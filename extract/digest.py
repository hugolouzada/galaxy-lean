#!/usr/bin/env python3
"""Turn Lean proofs into the data for the star maps.

The script starts at each theorem in settings.json and follows the names written in the results
that are opened. Two sources are combined:

- the .ilean files that Lean writes next to each compiled module, which say where in the source
  each name is written;
- Facts.lean, which asks Lean itself for kinds, statements and the theorems a proof uses. That
  includes the ones that tactics such as `simp` found and nobody wrote down.

Run it with `python3 digest.py`, after `lake exe cache get`.

In settings.json:

- `background` lists names that are never drawn or opened. `Iff.*` stands for every name inside
  the namespace `Iff`, but not for `Iff` itself.
- `levels` says how far to open results: 0 opens only the theorem, 1 also opens every result
  written directly in it, and so on. The default is 0.
- `open` lists further results to open wherever they are reached. A module name opens everything
  defined in that module.
"""
import argparse
import collections
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ILEAN_VERSION = 6
TEXT_FIELDS = ("area", "title", "notation", "explanation")


class DigestError(Exception):
    """A problem to report to the person running the script, without a traceback."""


# ---------------------------------------------------------------- Lean source text

def utf16_index(line, column):
    """Lean counts columns in UTF-16 units, in which characters such as 𝕜 count twice."""
    units = 0
    for index, char in enumerate(line):
        if units >= column:
            return index
        units += 2 if ord(char) > 0xFFFF else 1
    return len(line)


def without_comments(text):
    """Replace comments and string literals by spaces, so that positions stay the same."""
    out = list(text)
    i, n = 0, len(text)
    while i < n:
        start = i
        if text.startswith("--", i):
            i = text.find("\n", i)
            i = n if i < 0 else i
        elif text.startswith("/-", i):
            nested, i = 1, i + 2
            while i < n and nested:
                if text.startswith("/-", i):
                    nested, i = nested + 1, i + 2
                elif text.startswith("-/", i):
                    nested, i = nested - 1, i + 2
                else:
                    i += 1
        elif text.startswith("'\"'", i):
            i += 3
            continue
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
        else:
            i += 1
            continue
        for k in range(start, min(i, n)):
            if out[k] != "\n":
                out[k] = " "
    return "".join(out)


def statement_end(text):
    """Where the statement ends, in the text that follows a declared name, or None.

    That is the first `:=`, `where` or `| pattern =>` outside brackets. A `:=` that belongs to a
    `let` or `have` inside the statement does not count.
    """
    depth = pending = i = 0
    while i < len(text):
        char = text[i]
        if char in "([{⟨":
            depth += 1
        elif char in ")]}⟩":
            depth -= 1
        elif depth == 0:
            starts_word = i == 0 or not re.match(r"[\w.'!?]", text[i - 1])
            word = re.match(r"(let|have|letI|haveI|where)\b", text[i:]) if starts_word else None
            if word and word[1] == "where":
                return i
            if word:
                pending += 1
                i += len(word[1])
                continue
            if text.startswith(":=", i):
                if not pending:
                    return i
                pending -= 1
                i += 2
                continue
            if char == "|" and not text[text.rfind("\n", 0, i) + 1:i].strip():
                if "=>" in text[i:].split("\n\n")[0].split(":=")[0]:
                    return i
        i += 1
    return None


# ---------------------------------------------------------------- Compiled modules

class Module:
    """One module: its .ilean file and its source."""

    def __init__(self, name, ilean, source):
        self.name = name
        data = json.loads(ilean.read_text(encoding="utf-8"))
        if data.get("version") != ILEAN_VERSION:
            raise DigestError(
                f"{name}: the .ilean file has version {data.get('version')}, but this script "
                f"reads version {ILEAN_VERSION}. The format may have changed: check digest.py.")
        self.text = source.read_text(encoding="utf-8")
        self.lines = self.text.split("\n")
        self.offsets = [0]
        for line in self.lines:
            self.offsets.append(self.offsets[-1] + len(line) + 1)
        self.clean = without_comments(self.text)
        self.decls = data["decls"]
        self.definitions = {}  # name -> (offset, name of the source declaration or None)
        self.usages = {}       # parent declaration or None -> [(offset, module, name)]
        flat = data["references"]
        for (kind, module, name), entry in zip(flat[::2], flat[1::2]):
            if kind != 0:  # a local variable
                continue
            where = entry["definition"]
            if where:
                parent = where[4] if len(where) > 4 else None
                self.definitions[name] = (self.offset(*where[:2]), parent)
            for use in entry["usages"]:
                parent = use[4] if len(use) > 4 else None
                self.usages.setdefault(parent, []).append((self.offset(*use[:2]), module, name))

    def offset(self, line, column):
        return self.offsets[line] + utf16_index(self.lines[line], column)

    def is_data_type(self, name):
        """Whether a declaration is a structure, class or inductive type."""
        start = self.offset(*self.decls[name][0:2])
        end = self.offset(*self.decls[name][4:6])
        return bool(re.search(r"\b(structure|class|inductive)\b", self.clean[start:end]))

    def written(self, name):
        """The names written in a declaration: {name: (module, "statement" or "proof")}."""
        if name in self.decls:
            return self.written_in_source(name)
        if name not in self.definitions:
            return {}  # made by Lean, with no place in the source
        offset, parent = self.definitions[name]
        if parent and parent != name and parent in self.decls:
            # A field, a `to_additive` copy or similar: it comes from another declaration.
            return {parent: (self.name, "statement" if self.is_data_type(parent) else "proof")}
        return self.written_after(offset, name)

    def written_in_source(self, name):
        begin, end = self.offset(*self.decls[name][0:2]), self.offset(*self.decls[name][2:4])
        name_start, name_end = (self.offset(*self.decls[name][4:6]),
                                self.offset(*self.decls[name][6:8]))
        split = None if self.is_data_type(name) else statement_end(self.clean[name_end:end])
        split = end if split is None else name_end + split
        parents = [name] + [other for other, place in self.decls.items()
                            if other.startswith(name + ".")
                            and begin <= self.offset(*place[0:2])
                            and self.offset(*place[2:4]) <= end]
        found = {}
        for parent in parents:
            for offset, module, other in self.usages.get(parent, ()):
                if offset >= name_start and other not in parents:
                    self.add(found, other, module, "proof" if offset >= split else "statement")
        return found

    def written_after(self, offset, name):
        """For a declaration missing from `decls`, which is the case for aliases.

        It ends where the next line starts in the first column.
        """
        after = re.compile(r"\n(?=\S)").search(self.clean, offset)
        end = after.start() if after else len(self.clean)
        found = {}
        for place, module, other in self.usages.get(None, ()):
            if offset <= place < end and other != name:
                self.add(found, other, module, "proof")
        return found

    @staticmethod
    def add(found, name, module, part):
        if part == "proof" or name not in found:
            found[name] = (module, part)


class Library:
    """Finds modules in the places that Lake reports."""

    def __init__(self):
        env = dict(line.split("=", 1) for line in
                   run(["lake", "env", "printenv"]).splitlines() if "=" in line)
        toolchain = pathlib.Path(env["LEAN_SYSROOT"])
        self.compiled = list(dict.fromkeys(
            [pathlib.Path(p) for p in env["LEAN_PATH"].split(":") if p]
            + [toolchain / "lib/lean"]))
        self.sources = list(dict.fromkeys(
            [pathlib.Path(p) for p in env["LEAN_SRC_PATH"].split(":") if p]
            + [toolchain / "src/lean"]))
        self.modules = {}

    @staticmethod
    def find(folders, module, suffix):
        for folder in folders:
            path = folder / (module.replace(".", "/") + suffix)
            if path.is_file():
                return path
        return None

    def has_module(self, name):
        return self.find(self.compiled, name, ".ilean") is not None

    def module(self, name):
        if name not in self.modules:
            ilean = self.find(self.compiled, name, ".ilean")
            source = self.find(self.sources, name, ".lean")
            if not ilean or not source:
                raise DigestError(f"{name}: cannot find its .ilean file or its source. "
                                  "Has `lake exe cache get` been run?")
            self.modules[name] = Module(name, ilean, source)
        return self.modules[name]


def run(command, **options):
    try:
        result = subprocess.run(command, cwd=HERE, capture_output=True, text=True, **options)
    except FileNotFoundError:
        raise DigestError(f"cannot run `{command[0]}`. Is it installed and on the PATH?") from None
    if result.returncode:
        raise DigestError(f"`{' '.join(command)}` failed:\n{result.stdout}{result.stderr}")
    return result.stdout


# ---------------------------------------------------------------- Facts from Lean

class Facts:
    """Asks Facts.lean about names. Answers are kept in .lake, because Lean needs a while to load
    Mathlib. They are dropped when Lean, Mathlib or Facts.lean changes."""

    def __init__(self, use_cache=True):
        stamp = hashlib.sha256()
        for name in ("Facts.lean", "lean-toolchain", "lake-manifest.json"):
            stamp.update((HERE / name).read_bytes())
        self.stamp = stamp.hexdigest()
        self.path = HERE / ".lake" / "facts-cache.json" if use_cache else None
        self.known, self.followed = {}, set()
        if self.path and self.path.is_file():
            saved = json.loads(self.path.read_text(encoding="utf-8"))
            if saved["stamp"] == self.stamp:
                self.known, self.followed = saved["known"], set(saved["followed"])

    def load(self, names, follow=()):
        """Fetch facts about names, and for those in `follow` also about their proof's theorems."""
        names = sorted(set(names) - set(self.known))
        follow = sorted(set(follow) - self.followed)
        if not names and not follow:
            return
        print(f"Asking Lean about {len(set(names) | set(follow))} names...", file=sys.stderr)
        with tempfile.TemporaryDirectory() as folder:
            question, answer = pathlib.Path(folder, "in.json"), pathlib.Path(folder, "out.json")
            question.write_text(json.dumps({"names": names, "follow": follow}), encoding="utf-8")
            run(["lake", "env", "lean", "Facts.lean"],
                env=dict(os.environ, FACTS_IN=str(question), FACTS_OUT=str(answer)))
            self.known.update(json.loads(answer.read_text(encoding="utf-8")))
        self.followed.update(follow)
        if self.path:
            self.path.write_text(json.dumps({"stamp": self.stamp, "known": self.known,
                                             "followed": sorted(self.followed)}),
                                 encoding="utf-8")

    def __getitem__(self, name):
        return self.known[name]


def fingerprint(statement):
    """A short hash of a formal statement. Line breaks and universe numbering do not matter."""
    universes = {}
    text = re.sub(r"\bu_\d+", lambda m: universes.setdefault(m[0], f"u{len(universes)}"),
                  " ".join(statement.split()))
    return hashlib.sha256(text.encode()).hexdigest()[:12]


def readable(name):
    """`_private.Some.Module.0.Nat.P` is written `Nat.P` in the source."""
    return re.sub(r"^_private\..*?\.0\.", "", name)


# ---------------------------------------------------------------- Following names

class Background:
    """The names that are never drawn. `Iff.*` stands for all names inside `Iff`."""

    def __init__(self, entries):
        self.names = {entry for entry in entries if not entry.endswith(".*")}
        self.namespaces = tuple(entry[:-1] for entry in entries if entry.endswith(".*"))

    def __contains__(self, name):
        return name in self.names or name.startswith(self.namespaces)


def follow(library, facts, theorem, levels, opened_names, opened_modules, background):
    """Follow written names from a theorem. Returns ({name: module}, opened, written links)."""
    modules, opened, links = {theorem: facts[theorem]["module"]}, set(), {}
    # Names are visited in order of distance, so the first distance found is the shortest.
    distance, waiting = {theorem: 0}, collections.deque([theorem])
    while waiting:
        name = waiting.popleft()
        if not (distance[name] <= levels or name in opened_names
                or modules[name] in opened_modules):
            continue
        opened.add(name)
        for other, (module, part) in library.module(modules[name]).written(name).items():
            # Names from Lean's own implementation are syntax, not mathematics.
            if other in background or module.split(".")[0] == "Lean":
                continue
            links[name, other] = part
            if other not in distance:
                modules[other], distance[other] = module, distance[name] + 1
                waiting.append(other)
    return modules, opened, links


def depths(theorem, links):
    """The longest chain of written links from the theorem to each name.

    Names that lead back to each other count as one step and share a depth, so a cycle cannot
    make a chain endless.
    """
    targets = {theorem: []}
    for start, end in sorted(links):
        targets.setdefault(start, []).append(end)
        targets.setdefault(end, [])
    # Tarjan's algorithm, without recursion. Groups come out with the last in a chain first.
    index, low, group, stack, groups = {}, {}, {}, [], []
    index[theorem] = low[theorem] = 0
    stack.append(theorem)
    work = [(theorem, iter(targets[theorem]))]
    while work:
        name, rest = work[-1]
        for other in rest:
            if other not in index:
                index[other] = low[other] = len(index)
                stack.append(other)
                work.append((other, iter(targets[other])))
                break
            if other not in group:
                low[name] = min(low[name], index[other])
        else:
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[name])
            if low[name] == index[name]:
                members = []
                while not members or members[-1] != name:
                    members.append(stack.pop())
                    group[members[-1]] = len(groups)
                groups.append(members)
    depth = [0] * len(groups)
    for number in range(len(groups) - 1, -1, -1):
        for name in groups[number]:
            for other in targets[name]:
                if group[other] != number:
                    depth[group[other]] = max(depth[group[other]], depth[number] + 1)
    return {name: depth[number] for name, number in group.items()}


def explore(library, facts, entry, background):
    """Follow the names for one theorem in the settings."""
    opened_modules = {name for name in entry.get("open", []) if library.has_module(name)}
    opened_names = set(entry.get("open", [])) - opened_modules
    found = follow(library, facts, entry["theorem"], entry.get("levels", 0),
                   opened_names, opened_modules, background)
    for name in sorted(opened_names - found[1]):
        print(f"{entry['id']}: {name} is never reached, so opening it has no effect",
              file=sys.stderr)
    return found


def build(facts, entry, found, background):
    """The data for one theorem, and the names in it."""
    theorem = entry["theorem"]
    modules, opened, links = found
    unknown = {name for name in modules if facts[name] is None}
    if unknown:
        print(f"{entry['id']}: left out, not known to Lean: {', '.join(sorted(unknown))}",
              file=sys.stderr)
        links = {pair: part for pair, part in links.items() if pair[1] not in unknown}
    depth = depths(theorem, links)
    rows = [{"from": a, "to": b, "in": part, "via": "written"} for (a, b), part in links.items()]
    tactic_depth = {}
    for name in opened:
        for other in facts[name]["proofTheorems"]:
            if other in background or other == name or (name, other) in links:
                continue
            rows.append({"from": name, "to": other, "in": "proof", "via": "tactic"})
            if other not in depth:
                tactic_depth[other] = max(tactic_depth.get(other, 0), depth[name] + 1)
    depth.update(tactic_depth)
    data = {
        "format": 1, "id": entry["id"], "theorem": theorem,
        "nodes": [{"name": name, "depth": depth[name], "opened": name in opened}
                  for name in sorted(depth)],
        "links": sorted(rows, key=lambda row: (row["from"], row["to"])),
    }
    return data, set(depth)


# ---------------------------------------------------------------- Settings and output

def read_settings(path, library, facts):
    try:
        settings = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        raise DigestError(f"cannot read {path}: {error}") from None
    background = Background(settings["background"])
    seen = set()
    for entry in settings["theorems"]:
        if not re.fullmatch(r"[a-z0-9]+(-[a-z0-9]+)*", entry["id"]):
            raise DigestError(f"id {entry['id']!r}: use lower-case letters, digits and hyphens")
        if entry["id"] in seen:
            raise DigestError(f"id {entry['id']!r} is used twice")
        seen.add(entry["id"])
        levels = entry.get("levels", 0)
        if type(levels) is not int or levels < 0:
            raise DigestError(f"{entry['id']}: levels must be 0 or a larger whole number")
        hidden = [name for name in [entry["theorem"], *entry.get("open", [])]
                  if name in background]
        if hidden:
            raise DigestError(f"{entry['id']}: background names cannot be opened: "
                              + ", ".join(hidden))
    names = background.names | {entry["theorem"] for entry in settings["theorems"]}
    for entry in settings["theorems"]:
        names |= {name for name in entry.get("open", []) if not library.has_module(name)}
    facts.load(names)
    missing = sorted(name for name in names if facts[name] is None)
    if missing:
        raise DigestError("these names in the settings are not in Mathlib: " + ", ".join(missing))
    return settings


def update_dictionary(old, facts, used):
    """Add new names and refresh the facts. Text written by hand is never changed."""
    entries = {}
    for name, entry in old.items():
        # An entry that no theorem uses stays if somebody wrote text for it.
        if name in used or entry.get("reviewed") or any(entry.get(f) for f in TEXT_FIELDS):
            entries[name] = dict(entry)
    for name in used:
        fact = facts[name]
        new = {"kind": fact["kind"], "module": fact["module"],
               "fingerprint": fingerprint(fact["statement"])}
        entry = entries.get(name)
        if entry is None:
            entry = {**new, **{field: "" for field in TEXT_FIELDS}, "reviewed": False}
            if readable(name) != name:
                entry["label"] = readable(name)
        else:
            if entry.get("fingerprint") != new["fingerprint"]:
                entry["reviewed"] = False
            entry.update(new)
        entries[name] = entry
    return dict(sorted(entries.items()))


def write_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
    path.write_text(text, encoding="utf-8", newline="\n")


def main():
    parser = argparse.ArgumentParser(description="Turn Lean proofs into data for the star maps.")
    parser.add_argument("--settings", type=pathlib.Path, default=HERE / "settings.json")
    parser.add_argument("--out", type=pathlib.Path, default=HERE.parent / "site" / "data",
                        help="the folder to write to (default: site/data)")
    parser.add_argument("--no-cache", action="store_true",
                        help="ask Lean about every name again")
    options = parser.parse_args()

    library, facts = Library(), Facts(use_cache=not options.no_cache)
    settings = read_settings(options.settings, library, facts)
    dictionary_path = options.out / "nodes.json"
    old = {}
    if dictionary_path.is_file():
        old = json.loads(dictionary_path.read_text(encoding="utf-8"))["nodes"]

    background = Background(settings["background"])
    explored = [(entry, explore(library, facts, entry, background))
                for entry in settings["theorems"]]
    facts.load({name for _, (modules, _, _) in explored for name in modules},
               follow={name for _, (_, opened, _) in explored for name in opened})
    results, used = [], set()
    for entry, found in explored:
        data, names = build(facts, entry, found, background)
        results.append(data)
        used |= names
    manifest = json.loads((HERE / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = next(p["inputRev"] for p in manifest["packages"] if p["name"] == "mathlib")
    lean = (HERE / "lean-toolchain").read_text(encoding="utf-8").strip().split(":")[-1]

    for data in results:
        write_json(options.out / "theorems" / f"{data['id']}.json", data)
        written = sum(link["via"] == "written" for link in data["links"])
        print(f"{data['id']}: {len(data['nodes'])} names, {written} written links, "
              f"{len(data['links']) - written} tactic links")
    write_json(dictionary_path, {"format": 1, "mathlib": mathlib, "lean": lean,
                                 "nodes": update_dictionary(old, facts, used)})
    write_json(options.out / "index.json", {
        "format": 1,
        "theorems": [{"id": data["id"], "theorem": data["theorem"]} for data in results]})


if __name__ == "__main__":
    try:
        main()
    except DigestError as problem:
        sys.exit(f"digest.py: {problem}")
