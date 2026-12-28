#!/usr/bin/env python3
"""Check the data in site/data before it is published. Prints every problem it finds.

With --draft, the texts in the dictionary may still be empty or unreviewed.
"""
import argparse
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
TEXT_FIELDS = ("area", "title", "notation", "explanation")


def load(path, problems):
    def pairs(items):
        result = {}
        for key, value in items:
            if key in result:
                problems.append(f"{path.name}: {key} appears twice")
            result[key] = value
        return result
    try:
        data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=pairs)
    except (OSError, ValueError) as error:
        problems.append(f"{path.name}: cannot be read ({error})")
        return None
    if data.get("format") != 1:
        problems.append(f"{path.name}: format is {data.get('format')!r}, not 1")
    return data


def duplicates(items):
    seen, twice = set(), set()
    for item in items:
        (twice if item in seen else seen).add(item)
    return sorted(twice)


def check_theorem(entry, data, dictionary, draft, problems):
    def problem(text):
        problems.append(f"{entry['id']}: {text}")

    if (data["id"], data["theorem"]) != (entry["id"], entry["theorem"]):
        problem("the id or theorem differs from index.json")
    names = [node["name"] for node in data["nodes"]]
    nodes = set(names)
    for name in duplicates(names):
        problem(f"{name} appears twice")
    for start, end in duplicates((link["from"], link["to"]) for link in data["links"]):
        problem(f"the link {start} -> {end} appears twice")
    if data["theorem"] not in nodes:
        problem("the theorem itself is missing")

    targets, drawn = {}, {data["theorem"]}
    for link in data["links"]:
        for name in (link["from"], link["to"]):
            if name not in nodes:
                problem(f"the link {link['from']} -> {link['to']} points to a missing name")
        if link["in"] not in ("statement", "proof") or link["via"] not in ("written", "tactic"):
            problem(f"the link {link['from']} -> {link['to']} has an unknown type")
        targets.setdefault(link["from"], []).append(link["to"])
        if link["via"] == "written":
            drawn |= {link["from"], link["to"]}

    reached, waiting = set(), [data["theorem"]]
    while waiting:
        name = waiting.pop()
        if name not in reached:
            reached.add(name)
            waiting += targets.get(name, [])
    for name in sorted(nodes - reached):
        problem(f"{name} cannot be reached from the theorem")

    for name in sorted(nodes):
        text = dictionary.get(name)
        if text is None:
            problem(f"{name} is missing from nodes.json")
        elif name in drawn and not draft:
            empty = [field for field in TEXT_FIELDS if not str(text.get(field) or "").strip()]
            if empty:
                problem(f"{name} has no {', '.join(empty)}")
            if text.get("reviewed") is not True:
                problem(f"{name} is not reviewed")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--data", type=pathlib.Path, default=HERE.parent / "site" / "data")
    parser.add_argument("--draft", action="store_true", help="skip the checks on texts")
    options = parser.parse_args()

    problems = []
    index = load(options.data / "index.json", problems)
    dictionary = load(options.data / "nodes.json", problems)
    if index and dictionary:
        for field in ("id", "theorem"):
            for value in duplicates(entry[field] for entry in index["theorems"]):
                problems.append(f"index.json: {field} {value} appears twice")
        for entry in index["theorems"]:
            data = load(options.data / "theorems" / f"{entry['id']}.json", problems)
            if data:
                check_theorem(entry, data, dictionary["nodes"], options.draft, problems)
    for line in problems:
        print(line)
    if problems:
        sys.exit(f"{len(problems)} problem{'s' if len(problems) > 1 else ''} found")
    print("No problems found")


if __name__ == "__main__":
    main()
