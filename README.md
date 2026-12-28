# galaxy-lean

Lean proofs drawn as a night sky: **https://hugolouzada.github.io/galaxy-lean/**

[Lean](https://lean-lang.org) is a language for writing mathematical proofs that a computer can check. Its proofs are precise, but hard to read unless you already know the language. galaxy-lean turns a proof into a star map, so you can see how it holds together without reading the code.

It is made for people who are comfortable with mathematical notation but do not work in mathematics, such as engineers and former maths students.

## How to read the map

- **The theorem is at the centre.** The results it depends on spread outwards from it.
- **Each star is a name written in the Lean code**: a lemma, a definition or a rule. The name is either in the proof itself or in one of the results it uses.
- **Each line is a dependency.** It means that one proof names the other result.
- **Colour shows the area of maths**, such as number theory, algebra or order.
- **Brightness shows the number of links.** The more connections a star has, the brighter it is.

Point at a star to light up its direct neighbours. Click it to see the statement in normal notation, a short explanation and its Lean name.

## What the map covers

The map opens every result named in the proof once, and then stops. It does not go all the way down to the axioms of mathematics. It leaves out plain logic, such as "and" and "if and only if", and number sets such as ℕ.

Some steps have no star, because Lean's automatic tactics found them without naming a result.

The proofs come from [Mathlib](https://github.com/leanprover-community/mathlib4), Lean's community maths library.

## Theorems

- Infinitely many primes (`Nat.exists_infinite_primes`)

## How it works

- `extract/` turns a Lean proof into a graph file. `settings.json` lists the theorems and how far to open each one.
- `site/data/theorems/` holds one graph file per theorem: its stars and their links.
- `site/data/nodes.json` is a dictionary shared by all theorems. It holds the title, notation and explanation of each star, so the same Lean result reads the same on every map.
- `site/` is the website: plain HTML, CSS and JavaScript, with no build step.

To see the website on your computer, run this and open http://localhost:8000:

```
python3 -m http.server --directory site
```

To extract the graphs again, install [Lean](https://lean-lang.org/install/) first. Mathlib needs about 8 GB of disk space.

```
cd extract
lake exe cache get
python3 digest.py
python3 check.py
```

New stars start without a text. `check.py` lists the ones that still need one, and `check.py --draft` skips that check.

## Status

This is an early project, with one map so far. The titles, notation and explanations are written for this project, with the help of Claude. They are not part of Mathlib.
