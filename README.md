# galaxy-lean

Lean proofs drawn as a night sky.

[Lean](https://lean-lang.org) is a language for writing mathematical proofs that a computer can check. Its proofs are precise, but hard to read unless you already know the language. galaxy-lean turns a proof into a star map, so you can see how it holds together without reading the code.

It is made for people who are comfortable with mathematical notation but do not work in mathematics, such as engineers and former maths students.

## How to read the map

- **The theorem is at the centre.** The results it depends on spread outwards from it.
- **Each star is a name in the proof's Lean code**: a lemma, a definition or a rule.
- **Each line is a dependency.** It means that one proof names the other result.
- **Colour shows the area of maths**, such as geometry, algebra or logic.
- **Brightness shows the number of links.** The more connections a star has, the brighter it is.

Point at a star to light up its direct neighbours. Click it to see the statement in normal notation, a short explanation and its Lean name.

## What the map covers

The map follows the names written in a proof's code and stops at general results from elsewhere in the library. It does not go all the way down to the axioms of mathematics.

The proofs come from [Mathlib](https://github.com/leanprover-community/mathlib4), Lean's community maths library.

## Status

This is an early project. The first map, of Pythagoras' theorem, exists as a prototype and is not in this repository yet.
