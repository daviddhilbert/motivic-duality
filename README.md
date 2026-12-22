# Motivic duality and punctured neighborhoods

Lean 4 formalization, in progress, of the paper *Motivic duality and punctured neighborhoods*. The paper studies the duality
of Bittner on relative Grothendieck groups of varieties with an action of the roots of unity by means of motivic integration
over the Puiseux series field. The text itself is not in this repository yet; the Lean names and the tables below follow its
numbering.

## Layout

One Lake package in Lean 4.35.0 with Mathlib, with one library for each section of the paper. The root library
`MotivicDuality` imports them all.

| Folder | Section of the paper | Library | Status |
| --- | --- | --- | --- |
| [`section 2`](section%202) | Integration and residue-field coefficients | `MotivicDualitySection2` | formalized, except three points of Theorem 2.2 before evaluation, which later sections do not use |
| [`section 3`](section%203) | Duality by tame descent | `MotivicDualitySection3` | formalized, with one hypothesis from the literature; the last sentence of Lemma 3.2, before evaluation, for the trivial action |
| [`section 4`](section%204) | Retaining the punctured direction | `MotivicDualitySection4` | formalized, with the hypothesis of Section 3 |
| [`section 5`](section%205) | Normalized boundaries | `MotivicDualitySection5` | formalized, with the hypothesis of Section 3; includes Theorem 1.2 |
| [`section 6`](section%206) | Classes satisfying Bittner's equation | `MotivicDualitySection6` | formal part |
| [`section 7`](section%207) | Cyclic covers and the nearby tube | `MotivicDualitySection7` | not started |
| [`section 8`](section%208) | The ordinary triple point | `MotivicDualitySection8` | not started |

*Formal part* means proved for abstract interfaces with the properties of the refined involution. Sections 4 and 5 construct
these for Grothendieck groups of varieties, but the statements of Section 6 have not yet been carried over to them.

There is no `sorry`, and every declaration passes the axiom audit described below. Section 2 takes no hypothesis from the
literature. Section 3 takes one, the existence of smooth equivariant compactifications relative to a base with trivial action
(`EquivariantCompactification`, with sources); it is used for the involutivity and the uniqueness in Theorem 3.3 and for (3.8).
Section 4 adds none; it uses this one for the involutivity in Proposition 4.2, for the first identity of (4.16) and for
uniqueness. Section 5 adds none; Lemma 5.1 and Theorem 1.2 use this one, Proposition 5.2 does not. The tables in the READMEs of
[Section 2](section%202/README.md), [Section 3](section%203/README.md), [Section 4](section%204/README.md) and
[Section 5](section%205/README.md) go from the items of the paper to their Lean declarations.

## Building

The project requires Mathlib and [diamond-integral](https://github.com/daviddhilbert/diamond-integral) at release
formalization-v1.0 (commit `91e323d`), the formalization of Forey and Yin's bounded integral, which brings the revisions it
pins of ACVF-QE, special-transformations, hilbert-mathlib, integration-in-ACVF and Fubini-theorems.

```sh
lake exe cache get               # Mathlib; the other dependencies are compiled from source
lake build
python3 scripts/axiom_audit.py
```

The audit checks that every declaration of the project uses only `propext`, `Classical.choice` and `Quot.sound`. On macOS,
`sh scripts/build.sh` builds offline with the compiled dependencies write-protected, once they are present.

Continuous integration runs the build and the audit on every push to `main`. Pull requests get a light check of the sources
(`scripts/light_check.py`), since the dependencies take hours to compile.

## Licence

Everything in this repository is licensed under the [Apache License 2.0](LICENSE).
