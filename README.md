# Motivic duality and punctured neighborhoods

Lean 4 formalization of the paper *Motivic duality and punctured neighborhoods*. The paper studies the duality
of Bittner on relative Grothendieck groups of varieties with an action of the roots of unity by means of motivic integration
over the Puiseux series field.

- **The paper** is in [`paper/`](paper) ([PDF](paper/motivic-duality.pdf), [LaTeX source](paper/motivic-duality.tex)). The Lean
  names and the tables below follow its numbering.
- **The [blueprint](https://daviddhilbert.github.io/motivic-duality/)** gives each statement with an outline of its proof and links to
  its Lean declarations, and shows how the statements depend on each other.

All sections with proofs, 2 to 8, are formalized; what is left out is listed in the table and in the README of each section.

## Layout

One Lake package in Lean 4.35.0 with Mathlib, with one library for each section of the paper. The root library
`MotivicDuality` imports them all. Of the results stated in the introduction, Theorem 1.1 is `theorem_1_1` in Section 7 and
Theorem 1.2 is in Section 5. The displayed formulas of the introduction restate results of the later sections, except (1.5),
which quotes a formula of Bittner for comparison and is not used.

| Folder | Section of the paper | Library | Status |
| --- | --- | --- | --- |
| [`section 2`](section%202) | Integration and residue-field coefficients | `MotivicDualitySection2` | formalized, except a few side remarks and examples listed in its README |
| [`section 3`](section%203) | Duality by tame descent | `MotivicDualitySection3` | formalized, with one hypothesis from the literature |
| [`section 4`](section%204) | Retaining the punctured direction | `MotivicDualitySection4` | formalized, with the hypothesis of Section 3 |
| [`section 5`](section%205) | Normalized boundaries | `MotivicDualitySection5` | formalized, with the hypothesis of Section 3; includes Theorem 1.2 |
| [`section 6`](section%206) | Classes satisfying Bittner's equation | `MotivicDualitySection6` | formalized, with the hypothesis of Section 3; Propositions 6.3 and 6.4 do not use it |
| [`section 7`](section%207) | Cyclic covers and the nearby tube | `MotivicDualitySection7` | formalized, with the hypothesis of Section 3; includes Theorem 1.1; the computation of the boundary (Propositions 7.4 and 7.5) does not use it |
| [`section 8`](section%208) | The ordinary triple point | `MotivicDualitySection8` | formalized: (8.1) to (8.14); the formulas for the nearby fibre are proved by integration, without a resolution formula, and do not use the hypothesis of Section 3; the blowup is described on its two charts, and the genus of the residue curve is not formalized |

There is no `sorry`, and every declaration passes the axiom audit described below. Section 2 takes no hypothesis from the
literature. Section 3 takes one, the existence of smooth equivariant compactifications relative to a base with trivial action
(`EquivariantCompactification`, with sources); it is used for the involutivity and the uniqueness in Theorem 3.3 and for (3.8).
Section 4 adds none; it uses this one for the involutivity in Proposition 4.2, for the first identity of (4.16) and for
uniqueness. Section 5 adds none; Lemma 5.1 and Theorem 1.2 use this one, Proposition 5.2 does not. Section 6 adds none;
Theorem 6.1, Corollary 6.2, (6.9) for general classes and Proposition 6.5 use this one, Propositions 6.3 and 6.4 do not.
Section 7 adds none; Theorem 1.1 and Corollary 7.7 use this one, Lemmas 7.1 to 7.3 and Propositions 7.4 and 7.5 do not.
Section 8 adds none; only the second proof of (8.7), through the boundary, and the linearity of the costalk use this one. The first
proof of (8.7) gives the duality equation for the ordinary triple point without any hypothesis.

The coefficient ring `R` is not zero: Section 6 proves that the class of the affine line is transcendental over the integers
in `R`, and that `1 - 𝕃` is not a unit. The projectivized normal bundle in Proposition 6.3 is constructed as a scheme, by gluing
the projective spectra of the symmetric algebras of the conormal modules.

The tables in the READMEs of [Section 2](section%202/README.md), [Section 3](section%203/README.md),
[Section 4](section%204/README.md), [Section 5](section%205/README.md), [Section 6](section%206/README.md), [Section 7](section%207/README.md) and
[Section 8](section%208/README.md) go from the items of the paper to their Lean declarations.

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

Everything in this repository, including the paper and the blueprint, is licensed under the
[Apache License 2.0](LICENSE), except `blueprint/src/dependency_graph.py`, which keeps its MIT notice.
