# Section 5 · Normalized boundaries

Import `MotivicDualitySection5` for all declarations. The statements of the paper are gathered in
`MotivicDualitySection5/PaperStatements.lean`, whose header explains how the objects are represented and lists the differences from
the text. Theorem 1.2 of the introduction, whose proof is in Section 5, is included.

## Literature hypothesis

This section adds none. The rows marked † assume `EquivariantCompactification`, the hypothesis of
[Section 3](../section%203/README.md): smooth equivariant compactifications relative to a base with trivial action. It enters through
Theorem 3.3 (the involutivity of `D` and `D_S`) and Proposition 4.2 (the involutivity of `F` and `F_S`, and the first identity of (4.16)). All other rows are unconditional.

## Coverage

| Item | Lean | File | Status |
| --- | --- | --- | --- |
| Open immersion with its reduced closed complement: existence for every open immersion, open subset and closed immersion; uniqueness of the complement | `OpenClosedPair`, `pair_of_open`, `pair_of_open_subset`, `pair_of_closed`, `pair_complement_unique` | `OpenClosedPairs` | done |
| `j^* j_! = id`, `i^* i_! = id`, `i^* j_! = 0`, scissors; the same on the groups `𝓜` | `pair_identities`, `pair_identities_refined` | `OpenClosedPairs` | done |
| (5.1), the operations `j_*^F` and `Λ_F` | `OpenClosedPair.jStarF`, `OpenClosedPair.boundaryF`, `eq_5_1` | `Boundaries` | done |
| After (5.1), linearity for external coefficients | `eq_5_1_linear` | `Boundaries` | done † |
| Lemma 5.1, (5.2) | `lemma_5_1` | `Boundaries` | done † |
| Proof of Lemma 5.1: both extensions restrict to the class, (5.3), the exchange identities, and the result of applying `F_X` to (5.3) | `lemma_5_1_restrict`, `eq_5_3`, `exchange`, `lemma_5_1_difference` | `Boundaries` | done † |
| Proof of Lemma 5.1: `F_X i_! = i_! F_S` | `lemma_5_1_closed` | `Boundaries` | done |
| The basic puncture `𝔾ₘ ⊂ 𝔸¹`: `j_! β`, `j_*^F β`, `Λ_F β = 1 - a⁻¹ = P`, `∂ β = 1`, and the specialization `1 - 𝕃` | `basic_puncture`, `basic_puncture_boundary`, `basic_puncture_specialization` | `BasicPuncture` | done |
| (5.4), and `P F_S(α) = P D_S α` | `eq_5_4`, `eq_5_4_evaluation` | `Boundaries` | done |
| Proof of Theorem 1.2: `e_b F_T = e_b`, `e_b(Λ_F β) = i^* j_! β = 0` | `bounded_evaluation` | `Boundaries` | done † |
| Proof of Theorem 1.2: the kernel of `e_b` is `P R_S`, with a unique coefficient | `bounded_kernel` | `PaperStatements` | done |
| Theorem 1.2, existence, uniqueness and linearity of `∂`; (5.5) | `OpenClosedPair.boundary`, `theorem_1_2`, `eq_5_5` | `Boundaries` | done † |
| Theorem 1.2, (1.7) and (1.8), and the chain of equalities in the proof of (1.7) | `eq_1_7`, `eq_1_8`, `eq_1_7_chain` | `Boundaries` | done † |
| (5.6) | `eq_5_6`, `eq_5_6_eg` | `Boundaries` | done † |
| The ordinary operations `j_*` and `Λ = i^* j_*`, as geometric specializations | `ordinary_operations`, `geometric_specialization` | `Boundaries` | done |
| Before Theorem 1.2: `D_X j_* = j_! D_U` and `D_X j_! = j_* D_U`; `i_! Λ = j_* - j_!`; `D_S Λ = -Λ D_U` | `ordinary_exchange`, `ordinary_scissors`, `ordinary_duality` | `Boundaries` | done † |
| (5.7), and the formula for `∂` after `1 - 𝕃` is inverted | `eq_5_7`, `theorem_1_2_localized` | `Boundaries` | done † |
| Proposition 5.2, the inverse image of a pair and the restrictions `p_U`, `p_S` | `OpenClosedPair.Map`, `pair_preimage`, `map_of_preimage`, `map_open_part`, `map_closed_part` | `OpenClosedPairs` | done |
| Proposition 5.2, base change `i^* p_! = (p_S)_! i'^*` and `v^* j_! = j'_! (v_U)^*` | `proposition_5_2_base_change`, `proposition_5_2_base_change_open` | `OpenClosedPairs` | done |
| Proposition 5.2 for proper maps and for open immersions, and the same for `Λ_F` | `proposition_5_2_proper`, `proposition_5_2_open`, `proposition_5_2_proper_refined`, `proposition_5_2_open_refined` | `Naturality` | done |
| After Proposition 5.2: the second identity does not extend to closed immersions | `proposition_5_2_not_closed`, `proposition_5_2_closed_collapse` | `BasicPuncture` | done: in an example the two sides are the elements `1` and `0` of `R`; that `1 ≠ 0` in `R` is proved in [Section 6](../section%206/README.md), `lunit_transcendence` |
| After Proposition 5.2: duality exchanges `v^*` and `v^! = D v^* D` | `extraordinaryRestrict`, `extraordinary_exchange` | `Boundaries` | done † |

The formal arguments, for modules with the four operations and refined involutions, are in `Formalism` (`RefinedInvolution.Pair`); the pair of a variety is
`OpenClosedPair.toPair` †.

One remark is not formalized: the comparison of `j_*` and `i^* j_*` with the operations of the literature. No statement depends on it. That `1 - 𝕃` is not a unit of `R` is proved in
[Section 6](../section%206/README.md), `one_sub_lunit_not_unit`.
