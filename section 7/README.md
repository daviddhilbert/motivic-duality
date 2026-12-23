# Section 7 · Cyclic covers and the nearby tube

Import `MotivicDualitySection7` for all declarations. The statements of the paper are gathered in
`MotivicDualitySection7/PaperStatements.lean`, whose header explains how the objects are represented and lists the differences from
the text. They are about the Grothendieck groups of varieties. The sentences of the introduction that announce them are included.

## Literature hypothesis

This section adds none. The rows marked † assume `EquivariantCompactification`, the hypothesis of
[Section 3](../section%203/README.md), through Theorem 1.2 (Section 5) and Theorem 6.1 (Section 6). All other rows are unconditional;
in particular the computation of the boundary of the cyclic cover by integration is.

## Coverage

| Item | Lean | File | Status |
| --- | --- | --- | --- |
| (7.1) the cyclic cover `U_m → U`, inverse deck action, finite étale, smooth of dimension `d`, proper over `U` | `eq_7_1`, `cyclicCover`, `cyclicMap`, `kummerPointsEquiv`, `kummerPointsEquiv_action` | `KummerCover`, `CyclicCover`, `PaperStatements` | done |
| (7.2) `F_U β_m = a^d β_m` | `eq_7_2` | `CyclicCover` | done |
| (7.3) the part over `S` of `T_X(j_! β_m)` is `C_m = {(x, w) : x ∈ X(𝒪), res x ∈ S, w ≠ 0, f(x) = t w^m}` with label `res x` | `cyclicTube`, `eq_7_3`, `cyclicTube_eq`, `cyclicTubeSet_mem_iff`, `cyclicTubeSet_label` | `CyclicCover`, `CyclicTube`, `PaperStatements` | done |
| Lemma 7.1, the positive infinitesimal type (with a residue tuple) | `lemma_7_1`, `positive_type`, `positive_type_sum`, `positive_type_set` | `PositiveType`, `PaperStatements` | done |
| Lemma 7.2, first display: the presentation of `A_τ` for every `τ`, bounded value-group pieces, one rational value vector per piece | `lemma_7_2_at`, `PresentationAt`, `lemma_7_2_at_uniformizer`, `lemma_7_2_gammaFibre_bounded`, `lemma_7_2_residue_patterns`; the value-group pieces as one formula in the parameter: `gammaFibre_formula`; the value vector: `PresentationPieceAt.refineValues_value`; total finiteness: `transport_fibre_bound`; the label: `PresentationAt.stratumBijection_label` | `UniformLift`, `UniformDecomposition` | done, stratum by stratum |
| Lemma 7.2, (7.4): joint homogeneous RV presentation, one base presentation and one `N` for all strata | `lemma_7_2`, `lemma_7_2_base_joint`, `lemma_7_2_all`, `BasePresentation`, `JointPresentation`, `logEval_jointObject` | `UniformLift`, `UniformDecomposition` | done, stratum by stratum |
| (7.5), the monomial map `(v_j) ↦ (v_j r^{-m q_j})`, and the action of `μ_m` after it, the inflation of (2.4) | `eq_7_5`, `eq_7_5_action`, `NormalizedTuple`, `monomial_map`, `monomial_action`, `monodromyAction` | `MonomialAction`, `PaperStatements` | done, on the fibres over the parameter; the associated families `T_u ×^{μ_N} Y_ν` are not formed |
| (7.6), the nearby presentation `ψ_f = Σ [V_ν → S] c^{ℓ_ν} χ_b(P_ν)` | `eq_7_6` | `CyclicVolume` | done |
| Lemma 7.3 and (7.7) | `lemma_7_3`, `lemma_7_3_general`, `cone_euler`, `P_mul_gammaWeight`; (7.7) is `gammaWeight_cone` (Section 4) | `ConeEuler`, `ConeWeight` | done |
| Proposition 7.4, (7.8), its geometric form, (7.9), (7.10), `B_m ≅ C_m × (1 + 𝔪)` | `proposition_7_4`, `eq_7_8`, `proposition_7_4_geometric`, `eq_7_9_7_10`, `cls_thickTubeSet`, `volLog_thickTubeSet` | `CyclicVolume`, `CyclicTube`, `ThickStrata` | done |
| Proposition 7.5, (7.11), (7.12), and (1.10) of the introduction | `proposition_7_5`, `intro_boundary`; for a given `m`: `boundaries_of_cyclicTube` | `CyclicVolume`, `CyclicCover`, `PaperStatements` | done |
| Theorem 1.1, (1.4), and `ψ_f ∈ G_{d-1}(S)` | `theorem_1_1`, `intro_main`; for a given `m`: `theorem_1_1_of_cyclicTube` | `CyclicVolume`, `CyclicCover`, `PaperStatements` | done † |
| Corollary 7.7, (7.13): costalks, proper pushforward | `corollary_7_7`; for any class with the duality equation: `relDuality_stalk_of_eigen`, `relDuality_push_of_eigen` | `Corollaries`, `PaperStatements` | done †; the general part is unconditional |
| The check for `f = x^r`, `m = r h`: `ψ_f = ∂ β_m = [μ_r]`, `Λ_F β_m = P [μ_r]` | `power_check` | `PowerCheck` | done, for every `h` |
| Remark 7.6, the analogy with the Wang sequence | | | not formalized |

## How the proof is organised

* `Reduction`: for any smooth proper source over `U`, `Λ_F` is `a^{-d}` times the refined volume over `S` of the twist; so (7.11),
  (7.12) and Theorem 1.1 follow from (7.8) for one `m`.
* `TubeFamily`, `SmallBaseLift`, `UniformLift`: the strata of the tubes `A_τ = {rv f(x) = rv τ}` form one family over `ℂ`; the bounded lift
  of Forey and Yin (Lemma 6.21 of the library), chosen once over `ℂ ∪ {t}`, is transported to every `τ` of positive valuation by
  Lemma 7.1, and gives the joint RV object of each stratum of the thickened tube `B_m`.
* `RVBase`, `AngleInvariance`, `UniformDecomposition`, `MonomialAction`: a relative decomposition of the object at `t` is definable over `ℂ ∪ {t}` (RV
  stable embeddedness), transported in the same way; its value-group pieces depend only on `v(u)` (angle invariance), and its residue
  pieces, normalized by roots of `u`, do not depend on the root (Lemma 7.1 with residue tuples), which gives the monomial map (7.5)
  and the action of `μ_m` on the normalized coordinates.
* `ConeEuler`, `ConeWeight`: the cones over the value-group pieces have `χ_b = 0` and `χ_g = −χ_g` of the fibre, and `P² = −cP`, so
  the joint object has `a P` times the refined value of the object at `t`, piece by piece.
* `CyclicTube`, `ThickStrata`, `CyclicVolume`: (7.3), `B_m ≅ C_m × (1 + 𝔪)`, the strata, and the assembly.

## What is not formalized

Remark 7.6 (the comparison with the Wang sequence and mixed Hodge structures) is an analogy and is not formalized; no statement depends on
it. The text's observation that the class of `μ_r` with the inverse action equals that with the standard action is not stated.
