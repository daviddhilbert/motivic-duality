# Section 4 · Retaining the punctured direction

Import `MotivicDualitySection4` for all declarations. The statements of the paper are gathered in
`MotivicDualitySection4/PaperStatements.lean`, whose header explains how the objects are represented and lists the differences from
the text.

## Literature hypothesis

This section adds none. The rows marked † assume `EquivariantCompactification`, the hypothesis of
[Section 3](../section%203/README.md): smooth equivariant compactifications relative to a base with trivial action. It is used only to
show that smooth sources proper over the base generate the relative Grothendieck group. All other rows are unconditional.

## Coverage

| Item | Lean | File | Status |
| --- | --- | --- | --- |
| Before (4.1), the isomorphisms of the two components of `Q ∖ Δ` with `Q`, and the integral shear of `Δ` | `scissors_upper`, `scissors_lower`, `scissors_shear` | `ScissorsPlane` | done |
| Before (4.1), `[Q] = 2[Q] + [Δ] = -[Δ]` and the relation `P² = -cP` | `scissors_quadrant`, `scissors_quadrant_neg`, `scissors_diagonal`, `scissors_relation`, `scissors_weight` | `ScissorsPlane` | done |
| (4.1), the coefficient algebra and `𝓜_S` | `CoeffAlg`, `RefinedModule`, `MS`, `eq_4_1`, `eq_4_1_module` | `CoefficientAlgebra`, `LogVolume` | done |
| (4.2), the injectivity of `r ↦ P r` from `R_S` to `𝓜_S` | `eq_4_2` | `CoefficientAlgebra` | done |
| After (4.2), the evaluations `e_b`, `e_g` with `e_b(P) = 0`, `e_g(P) = -c` | `evaluation_b`, `evaluation_g` | `CoefficientAlgebra` | done |
| After (4.2), the product after inverting `c`, and its idempotent | `product_description`, `product_idempotent` | `Presentations` | done |
| (4.3), (4.4) | `eq_4_3`, `eq_4_4` | `CoefficientAlgebra` | done |
| (4.5), the disc presentation | `eq_4_5`, `eq_4_5_generator` | `Presentations` | done |
| (4.6), the weight `G_ℓ` | `eq_4_6`, `eq_4_6_zero`, `eq_4_6_union` | `GammaWeights`, `LogWeight`, `FiniteUnions` | done |
| (4.7), the radial boundary | `eq_4_7`, `eq_4_7_union` | `RadialBoundary`, `FiniteUnions` | done |
| (4.8), the value on a tensor, and on any finite sum of tensors | `eq_4_8`, `eq_4_8_union`, `eq_4_8_sum` | `LogTensor`, `FiniteUnions` | done |
| Proposition 4.1, the map `Vol_{log,S}` | `volLog`, `proposition_4_1`, `proposition_4_1_chart` | `LogVolume`, `LogTensor` | done, on the group of labelled objects of Section 2 |
| Proposition 4.1, external products, absolute classes, composition and restriction of the label | `proposition_4_1_product`, `proposition_4_1_smul`, `proposition_4_1_point`, `proposition_4_1_relabel`, `proposition_4_1_restrict` | `LogVolume` | done |
| Proof of Proposition 4.1, multiplicativity of `G_ℓ`, finite sets, the ray, the special relation, `P = 0` and `P = -c` | `proposition_4_1_weights`, `proposition_4_1_finite`, `proposition_4_1_ray`, `proposition_4_1_special`, `proposition_4_1_specialize` | `GammaWeights`, `LogWeight`, `PaperStatements` | done |
| (4.9), (4.10) | `eq_4_9_b`, `eq_4_9_g`, `eq_4_10` | `LogVolume` | done |
| (4.11), the reduction along `c = 0`, where the two evaluations coincide | `eq_4_11`, `reduction_mod_c`, `reduction_mod_c_eval` | `CoefficientAlgebra`, `Presentations` | done |
| End of Section 4.2, the volumes `a` and `aP` of the open unit ball and the punctured one | `unit_ball`, `unit_ball_punctured` | `UnitBall` | done, for the open balls around `0` of definable radius |
| (4.12), the maps `F` and `F_S` | `Fpt`, `FS`, `eq_4_12`, `eq_4_12_point`, `eq_4_12_compatible` | `RefinedTwist` | done |
| (4.13), the normalization | `eq_4_13` | `RefinedTwist` | done, for every good action |
| (4.14), `F(𝕃) = a(𝕃 + 1) - 1 = 𝕃a²`, and (4.15), `F(P) = -𝕃⁻¹P` | `eq_4_14`, `eq_4_15`, `proposition_4_2_a` | `RefinedTwist` | done |
| Proposition 4.2, involutions, external semilinearity | `proposition_4_2` | `RefinedTheorem` | done †; the semilinearity is unconditional |
| Proposition 4.2, proper pushforward, open restriction; external products | `proposition_4_2_push`, `proposition_4_2_restrict`, `proposition_4_2_product` | `RefinedTwist` | done |
| (4.16), `e_b(F_S α) = α` | `eq_4_16_b` | `RefinedTheorem` | done † |
| (4.16), `e_g(F_S α) = D_S α`, and `e_g F_S = D_S e_g` on `𝓜_S` | `eq_4_16_g`, `proposition_4_2_eg`, `proposition_4_2_eg_P` | `RefinedTwist` | done |
| Uniqueness of `F_S` among the maps of `𝓜_S` that are semilinear over the involution `F` of `𝓡` and have the normalization (4.13) | `proposition_4_2_unique` | `RefinedTheorem` | done † |
| The interfaces used by Sections 5 and 6 | `refinedInvolution`, `refinedOnModule`, `refined_involution_point`, `refined_involution_base` | `RefinedInvolution`, `Extension`, `RefinedTheorem` | constructed † |

The comparison of the coefficient algebra and of `F` with the logarithmic Grothendieck ring of varieties and its involutions is a remark
on the literature and is not formalized.
