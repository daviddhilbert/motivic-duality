# Section 6 · Classes satisfying Bittner's equation

Import `MotivicDualitySection6` for all declarations. The statements of the paper are gathered in
`MotivicDualitySection6/PaperStatements.lean`, whose header explains how the objects are represented and lists the differences from
the text. They are about the Grothendieck groups of varieties. The sentences of the introduction that announce them are included.

## Literature hypothesis

This section adds none. The rows marked † assume `EquivariantCompactification`, the hypothesis of
[Section 3](../section%203/README.md): smooth equivariant compactifications relative to a base with trivial action. It is used to compactify a smooth
source proper over the open part, for the generation of `R_S` by smooth proper classes, and through Theorem 1.2. All other rows are unconditional.

## Coverage

| Item | Lean | File | Status |
| --- | --- | --- | --- |
| The class `𝕃` is transcendental over `ℤ` in `R`; `1 - 𝕃` is not a unit in `R` | `lunit_transcendence`, `one_sub_lunit_not_unit` | `Transcendence` | done |
| (6.1), the groups `E_n(S)`; they are in general not `R`-submodules | `eigen`, `eq_6_1`, `eigen_no_submodule` | `Classes`, `Sharpness` | done |
| The groups `G_n(S)`, with `G_n(S) = 0` for `n < 0`, and `G_n(S) ⊆ E_n(S)` | `geom`, `geom_span`, `geom_neg`, `normalization_inclusion` | `Classes` | done |
| `G_n(S)` can be smaller than `E_n(S)` | `geom_stronger` | `Sharpness` | done |
| Theorem 6.1, (6.2), and its announcement in the introduction | `theorem_6_1`, `intro_boundary` | `GeometricBoundary` | done † |
| (6.3), with the compactification, in which `Y` is the whole part over `U`, and the decomposition of its boundary | `eq_6_3` | `Compactifications`, `GeometricBoundary` | done † |
| Corollary 6.2, (6.4), and its consequence for `F_U z = a^n z` | `corollary_6_2`, `corollary_6_2_eigen` | `GeometricBoundary` | done † |
| Multiplication by `P` cannot be cancelled on `𝓜_S` | `corollary_6_2_cancellation` | `Sharpness` | done |
| (6.5), the class `α_{X,S}`, its membership in `G_{d-1}(S)` and its equation | `ambientBoundary`, `eq_6_5`, `eq_6_5_geom`, `eq_6_5_eigen` | `AmbientBoundary` | done †; the definition is unconditional |
| Finite étale covers and proper families over `X ∖ S` | `finite_etale_covers`, `proper_families` | `AmbientBoundary` | done † |
| Proposition 6.3, the projectivized normal bundle `ℙ(N_{S/X}) = Proj Sym (I / I²)`: construction, smooth of dimension `d - 1`, proper over `S`, locally trivial | `normalProjectivization`, `proposition_6_3_chart`, `proposition_6_3_source` | `ConormalModule`, `ConormalRank`, `ConormalCharts`, `SymmetricProj`, `ProjectiveBaseChange`, `ProjLocalization`, `ProjConormal`, `NormalBundle` | done |
| Proposition 6.3, (6.6), which is (1.9), and its form `[ℙ^{r-1}] [id_S]` | `proposition_6_3`, `proposition_6_3_class`, `projective_factor` | `SmoothCenter`, `NormalBundle` | done |
| The examples after it: the origin of `𝔸^r`, a smooth divisor | `affine_origin`, `smooth_divisor` | `AffineOrigin`, `SmoothCenter` | done |
| Proposition 6.4, (6.7), its sources, and the inclusion–exclusion in its proof | `proposition_6_4`, `proposition_6_4_sources`, `proposition_6_4_identity` | `Arrangements` | done |
| (6.8), the three axes in `𝔸³`, with their equation; their union is not a hypersurface | `eq_6_8`, `eq_6_8_sources`, `eq_6_8_eigen`, `eq_6_8_not_hypersurface` | `Axes` | done |
| Section 6.4, the table: proper pushforward, open restriction, external products, Tate shifts | `operations_push`, `operations_restrict`, `operations_product`, `operations_tate` | `Operations`, `Classes` | done |
| Section 6.4, the table: `∂`; successive boundaries along a closed flag | `operations_boundary`, `operations_flag` | `GeometricBoundary`, `Operations` | done † |
| Closed pullback does not preserve the groups `E_n` | `operations_not_closed_pullback` | `Sharpness` | done |
| (6.9) for every class, and the value of `Λ_F` in its proof | `eq_6_9`, `eq_6_9_refined` | `Cylinder` | done † |
| (6.9) for a smooth proper source | `eq_6_9_smoothProper` | `Cylinder` | done |
| `G_n(S) = ∂ G_{n+1}(S × 𝔾ₘ)` | `eq_6_9_geom` | `Cylinder` | done † |
| The projection `𝔾ₘ × 𝔾ₘ → 𝔾ₘ` | `torus_example`, `torus_example_fails` | `Criterion`, `Sharpness` | done † |
| (6.10) | `eq_6_10` | `Criterion` | done † |
| After (6.10): the boundary can kill a nonzero defect; the class of a point of `𝔾ₘ` for the pair `(𝔸¹, {0})` | `defect_killed_point`, `defect_killed` | `Sharpness` | done |
| Proposition 6.5, (6.11), and the norm in its proof | `proposition_6_5`, `proposition_6_5_norm` | `Eigenclasses`, `Classes` | done †; the inclusion `T_n(S) ⊆ E_n(S)` is unconditional |
| Proposition 6.5, consequences for the quotient and after adjoining `1/2` | `proposition_6_5_quotient`, `proposition_6_5_half` | `Criterion` | done † |

The formal arguments, for modules with refined involutions, are in `Eigenclasses` and `FormalBoundaries`.

## The class `𝕃` in the coefficient ring

`Transcendence` proves, without a hypothesis from the literature, that `𝕃` is transcendental over `ℤ` in `R` and that `1 - 𝕃` is not a unit in `R`. In particular `R ≠ 0`. Forgetting the action of the roots of
unity maps `R` to the localized Grothendieck ring of definable sets of the field `ℂ`, where point counts over large finite fields give both statements. This also
gives `2 (𝕃 - 1) ≠ 0`, which the example `𝔾ₘ × 𝔾ₘ → 𝔾ₘ` needs; the Hodge–Deligne realization is not used.

## What is not formalized

No statement depends on the following remarks: a finite étale cover of `X ∖ S` need not come from a root of one function; `ℙ(N_{S/X})` is the exceptional divisor of the blowup of `X` along `S`;
the union of the three axes is singular and of codimension two.
