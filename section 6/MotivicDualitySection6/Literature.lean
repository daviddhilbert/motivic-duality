import MotivicDualitySection5.Literature
import MotivicDualitySection6.GeometricBoundary

/-!
# Literature used in Section 6

Section 6 adds no literature hypothesis. It uses the one of Section 3, `EquivariantCompactification`: smooth equivariant compactifications relative to a base with
trivial action. It enters in three ways.

* Through the compactification of a smooth source proper over `U` to a smooth source proper over `X`, and the decomposition of the class of a source over `S` as a combination of
  smooth proper ones: Theorem 6.1 with (6.3), and its consequences for the classes `∂ [id_{X ∖ S}]`, for finite étale covers and for proper families.
* Through the generation of `R_S` by the classes `𝕃 ^ q [Y → S]` of smooth proper sources: Corollary 6.2, (6.9) for an arbitrary class, and Proposition 6.5.
* Through Theorem 1.2, that is, the linearity of `∂` over `R` and the rule `D_S ∂ = 𝕃 ∂ D_U`: the row of `∂` in the table of Section 6.4, the boundaries along a closed flag, the
  example `𝔾ₘ × 𝔾ₘ → 𝔾ₘ`, and (6.10).

The following do not use it: the inclusions `G_n(S) ⊆ T_n(S) ⊆ E_n(S)`; (6.3) for a source that is given with a smooth proper model over `X`
and a decomposition of the part of the model over `S` into classes of smooth proper sources of smaller dimension (`boundary_of_model`);
Proposition 6.3, with the construction of the projectivized normal bundle; Proposition 6.4 and the example of the coordinate axes; the rows of the table of Section 6.4 for proper pushforward,
open restriction, external products and Tate shifts; (6.9) for the classes of `G_n(S)`; and the example after (6.10) of a point, whose nonzero
defect the boundary kills.
-/
