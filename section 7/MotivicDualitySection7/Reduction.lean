import MotivicDualitySection6.AmbientBoundary

/-!
# The refined boundary of a smooth proper source, through the twist

Let `(X, U, S)` be an open-closed pair and `Y → U` a source smooth of pure dimension `d` and proper over `U`. Since `F_U [Y] = a^d [Y]`,
external semilinearity gives `Λ_F [Y] = a⁻ᵈ i^* F_X j_! [Y]`, and `i^* F_X j_! [Y]` is the refined volume, over `S`, of the part of the twist
`T_X (j_! [Y])` whose residue lies in `S`. When this volume is `a^d P ψ`, the refined boundary of `[Y]` is `P ψ`, its normalized boundary is `ψ`
and its ordinary boundary is `(1 - 𝕃) ψ`. None of this uses a hypothesis from the literature; the duality equation for `ψ` then follows from
Theorem 1.2, which does.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section7

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5 MotivicDuality.Section6
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

variable {X U S : Object} (T : OpenClosedPair X U S)

/-- The inverse of the unit `a` of the coefficient algebra. -/
abbrev aInv : CoeffAlg Lunit := (((CoeffAlg.aUnit Lunit)⁻¹ : (CoeffAlg Lunit)ˣ) : CoeffAlg Lunit)

theorem aInv_pow_mul_a_pow (d : ℕ) : aInv ^ d * CoeffAlg.a Lunit ^ d = 1 := by
  rw [← mul_pow]
  have h : aInv * CoeffAlg.a Lunit = 1 := (CoeffAlg.aUnit Lunit).inv_mul
  rw [h, one_pow]

/-- The part over `S` of the twist `T_X (j_! [Y → U])`: the twist of `Y`, over the integral points of `X` whose residue lies in `S`,
labelled by that residue. -/
def twistOver (c : ResidueChart X) {Y : Object} (p : Morphism Y U) : KVF S (c.restrict T.i T.trivial_S) :=
  KVF.restrictLabel T.i c T.trivial_S (relTwist T.trivial c (K0.cls ⟨Y, T.j.comp p⟩))

/-- `Λ_F [Y] = a⁻ᵈ Vol_{log,S}` of the part over `S` of the twist of `j_! [Y]`, for a source smooth of pure dimension `d`, proper over `U`. -/
theorem boundaryF_smoothProper (c : ResidueChart X) {Y : Object} (p : Morphism Y U) [IsProper p.hom] (d : ℕ)
    [SmoothOfRelativeDimension d Y.toC] :
    T.boundaryF (RefinedModule.of Lunit (RS.cls ⟨Y, p⟩)) =
      aInv ^ d • volLog (c.restrict T.i T.trivial_S) (twistOver T c p) := by
  rw [T.boundaryF_apply, T.jStarF_apply, FS_smoothProper T.trivial_U p d, map_smul, RefinedModule.map_of, RS.push_cls,
    FS_smul, Fpt_a_pow, map_smul, twistOver, volLog_restrictLabel]
  congr 2
  exact FS_ofK0 T.trivial c (K0.cls ⟨Y, T.j.comp p⟩)

/-- `Λ_F`, `∂` and `Λ` of a smooth proper source, when the refined volume of the part over `S` of its twist is `a^d P ψ`. -/
theorem boundaries_of_volLog (c : ResidueChart X) {Y : Object} (p : Morphism Y U) [IsProper p.hom] (d : ℕ)
    [SmoothOfRelativeDimension d Y.toC] (ψ : RS S)
    (h : volLog (c.restrict T.i T.trivial_S) (twistOver T c p) =
      CoeffAlg.a Lunit ^ d • CoeffAlg.P Lunit • RefinedModule.of Lunit ψ) :
    T.boundaryF (RefinedModule.of Lunit (RS.cls ⟨Y, p⟩)) = CoeffAlg.P Lunit • RefinedModule.of Lunit ψ ∧
      T.boundary (RS.cls ⟨Y, p⟩) = ψ ∧
      T.ordinaryBoundary (RS.cls ⟨Y, p⟩) = (1 - (Lunit : Rloc)) • ψ := by
  have hF : T.boundaryF (RefinedModule.of Lunit (RS.cls ⟨Y, p⟩)) = CoeffAlg.P Lunit • RefinedModule.of Lunit ψ := by
    rw [boundaryF_smoothProper T c p d, h, smul_smul, aInv_pow_mul_a_pow, one_smul]
  refine ⟨hF, ?_, ?_⟩
  · rw [T.boundary_apply, hF, RefinedModule.P_smul_of]
    simp [RefinedModule.ofP]
  · have he := T.eg_boundaryF (RefinedModule.of Lunit (RS.cls ⟨Y, p⟩))
    rw [hF, RefinedModule.P_smul_of] at he
    have hx : RefinedModule.eg Lunit (RS U) (RefinedModule.of Lunit (RS.cls ⟨Y, p⟩)) = RS.cls ⟨Y, p⟩ := by
      simp [RefinedModule.eg_apply, RefinedModule.of]
    rw [hx] at he
    rw [← he]
    simp [RefinedModule.eg_apply, RefinedModule.ofP]

/-- The duality equation for `ψ`, by Theorem 1.2, when `ψ` is the normalized boundary of a smooth proper source of dimension `d`. -/
theorem relDuality_of_volLog (hC : EquivariantCompactification) (c : ResidueChart X) {Y : Object} (p : Morphism Y U) [IsProper p.hom]
    (d : ℕ) [SmoothOfRelativeDimension d Y.toC] (ψ : RS S)
    (h : volLog (c.restrict T.i T.trivial_S) (twistOver T c p) =
      CoeffAlg.a Lunit ^ d • CoeffAlg.P Lunit • RefinedModule.of Lunit ψ) :
    relDuality T.trivial_S ψ = (↑(Lunit ^ (1 - (d : ℤ))) : Rloc) • ψ := by
  have hb := (boundaries_of_volLog T c p d ψ h).2.1
  rw [← hb]
  exact OpenClosedPair.relDuality_boundary_smoothProper T hC p d

end MotivicDuality.Section7
