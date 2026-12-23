import MotivicDualitySection7.CyclicCover

/-!
# Local and proper consequences of the duality equation (Corollary 7.7)

For a class `ψ` over `S` with `D_S ψ = 𝕃^n ψ`: at a closed point `x` the dual of the stalk is `𝕃^n` times the costalk
`i_x^! ψ = D_k i_x^* D_S ψ` (7.13), and the direct image along a proper map to the point satisfies the same equation. With
`n = 1 - d` and `ψ = ψ_f` these are Corollary 7.7; the instance is in `PaperStatements`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section7

open MotivicDuality.Section2 MotivicDuality.Section3 AlgebraicGeometry
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety DiamondIntegral.Section8.Hm

/-- The duality involution of the coefficient ring sends `𝕃^n` to `𝕃^{-n}`. -/
theorem duality_Lunit_zpow (n : ℤ) : duality (↑(Lunit ^ n) : Rloc) = ↑(Lunit ^ (-n)) := by
  have h : Units.map (duality : Rloc →+* Rloc).toMonoidHom Lunit = Lunit⁻¹ :=
    Units.ext (by simpa using duality_Lunit)
  have h2 := congrArg Units.val (map_zpow (Units.map (duality : Rloc →+* Rloc).toMonoidHom) Lunit n)
  rw [h, inv_zpow', Units.coe_map] at h2
  exact h2

variable {S : Object} (hS : TrivialAction S)

/-- The costalk `i_x^! = D_k i_x^* D_S` at an immersed point. -/
def costalk (x : Morphism pt S) [IsImmersion x.hom] (ψ : RS S) : RS pt :=
  relDuality pt_trivial (RS.restrict x (relDuality hS ψ))

/-- (7.13): if `D_S ψ = 𝕃^n ψ`, the dual of the stalk at a point is `𝕃^n` times the costalk. -/
theorem relDuality_stalk_of_eigen (n : ℤ) (ψ : RS S) (hψ : relDuality hS ψ = (↑(Lunit ^ n) : Rloc) • ψ)
    (x : Morphism pt S) [IsImmersion x.hom] :
    relDuality pt_trivial (RS.restrict x ψ) = (↑(Lunit ^ n) : Rloc) • costalk hS x ψ := by
  rw [costalk, hψ, map_smul, map_smulₛₗ, duality_Lunit_zpow, smul_smul, ← Units.val_mul, ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one, one_smul]

/-- If `D_S ψ = 𝕃^n ψ` and `p : S → pt` is proper, then `D_k (p_! ψ) = 𝕃^n p_! ψ`. -/
theorem relDuality_push_of_eigen (n : ℤ) (ψ : RS S) (hψ : relDuality hS ψ = (↑(Lunit ^ n) : Rloc) • ψ)
    (p : Morphism S pt) [IsProper p.hom] :
    relDuality pt_trivial (RS.push p ψ) = (↑(Lunit ^ n) : Rloc) • RS.push p ψ := by
  rw [relDuality_push hS pt_trivial p ψ, hψ, map_smul]

end MotivicDuality.Section7
