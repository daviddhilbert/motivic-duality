import MotivicDualitySection8.CyclicThree

/-!
# Points of the special fibre and of the cyclic cover

The function `xy(x + y)` and the cover `z³ = xy(x + y)` with its inverse deck action, on points with values in any field extension of `ℂ`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open MotivicDuality.Section2 MotivicDuality.Section7
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal

variable {R : Type} [Field R] [Algebra ℂ R]

/-- The value of a polynomial at a point of affine space. -/
theorem polynomial_value {d : ℕ} (f : MvPolynomial (Fin d) ℂ) (x : (labelSpace d).Points R) :
    kummerFunctionValue (originCheckFunction f) x = MvPolynomial.aeval (labelSpaceCoords x) f := by
  have h : MvPolynomial.aeval (labelSpaceCoords x) = specOverAlgHom x.hom x.overC := by
    ext i
    simp [labelSpaceCoords]
  have h1 : Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (labelSpaceCoords x)).toRingHom) = x.hom := by
    rw [h]
    exact Spec.map_preimage _
  have h2 : x.hom.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom =
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin d) ℂ))).hom ≫ CommRingCat.ofHom (MvPolynomial.aeval (labelSpaceCoords x)).toRingHom := by
    rw [← h1]
    exact Scheme.ΓSpecIso_naturality _
  change (x.hom.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) _ = _
  rw [h2]
  change (MvPolynomial.aeval (labelSpaceCoords x)) (((Scheme.ΓSpecIso (.of (MvPolynomial (Fin d) ℂ))).inv ≫
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin d) ℂ))).hom) f) = _
  rw [Iso.inv_hom_id]
  rfl

/-- The value of `f` at the point `(a, b)` of the plane is `ab(a + b)`. -/
theorem tripleFunction_value (x : (labelSpace 2).Points R) :
    kummerFunctionValue tripleFunction x = labelSpaceCoords x 0 * labelSpaceCoords x 1 * (labelSpaceCoords x 0 + labelSpaceCoords x 1) := by
  rw [polynomial_value]
  simp [triplePoly]

/-- The value of a restricted function. -/
theorem functionValue_map {X Y : Object} (g : Morphism X Y) (f : Γ(Y.scheme, ⊤)) (x : X.Points R) :
    kummerFunctionValue (g.hom.appTop f) x = kummerFunctionValue f (x.map g) := by
  change _ = ((x.hom ≫ g.hom).appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) f
  rw [Scheme.Hom.comp_appTop, Category.assoc]
  rfl

/-- The coordinates in the plane of a point of the complement of `S`. -/
def openCoords (x : (nearbyOpen (labelSpace_trivial 2) tripleFunction).Points R) : Fin 2 → R := labelSpaceCoords (x.map triplePair.j)

/-- The points of `U₃` are the pairs of a point `(x, y)` of the complement of `S` and `z` with `z³ = xy(x + y)`, and `ζ` acts by
`(x, y, z) ↦ (x, y, ζ⁻¹ z)`. -/
def coverPoints : (cyclicCover (labelSpace_trivial 2) tripleFunction 3).Points R ≃
    {p : (nearbyOpen (labelSpace_trivial 2) tripleFunction).Points R × R //
      p.2 ^ 3 = openCoords p.1 0 * openCoords p.1 1 * (openCoords p.1 0 + openCoords p.1 1)} :=
  (kummerPointsEquiv triplePair.trivial_U (triplePair.j.hom.appTop tripleFunction) (nearbyUnit (labelSpace_trivial 2) tripleFunction) 3).trans
    (Equiv.subtypeEquivRight fun p => by
      rw [functionValue_map, tripleFunction_value]
      rfl)

theorem coverPoints_fst (y : (cyclicCover (labelSpace_trivial 2) tripleFunction 3).Points R) :
    (coverPoints y).val.1 = y.map (cyclicMap (labelSpace_trivial 2) tripleFunction 3) := rfl

theorem coverPoints_action (η : CompatibleRoots ℂ) (y : (cyclicCover (labelSpace_trivial 2) tripleFunction 3).Points R) :
    (coverPoints (pointAction η y)).val = ((coverPoints y).val.1, (algebraMap ℂ R (η.val 3 : ℂ))⁻¹ * (coverPoints y).val.2) := by
  have h := kummerPointsEquiv_action triplePair.trivial_U (triplePair.j.hom.appTop tripleFunction)
    (nearbyUnit (labelSpace_trivial 2) tripleFunction) 3 η y
  exact congrArg Subtype.val h

end MotivicDuality.Section8
