import MotivicDualitySection7.Corollaries
import MotivicDualitySection2.NearbyOriginCheck
import MotivicDualitySection6.AffineOrigin

/-!
# The ordinary triple point: the function and its residue curve

The function is `f = x y (x + y)` on the affine plane. Its level set `V = {f = 1}` carries the action
`ζ (X, Y) = (ζ X, ζ Y)` of the cube roots of unity: it is a closed invariant subvariety of the affine plane on which the group of
compatible roots of unity acts with the weights `(1/3, 1/3)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open Classical AlgebraicGeometry CategoryTheory
open MotivicDuality.Section2 MotivicDuality.Section3
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal

/-- The polynomial `x y (x + y)`. -/
def triplePoly : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1)

@[simp] theorem aeval_triplePoly {R : Type*} [CommRing R] [Algebra ℂ R] (x : Fin 2 → R) :
    MvPolynomial.aeval x triplePoly = x 0 * x 1 * (x 0 + x 1) := by
  simp [triplePoly]

/-- The weights of the action `ζ (X, Y) = (ζ X, ζ Y)`: the element `(η_N)` of the group of compatible roots of unity acts by `η_3`. -/
def scalingWeight : Fin 2 → ℚ := fun _ => ((1 : ℤ) : ℚ) / ((3 : ℕ+) : ℕ)

/-- The affine plane with the scaling action of the cube roots of unity. -/
abbrev scalingPlane : Object := rationalAffineObject scalingWeight

/-- The level set `{X Y (X + Y) = 1}` in the affine plane. -/
def levelSet : Set scalingPlane.scheme := PrimeSpectrum.zeroLocus {triplePoly - 1}

theorem levelSet_isClosed : IsClosed levelSet := PrimeSpectrum.isClosed_zeroLocus _

/-- The scaling action multiplies both coordinates by a cube root of unity, so it preserves the polynomial `x y (x + y)`. -/
theorem scalingAction_triplePoly (η : CompatibleRoots ℂ) :
    rationalPolynomialAction (fun i => -scalingWeight i) η triplePoly = triplePoly := by
  have hw : (fun i => -scalingWeight i) = fun i : Fin 2 => (((-1 : ℤ)) : ℚ) / ((3 : ℕ+) : ℕ) := by
    funext i
    simp [scalingWeight, neg_div]
  have hη : ((η.val (3 : ℕ+) : ℂˣ) : ℂ) ^ 3 = 1 := by
    have h := congrArg Units.val (η.property.1 3)
    simpa using h
  rw [hw, rationalPolynomialAction_common_level]
  change polynomialDiagonalAction (fun _ => (-1 : ℤ)) (η.val 3) triplePoly = triplePoly
  have hX (i : Fin 2) : polynomialDiagonalAction (fun _ : Fin 2 => (-1 : ℤ)) (η.val 3) (MvPolynomial.X i) =
      MvPolynomial.C ((η.val (3 : ℕ+) : ℂˣ) : ℂ)⁻¹ * MvPolynomial.X i := by
    simp [polynomialDiagonalAction]
  have h3 : (MvPolynomial.C ((η.val (3 : ℕ+) : ℂˣ) : ℂ)⁻¹ : MvPolynomial (Fin 2) ℂ) ^ 3 = 1 := by
    rw [← map_pow, inv_pow, hη, inv_one, map_one]
  rw [triplePoly, map_mul, map_mul, map_add, hX, hX]
  linear_combination (MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1)) * h3

theorem levelSet_invariant : scalingPlane.Invariant levelSet := by
  intro η x
  let φ := rationalPolynomialAction (fun i => -scalingWeight i) η⁻¹
  have h : schemePointAction scalingPlane.action η x = PrimeSpectrum.comap φ.toRingEquiv.toRingHom x := rfl
  rw [h, levelSet, PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, Set.singleton_subset_iff]
  change φ (triplePoly - 1) ∈ x.asIdeal ↔ triplePoly - 1 ∈ x.asIdeal
  rw [map_sub, map_one, scalingAction_triplePoly]

/-- The curve `V = {X Y (X + Y) = 1}` with the action `ζ (X, Y) = (ζ X, ζ Y)`. -/
def levelCurve : Object := subsetObject scalingPlane levelSet levelSet_isClosed.isLocallyClosed levelSet_invariant

/-- The inclusion of `V` in the plane with the scaling action. -/
def levelInclusion : Morphism levelCurve scalingPlane :=
  subsetInclusion scalingPlane levelSet levelSet_isClosed.isLocallyClosed levelSet_invariant

theorem levelInclusion_range : Set.range levelInclusion.hom = levelSet := subsetInclusion_range _ _ _ _

instance levelInclusion_isClosedImmersion : IsClosedImmersion levelInclusion.hom := by
  have h : IsImmersion levelInclusion.hom := subsetInclusion_immersion _ _ _ _
  exact IsClosedImmersion.of_isPreimmersion _ (levelInclusion_range.symm ▸ levelSet_isClosed)

/-! ### Points of closed subvarieties of affine space -/

section Points

attribute [local instance] Object.reduced

variable {n : ℕ} {q : Fin n → ℚ} {Y : Object} (f : Morphism Y (rationalAffineObject q)) [hfi : IsImmersion f.hom]
  (I : Set (MvPolynomial (Fin n) ℂ)) (hr : Set.range f.hom = PrimeSpectrum.zeroLocus I)
  {R : Type} [CommRing R] [Algebra ℂ R] [hR : _root_.IsReduced R]

include hr in
/-- A tuple over a reduced ring is a point of a closed subvariety of affine space if and only if it satisfies the equations. -/
theorem mem_embeddedPoints_iff_equations (a : Fin n → R) :
    a ∈ embeddedPoints f R ↔ ∀ p ∈ I, MvPolynomial.aeval a p = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ p hp
    refine IsReduced.eq_zero _ (nilpotent_iff_mem_prime.mpr fun J hJ => ?_)
    let P : PrimeSpectrum R := ⟨J, hJ⟩
    have h1 : f.hom (x.hom P) ∈ PrimeSpectrum.zeroLocus I := hr ▸ Set.mem_range_self _
    have h2 : p ∈ ((f.hom (x.hom P) : PrimeSpectrum (MvPolynomial (Fin n) ℂ))).asIdeal := h1 hp
    have h3 := congrArg Object.Points.hom ((affinePointsEquiv q R).symm_apply_apply (x.map f))
    have h4 : (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) (affinePointsEquiv q R (x.map f))).toRingHom) : _ ⟶ _) =
        x.hom ≫ f.hom := h3
    have h5 : f.hom (x.hom P) = PrimeSpectrum.comap (MvPolynomial.aeval (R := ℂ) (affinePointsEquiv q R (x.map f))).toRingHom P :=
      (congrArg (fun g : Spec (.of R) ⟶ (rationalAffineObject q).scheme => g P) h4).symm
    rw [h5] at h2
    exact h2
  · intro ha
    let y := (affinePointsEquiv q R).symm a
    have hy : Set.range y.hom ⊆ Set.range f.hom := by
      rintro _ ⟨P, rfl⟩
      rw [hr]
      intro p hp
      change MvPolynomial.aeval (R := ℂ) a p ∈ PrimeSpectrum.asIdeal P
      rw [ha p hp]
      exact Submodule.zero_mem _
    have hred : AlgebraicGeometry.IsReduced (Spec (.of R)) := inferInstance
    let L := reducedImmersionLift f.hom y.hom hy
    have hL : L ≫ f.hom = y.hom := reducedImmersionLift_fac _ _ _
    refine ⟨⟨L, by rw [← f.overC, ← Category.assoc, hL, y.overC]⟩, ?_⟩
    change affinePointsEquiv q R (Object.Points.map _ f) = a
    rw [show Object.Points.map (⟨L, _⟩ : Y.Points R) f = y from Object.Points.ext hL]
    exact (affinePointsEquiv q R).apply_symm_apply a

end Points

/-- Over a reduced ring the points of `V` are the solutions of `X Y (X + Y) = 1`. -/
theorem mem_embeddedPoints_levelCurve {R : Type} [CommRing R] [Algebra ℂ R] [_root_.IsReduced R] (a : Fin 2 → R) :
    a ∈ embeddedPoints levelInclusion R ↔ a 0 * a 1 * (a 0 + a 1) = 1 := by
  rw [mem_embeddedPoints_iff_equations levelInclusion {triplePoly - 1} levelInclusion_range]
  simp [sub_eq_zero]

/-- The action on the points of `V` is `ζ (X, Y) = (ζ X, ζ Y)`, where `ζ = η_3` for a system `η` of compatible roots of unity. -/
theorem levelCurve_action {R : Type} [CommRing R] [Algebra ℂ R] (η : CompatibleRoots ℂ) (x : levelCurve.Points R) (i : Fin 2) :
    affinePointsEquiv scalingWeight R ((pointAction η x).map levelInclusion) i =
      algebraMap ℂ R (η.val 3 : ℂˣ) * affinePointsEquiv scalingWeight R (x.map levelInclusion) i := by
  rw [pointAction_map]
  exact (affinePointsEquiv_action (q := scalingWeight) 3 (fun _ => 1) (fun _ => rfl) η _ i).trans (by rw [zpow_one])

end MotivicDuality.Section8
