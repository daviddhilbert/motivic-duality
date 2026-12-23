import MotivicDualitySection8.ResidueCurve
import Mathlib.RingTheory.DualNumber

/-!
# The two actions on the residue curve

At infinity, the diagonal action multiplies the tangent coordinate by the inverse cube root.
This character distinguishes the diagonal action from its inverse.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open Classical AlgebraicGeometry CategoryTheory
open MotivicDuality.Section2 MotivicDuality.Section3
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The same scheme with the action obtained by inverting the compatible roots of unity. -/
def inverseObject (X : Object) : Object where
  __ := X
  action := X.action.comp invMonoidHom
  overC η := X.overC η⁻¹
  finite_level := by
    obtain ⟨N, ρ, hρ⟩ := X.finite_level
    refine ⟨N, ρ.comp invMonoidHom, MonoidHom.ext fun η => ?_⟩
    change X.action η⁻¹ = ρ ((finiteRootProjection N η)⁻¹)
    simp [hρ]
  good x := by
    obtain ⟨U, hU, h⟩ := X.good x
    exact ⟨U, hU, fun η => h η⁻¹⟩

private def forgetInversePoint {X : Object} {R : Type} [CommRing R] [Algebra ℂ R]
    (x : (inverseObject X).Points R) : X.Points R := ⟨x.hom, x.overC⟩

private theorem forgetInversePoint_action {X : Object} {R : Type} [CommRing R] [Algebra ℂ R]
    (η : CompatibleRoots ℂ) (x : (inverseObject X).Points R) :
    forgetInversePoint (pointAction η x) = pointAction η⁻¹ (forgetInversePoint x) := rfl

private theorem forgetInversePoint_baseChange {X : Object} {R S : Type}
    [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (x : (inverseObject X).Points R) (φ : R →ₐ[ℂ] S) :
    forgetInversePoint (x.baseChange φ) = (forgetInversePoint x).baseChange φ := rfl

private theorem residueInclusion_injective {R : Type} [CommRing R] [Algebra ℂ R] :
    Function.Injective (fun x : residueCurve.Points R => x.map residueInclusion) := by
  intro x y h
  apply Object.Points.ext
  exact (cancel_mono residueInclusion.hom).mp (congrArg Object.Points.hom h)

private abbrev D := DualNumber ℂ

private abbrev dualReduction : D →ₐ[ℂ] ℂ := TrivSqZeroExt.fstHom ℂ ℂ ℂ

/-- The endomorphism of the dual numbers sending `ε` to `c ε`. -/
private def dualScale (c : ℂ) : D →ₐ[ℂ] D :=
  TrivSqZeroExt.map (c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))

private theorem dualScale_mul (c : ℂ) (z : D) (hz : z.fst = 0) :
    dualScale c z = algebraMap ℂ D c * z := by
  apply TrivSqZeroExt.ext
  · simp [dualScale, hz, TrivSqZeroExt.algebraMap_eq_inl]
  · simp [dualScale, TrivSqZeroExt.algebraMap_eq_inl]

private theorem dual_cube_eq_zero (z : D) (hz : z.fst = 0) : z ^ 3 = 0 := by
  have h₂ : z * z = 0 := by
    apply TrivSqZeroExt.ext <;> simp [hz]
  rw [pow_succ, pow_two, h₂, zero_mul]

private theorem dual_eq_zero_or_neg_one (a : D) (ha : a * (1 + a) = 0) : a = 0 ∨ a = -1 := by
  by_cases h : a.fst = 0
  · left
    have hu : IsUnit (1 + a) := by
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
      simp [h]
    exact hu.mul_right_cancel (ha.trans (zero_mul _).symm)
  · right
    have hu : IsUnit a := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)
    have he : 1 + a = 0 := hu.mul_left_cancel (ha.trans (mul_zero _).symm)
    exact eq_neg_of_add_eq_zero_right he

/-- On the cubic the complex fixed points of a nonidentity cube root lie on `Z = 0`. -/
private theorem planePoint_fixed_iff (η : CompatibleRoots ℂ) (hη : (η.val 3 : ℂ) ≠ 1)
    (v : Fin 3 → ℂ) (i : Fin 3) (hi : IsUnit (v i)) (hv : v 0 * v 1 * (v 0 + v 1) = v 2 ^ 3) :
    pointAction η (planePoint v i hi) = planePoint v i hi ↔ v 2 = 0 := by
  rw [planePoint_action]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (planePoint_eq_iff _ _ _ _ _ _).mp h.symm
    by_contra hz
    have h₂ : v 2 = (a : ℂ) * v 2 := ha 2
    have h₁ : (a : ℂ) = 1 := mul_right_cancel₀ hz (h₂.symm.trans (one_mul _).symm)
    have h₀ (b : ℂ) (hb : (η.val 3 : ℂ) * b = (a : ℂ) * b) : b = 0 := by
      by_contra hn
      exact hη ((mul_right_cancel₀ hn hb).trans h₁)
    have hx : v 0 = 0 := h₀ _ (by simpa using ha 0)
    have hz' : v 2 ^ 3 = 0 := by simpa [hx] using hv.symm
    exact pow_ne_zero 3 hz hz'
  · intro hz
    apply (planePoint_eq_iff _ _ _ _ _ _).mpr
    refine ⟨(η.val 3)⁻¹, fun j => ?_⟩
    fin_cases j <;> simp [hz]

private theorem reduction_fixed_iff (η : CompatibleRoots ℂ) (hη : (η.val 3 : ℂ) ≠ 1)
    (x : residueCurve.Points D) {v : Fin 3 → D} {i : Fin 3} {hi : IsUnit (v i)}
    (hx : x.map residueInclusion = planePoint v i hi) :
    pointAction η (x.baseChange dualReduction) = x.baseChange dualReduction ↔ (v 2).fst = 0 := by
  have he : (x.baseChange dualReduction).map residueInclusion =
      planePoint (dualReduction ∘ v) i (hi.map dualReduction) := by
    rw [← Object.Points.map_baseChange, hx, planePoint_baseChange]
  rw [← residueInclusion_injective.eq_iff, pointAction_map, he]
  exact planePoint_fixed_iff η hη _ _ _ (residueCurve_equation _ he)

/-- At infinity, scaling `X` and `Y` by `ζ` multiplies the first-order coordinate `Z` by `ζ⁻¹`. -/
private theorem residue_action_at_infinity (η : CompatibleRoots ℂ) (x : residueCurve.Points D)
    {v : Fin 3 → D} {i : Fin 3} {hi : IsUnit (v i)}
    (hx : x.map residueInclusion = planePoint v i hi) (hz : (v 2).fst = 0) :
    pointAction η x = x.baseChange (dualScale ((η.val 3)⁻¹ : ℂˣ)) := by
  let w (j : Fin 3) := (↑(hi.unit⁻¹) : D) * v j
  have hw : w i = 1 := hi.val_inv_mul
  have hwi : IsUnit (w i) := hw ▸ isUnit_one
  have hx' : x.map residueInclusion = planePoint w i hwi :=
    hx.trans ((planePoint_eq_iff _ _ _ _ _ _).mpr ⟨hi.unit⁻¹, fun _ => rfl⟩)
  have hz' : (w 2).fst = 0 := by simp [w, hz]
  have he := residueCurve_equation x hx'
  rw [dual_cube_eq_zero _ hz'] at he
  let c : ℂ := ((η.val 3)⁻¹ : ℂˣ)
  have hconst (a : D) (ha : a * (1 + a) = 0) : dualScale c a = a := by
    rcases dual_eq_zero_or_neg_one a ha with h | h <;> simp [h]
  have hhor : dualScale c (w 0) = w 0 ∧ dualScale c (w 1) = w 1 := by
    fin_cases i
    · change w 0 = 1 at hw
      rw [hw] at he ⊢
      exact ⟨map_one _, hconst _ (by simpa using he)⟩
    · change w 1 = 1 at hw
      rw [hw] at he ⊢
      exact ⟨hconst _ (by simpa [add_comm] using he), map_one _⟩
    · change w 2 = 1 at hw
      rw [hw] at hz'
      exact (one_ne_zero hz').elim
  apply residueInclusion_injective
  change (pointAction η x).map residueInclusion = (x.baseChange (dualScale c)).map residueInclusion
  rw [pointAction_map, ← Object.Points.map_baseChange, hx', planePoint_action, planePoint_baseChange]
  apply (planePoint_eq_iff _ _ _ _ _ _).mpr
  refine ⟨Units.map (algebraMap ℂ D) (η.val 3)⁻¹, fun j => ?_⟩
  fin_cases j
  · simpa [Function.comp_def, c, ← mul_assoc, ← map_mul] using hhor.1
  · simpa [Function.comp_def, c, ← mul_assoc, ← map_mul] using hhor.2
  · exact dualScale_mul c (w 2) hz'

open private chartQuotientMap residueOpenIso residueOpenIso_fac from MotivicDualitySection8.ResidueCurve

private def tangentVector : Fin 3 → D := ![1, 0, DualNumber.eps]

private theorem tangentVector_unit : IsUnit (tangentVector 0) := isUnit_one

/-- The point `[1 : 0 : ε]` in the first affine chart of the cubic. -/
private theorem exists_tangentPoint :
    ∃ x : residueCurve.Points D, x.map residueInclusion = planePoint tangentVector 0 tangentVector_unit := by
  let f := planeEvaluateAway tangentVector (MvPolynomial.X 0) (by simpa using tangentVector_unit)
  have hf : f (cubicOnChart 0) = 0 := by
    have h := planeEvaluateAway_mk tangentVector (f := MvPolynomial.X 0) (by simpa using tangentVector_unit)
      (MvPolynomial.isHomogeneous_X ℂ 0) 3 cubicPoly cubicPoly_homogeneous
    simpa [f, cubicOnChart, tangentVector, pow_succ, cubicPoly] using h
  have hk : Ideal.span {cubicOnChart 0} ≤ RingHom.ker f := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hf
  let φ := Ideal.Quotient.lift (Ideal.span {cubicOnChart 0}) f fun a ha => hk ha
  let e := residueOpenIso 0 (by decide)
  let m := Spec.map (CommRingCat.ofHom φ) ≫ e.hom ≫ (residueOpen 0).ι
  have hm : m ≫ residueInclusion.hom = (planePoint tangentVector 0 tangentVector_unit).hom := by
    dsimp only [m, e]
    rw [Category.assoc, Category.assoc, residueOpenIso_fac, residueChart, chartQuotientMap,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.lift_comp_mk, planePoint_hom]
  exact ⟨⟨m, by rw [← residueInclusion.overC, ← Category.assoc, hm, Object.Points.overC]⟩, Object.Points.ext hm⟩

private theorem tangentPoint_scale_injective (x : residueCurve.Points D)
    (hx : x.map residueInclusion = planePoint tangentVector 0 tangentVector_unit) :
    Function.Injective (fun c : ℂ => x.baseChange (dualScale c)) := by
  intro c d h
  have he := congrArg (fun p : residueCurve.Points D => p.map residueInclusion) h
  simp only [← Object.Points.map_baseChange, hx, planePoint_baseChange] at he
  obtain ⟨a, ha⟩ := (planePoint_eq_iff _ _ _ _ _ _).mp he
  have ha₀ : (a : D) = 1 := by simpa [Function.comp_def, tangentVector] using (ha 0).symm
  have ha₂ := congrArg TrivSqZeroExt.snd (ha 2)
  simpa [Function.comp_def, tangentVector, ha₀, dualScale] using ha₂.symm

/-- The diagonal action on the residue curve and its inverse are inequivalent. -/
theorem residueCurve_not_iso_inverse : ¬ Nonempty (Iso residueCurve (inverseObject residueCurve)) := by
  rintro ⟨g⟩
  let η := windingRootSystem
  have hp : IsPrimitiveRoot (η.val 3 : ℂ) 3 := windingRootSystem_primitive 3
  have hη : (η.val 3 : ℂ) ≠ 1 := hp.ne_one (by decide)
  obtain ⟨x, hx⟩ := exists_tangentPoint
  have hx₀ : (tangentVector 2).fst = 0 := DualNumber.fst_eps
  let y := forgetInversePoint (x.map g.toMorphism)
  have hf {R : Type} [CommRing R] [Algebra ℂ R] (p : residueCurve.Points R) :
      forgetInversePoint ((pointAction η p).map g.toMorphism) =
        pointAction η⁻¹ (forgetInversePoint (p.map g.toMorphism)) := by
    rw [pointAction_map, forgetInversePoint_action]
  have hbase {R : Type} [CommRing R] [Algebra ℂ R] (φ : D →ₐ[ℂ] R) :
      forgetInversePoint ((x.baseChange φ).map g.toMorphism) = y.baseChange φ := by
    rw [← Object.Points.map_baseChange, forgetInversePoint_baseChange]
  have hxred := (reduction_fixed_iff η hη x hx).mpr hx₀
  have hyredInv : pointAction η⁻¹ (y.baseChange dualReduction) = y.baseChange dualReduction := by
    rw [← hbase, ← hf, hxred]
  have hyred := congrArg (pointAction η) hyredInv
  rw [← pointAction_mul, mul_inv_cancel, pointAction_one] at hyred
  obtain ⟨v, i, hi, hv⟩ := exists_planePoint (y.map residueInclusion)
  have hz := (reduction_fixed_iff η hη y hv).mp hyred.symm
  have he := hf x
  change forgetInversePoint ((pointAction η x).map g.toMorphism) = pointAction η⁻¹ y at he
  rw [residue_action_at_infinity η x hx hx₀, residue_action_at_infinity η⁻¹ y hv hz, ← hbase] at he
  have hxy : x.baseChange (dualScale ((η.val 3)⁻¹ : ℂˣ)) =
      x.baseChange (dualScale (((η⁻¹).val 3)⁻¹ : ℂˣ)) := by
    apply Object.Points.ext
    apply (cancel_mono g.iso.hom).mp
    exact congrArg (fun p : residueCurve.Points D => p.hom) he
  have hζ := tangentPoint_scale_injective x hx hxy
  have hval : (η⁻¹).val 3 = (η.val 3)⁻¹ := rfl
  rw [hval, inv_inv] at hζ
  apply hp.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by decide)
  rw [pow_two]
  exact (congrArg (fun c : ℂ => c * (η.val 3 : ℂ)) hζ.symm).trans ((η.val 3).inv_mul)

end MotivicDuality.Section8
