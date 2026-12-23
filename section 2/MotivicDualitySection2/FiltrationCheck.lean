import MotivicDualitySection2.SmoothTubeEvaluation
import MotivicDualitySection2.BaseVolumes

/-! # The filtration of the labelled integral over a point is not trivial

Over a point (residue labels in `RV^0`), every labelled RV object of degree zero has a finite
domain, so its geometric evaluation is its bounded one. The degree-one point `rv(1)` in `RV^1`
has geometric evaluation `𝕃⁻¹` times its bounded one, and its bounded one is the class of the
point. Hence it does not lie in the degree-zero step of the filtration as soon as `𝕃⁻¹ ≠ 1`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2.Labelled

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.EquivariantVariety DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm

variable {Λ : ResidueLabels 0}

/-! ## The degree-zero step -/

/-- Over a point, a labelled RV object of degree zero has a finite domain. -/
private theorem filtrationCheck_domain_finite (U : LabelledRVObject Λ.toGammaGroundDefSet 0) :
    U.domain.carrier.Finite := by
  rcases U.domain.carrier.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]
    exact Set.finite_empty
  · let u₀ : U.domain := ⟨x, hx⟩
    have huniv : (Set.univ : Set U.domain).Finite :=
      (U.fibre_finite (U.label u₀) (U.p u₀).val).subset fun u _ =>
        ⟨Subtype.ext (Subsingleton.elim (α := Fin 0 → RV0U) _ _),
          Subsingleton.elim (α := Fin 0 → RV0U) _ _⟩
    have : Finite U.domain := Set.finite_univ_iff.mp huniv
    exact Set.finite_coe_iff.mp this

/-- Over a point, the geometric evaluation is the bounded one on the degree-zero step of the
filtration. -/
theorem filtration_zero_evalG_eq_evalB (x : KLabelledRVModP Λ.toGammaGroundDefSet)
    (hx : x ∈ KLabelledRVModP.filtration Λ.toGammaGroundDefSet 0) :
    RelRES.realizeLocalized Λ (evalGMod Λ x) =
      RS.ofK0 (labelSpace 0) (RelRES.realize Λ (evalBMod Λ x)) := by
  induction hx using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨k, U, hk, rfl⟩ := ha
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    have hfin := filtrationCheck_domain_finite U
    have : Finite U.domain := Set.finite_coe_iff.mpr hfin
    have hU : IsTotallyFinite U := fun _ => Set.toFinite _
    have h : ∀ i : Fin U.arity,
        ((fun x : Fin U.arity → RV0U => Values.vrv (x i)) '' U.domain.carrier).Finite :=
      fun _ => hfin.image _
    have hB := smoothTubeLift_volB U h hU
    have hG := smoothTubeLift_volG U h hU
    rw [labelledVolB, integral_liftObject] at hB
    rw [labelledVolG, integral_liftObject] at hG
    rw [hB, hG, pow_zero, Units.val_one, one_smul]
  | zero => simp only [map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, map_add]
  | neg a _ ha => rw [map_neg, map_neg, ha, map_neg, map_neg, map_neg]

/-! ## The degree-one point -/

/-- The residue torus of arity zero contains the empty tuple. -/
theorem residueTorus_zero_nonempty : (residueTorus 0).carrier.Nonempty :=
  ⟨Fin.elim0, fun i => Fin.elim0 i⟩

/-- The RV point `rv(1)` in `RV^1` as an absolute RV object. -/
private abbrev filtrationCheckPointRV : RVObjectOver S_base 1 :=
  GammaGroundRVObject.ofReal (hc := ambient.hc) (ground := S_base) (rvOneObject S_base.real)

/-- Over a point with a nonempty label set, every label tuple is a label. -/
private theorem filtrationCheck_mem_of_nonempty (hΛ : Λ.carrier.Nonempty) (a : Fin 0 → RV0U) :
    a ∈ Λ.carrier := by
  obtain ⟨r, hr⟩ := hΛ
  exact (Subsingleton.elim (α := Fin 0 → RV0U) r a) ▸ hr

/-- The domain of the RV point `rv(1)` has exactly one element. -/
private theorem filtrationCheckPointRV_domain :
    ∃ a : filtrationCheckPointRV.domain, ∀ b : filtrationCheckPointRV.domain, b = a := by
  let z : (RVObject.unit S_base.real).domain := ⟨Fin.elim0, Set.mem_univ _⟩
  let f := rvRightTagMap (RVObject.unit S_base.real).domain 0
  refine ⟨⟨(f z).val, Set.mem_range_self z⟩, ?_⟩
  intro b
  obtain ⟨w, hw⟩ := b.property
  have hwz : w = z := Subtype.ext (funext (fun i => Fin.elim0 (show Fin 0 from i)))
  exact Subtype.ext (hw.symm.trans (congrArg (fun w => (f w).val) hwz))

/-- The degree-one point over a point: the RV point `rv(1)` in `RV^1`, with the identity as
structural map and the unique label. -/
def degreeOnePoint (Λ : ResidueLabels 0) (hΛ : Λ.carrier.Nonempty) :
    LabelledRVObject Λ.toGammaGroundDefSet 1 where
  arity := filtrationCheckPointRV.arity
  domain := filtrationCheckPointRV.domain
  p := filtrationCheckPointRV.volume
  label := GammaGroundMap.ofGlobal filtrationCheckPointRV.domain Λ.toGammaGroundDefSet
    (rvSelectCoordinates Fin.elim0
      (DefSet.univ (rawRVSpace filtrationCheckPointRV.arity) S_base.real))
    (fun _ => filtrationCheck_mem_of_nonempty hΛ _)
  nonzero := filtrationCheckPointRV.nonzero
  fibre_finite _ y :=
    (filtrationCheckPointRV.finite ⟨y, Set.mem_univ _⟩).subset fun _ h => Subtype.ext h.2

/-- The degree-one point is totally finite. -/
theorem degreeOnePoint_isTotallyFinite (hΛ : Λ.carrier.Nonempty) :
    IsTotallyFinite (degreeOnePoint Λ hΛ) :=
  filtrationCheckPointRV.finite

/-- The degree-one point takes finitely many values in each coordinate. -/
private theorem filtrationCheck_finiteValues (hΛ : Λ.carrier.Nonempty) :
    ∀ i : Fin (degreeOnePoint Λ hΛ).arity,
      ((fun x : Fin (degreeOnePoint Λ hΛ).arity → RV0U => Values.vrv (x i)) ''
        (degreeOnePoint Λ hΛ).domain.carrier).Finite := by
  obtain ⟨a, ha⟩ := filtrationCheckPointRV_domain
  have hsub : (degreeOnePoint Λ hΛ).domain.carrier ⊆ {a.val} := fun x hx =>
    congrArg Subtype.val (ha ⟨x, hx⟩)
  exact fun _ => ((Set.finite_singleton a.val).subset hsub).image _

/-- The residue family of the degree-one point is the unit family. -/
private theorem filtrationCheck_family_class (hΛ : Λ.carrier.Nonempty) :
    RelRES.classOf
      (smoothTubeLiftFamily (degreeOnePoint Λ hΛ) (filtrationCheck_finiteValues hΛ)) = 1 := by
  rw [← RelRES.class_one Λ]
  apply RelRES.class_iso
  refine ⟨⟨(degreeOnePoint Λ hΛ).label, ?_, ?_⟩, fun _ => rfl⟩
  · intro u v _
    obtain ⟨a, ha⟩ := filtrationCheckPointRV_domain
    exact (ha u).trans (ha v).symm
  · intro r
    obtain ⟨a, _⟩ := filtrationCheckPointRV_domain
    refine ⟨a, ?_⟩
    exact Subtype.ext (Subsingleton.elim (α := Fin 0 → RV0U) _ _)

/-- Over a point with a nonempty label set, the unit family realizes to the class of the point. -/
private theorem filtrationCheck_realize_one_push_point (hΛ : Λ.carrier.Nonempty) :
    K0.ptRing (K0.push (Rel.toPt (labelSpace 0)).map (RelRES.realize Λ 1)) = 1 := by
  rw [← RelRES.class_one, RelRES.realize_push_point_classOf]
  let U := LabelledRESSet.unit Λ
  let V := GammaGroundRESObject.unit ambient.hc S_base
  have hcarrier : U.forgetLabelObject.obj.domain.carrier = V.obj.domain.carrier := by
    change Λ.carrier = Set.univ
    exact Set.eq_univ_of_forall (filtrationCheck_mem_of_nonempty hΛ)
  change resToVariety (RESDimensionFreeReduction.quotient S_base
    (nativeUngradedClass ambient.hc U.forgetLabelObject)) = 1
  rw [nativeUngradedClass_bijection ambient.hc U.forgetLabelObject V
    (GammaGroundBijection.ofCarrierEq hcarrier)]
  change resToVariety (RESDimensionFreeReduction.quotient S_base
    (nativeUngradedClass ambient.hc (GammaGroundRESObject.unit ambient.hc S_base))) = 1
  rw [nativeUngradedClass_unit, map_one, map_one]

/-- The value at the point of a realized class over the label space of arity zero. -/
private theorem filtrationCheck_ptValue_ofK0 (y : K0 (labelSpace 0)) :
    RS.ptEquiv (RS.push (Rel.toPt (labelSpace 0)).map (RS.ofK0 (labelSpace 0) y)) =
      algebraMap ModifiedRing Rloc (K0.ptRing (K0.push (Rel.toPt (labelSpace 0)).map y)) := by
  have h : RS.push (Rel.toPt (labelSpace 0)).map (RS.ofK0 (labelSpace 0) y) =
      RS.ofK0 pt (K0.push (Rel.toPt (labelSpace 0)).map y) :=
    RS.push_ofK0 (Rel.toPt (labelSpace 0)).map y
  rw [h, RS.ptEquiv_ofK0]
  rfl

/-- Over a point, the degree-one point is not in the degree-zero step when `𝕃⁻¹ ≠ 1`. -/
theorem degreeOnePoint_not_mem_filtration_zero (hΛ : Λ.carrier.Nonempty)
    (hL : ((Lunit⁻¹ : Rlocˣ) : Rloc) ≠ 1) :
    labelledClass (degreeOnePoint Λ hΛ) ∉
      KLabelledRVModP.filtration Λ.toGammaGroundDefSet 0 := by
  intro hmem
  have heq := filtration_zero_evalG_eq_evalB _ hmem
  have hU := degreeOnePoint_isTotallyFinite hΛ
  have hB := smoothTubeLift_volB _ (filtrationCheck_finiteValues hΛ) hU
  have hG := smoothTubeLift_volG _ (filtrationCheck_finiteValues hΛ) hU
  rw [labelledVolB, integral_liftObject] at hB
  rw [labelledVolG, integral_liftObject] at hG
  rw [hG, hB, filtrationCheck_family_class] at heq
  have h := congrArg (fun z => RS.ptEquiv (RS.push (Rel.toPt (labelSpace 0)).map z)) heq
  simp only [map_smul, filtrationCheck_ptValue_ofK0, filtrationCheck_realize_one_push_point hΛ,
    map_one, smul_eq_mul, mul_one, pow_one] at h
  exact hL h

/-- The degree-one point over the residue torus of arity zero is not in the degree-zero step when
`𝕃⁻¹ ≠ 1`. -/
theorem degreeOnePoint_residueTorus_not_mem_filtration_zero
    (hL : ((Lunit⁻¹ : Rlocˣ) : Rloc) ≠ 1) :
    labelledClass (degreeOnePoint (residueTorus 0) residueTorus_zero_nonempty) ∉
      KLabelledRVModP.filtration (residueTorus 0).toGammaGroundDefSet 0 :=
  degreeOnePoint_not_mem_filtration_zero residueTorus_zero_nonempty hL

end MotivicDuality.Section2.Labelled
