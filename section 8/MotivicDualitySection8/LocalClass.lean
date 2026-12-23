import MotivicDualitySection8.ClosedFormula
import MotivicDualitySection6.Transcendence

/-!
# The local class at the triple point

The stalk of the nearby class of `xy(x + y)` at the origin is `[V] + 3 (1 - 𝕃) = [W] - 3 𝕃`, and its costalk is `[V]`. The ordinary dual of
the stalk is `𝕃⁻¹ [V]`, which differs from `𝕃⁻¹` times the stalk by `3 (1 - 𝕃⁻¹) ≠ 0`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open MotivicDuality.Section6 MotivicDuality.Section7
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Hm (Rloc Lunit)

theorem ptEquiv_toPt (Y : Object) : RS.ptEquiv (RS.cls (Rel.toPt Y)) = rClass Y := by
  rw [RS.cls, RS.ptEquiv_ofK0]
  exact congrArg _ (K0.ptRing_cls _)

/-! ### Stalks at the origin -/

/-- The stalk at the origin of a class over the origin. -/
theorem restrict_overOrigin (Y : Object) : RS.restrict tripleOrigin (RS.cls (overOrigin Y)) = RS.cls (Rel.toPt Y) := by
  rw [overOrigin, ← RS.push_cls]
  exact originPairS.restrict_push_i _

theorem restrict_tripleOpenClass : RS.restrict tripleOrigin tripleOpenClass = 0 := by
  rw [tripleOpenClass_eq_push]
  exact originPairS.restrict_i_push_j _

/-- The stalk at the origin of the class of a line is the class of a point. -/
theorem restrict_lineSource (i : Fin 3) : RS.restrict tripleOrigin (RS.cls (lineSource i)) = RS.cls (Rel.toPt pt) := by
  have h : ((lineSource i).map.comp lineZero).hom = originLabel.hom := by rw [line_comp_zero]
  have h1 : lineZero.hom ≫ (lineSource i).map.hom = (labelSpace 0).toC ≫ tripleOrigin.hom := h
  have hp : Function.Surjective (labelSpace 0).toC := by
    have : IsIso (labelSpace 0).toC := rationalAffineObject_zero_toC_isIso
    exact (labelSpace 0).toC.homeomorph.surjective
  have hinj : Function.Injective (lineSource i).map.hom := by
    have _ : IsClosedImmersion ((lineSource i).map.hom ≫ (locusInclusion triplePoly).hom) := by
      rw [lineSource_fac]
      exact affineMorphism_closed _ (lineHom_surjective i)
    exact Function.Injective.of_comp (f := (locusInclusion triplePoly).hom)
      ((lineSource i).map.hom ≫ (locusInclusion triplePoly).hom).isClosedEmbedding.injective
  have hr : Set.range lineZero.hom = (lineSource i).map.hom ⁻¹' Set.range tripleOrigin.hom := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(labelSpace 0).toC q, (congrArg (fun g : (labelSpace 0).scheme ⟶ tripleLocus.scheme => g q) h1).symm⟩
    · rintro ⟨y, hy⟩
      obtain ⟨q, rfl⟩ := hp y
      exact ⟨q, hinj ((congrArg (fun g : (labelSpace 0).scheme ⟶ tripleLocus.scheme => g q) h1).trans hy)⟩
  have h2 : RS.restrict tripleOrigin (RS.cls (lineSource i)) = RS.cls (Rel.toPt (labelSpace 0)) := by
    rw [RS.cls, RS.restrict_ofK0]
    exact congrArg _ (restrict_cls_eq tripleOrigin (Rel.toPt (labelSpace 0)).map (lineSource i).map lineZero h1 hr)
  rw [h2]
  apply RS.ptEquiv.injective
  rw [ptEquiv_toPt, ptEquiv_toPt, rClass_space_zero, rClass_pt]

/-- The stalk `ψ_{f,o}` of the nearby class at the origin. -/
def tripleStalk : RS pt := RS.restrict tripleOrigin tripleNearby

/-- `ψ_{f,o} = [V] + 3 (1 - 𝕃)`. -/
theorem tripleStalk_open : RS.ptEquiv tripleStalk = rClass levelCurve + 3 * (1 - (Lunit : Rloc)) := by
  have h : tripleStalk = RS.cls (Rel.toPt levelCurve) + (3 * (1 - (Lunit : Rloc))) • RS.cls (Rel.toPt pt) := by
    rw [tripleStalk, tripleNearby_open, map_add (RS.restrict tripleOrigin), map_add (RS.restrict tripleOrigin), map_smul, restrict_tripleOpenClass,
      restrict_overOrigin, restrict_overOrigin, zero_add]
  rw [h, map_add, map_smul, ptEquiv_toPt, RS.ptEquiv_pt, smul_eq_mul, mul_one]

/-- `ψ_{f,o} = [W] - 3 𝕃`. -/
theorem tripleStalk_closed : RS.ptEquiv tripleStalk = rClass residueCurve - 3 * (Lunit : Rloc) := by
  rw [tripleStalk_open, rClass_levelCurve]
  ring

/-! ### Ordinary duality -/

/-- The dual of the class of a smooth proper curve. -/
theorem duality_rClass_curve (Y : Object) (hs : SmoothOfRelativeDimension 1 Y.toC) (hp : IsProper Y.toC) :
    duality (rClass Y) = (↑(Lunit⁻¹) : Rloc) * rClass Y := by
  have _ : IsProper (Rel.toPt Y).map.hom := hp
  have _ : SmoothOfRelativeDimension 1 (Rel.toPt Y).source.toC := hs
  have h := relDuality_smoothProper pt_trivial (Rel.toPt Y).map 1
  rw [← ptEquiv_toPt, ← ptEquiv_relDuality]
  refine (congrArg RS.ptEquiv h).trans ?_
  rw [map_smul, pow_one, smul_eq_mul]

theorem duality_residueCurve : duality (rClass residueCurve) = (↑(Lunit⁻¹) : Rloc) * rClass residueCurve :=
  duality_rClass_curve _ residueCurve_smooth residueCurve_isProper

/-- `D_k [V] = 𝕃⁻¹ [W] - 3`. -/
theorem duality_levelCurve : duality (rClass levelCurve) = (↑(Lunit⁻¹) : Rloc) * rClass residueCurve - 3 := by
  rw [rClass_levelCurve, map_sub, duality_residueCurve, map_ofNat]

/-- `D_k [V] = 𝕃⁻¹ [V] + 3 (𝕃⁻¹ - 1)`. -/
theorem duality_levelCurve' : duality (rClass levelCurve) = (↑(Lunit⁻¹) : Rloc) * rClass levelCurve + 3 * ((↑(Lunit⁻¹) : Rloc) - 1) := by
  rw [duality_levelCurve, rClass_levelCurve]
  ring

/-- `F_k [V] = a [V] + 3 a P = a [W] - 3`, by completion of `V`. -/
theorem FS_levelCurve :
    FS pt_trivial (RefinedModule.of Lunit (RS.cls (Rel.toPt levelCurve))) =
      CoeffAlg.a Lunit • RefinedModule.of Lunit (RS.cls (Rel.toPt residueCurve)) - 3 • RefinedModule.of Lunit (RS.cls (Rel.toPt pt)) := by
  have hV : RS.cls (Rel.toPt levelCurve) = RS.cls (Rel.toPt residueCurve) - 3 • RS.cls (Rel.toPt pt) := by
    apply RS.ptEquiv.injective
    rw [map_sub, map_nsmul, ptEquiv_toPt, ptEquiv_toPt, RS.ptEquiv_pt, rClass_levelCurve]
    simp
  have _ : IsProper (Rel.toPt residueCurve).map.hom := residueCurve_isProper
  have _ : IsProper (Rel.toPt pt).map.hom := inferInstanceAs (IsProper pt.toC)
  have _ : SmoothOfRelativeDimension 1 (Rel.toPt residueCurve).source.toC := residueCurve_smooth
  have _ : SmoothOfRelativeDimension 0 (Rel.toPt pt).source.toC := by
    change SmoothOfRelativeDimension 0 pt.toC
    rw [pt_toC]
    infer_instance
  have h1 := FS_smoothProper pt_trivial (Rel.toPt residueCurve).map 1
  have h2 := FS_smoothProper pt_trivial (Rel.toPt pt).map 0
  rw [pow_one] at h1
  rw [pow_zero, one_smul] at h2
  rw [hV, map_sub, map_nsmul, map_sub, map_nsmul]
  exact congrArg₂ (fun x y => x - 3 • y) h1 h2

theorem FS_levelCurve' :
    FS pt_trivial (RefinedModule.of Lunit (RS.cls (Rel.toPt levelCurve))) =
      CoeffAlg.a Lunit • RefinedModule.of Lunit (RS.cls (Rel.toPt levelCurve)) +
        (3 * (CoeffAlg.a Lunit * CoeffAlg.P Lunit)) • RefinedModule.of Lunit (RS.cls (Rel.toPt pt)) := by
  have hV : RS.cls (Rel.toPt levelCurve) = RS.cls (Rel.toPt residueCurve) - 3 • RS.cls (Rel.toPt pt) := by
    apply RS.ptEquiv.injective
    rw [map_sub, map_nsmul, ptEquiv_toPt, ptEquiv_toPt, RS.ptEquiv_pt, rClass_levelCurve]
    simp
  rw [FS_levelCurve, hV, map_sub, map_nsmul, smul_sub, sub_add, ← Nat.cast_smul_eq_nsmul (CoeffAlg Lunit) 3
    (RefinedModule.of Lunit (RS.cls (Rel.toPt pt))), smul_smul, ← sub_smul]
  congr 2
  have h := CoeffAlg.a_eq_one_add_a_mul_P (L := Lunit)
  push_cast
  linear_combination (-3 : CoeffAlg Lunit) * h

/-! ### The defect of the ordinary eigenidentity -/

/-- `D_k ψ_{f,o} = 𝕃⁻¹ [W] - 3 𝕃⁻¹ = 𝕃⁻¹ [V]`. -/
theorem duality_tripleStalk : duality (RS.ptEquiv tripleStalk) = (↑(Lunit⁻¹) : Rloc) * rClass residueCurve - 3 * (↑(Lunit⁻¹) : Rloc) ∧
    duality (RS.ptEquiv tripleStalk) = (↑(Lunit⁻¹) : Rloc) * rClass levelCurve := by
  have h : duality (RS.ptEquiv tripleStalk) = (↑(Lunit⁻¹) : Rloc) * rClass residueCurve - 3 * (↑(Lunit⁻¹) : Rloc) := by
    rw [tripleStalk_closed, map_sub, map_mul, map_ofNat, duality_residueCurve, duality_Lunit]
  exact ⟨h, by rw [h, rClass_levelCurve]; ring⟩

/-- `𝕃⁻¹ ψ_{f,o} = 𝕃⁻¹ [W] - 3`. -/
theorem inv_mul_tripleStalk : (↑(Lunit⁻¹) : Rloc) * RS.ptEquiv tripleStalk = (↑(Lunit⁻¹) : Rloc) * rClass residueCurve - 3 := by
  rw [tripleStalk_closed, mul_sub, mul_left_comm, Units.inv_mul, mul_one]

/-- `D_k ψ_{f,o} - 𝕃⁻¹ ψ_{f,o} = 3 (1 - 𝕃⁻¹)`. -/
theorem tripleStalk_defect : duality (RS.ptEquiv tripleStalk) - (↑(Lunit⁻¹) : Rloc) * RS.ptEquiv tripleStalk = 3 * (1 - (↑(Lunit⁻¹) : Rloc)) := by
  rw [duality_tripleStalk.1, inv_mul_tripleStalk]
  ring

theorem three_mul_ne_zero : (3 * (1 - (Lunit : Rloc)) : Rloc) ≠ 0 := by
  have h := lunit_aeval_ne_zero (3 * (1 - Polynomial.X)) (by
    intro h
    have h1 := congrArg (Polynomial.eval 0) h
    simp at h1)
  rwa [map_mul, map_ofNat, map_sub, map_one, Polynomial.aeval_X] at h

theorem tripleStalk_defect_ne_zero : (3 * (1 - (↑(Lunit⁻¹) : Rloc)) : Rloc) ≠ 0 := by
  intro h
  apply three_mul_ne_zero
  have h1 := congrArg ((Lunit : Rloc) * ·) h
  simp only [mul_zero] at h1
  have h2 : (Lunit : Rloc) * (3 * (1 - (↑(Lunit⁻¹) : Rloc))) = 3 * ((Lunit : Rloc) - (Lunit : Rloc) * ↑(Lunit⁻¹)) := by ring
  rw [h2, Units.mul_inv] at h1
  rw [show (3 * (1 - (Lunit : Rloc)) : Rloc) = -(3 * ((Lunit : Rloc) - 1)) by ring, h1, neg_zero]

/-- The stalk of the nearby class is not the class of the affine level curve. -/
theorem tripleStalk_ne : RS.ptEquiv tripleStalk ≠ rClass levelCurve := by
  rw [tripleStalk_open]
  exact fun h => three_mul_ne_zero (add_eq_left.mp h)

/-! ### The costalk -/

/-- The costalk at the origin of the class of a smooth curve, proper over `S`, is the class of the curve of the stalk. -/
theorem costalk_eq (Y : Rel tripleLocus) (hY : Y.IsSmoothProper 1) :
    RS.ptEquiv (costalk tripleLocus_trivial tripleOrigin (RS.cls Y)) = (Lunit : Rloc) * duality (RS.ptEquiv (RS.restrict tripleOrigin (RS.cls Y))) := by
  have h := cls_mem_eigen tripleLocus_trivial hY
  rw [mem_eigen] at h
  rw [costalk, h, map_smul, ptEquiv_relDuality, map_smul, smul_eq_mul, map_mul]
  congr 1
  rw [Nat.cast_one, zpow_neg_one, duality_Lunit_inv]

theorem costalk_line (i : Fin 3) : RS.ptEquiv (costalk tripleLocus_trivial tripleOrigin (RS.cls (lineSource i))) = (Lunit : Rloc) := by
  rw [costalk_eq _ (lineSource_isSmoothProper i), restrict_lineSource, RS.ptEquiv_pt, map_one, mul_one]

theorem costalk_overOrigin (Y : Object) (hs : SmoothOfRelativeDimension 1 Y.toC) (hp : IsProper Y.toC) :
    RS.ptEquiv (costalk tripleLocus_trivial tripleOrigin (RS.cls (overOrigin Y))) = rClass Y := by
  rw [costalk_eq _ (overOrigin_isSmoothProper hs hp), restrict_overOrigin, ptEquiv_toPt, duality_rClass_curve Y hs hp, ← mul_assoc, Units.mul_inv, one_mul]

/-- The costalk is additive. -/
theorem costalk_add (x y : RS tripleLocus) : costalk tripleLocus_trivial tripleOrigin (x + y) =
    costalk tripleLocus_trivial tripleOrigin x + costalk tripleLocus_trivial tripleOrigin y := by
  simp only [costalk, map_add]

/-- The costalk is linear over the coefficient ring. -/
theorem costalk_smul (hC : EquivariantCompactification) (r : Rloc) (x : RS tripleLocus) : costalk tripleLocus_trivial tripleOrigin (r • x) =
    r • costalk tripleLocus_trivial tripleOrigin x := by
  rw [costalk, costalk, map_smulₛₗ, map_smul, map_smulₛₗ, duality_duality hC]

/-- `i_o^! ψ_f = 3 𝕃 + [W] - 3 (1 + 𝕃) = [V]`. -/
theorem costalk_tripleNearby : RS.ptEquiv (costalk tripleLocus_trivial tripleOrigin tripleNearby) =
      3 * (Lunit : Rloc) + rClass residueCurve - 3 * (1 + (Lunit : Rloc)) ∧
    RS.ptEquiv (costalk tripleLocus_trivial tripleOrigin tripleNearby) = rClass levelCurve := by
  let i : RS tripleLocus →+ Rloc :=
    { toFun := fun x => RS.ptEquiv (costalk tripleLocus_trivial tripleOrigin x)
      map_zero' := by simp only [costalk, map_zero]
      map_add' := fun x y => by rw [costalk_add, map_add] }
  have h1 (k) : i (RS.cls (lineSource k)) = (Lunit : Rloc) := costalk_line k
  have h2 : i (RS.cls (overOrigin residueCurve)) = rClass residueCurve := costalk_overOrigin _ residueCurve_smooth residueCurve_isProper
  have h3 : i (RS.cls (overOrigin (projSpace 1))) = rClass (projSpace 1) := costalk_overOrigin _ (projSpace_smooth 1) (projSpace_proper 1)
  have h : i tripleNearby = 3 * (Lunit : Rloc) + rClass residueCurve - 3 * (1 + (Lunit : Rloc)) := by
    rw [tripleNearby_closed, map_sub, map_add, map_sum, map_nsmul, h2, h3, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, rClass_projLine, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rfl
  exact ⟨h, h.trans (by rw [rClass_levelCurve]; ring)⟩

/-- `D_k ψ_{f,o} = 𝕃⁻¹ i_o^! ψ_f`. -/
theorem duality_tripleStalk_costalk : duality (RS.ptEquiv tripleStalk) =
    (↑(Lunit⁻¹) : Rloc) * RS.ptEquiv (costalk tripleLocus_trivial tripleOrigin tripleNearby) := by
  rw [costalk_tripleNearby.2, duality_tripleStalk.2]

end MotivicDuality.Section8
