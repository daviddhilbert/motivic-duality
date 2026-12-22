import MotivicDualitySection2.RelativeEvaluation
import MotivicDualitySection2.LabelledIntegralOps
import MotivicDualitySection2.LabelledBounded
import MotivicDualitySection2.RelativeRealization

/-! # Bounded and geometric volumes with residue labels -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace MotivicDuality.Section2.Labelled

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section4.Section3RVClassCuts
open DiamondIntegral.Section8.Closed (ambient)

open private eulerData geometricDegreeValue_inv from MotivicDualitySection2.RelativeEvaluation
open private kLabelledRV_lift kLabelledRV_lift_class kLabelledRV_addHom_ext
  from MotivicDualitySection2.LabelledRV
open private krvStar_subring_eq_top' kLabelledRVModP_addHom_ext
  from MotivicDualitySection2.LabelledGerms

variable {e k l : ℕ} {Λ : ResidueLabels e}

private def augmentMap (X : LabelledRVObject Λ.toGammaGroundDefSet k) :=
  gammaGroundRVAppendTargets.comp (X.p.pair X.label.toUniv)

private theorem augmentMap_fibres (X : LabelledRVObject Λ.toGammaGroundDefSet k) :
    (augmentMap X).FiniteFibres := by
  intro y
  let y₁ : Fin k → RV0U := y.val ∘ Fin.castAdd e
  let y₂ : Fin e → RV0U := y.val ∘ Fin.natAdd k
  by_cases hy : y₂ ∈ Λ.carrier
  · refine (X.fibre_finite ⟨y₂, hy⟩ y₁).subset ?_
    intro u hu
    change augmentMap X u = y at hu
    have h := congrArg Subtype.val hu
    change rvAppend (X.p u).val (X.label u).val = y.val at h
    exact ⟨Subtype.ext (funext fun i => by
      simpa only [rvAppend, Fin.append_right, y₂, Function.comp_apply] using
        congrFun h (Fin.natAdd k i)),
      funext fun i => by
        simpa only [rvAppend, Fin.append_left, y₁, Function.comp_apply] using
          congrFun h (Fin.castAdd e i)⟩
  · refine Set.finite_empty.subset ?_
    intro u hu
    change augmentMap X u = y at hu
    have h := congrArg Subtype.val hu
    change rvAppend (X.p u).val (X.label u).val = y.val at h
    have hlabel : (X.label u).val = y₂ := funext fun i => by
      simpa only [rvAppend, Fin.append_right, y₂, Function.comp_apply] using
        congrFun h (Fin.natAdd k i)
    exact (hy (hlabel ▸ (X.label u).property)).elim

/-- Append the label to the structural map while retaining the original label. -/
def augment (X : LabelledRVObject Λ.toGammaGroundDefSet k) :
    LabelledRVObject Λ.toGammaGroundDefSet (k + e) where
  arity := X.arity
  domain := X.domain
  p := augmentMap X
  label := X.label
  nonzero u i := by
    change (rvAppend (X.p u).val (X.label u).val i).val ≠ iRVZero
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [rvAppend, Fin.append_left] using X.nonzero u j
    · rw [rvAppend, Fin.append_right]
      intro h
      have hv := (Values.vrv_eq_infinity_iff ((X.label u).val j)).mpr h
      rw [Λ.value_one _ (X.label u).property j] at hv
      exact one_ne_zero (hv.trans Values.infinity_eq_zero)
  fibre_finite _ y := ((augmentMap_fibres X) ⟨y, Set.mem_univ _⟩).subset
    fun _ h => Subtype.ext h.2

/-- Appending the label makes the structural map finite-to-one on the whole domain. -/
theorem augment_isTotallyFinite (X : LabelledRVObject Λ.toGammaGroundDefSet k) :
    IsTotallyFinite (augment X) :=
  augmentMap_fibres X

private theorem evalEuler_augment (kind : EulerKind)
    (X : LabelledRVObject Λ.toGammaGroundDefSet k) (hX : IsTotallyFinite X) :
    (eulerData Λ kind).eval (augment X) (augment_isTotallyFinite X) =
      (eulerData Λ kind).eval X hX := by
  apply sub_eq_zero.mp
  apply RelRES.germ_detects_zero
  intro r
  rw [map_sub]
  change (eulerData Λ kind).germ r ((eulerData Λ kind).eval _ _) -
    (eulerData Λ kind).germ r ((eulerData Λ kind).eval _ _) = 0
  rw [WeightedEvaluationData.germ_eval, WeightedEvaluationData.germ_eval]
  apply sub_eq_zero.mpr
  change Theta r (absoluteEulerAtRow r kind (ordinaryClass (row r (augment X)))) =
    Theta r (absoluteEulerAtRow r kind (ordinaryClass (row r X)))
  congr 1
  apply nativeGroundRVEvaluation_bijection
  exact GammaGroundBijection.ofCarrierEq rfl

/-- Appending the label preserves the bounded value of a totally finite object. -/
theorem evalB_augment (X : LabelledRVObject Λ.toGammaGroundDefSet k) (hX : IsTotallyFinite X) :
    evalB (augment X) (augment_isTotallyFinite X) = evalB X hX :=
  evalEuler_augment .bounded X hX

/-- Appending the label divides the geometric value by one affine class per label coordinate. -/
theorem evalG_augment (X : LabelledRVObject Λ.toGammaGroundDefSet k) (hX : IsTotallyFinite X) :
    evalG (augment X) (augment_isTotallyFinite X) =
      (IsLocalization.Away.invSelf (RelRES.affine Λ) : RelRES.Localized Λ) ^ e * evalG X hX := by
  rw [evalG, evalG, evalEuler_augment .geometric X hX]
  simp only [geometricDegreeValue_inv, pow_add]
  ac_rfl

private def liftEvaluation (Λ : ResidueLabels e) {C : Type*} [CommRing C]
    (f : ∀ {n : ℕ}, LabelledRVObject Λ.toGammaGroundDefSet n → C)
    (hiso : ∀ {n} {X Y : LabelledRVObject Λ.toGammaGroundDefSet n},
      LabelledRVIso X Y → f X = f Y)
    (hempty : f (LabelledRVObject.empty Λ.toGammaGroundDefSet 0) = 0)
    (hscissor : ∀ {n} (X : LabelledRVObject Λ.toGammaGroundDefSet n) (D : Labels X.arity)
      (hD : D.carrier ⊆ X.domain.carrier),
      f X = f (X.restrict D hD) + f (X.restrict (X.domain.sdiff D) (fun _ h => h.1))) :
    KLabelledRV Λ.toGammaGroundDefSet →+ C :=
  kLabelledRV_lift
    { toFun := fun A => f A.2
      iso := by
        rintro ⟨n, X⟩ ⟨m, Y⟩ ⟨rfl, ⟨F⟩⟩
        exact hiso F
      empty := hempty
      scissor := by
        rintro A B D E ⟨n, X, W, hW, rfl, rfl, rfl, rfl⟩
        change _ + _ = f X + f (LabelledRVObject.empty Λ.toGammaGroundDefSet 0)
        rw [hempty, add_zero]
        exact (hscissor X W hW).symm }

private def evalB₀ (Λ : ResidueLabels e) : KLabelledRV Λ.toGammaGroundDefSet →+ RelRES Λ :=
  liftEvaluation Λ (fun X => evalB (augment X) (augment_isTotallyFinite X))
    (fun F => evalB_iso _ _ ⟨F.bij, F.map_label⟩) (evalB_empty _ rfl)
    (fun X D hD => evalB_scissor (augment_isTotallyFinite X) D hD)

private def evalG₀ (Λ : ResidueLabels e) :
    KLabelledRV Λ.toGammaGroundDefSet →+ RelRES.Localized Λ :=
  let L := algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.affine Λ)
  (AddMonoidHom.mulLeft (L ^ e)).comp
    (liftEvaluation Λ (fun X => evalG (augment X) (augment_isTotallyFinite X))
      (fun F => evalG_iso _ _ ⟨F.bij, F.map_label⟩) (evalG_empty _ rfl)
      (fun X D hD => evalG_scissor (augment_isTotallyFinite X) D hD))

private theorem evalB₀_class (X : LabelledRVObject Λ.toGammaGroundDefSet k) :
    evalB₀ Λ (labelledClass₀ X) = evalB (augment X) (augment_isTotallyFinite X) :=
  kLabelledRV_lift_class _ X

private theorem evalG₀_class (X : LabelledRVObject Λ.toGammaGroundDefSet k) :
    evalG₀ Λ (labelledClass₀ X) =
      algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.affine Λ) ^ e *
        evalG (augment X) (augment_isTotallyFinite X) :=
  congrArg (fun z => algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.affine Λ) ^ e * z)
    (kLabelledRV_lift_class _ X)

private def augmentScaleIso (V : RVObjectOver S_base l)
    (X : LabelledRVObject Λ.toGammaGroundDefSet k) :
    LabelledRVIso (augment (X.scale V)) ((augment X).scale V) :=
  ⟨GammaGroundBijection.id _, fun _ => rfl⟩

private theorem evalB_of_iso {m : ℕ} {X : LabelledRVObject Λ.toGammaGroundDefSet k}
    {Y : LabelledRVObject Λ.toGammaGroundDefSet m} (h : k = m) (F : LabelledRVIso X Y)
    (hX : IsTotallyFinite X) (hY : IsTotallyFinite Y) :
    evalB X hX = evalB Y hY := by
  subst m
  exact evalB_iso hX hY F

private theorem evalG_of_iso {m : ℕ} {X : LabelledRVObject Λ.toGammaGroundDefSet k}
    {Y : LabelledRVObject Λ.toGammaGroundDefSet m} (h : k = m) (F : LabelledRVIso X Y)
    (hX : IsTotallyFinite X) (hY : IsTotallyFinite Y) :
    evalG X hX = evalG Y hY := by
  subst m
  exact evalG_iso hX hY F

private theorem evalB₀_scale (V : RVObjectOver S_base l)
    (X : LabelledRVObject Λ.toGammaGroundDefSet k) :
    evalB₀ Λ (labelledClass₀ (X.scale V)) =
      absoluteBounded Λ (rvClass V) * evalB₀ Λ (labelledClass₀ X) := by
  rw [evalB₀_class, evalB₀_class,
    evalB_of_iso (Nat.add_assoc l k e) (augmentScaleIso V X) _
      ((augment_isTotallyFinite X).scale V), evalB_scale]

private theorem evalG₀_scale (V : RVObjectOver S_base l)
    (X : LabelledRVObject Λ.toGammaGroundDefSet k) :
    evalG₀ Λ (labelledClass₀ (X.scale V)) =
      absoluteGeometric Λ (rvClass V) * evalG₀ Λ (labelledClass₀ X) := by
  rw [evalG₀_class, evalG₀_class,
    evalG_of_iso (Nat.add_assoc l k e) (augmentScaleIso V X) _
      ((augment_isTotallyFinite X).scale V), evalG_scale V (augment_isTotallyFinite X)]
  ac_rfl

private theorem evaluation_smul {C : Type*} [CommRing C]
    (f : KLabelledRV Λ.toGammaGroundDefSet →+ C) (a : KRVStar S_base →+* C)
    (hscale : ∀ (l k : ℕ) (V : RVObjectOver S_base l)
      (X : LabelledRVObject Λ.toGammaGroundDefSet k),
      f (labelledClass₀ (X.scale V)) = a (rvClass V) * f (labelledClass₀ X))
    (r : KRVStar S_base) (x : KLabelledRV Λ.toGammaGroundDefSet) :
    f (r • x) = a r * f x := by
  let scalars : Subring (KRVStar S_base) :=
    { carrier := {s | ∀ z, f (s • z) = a s * f z}
      zero_mem' := fun z => by
        rw [zero_smul (M₀ := KRVStar S_base) z, map_zero, map_zero, zero_mul]
      one_mem' := fun z => by rw [one_smul (KRVStar S_base), map_one, one_mul]
      add_mem' := fun hs ht z => by rw [add_smul, map_add, map_add, hs z, ht z, add_mul]
      neg_mem' := fun hs z => by rw [neg_smul, map_neg, map_neg, hs z, neg_mul]
      mul_mem' := fun hs ht z => by rw [mul_smul, map_mul, hs, ht, mul_assoc] }
  have htop : scalars = ⊤ := by
    apply krvStar_subring_eq_top'
    intro n V
    have he : f.comp (moduleHom Λ.toGammaGroundDefSet (rvClass V)) =
        (AddMonoidHom.mulLeft (a (rvClass V))).comp f := by
      apply kLabelledRV_addHom_ext
      intro m X
      change f (moduleHom Λ.toGammaGroundDefSet (rvClass V) (labelledClass₀ X)) = _
      rw [moduleHom_class]
      exact hscale n m V X
    exact fun z => DFunLike.congr_fun he z
  exact (show r ∈ scalars from htop.ge (Set.mem_univ r)) x

private def descendEvaluation {C : Type*} [CommRing C]
    (f : KLabelledRV Λ.toGammaGroundDefSet →+ C) (a : KRVStar S_base →+* C)
    (hsmul : ∀ (r : KRVStar S_base) (x : KLabelledRV Λ.toGammaGroundDefSet),
      f (r • x) = a r * f x) (hsigma : a sigma = 0) :
    KLabelledRVModP Λ.toGammaGroundDefSet →+ C :=
  letI : Module (KRVStar S_base) C := Module.compHom C a
  let F : KLabelledRV Λ.toGammaGroundDefSet →ₗ[KRVStar S_base] C :=
    { __ := f, map_smul' := hsmul }
  (Submodule.liftQ _ F (by
    change Ideal.span ({sigma} : Set (KRVStar S_base)) • ⊤ ≤ LinearMap.ker F
    refine Submodule.smul_le.mpr fun r hr x _ => ?_
    have hker : Ideal.span ({sigma} : Set (KRVStar S_base)) ≤ RingHom.ker a :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hsigma))
    change f (r • x) = 0
    rw [hsmul, RingHom.mem_ker.mp (hker hr), zero_mul])).toAddMonoidHom

/-- Evaluate a labelled class by bounded evaluation after appending its label. -/
def evalBMod (Λ : ResidueLabels e) : KLabelledRVModP Λ.toGammaGroundDefSet →+ RelRES Λ :=
  descendEvaluation (evalB₀ Λ) (absoluteBounded Λ)
    (evaluation_smul _ _ fun _ _ => evalB₀_scale) (absoluteBounded_sigma Λ)

/-- Evaluate a labelled class geometrically, compensating for the added label coordinates. -/
def evalGMod (Λ : ResidueLabels e) :
    KLabelledRVModP Λ.toGammaGroundDefSet →+ RelRES.Localized Λ :=
  descendEvaluation (evalG₀ Λ) (absoluteGeometric Λ)
    (evaluation_smul _ _ fun _ _ => evalG₀_scale) (absoluteGeometric_sigma Λ)

/-- The bounded quotient evaluation on an object class is its augmented bounded value. -/
theorem evalBMod_labelledClass (X : LabelledRVObject Λ.toGammaGroundDefSet k) :
    evalBMod Λ (labelledClass X) = evalB (augment X) (augment_isTotallyFinite X) :=
  evalB₀_class X

/-- The geometric quotient evaluation on an object class is its corrected augmented value. -/
theorem evalGMod_labelledClass (X : LabelledRVObject Λ.toGammaGroundDefSet k) :
    evalGMod Λ (labelledClass X) =
      algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.affine Λ) ^ e *
        evalG (augment X) (augment_isTotallyFinite X) :=
  evalG₀_class X

/-- The bounded quotient evaluation agrees with bounded evaluation on totally finite objects. -/
theorem evalBMod_labelledClass_of_totallyFinite (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (hX : IsTotallyFinite X) : evalBMod Λ (labelledClass X) = evalB X hX :=
  (evalBMod_labelledClass X).trans (evalB_augment X hX)

/-- The geometric quotient evaluation agrees with geometric evaluation on totally finite objects. -/
theorem evalGMod_labelledClass_of_totallyFinite (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (hX : IsTotallyFinite X) : evalGMod Λ (labelledClass X) = evalG X hX := by
  rw [evalGMod_labelledClass, evalG_augment X hX, ← mul_assoc, ← mul_pow,
    IsLocalization.Away.mul_invSelf, one_pow, one_mul]

/-- Bounded evaluation intertwines the absolute RV action. -/
theorem evalBMod_smul (r : KRVStar S_base) (x : KLabelledRVModP Λ.toGammaGroundDefSet) :
    evalBMod Λ (r • x) = absoluteBounded Λ r * evalBMod Λ x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (pSubmodule Λ.toGammaGroundDefSet) x
  exact evaluation_smul _ _ (fun _ _ => evalB₀_scale) r y

/-- Geometric evaluation intertwines the absolute RV action. -/
theorem evalGMod_smul (r : KRVStar S_base) (x : KLabelledRVModP Λ.toGammaGroundDefSet) :
    evalGMod Λ (r • x) = absoluteGeometric Λ r * evalGMod Λ x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (pSubmodule Λ.toGammaGroundDefSet) x
  exact evaluation_smul _ _ (fun _ _ => evalG₀_scale) r y

section Volumes

open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8 DiamondIntegral.Section8.Hm

private abbrev absoluteIdeal := Ideal.span ({sigma} : Set (KRVStar S_base))

private theorem normalized_absIntegral (y : KRVStar S_base) :
    nativeVFChartIntegral (completed18GroundLiftInput ambient.G ambient.hc)
      (eq_2_3.symm (Ideal.Quotient.mk absoluteIdeal y)) = toModP S_base y := by
  let f := (nativeVFChartIntegral (completed18GroundLiftInput ambient.G ambient.hc)).comp
    (eq_2_3.symm.toRingHom.comp (Ideal.Quotient.mk absoluteIdeal))
  have hf : f.toAddMonoidHom = (toModP S_base).toAddMonoidHom := by
    apply rvStar_addHom_ext
    intro k U
    have h := congrArg eq_2_3.symm (eq_2_3_lift_class U)
    rw [RingEquiv.symm_apply_apply] at h
    change vfClass (liftRV U) = eq_2_3.symm (Ideal.Quotient.mk absoluteIdeal (rvClass U)) at h
    change nativeVFChartIntegral (completed18GroundLiftInput ambient.G ambient.hc)
      (eq_2_3.symm (Ideal.Quotient.mk absoluteIdeal (rvClass U))) =
        RVOrdinaryPNormalization.quotient S_base
          (Section3RVChartRingMaps.ordinary ambient.hc S_base (ordinaryClass U))
    rw [← h, vfClass, liftRV, nativeVFChartIntegral_lift_class,
      Section3RVChartRingMaps.ordinary_class]
  exact DFunLike.congr_fun hf y

private theorem bounded_absIntegral (y : KRVStar S_base) :
    resToVariety (evalBounded (toModP S_base y)) =
      vol_b (eq_2_3.symm (Ideal.Quotient.mk absoluteIdeal y)) := by
  rw [vol_b, VolComparison.vol_eq]
  change _ = resToVariety (evalBounded
    (nativeVFChartIntegral (completed18GroundLiftInput ambient.G ambient.hc)
      (eq_2_3.symm (Ideal.Quotient.mk absoluteIdeal y))))
  rw [normalized_absIntegral]

private theorem geometric_absIntegral (y : KRVStar S_base) :
    resToVarietyLocalized (evalGeometric (toModP S_base y)) =
      vol_g (eq_2_3.symm (Ideal.Quotient.mk absoluteIdeal y)) := by
  rw [vol_g_apply]
  change _ = resToVarietyLocalized (evalGeometric
    (nativeVFChartIntegral (completed18GroundLiftInput ambient.G ambient.hc)
      (eq_2_3.symm (Ideal.Quotient.mk absoluteIdeal y))))
  rw [normalized_absIntegral]

open private ofAbsoluteLoc from MotivicDualitySection2.RelativeEvaluation

private theorem realizeLocalized_affine_pow_mul {e : ℕ} {Λ : ResidueLabels e}
    (n : ℕ) (y : RelRES.Localized Λ) :
    RelRES.realizeLocalized Λ ((algebraMap (RelRES Λ) _ (RelRES.affine Λ)) ^ n * y) =
      (Lunit : Rloc) ^ n • RelRES.realizeLocalized Λ y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, RelRES.realizeLocalized_affine_mul, ih, ← mul_smul, ← pow_succ']

private theorem realizeLocalized_ofAbsolute_mul {e : ℕ} {Λ : ResidueLabels e}
    (a : RESDimensionFreeReduction.Ring S_base) (y : RelRES.Localized Λ) :
    RelRES.realizeLocalized Λ (algebraMap (RelRES Λ) _ (RelRES.ofAbsolute Λ a) * y) =
      algebraMap ModifiedRing Rloc (resToVariety a) • RelRES.realizeLocalized Λ y := by
  obtain ⟨n, y', hy⟩ := IsLocalization.Away.surj (RelRES.affine Λ) y
  rw [mul_comm y] at hy
  apply RS.Lunit_pow_smul_injective n
  rw [← realizeLocalized_affine_pow_mul, smul_comm, ← realizeLocalized_affine_pow_mul]
  rw [mul_left_comm, hy, ← map_mul, RelRES.realizeLocalized_algebraMap,
    RelRES.realize_ofAbsolute_mul, RelRES.realizeLocalized_algebraMap,
    RS.algebraMap_smul, map_smul]

private theorem realizeLocalized_ofAbsoluteLoc_mul {e : ℕ} {Λ : ResidueLabels e}
    (a : RESAffineLocalization.Target S_base) (y : RelRES.Localized Λ) :
    RelRES.realizeLocalized Λ (ofAbsoluteLoc Λ a * y) =
      resToVarietyLocalized a • RelRES.realizeLocalized Λ y := by
  obtain ⟨n, a', ha⟩ := IsLocalization.Away.surj resAffine a
  rw [mul_comm a] at ha
  have hloc (x : RESDimensionFreeReduction.Ring S_base) :
      ofAbsoluteLoc Λ (algebraMap _ (RESAffineLocalization.Target S_base) x) =
        algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.ofAbsolute Λ x) :=
    IsLocalization.Away.lift_eq resAffine _ x
  have hrel := congrArg (ofAbsoluteLoc Λ) ha
  rw [map_mul, map_pow, hloc, hloc] at hrel
  change (algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.affine Λ)) ^ n *
    ofAbsoluteLoc Λ a = algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.ofAbsolute Λ a') at hrel
  have habs := congrArg resToVarietyLocalized ha
  rw [map_mul, map_pow, resToVarietyLocalized_algebraMap, resToVarietyLocalized_algebraMap,
    resToVariety_affine, ← Lunit_val] at habs
  apply RS.Lunit_pow_smul_injective n
  rw [← realizeLocalized_affine_pow_mul, ← mul_assoc, hrel, realizeLocalized_ofAbsolute_mul,
    ← mul_smul, habs]

/-- The bounded motivic volume of a VF object over its residue label space. -/
def labelledVolB (A : LabelledVFObject Λ.toGammaGroundDefSet) : K0 (labelSpace e) :=
  RelRES.realize Λ (evalBMod Λ (integral A))

/-- The geometric motivic volume of a VF object over its residue label space. -/
def labelledVolG (A : LabelledVFObject Λ.toGammaGroundDefSet) : RS (labelSpace e) :=
  RelRES.realizeLocalized Λ (evalGMod Λ (integral A))

/-- The bounded volume is invariant under labelled VF isomorphisms. -/
theorem labelledVolB_iso {A B : LabelledVFObject Λ.toGammaGroundDefSet}
    (f : LabelledVFIso A B) : labelledVolB A = labelledVolB B := by
  rw [labelledVolB, labelledVolB, integral_iso f]

/-- The geometric volume is invariant under labelled VF isomorphisms. -/
theorem labelledVolG_iso {A B : LabelledVFObject Λ.toGammaGroundDefSet}
    (f : LabelledVFIso A B) : labelledVolG A = labelledVolG B := by
  rw [labelledVolG, labelledVolG, integral_iso f]

/-- The bounded volume adds over a definable subset and its complement. -/
theorem labelledVolB_scissors (A : LabelledVFObject Λ.toGammaGroundDefSet)
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) A.A.vfArity A.A.rvArity))
    (hD : D.carrier ⊆ A.A.domain.carrier) :
    labelledVolB A = labelledVolB (A.restrict D hD) +
      labelledVolB (A.restrict (A.A.domain.sdiff D) (fun _ h => h.1)) := by
  simp only [labelledVolB, integral_scissors A D hD, map_add]

/-- The geometric volume adds over a definable subset and its complement. -/
theorem labelledVolG_scissors (A : LabelledVFObject Λ.toGammaGroundDefSet)
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) A.A.vfArity A.A.rvArity))
    (hD : D.carrier ⊆ A.A.domain.carrier) :
    labelledVolG A = labelledVolG (A.restrict D hD) +
      labelledVolG (A.restrict (A.A.domain.sdiff D) (fun _ h => h.1)) := by
  simp only [labelledVolG, integral_scissors A D hD, map_add]

/-- The bounded volume of the empty labelled VF object is zero. -/
theorem labelledVolB_empty (Λ : ResidueLabels e) :
    labelledVolB (LabelledVFObject.empty Λ.toGammaGroundDefSet) = 0 := by
  rw [labelledVolB, integral_empty, map_zero, map_zero]

/-- The geometric volume of the empty labelled VF object is zero. -/
theorem labelledVolG_empty (Λ : ResidueLabels e) :
    labelledVolG (LabelledVFObject.empty Λ.toGammaGroundDefSet) = 0 := by
  rw [labelledVolG, integral_empty, map_zero, map_zero]

/-- An absolute VF factor acts on bounded volume by its absolute bounded volume. -/
theorem labelledVolB_scale (V : VFStarObject S_base) (A : LabelledVFObject Λ.toGammaGroundDefSet) :
    labelledVolB (A.scale V) = vol_b (vfClass V) • labelledVolB A := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (I := absoluteIdeal) (eq_2_3 (vfClass V))
  have hV : eq_2_3.symm (Ideal.Quotient.mk absoluteIdeal y) = vfClass V := by
    rw [hy, RingEquiv.symm_apply_apply]
  rw [labelledVolB, integral_scale, ← hy]
  change RelRES.realize Λ (evalBMod Λ (y • integral A)) = _
  rw [evalBMod_smul]
  change RelRES.realize Λ
    (RelRES.ofAbsolute Λ (evalBounded (toModP S_base y)) * evalBMod Λ (integral A)) = _
  rw [RelRES.realize_ofAbsolute_mul, bounded_absIntegral, hV, labelledVolB]

/-- An absolute VF factor acts on geometric volume by its absolute geometric volume. -/
theorem labelledVolG_scale (V : VFStarObject S_base) (A : LabelledVFObject Λ.toGammaGroundDefSet) :
    labelledVolG (A.scale V) = vol_g (vfClass V) • labelledVolG A := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (I := absoluteIdeal) (eq_2_3 (vfClass V))
  have hV : eq_2_3.symm (Ideal.Quotient.mk absoluteIdeal y) = vfClass V := by
    rw [hy, RingEquiv.symm_apply_apply]
  rw [labelledVolG, integral_scale, ← hy]
  change RelRES.realizeLocalized Λ (evalGMod Λ (y • integral A)) = _
  rw [evalGMod_smul]
  change RelRES.realizeLocalized Λ
    (ofAbsoluteLoc Λ (evalGeometric (toModP S_base y)) * evalGMod Λ (integral A)) = _
  rw [realizeLocalized_ofAbsoluteLoc_mul, geometric_absIntegral, hV, labelledVolG]

end Volumes


section BoundedVolume

open DiamondIntegral.Section4.Section3RVCodeBridge
open DiamondIntegral.Section5.EquivariantVariety DiamondIntegral.Section8.Hm

variable {n : ℕ}

private theorem row_chart_bounded (X : LabelledRVObject Λ.toGammaGroundDefSet n)
    (hX : X.doublyBounded) (r : Λ) :
    RVMeasuredBounds.DomainBounded (Section3RVChartBridge.chart (row r X)) := by
  obtain ⟨β, hβ⟩ := hX.1
  refine ⟨β, ?_⟩
  intro t ht i _
  change t ∈ rawDomain (row r X).domain at ht
  obtain ⟨u, hu, rfl⟩ := ht
  obtain ⟨x, rfl, _⟩ := hu
  change (β⁻¹).val ≤ (codeValue (x.val i).val).val ∧ (codeValue (x.val i).val).val ≤ β.val
  rw [DiamondIntegral.Section2.nonzero_rv_codeValue_val
    (x.val i) (hX.1.nonzero x.val x.property i)]
  exact hβ x.val x.property i

private theorem row_euler_agree (X : LabelledRVObject Λ.toGammaGroundDefSet n)
    (hX : X.doublyBounded) (r : Λ) :
    absoluteEulerAtRow r .geometric (ordinaryClass (row r X)) =
      absoluteEulerAtRow r .bounded (ordinaryClass (row r X)) := by
  let B := Br r.val
  have hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B :=
    ambient.G.nontrivial_definable_gamma.mono Set.subset_union_left (Set.Subset.refl _)
  let a : RVBoundedCharts.BoundedChart B n :=
    ⟨Section3RVChartBridge.chart (row r X), row_chart_bounded X hX r⟩
  have h := RingHom.congr_fun (RVBoundedDecomposition.boundedEvaluation_geometric_eq_bounded
    ambient.hc ambient.G.model00 GammaQE.gamma_piecewise_rational_affine
    ambient.G.uncountable.le ambient.G.saturated B (small_Br r.val).1 (small_Br r.val).2 hΓ
    (Section3T001Integration.ordinary (hc := ambient.hc) ambient.G.uncountable.le
      ambient.G.saturated ambient.G.model00 (small_Br r.val).1 (small_Br r.val).2 hΓ))
    (RVBoundedRing.objectClass a)
  simp only [RVT001OrdinaryDescent.boundedEvaluation, RingHom.comp_apply,
    RVOrdinaryMaps.boundedForget_class] at h
  simpa only [absoluteEulerAtRow, absoluteEuler, nativeGroundRVEvaluation_class,
    nativeRVEvaluation, RingHom.comp_apply] using congrArg (RESDimensionFreeReduction.fromGradedReduced B) h

private theorem affine_pow_mul_geometricDegreeValue {R : Type*} [CommRing R] (L x : R) (n : ℕ) :
    algebraMap R (Localization.Away L) L ^ n * geometricDegreeValue L x n =
      algebraMap R (Localization.Away L) x := by
  rw [mul_comm, ← map_pow]
  exact IsLocalization.mk'_spec (M := Submonoid.powers L) (Localization.Away L) x ⟨L ^ n, n, rfl⟩

private theorem affine_pow_mul_evalG (X : LabelledRVObject Λ.toGammaGroundDefSet n)
    (hX : IsTotallyFinite X) (hB : X.doublyBounded) :
    algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.affine Λ) ^ n * evalG X hX =
      algebraMap (RelRES Λ) (RelRES.Localized Λ) (evalB X hX) := by
  apply sub_eq_zero.mp
  apply RelRES.localizedGerm_detects_zero
  intro r
  have hg (z : RelRES Λ) :
      RelRES.localizedGerm r (algebraMap (RelRES Λ) (RelRES.Localized Λ) z) =
        algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r) (RelRES.germ r z) := by
    simp [RelRES.localizedGerm, IsLocalization.Away.map]
  rw [map_sub, map_mul, map_pow, hg, localizedGerm_evalG, hg, germ_evalB,
    ← ThetaLoc_affine, ← map_pow, ← map_mul]
  rw [absoluteGeometricAtRow, nativeGroundGeometricRetraction_class,
    affine_pow_mul_geometricDegreeValue]
  change ThetaLoc r (algebraMap _ _ (absoluteEulerAtRow r .geometric (ordinaryClass (row r X)))) - _ = 0
  rw [row_euler_agree X hB r, ThetaLoc_algebraMap, sub_self]

/-- A doubly bounded representative relates the two volumes by the inverse Lefschetz power. -/
theorem labelledVolG_of_doublyBounded (A : LabelledVFObject Λ.toGammaGroundDefSet)
    (X : LabelledRVObject Λ.toGammaGroundDefSet n) (hX : IsTotallyFinite X)
    (hB : X.doublyBounded) (hIntegral : integral A = labelledClass X) :
    labelledVolG A = (↑(Lunit⁻¹ ^ n) : Rloc) • RS.ofK0 (labelSpace e) (labelledVolB A) := by
  rw [labelledVolG, labelledVolB, hIntegral, evalGMod_labelledClass_of_totallyFinite X hX,
    evalBMod_labelledClass_of_totallyFinite X hX]
  have h := congrArg (RelRES.realizeLocalized Λ) (affine_pow_mul_evalG X hX hB)
  rw [realizeLocalized_affine_pow_mul, RelRES.realizeLocalized_algebraMap] at h
  rw [← h, smul_smul, ← Units.val_pow_eq_pow_val, inv_pow, Units.inv_mul, one_smul]

/-- For a proper invariant total graph the inverse Lefschetz power uses the VF arity. -/
theorem labelledVolG_of_properInvariant (A : LabelledVFObject Λ.toGammaGroundDefSet)
    (hA : DiamondIntegral.Section6.ProperInvariant (ambient.G.real : Set 𝕌) A.totalGraph.carrier) :
    labelledVolG A =
      (↑(Lunit⁻¹ ^ A.A.vfArity) : Rloc) • RS.ofK0 (labelSpace e) (labelledVolB A) := by
  obtain ⟨X, hX, hB, _, _, hIntegral⟩ := integral_eq_doublyBounded A hA
  exact labelledVolG_of_doublyBounded A X hX hB hIntegral

end BoundedVolume


section LabelCuts

open DiamondIntegral.Section4.Section3RVCodeBridge

private theorem row_cut_support (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (D : Labels e) (r : Λ) (x : Fin X.arity → RV0U) :
    x ∈ (row r (cutObj D X)).domain.carrier ↔
      x ∈ (row r X).domain.carrier ∧ r.val ∈ D.carrier := by
  change (∃ u : (cutObj D X).domain, u.val = x ∧ (cutObj D X).label u = r) ↔
    (∃ u : X.domain, u.val = x ∧ X.label u = r) ∧ r.val ∈ D.carrier
  constructor
  · rintro ⟨u, rfl, hr⟩
    obtain ⟨hx, hD⟩ := (mem_cutObj_domain D X u.val).mp u.property
    refine ⟨⟨⟨u.val, hx⟩, rfl, hr⟩, ?_⟩
    exact hr ▸ hD
  · rintro ⟨⟨u, rfl, hr⟩, hD⟩
    exact ⟨⟨u.val, (mem_cutObj_domain D X u.val).mpr ⟨u.property, hr.symm ▸ hD⟩⟩, rfl, hr⟩

private theorem row_class_cut (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (D : Labels e) (r : Λ) :
    ordinaryClass (row r (cutObj D X)) =
      if r.val ∈ D.carrier then ordinaryClass (row r X) else 0 := by
  by_cases h : r.val ∈ D.carrier
  · rw [ite_eq_left h]
    apply ordinary_iso
    apply GammaGroundBijection.ofCarrierEq
    exact Set.ext fun x => (row_cut_support X D r x).trans (and_iff_left h)
  · rw [ite_eq_right h]
    let V := GammaGroundRVObject.empty ambient.hc (Br r.val) k
    have F : GammaGroundBijection (row r (cutObj D X)).domain V.domain :=
      Section3RVBasicClasses.emptyBijection _ _
        (fun x => h ((row_cut_support X D r x.val).mp x.property).2) (fun x => x.property)
    exact (ordinary_iso F).trans (ordinary_empty k)

private theorem germ_cut_unit (D : Labels e) (r : Λ) :
    RelRES.germ r (RelRES.cut Λ D 1) = if r.val ∈ D.carrier then 1 else 0 := by
  by_cases h : r.val ∈ D.carrier
  · rw [ite_eq_left h, RelRES.germ_cut r D h, map_one]
  · rw [ite_eq_right h]
    have h' := congrArg (RelRES.germ r) (RelRES.cut_split_compl (Λ := Λ) D 1)
    change RelRES.germ r (1 : RelRES Λ) =
      RelRES.germ r (RelRES.cut Λ D 1 + RelRES.cut Λ D.compl 1) at h'
    rw [map_add, RelRES.germ_cut r D.compl h] at h'
    exact add_right_cancel (show RelRES.germ r (RelRES.cut Λ D 1) + RelRES.germ r 1 =
      0 + RelRES.germ r 1 by rw [← h', zero_add])

private theorem evalB_cutObj (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (D : Labels e) (hX : IsTotallyFinite X) :
    evalB (cutObj D X) (hX.restrict _ _) = RelRES.cut Λ D (evalB X hX) := by
  apply sub_eq_zero.mp
  apply RelRES.germ_detects_zero
  intro r
  rw [map_sub, sub_eq_zero, germ_evalB, row_class_cut, RelRES.cut_mul, map_mul, germ_cut_unit, germ_evalB]
  split <;> simp

private theorem evalG_cutObj (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (D : Labels e) (hX : IsTotallyFinite X) :
    evalG (cutObj D X) (hX.restrict _ _) = RelRES.localizedCut Λ D (evalG X hX) := by
  apply sub_eq_zero.mp
  apply RelRES.localizedGerm_detects_zero
  intro r
  rw [map_sub, sub_eq_zero, localizedGerm_evalG, row_class_cut]
  change ThetaLoc r (absoluteGeometricAtRow r _) =
    RelRES.localizedGerm r (algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.cut Λ D 1) *
      evalG X hX)
  rw [map_mul, localizedGerm_evalG]
  have hr : RelRES.localizedGerm r
      (algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.cut Λ D 1)) =
        algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r) (if r.val ∈ D.carrier then 1 else 0) := by
    rw [← germ_cut_unit]
    simp [RelRES.localizedGerm, IsLocalization.Away.map]
  rw [hr]
  split <;> simp

private def augmentCutIso (X : LabelledRVObject Λ.toGammaGroundDefSet k) (D : Labels e) :
    LabelledRVIso (augment (cutObj D X)) (cutObj D (augment X)) where
  bij := GammaGroundBijection.id _
  map_label _ := rfl

/-- Bounded evaluation commutes with restricting the labels. -/
theorem evalBMod_cut (D : Labels e) (x : KLabelledRVModP Λ.toGammaGroundDefSet) :
    evalBMod Λ (cut Λ.toGammaGroundDefSet D x) = RelRES.cut Λ D (evalBMod Λ x) := by
  have H : (evalBMod Λ).comp (cut Λ.toGammaGroundDefSet D).toAddMonoidHom =
      (RelRES.cut Λ D).comp (evalBMod Λ) := by
    apply kLabelledRVModP_addHom_ext
    intro n X
    change evalBMod Λ (cut Λ.toGammaGroundDefSet D (labelledClass X)) =
      RelRES.cut Λ D (evalBMod Λ (labelledClass X))
    rw [cut_class, evalBMod_labelledClass, evalBMod_labelledClass,
      evalB_iso (augment_isTotallyFinite (cutObj D X)) ((augment_isTotallyFinite X).restrict _ _)
        (augmentCutIso X D)]
    exact evalB_cutObj (augment X) D (augment_isTotallyFinite X)
  exact DFunLike.congr_fun H x

/-- Geometric evaluation commutes with restricting the labels. -/
theorem evalGMod_cut (D : Labels e) (x : KLabelledRVModP Λ.toGammaGroundDefSet) :
    evalGMod Λ (cut Λ.toGammaGroundDefSet D x) = RelRES.localizedCut Λ D (evalGMod Λ x) := by
  have H : (evalGMod Λ).comp (cut Λ.toGammaGroundDefSet D).toAddMonoidHom =
      (RelRES.localizedCut Λ D).comp (evalGMod Λ) := by
    apply kLabelledRVModP_addHom_ext
    intro n X
    change evalGMod Λ (cut Λ.toGammaGroundDefSet D (labelledClass X)) =
      RelRES.localizedCut Λ D (evalGMod Λ (labelledClass X))
    rw [cut_class, evalGMod_labelledClass, evalGMod_labelledClass,
      evalG_iso (augment_isTotallyFinite (cutObj D X)) ((augment_isTotallyFinite X).restrict _ _)
        (augmentCutIso X D)]
    change _ * evalG (cutObj D (augment X)) ((augment_isTotallyFinite X).restrict _ _) = _
    rw [evalG_cutObj (augment X) D (augment_isTotallyFinite X)]
    exact mul_left_comm
      (algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.affine Λ) ^ e)
      (algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.cut Λ D 1))
      (evalG (augment X) (augment_isTotallyFinite X))
  exact DFunLike.congr_fun H x

/-- The bounded evaluation of the integral restricts to the selected labels. -/
theorem evalBMod_integral_cutObject (A : LabelledVFObject Λ.toGammaGroundDefSet) (D : Labels e) :
    evalBMod Λ (integral (A.cutObject D)) = RelRES.cut Λ D (evalBMod Λ (integral A)) := by
  rw [integral_cutObject, evalBMod_cut]

/-- The geometric evaluation of the integral restricts to the selected labels. -/
theorem evalGMod_integral_cutObject (A : LabelledVFObject Λ.toGammaGroundDefSet) (D : Labels e) :
    evalGMod Λ (integral (A.cutObject D)) = RelRES.localizedCut Λ D (evalGMod Λ (integral A)) := by
  rw [integral_cutObject, evalGMod_cut]

end LabelCuts

section LabelProducts

open Algebra.GrothendieckAddGroup
open DiamondIntegral.Section4.Section3RVCodeBridge

open private monoRealRV from MotivicDualitySection2.LabelledSpreading
open private product_label_pack from MotivicDualitySection2.LabelledIntegralOps

/-- Pack two residue label spaces into a single residue label space. -/
def residueLabelProduct {e e' : ℕ} (Λ : ResidueLabels e) (Λ' : ResidueLabels e') :
    ResidueLabels (e + e') where
  toGammaGroundDefSet := labelProduct Λ.toGammaGroundDefSet Λ'.toGammaGroundDefSet
  value_one r hr i := by
    obtain ⟨u, hu, v, hv, rfl⟩ := (mem_gammaGroundRVProductDomain _ _ r).mp hr
    exact Fin.addCases
      (fun j => by simpa only [rvAppend, Fin.append_left] using Λ.value_one u hu j)
      (fun j => by simpa only [rvAppend, Fin.append_right] using Λ'.value_one v hv j) i

/-- Pack a point of each residue label space as a point of their product. -/
def packResidueLabels {e e' : ℕ} {Λ : ResidueLabels e} {Λ' : ResidueLabels e'}
    (r : Λ) (s : Λ') : residueLabelProduct Λ Λ' :=
  gammaGroundRVPackPair Λ.toGammaGroundDefSet Λ'.toGammaGroundDefSet r s

variable {e e' k l : ℕ} {Λ : ResidueLabels e} {Λ' : ResidueLabels e'}

private theorem row_left_base (r : Λ) (s : Λ') :
    (Br r.val).real ⊆ (Br (packResidueLabels r s).val).real := by
  unfold Br
  apply Set.union_subset_union_right
  rintro x ⟨i, rfl⟩
  refine ⟨Fin.castAdd e' i, ?_⟩
  change rvValues (Fin.append r.val s.val) (Fin.castAdd e' i) = rvValues r.val i
  simp only [rvValues, Fin.append_left]

private theorem row_right_base (r : Λ) (s : Λ') :
    (Br s.val).real ⊆ (Br (packResidueLabels r s).val).real := by
  unfold Br
  apply Set.union_subset_union_right
  rintro x ⟨i, rfl⟩
  refine ⟨Fin.natAdd e i, ?_⟩
  change rvValues (Fin.append r.val s.val) (Fin.natAdd e i) = rvValues s.val i
  simp only [rvValues, Fin.append_right]

private def productRowLeft (X : LabelledRVObject Λ.toGammaGroundDefSet k) (r : Λ) (s : Λ') :
    RVObjectOver (Br (packResidueLabels r s).val) k :=
  monoRealRV (B := Br r.val) (row r X) (row_left_base r s)

private def productRowRight (Y : LabelledRVObject Λ'.toGammaGroundDefSet l) (r : Λ) (s : Λ') :
    RVObjectOver (Br (packResidueLabels r s).val) l :=
  monoRealRV (B := Br s.val) (row s Y) (row_right_base r s)

private def row_product (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (Y : LabelledRVObject Λ'.toGammaGroundDefSet l) (r : Λ) (s : Λ') :
    GammaGroundBijection (row (packResidueLabels r s) (X.product Y)).domain
      ((productRowLeft X r s).product (productRowRight Y r s)).domain := by
  apply GammaGroundBijection.ofCarrierEq
  apply Set.ext
  intro t
  change (∃ u : (X.product Y).domain, u.val = t ∧ (X.product Y).label u = packResidueLabels r s) ↔
    t ∈ (gammaGroundRVProductDomain (productRowLeft X r s).domain (productRowRight Y r s).domain).carrier
  rw [mem_gammaGroundRVProductDomain]
  let pD := gammaGroundRVPackBijection X.domain Y.domain
  let pL := gammaGroundRVPackBijection Λ.toGammaGroundDefSet Λ'.toGammaGroundDefSet
  constructor
  · rintro ⟨u, rfl, hu⟩
    obtain ⟨v, rfl⟩ := pD.bijective.surjective u
    rw [product_label_pack] at hu
    have hv := pL.bijective.injective hu
    refine ⟨v.val.1, ⟨⟨v.val.1, v.property.1⟩, rfl, ?_⟩,
      v.val.2, ⟨⟨v.val.2, v.property.2⟩, rfl, ?_⟩, rfl⟩
    · exact Subtype.ext (congrArg (fun u : Λ.toGammaGroundDefSet.prod Λ'.toGammaGroundDefSet => u.val.1) hv)
    · exact Subtype.ext (congrArg (fun u : Λ.toGammaGroundDefSet.prod Λ'.toGammaGroundDefSet => u.val.2) hv)
  · rintro ⟨_, ⟨x, rfl, hx⟩, _, ⟨y, rfl, hy⟩, hxy⟩
    let u : X.domain.prod Y.domain := ⟨(x.val, y.val), x.property, y.property⟩
    refine ⟨pD.map u, hxy, ?_⟩
    rw [product_label_pack]
    apply congrArg pL.map
    exact Subtype.ext (Prod.ext (congrArg Subtype.val hx) (congrArg Subtype.val hy))

private theorem ordinaryClass_row_product (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (Y : LabelledRVObject Λ'.toGammaGroundDefSet l) (r : Λ) (s : Λ') :
    ordinaryClass (row (packResidueLabels r s) (X.product Y)) =
      ordinaryClass (productRowLeft X r s) * ordinaryClass (productRowRight Y r s) := by
  rw [ordinary_iso (row_product X Y r s)]
  simp only [ordinaryClass, gammaGroundRVSemiringClass_product]
  exact (of_mul_of _ _).symm

private theorem germ_evalBMod_labelledClass (X : LabelledRVObject Λ.toGammaGroundDefSet k) (r : Λ) :
    RelRES.germ r (evalBMod Λ (labelledClass X)) =
      Theta r (absoluteEulerAtRow r .bounded (ordinaryClass (row r X))) := by
  rw [evalBMod_labelledClass, germ_evalB]
  congr 1
  apply nativeGroundRVEvaluation_bijection
  exact GammaGroundBijection.ofCarrierEq rfl

private theorem localizedGerm_evalGMod_labelledClass (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (r : Λ) : RelRES.localizedGerm r (evalGMod Λ (labelledClass X)) =
      ThetaLoc r (absoluteGeometricAtRow r (ordinaryClass (row r X))) := by
  rw [evalGMod_labelledClass, map_mul, map_pow, localizedGerm_evalG]
  have hL : RelRES.localizedGerm r
      (algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.affine Λ)) =
      ThetaLoc r (algebraMap _ _ (RESAffineLocalization.dimensionFreeAffine (Br r.val))) := by
    rw [ThetaLoc_affine]
    simp [RelRES.localizedGerm, IsLocalization.Away.map]
  rw [hL, ← map_pow, ← map_mul]
  congr 1
  have hr : absoluteEulerAtRow r .geometric (ordinaryClass (row r (augment X))) =
      absoluteEulerAtRow r .geometric (ordinaryClass (row r X)) := by
    apply nativeGroundRVEvaluation_bijection
    exact GammaGroundBijection.ofCarrierEq rfl
  simp only [absoluteGeometricAtRow, nativeGroundGeometricRetraction_class,
    geometricDegreeValue_inv]
  let L := RESAffineLocalization.dimensionFreeAffine (Br r.val)
  let a : Localization.Away L := algebraMap _ _ L
  let b : Localization.Away L := IsLocalization.Away.invSelf L
  let u := absoluteEulerAtRow r .geometric (ordinaryClass (row r X))
  change a ^ e * (b ^ (k + e) * algebraMap _ _ (absoluteEulerAtRow r .geometric
    (ordinaryClass (row r (augment X))))) = b ^ k * algebraMap _ _ u
  have hab : a * b = 1 := IsLocalization.Away.mul_invSelf L
  rw [hr, Nat.add_comm k e, pow_add, mul_assoc, ← mul_assoc (a ^ e) (b ^ e), ← mul_pow,
    hab, one_pow, one_mul]

private theorem germ_evalBMod_externalProduct_class (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (Y : LabelledRVObject Λ'.toGammaGroundDefSet l) (r : Λ) (s : Λ') :
    RelRES.germ (packResidueLabels r s)
      (evalBMod (residueLabelProduct Λ Λ')
        (externalProduct _ _ (labelledClass X) (labelledClass Y))) =
      Theta (packResidueLabels r s) (absoluteEulerAtRow (packResidueLabels r s) .bounded
        (ordinaryClass (productRowLeft X r s))) *
      Theta (packResidueLabels r s) (absoluteEulerAtRow (packResidueLabels r s) .bounded
        (ordinaryClass (productRowRight Y r s))) := by
  rw [externalProduct_class, germ_evalBMod_labelledClass, ordinaryClass_row_product,
    map_mul, map_mul]

private theorem localizedGerm_evalGMod_externalProduct_class
    (X : LabelledRVObject Λ.toGammaGroundDefSet k) (Y : LabelledRVObject Λ'.toGammaGroundDefSet l)
    (r : Λ) (s : Λ') :
    RelRES.localizedGerm (packResidueLabels r s)
      (evalGMod (residueLabelProduct Λ Λ')
        (externalProduct _ _ (labelledClass X) (labelledClass Y))) =
      ThetaLoc (packResidueLabels r s) (absoluteGeometricAtRow (packResidueLabels r s)
        (ordinaryClass (productRowLeft X r s))) *
      ThetaLoc (packResidueLabels r s) (absoluteGeometricAtRow (packResidueLabels r s)
        (ordinaryClass (productRowRight Y r s))) := by
  rw [externalProduct_class, localizedGerm_evalGMod_labelledClass, ordinaryClass_row_product,
    map_mul, map_mul]

end LabelProducts

open private dimensionFreeAffine_charts from MotivicDualitySection2.RESSpreading

private theorem transferRES_affine {B C : Base (M := 𝕌)}
    (H : ∀ {d : ℕ} (sn : Fin d → SortTag) (A : Set (Fin d → 𝕌)),
      DefinableOverBase B sn A → DefinableOverBase C sn A) :
    resGroundTransferReduced H (RESAffineLocalization.dimensionFreeAffine B) =
      RESAffineLocalization.dimensionFreeAffine C := by
  have torus : RESOrdinaryRing.objectClass (resGroundTransferObject H (RESFibreObjects.torus B)) =
      RESOrdinaryRing.objectClass (RESFibreObjects.torus C) :=
    RESOrdinaryRing.objectClass_iso (resGroundTransferFibreIso H 1 (GammaGroupNames.one_definable_base B))
  have point : RESOrdinaryRing.objectClass (resGroundTransferObject H (RESFibreObjects.point B)) =
      RESOrdinaryRing.objectClass (RESFibreObjects.point C) :=
    RESOrdinaryRing.objectClass_iso (RVForgetScissors.ofMap _ _ id
      (RVSharpCharts.identity_graph_definable _ _ (H _ _ (RESFibreObjects.point B).domain_definable))
      (Set.bijOn_id _))
  rw [dimensionFreeAffine_charts, dimensionFreeAffine_charts, map_add]
  change RESDimensionFreeReduction.fromOrdinary C (resGroundTransferOrdinary H _) +
    RESDimensionFreeReduction.fromOrdinary C (resGroundTransferOrdinary H _) = _
  rw [resGroundTransferOrdinary_class, resGroundTransferOrdinary_class, torus, point]

section RowGerms

open RVMeasuredCharts Section3RVCodeBridge
open private resAsRV mem_resRow_restrict resRow_cut row_constant resRow_mul resRow_unit chartFamily
  chartFamily_bij definableOverBr from MotivicDualitySection2.RESSpreading
open private rowIso from MotivicDualitySection2.RelativeEvaluation

private abbrev RowRES (r : Λ) := RESDimensionFreeReduction.Ring (Br r.val)

private def rowValue (r : Λ) (X : LabelledRESSet Λ) : RowRES r :=
  RESDimensionFreeReduction.quotient (Br r.val) (nativeUngradedClass ambient.hc (resRow r X))

private theorem rowValue_eq_of_bij (r : Λ) (X Y : LabelledRESSet Λ)
    (F : GammaGroundBijection (resRow r X).obj.domain (resRow r Y).obj.domain) :
    rowValue r X = rowValue r Y :=
  congrArg (RESDimensionFreeReduction.quotient (Br r.val))
    (nativeUngradedClass_bijection ambient.hc _ _ F)

private theorem rowValue_mul (r : Λ) (X Y : LabelledRESSet Λ) :
    rowValue r (X.mul Y) = rowValue r X * rowValue r Y := by
  unfold rowValue
  rw [← map_mul, ← nativeUngradedClass_product]
  exact congrArg (RESDimensionFreeReduction.quotient (Br r.val))
    (nativeUngradedClass_bijection ambient.hc _ _ (resRow_mul r X Y))

private theorem rowValue_scissor (r : Λ) (X : LabelledRESSet Λ)
    (D : Labels X.arity) (hD : D.carrier ⊆ X.domain.carrier) :
    rowValue r (X.restrict D hD) +
      rowValue r (X.restrict (X.domain.sdiff D) (fun _ h => h.1)) = rowValue r X := by
  let U := resRow r X
  let E := U.obj.domain.inter (D.monoReal (T := (Br r.val).real) Set.subset_union_left)
  have hE : E.carrier ⊆ U.obj.domain.carrier := fun _ h => h.1
  have F : GammaGroundBijection (resRow r (X.restrict D hD)).obj.domain
      (U.restrict E hE).obj.domain := by
    apply GammaGroundBijection.ofCarrierEq
    ext x
    rw [mem_resRow_restrict]
    change x ∈ U.obj.domain.carrier ∧ x ∈ D.carrier ↔
      x ∈ U.obj.domain.carrier ∧ x ∈ D.carrier
    rfl
  have G : GammaGroundBijection
      (resRow r (X.restrict (X.domain.sdiff D) (fun _ h => h.1))).obj.domain
      (U.restrict (U.obj.domain.sdiff E) (fun _ h => h.1)).obj.domain := by
    apply GammaGroundBijection.ofCarrierEq
    ext x
    rw [mem_resRow_restrict]
    change x ∈ U.obj.domain.carrier ∧ (x ∈ X.domain.carrier ∧ x ∉ D.carrier) ↔
      x ∈ U.obj.domain.carrier ∧ ¬(x ∈ U.obj.domain.carrier ∧ x ∈ D.carrier)
    constructor
    · exact fun ⟨hu, _, hd⟩ => ⟨hu, fun h => hd h.2⟩
    · exact fun ⟨hu, hd⟩ => ⟨hu, (by obtain ⟨u, rfl, _⟩ := hu; exact u.property),
        fun h => hd ⟨hu, h⟩⟩
  unfold rowValue
  rw [nativeUngradedClass_bijection ambient.hc _ _ F, nativeUngradedClass_bijection ambient.hc _ _ G,
    ← map_add, nativeUngradedClass_cut]

private theorem rowValue_constFibre (r : Λ) (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) :
    rowValue r (LabelledRESSet.constant Λ (valueFibre γ hγ) (valueFibre_finite γ hγ)) =
      RESDimensionFreeReduction.fromGradedReduced (Br r.val) (RESOrdinaryReduction.torusClass (Br r.val)) := by
  let B := Br r.val
  let hb := resGroundTransferGamma (definableOverBr r) γ hγ
  let a := RESFibreObjects.fibre B γ 1 hb (GammaGroupNames.one_definable_base B)
  have F : GammaGroundBijection
      (resRow r (LabelledRESSet.constant Λ (valueFibre γ hγ) (valueFibre_finite γ hγ))).obj.domain
      (Section3RVChartBridge.nativeRES ambient.hc a).obj.domain :=
    (GammaGroundBijection.ofCarrierEq rfl).comp (row_constant r _ _)
  unfold rowValue
  rw [nativeUngradedClass_bijection ambient.hc _ _ F, nativeUngradedClass_nativeRES]
  change RESDimensionFreeReduction.fromOrdinary B (RESOrdinaryRing.objectClass a) = _
  rw [← RESDimensionFreeReduction.fromGradedReduced_raw, RESOrdinaryReduction.fibre_class]

private def rowAdd (r : Λ) : RelRES Λ →+ RowRES r :=
  RelRES.liftAdd {
    value := rowValue r
    iso := fun {X Y} F => by
      let m := max X.arity Y.arity
      let U := resAsRV X (m - X.arity) m (Nat.add_sub_of_le (le_max_left _ _))
      let V := resAsRV Y (m - Y.arity) m (Nat.add_sub_of_le (le_max_right _ _))
      exact rowValue_eq_of_bij r X Y (rowIso r (X := U) (Y := V) ⟨F.bij, F.map_label⟩)
    empty := fun X hX => by
      unfold rowValue
      rw [nativeUngradedClass_bijection ambient.hc _
        (GammaGroundRESObject.empty ambient.hc (Br r.val) X.arity)
        (Section3RVBasicClasses.emptyBijection _ _ (fun x => by
          obtain ⟨u, _, _⟩ := x.property
          exact Set.eq_empty_iff_forall_notMem.mp hX _ u.property) (fun x => x.property)),
        nativeUngradedClass_empty, map_zero]
    scissor := rowValue_scissor r
    fibre := fun X γ hγ => by rw [rowValue_mul, rowValue_mul, rowValue_constFibre, rowValue_constFibre] }

private theorem rowAdd_class (r : Λ) (X : LabelledRESSet Λ) :
    rowAdd r (RelRES.classOf X) = rowValue r X := RelRES.liftAdd_classOf _ _

private def rowRing (r : Λ) : RelRES Λ →+* RowRES r where
  __ := rowAdd r
  map_one' := by
    change rowAdd r 1 = 1
    rw [← RelRES.class_one Λ, rowAdd_class, rowValue,
      nativeUngradedClass_bijection ambient.hc _ _ (resRow_unit r), nativeUngradedClass_nativeRES]
    change RESDimensionFreeReduction.fromOrdinary _ (RESOrdinaryRing.objectClass (RESChartRing.unit _)) = 1
    rw [RESOrdinaryRing.objectClass_unit, map_one]
  map_mul' := by
    intro x y
    obtain ⟨X, X', rfl⟩ := RelRES.exists_classOf_sub x
    obtain ⟨Y, Y', rfl⟩ := RelRES.exists_classOf_sub y
    change rowAdd r ((RelRES.classOf X - RelRES.classOf X') *
      (RelRES.classOf Y - RelRES.classOf Y')) =
        rowAdd r (RelRES.classOf X - RelRES.classOf X') *
          rowAdd r (RelRES.classOf Y - RelRES.classOf Y')
    simp only [sub_mul, mul_sub, map_sub, ← RelRES.class_mul, rowAdd_class, rowValue_mul]

private def rowGerm (r : Λ) : RelRES.Germ r →+* RowRES r :=
  Ideal.Quotient.lift _ (rowRing r) (by
    intro x hx
    obtain ⟨D, hD, hx⟩ := (RelRES.germ_zero_iff r x).mp (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    have h : (rowAdd r).comp (RelRES.cut Λ D) = rowAdd r := by
      apply RelRES.addHom_ext
      intro X
      rw [AddMonoidHom.comp_apply, RelRES.cut_class, rowAdd_class, rowAdd_class]
      exact rowValue_eq_of_bij r _ _ (resRow_cut r D hD X)
    change rowAdd r x = 0
    rw [← DFunLike.congr_fun h x, AddMonoidHom.comp_apply, hx, map_zero])

private theorem rowGerm_class (r : Λ) (X : LabelledRESSet Λ) :
    rowGerm r (RelRES.germ r (RelRES.classOf X)) = rowValue r X := by
  change rowRing r (RelRES.classOf X) = _
  exact rowAdd_class r X

private theorem rowGerm_Theta (r : Λ) (x : RowRES r) : rowGerm r (Theta r x) = x := by
  let q := RESDimensionFreeReduction.fromOrdinary (Br r.val)
  have h : ((rowGerm r).comp (Theta r)).comp q = q := by
    apply RESOrdinaryRing.hom_ext
    intro k a
    change rowGerm r (Theta r (q (RESOrdinaryRing.objectClass a))) = _
    rw [Theta_class r a (chartFamily r a) (chartFamily_bij r a), rowGerm_class, rowValue,
      nativeUngradedClass_bijection ambient.hc _ _ (chartFamily_bij r a), nativeUngradedClass_nativeRES]
    rfl
  obtain ⟨y, rfl⟩ := (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective :
    Function.Surjective q) x
  exact DFunLike.congr_fun h y

private theorem rowGerm_affine (r : Λ) :
    rowGerm r (RelRES.germ r (RelRES.affine Λ)) =
      RESAffineLocalization.dimensionFreeAffine (Br r.val) := by
  rw [← Theta_affine, rowGerm_Theta]

private def rowLocalizedGerm (r : Λ) : RelRES.LocalizedGerm r →+* RESAffineLocalization.Target (Br r.val) :=
  IsLocalization.Away.lift (RelRES.germ r (RelRES.affine Λ))
    (g := (algebraMap (RowRES r) (RESAffineLocalization.Target (Br r.val))).comp (rowGerm r))
    (by
      rw [RingHom.comp_apply, rowGerm_affine]
      exact IsLocalization.Away.algebraMap_isUnit (RESAffineLocalization.dimensionFreeAffine (Br r.val)))

private theorem rowLocalizedGerm_algebraMap (r : Λ) (x : RelRES.Germ r) :
    rowLocalizedGerm r (algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r) x) =
      algebraMap (RowRES r) (RESAffineLocalization.Target (Br r.val)) (rowGerm r x) :=
  IsLocalization.Away.lift_eq (RelRES.germ r (RelRES.affine Λ)) _ x

private theorem rowLocalizedGerm_ThetaLoc (r : Λ) (x : RESAffineLocalization.Target (Br r.val)) :
    rowLocalizedGerm r (ThetaLoc r x) = x := by
  have h : (rowLocalizedGerm r).comp (ThetaLoc r) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (RESAffineLocalization.dimensionFreeAffine (Br r.val)))
    ext x
    change rowLocalizedGerm r (ThetaLoc r (algebraMap (RowRES r) _ x)) = algebraMap (RowRES r) _ x
    rw [ThetaLoc_algebraMap, rowLocalizedGerm_algebraMap, rowGerm_Theta]
  exact DFunLike.congr_fun h x

end RowGerms


section RowTransfer

open private nontrivial_Br map_geometricDegreeValue from MotivicDualitySection2.RelativeEvaluation

variable {e' n : ℕ} {Λ' : ResidueLabels e'}

private def transferRESLoc {B C : Base (M := 𝕌)}
    (H : ∀ {d : ℕ} (sn : Fin d → SortTag) (A : Set (Fin d → 𝕌)),
      DefinableOverBase B sn A → DefinableOverBase C sn A) :
    RESAffineLocalization.Target B →+* RESAffineLocalization.Target C :=
  IsLocalization.Away.lift (RESAffineLocalization.dimensionFreeAffine B)
    (g := (algebraMap _ (RESAffineLocalization.Target C)).comp (resGroundTransferReduced H))
    (by
      change IsUnit (algebraMap _ (RESAffineLocalization.Target C)
        (resGroundTransferReduced H (RESAffineLocalization.dimensionFreeAffine B)))
      rw [transferRES_affine H]
      exact IsLocalization.Away.algebraMap_isUnit (RESAffineLocalization.dimensionFreeAffine C))

private theorem transferRESLoc_algebraMap {B C : Base (M := 𝕌)}
    (H : ∀ {d : ℕ} (sn : Fin d → SortTag) (A : Set (Fin d → 𝕌)),
      DefinableOverBase B sn A → DefinableOverBase C sn A)
    (x : RESDimensionFreeReduction.Ring B) :
    transferRESLoc H (algebraMap _ (RESAffineLocalization.Target B) x) =
      algebraMap _ (RESAffineLocalization.Target C) (resGroundTransferReduced H x) :=
  IsLocalization.Away.lift_eq (RESAffineLocalization.dimensionFreeAffine B) _ x

private theorem transferEulerAtRow (r : Λ) (s : Λ')
    (H : ∀ {d : ℕ} (sn : Fin d → SortTag) (A : Set (Fin d → 𝕌)),
      DefinableOverBase (Br r.val) sn A → DefinableOverBase (Br s.val) sn A)
    (kind : EulerKind) (U : RVObjectOver (Br r.val) n) (V : RVObjectOver (Br s.val) n)
    (F : GammaGroundBijection (sortedTransferRVObject H U).domain V.domain) :
    resGroundTransferReduced H (absoluteEulerAtRow r kind (ordinaryClass U)) =
      absoluteEulerAtRow s kind (ordinaryClass V) := by
  simp only [absoluteEulerAtRow, absoluteEuler]
  refine (nativeGroundRVEvaluation_parameter_naturality H ambient.G.model00
    GammaQE.gamma_piecewise_rational_affine ambient.G.uncountable.le ambient.G.saturated
    (small_Br r.val).1 (small_Br r.val).2 (nontrivial_Br r)
    (small_Br s.val).1 (small_Br s.val).2 (nontrivial_Br s) kind U).trans ?_
  apply nativeGroundRVEvaluation_bijection
  exact F

private theorem transferGeometricAtRow (r : Λ) (s : Λ')
    (H : ∀ {d : ℕ} (sn : Fin d → SortTag) (A : Set (Fin d → 𝕌)),
      DefinableOverBase (Br r.val) sn A → DefinableOverBase (Br s.val) sn A)
    (U : RVObjectOver (Br r.val) n) (V : RVObjectOver (Br s.val) n)
    (F : GammaGroundBijection (sortedTransferRVObject H U).domain V.domain) :
    transferRESLoc H (absoluteGeometricAtRow r (ordinaryClass U)) =
      absoluteGeometricAtRow s (ordinaryClass V) := by
  simp only [absoluteGeometricAtRow, nativeGroundGeometricRetraction_class]
  rw [map_geometricDegreeValue (transferRESLoc H) (resGroundTransferReduced H)
    (transferRES_affine H) (transferRESLoc_algebraMap H)]
  exact congrArg (fun x => geometricDegreeValue (RESAffineLocalization.dimensionFreeAffine (Br s.val)) x n)
    (transferEulerAtRow r s H .geometric U V F)

end RowTransfer

section RelativeProducts

open DiamondIntegral.Section4.Section3RVCodeBridge
open private FiniteValues.product from MotivicDualitySection2.RelativeRES
open private resAsRV from MotivicDualitySection2.RESSpreading

variable {e' : ℕ} {Λ' : ResidueLabels e'}

/-- Take the Cartesian product of two residue families with the packed pair of labels. -/
def LabelledRESSet.externalProduct
    (X : LabelledRESSet Λ) (Y : LabelledRESSet Λ') :
    LabelledRESSet (residueLabelProduct Λ Λ') where
  arity := X.arity + Y.arity
  domain := gammaGroundRVProductDomain X.domain Y.domain
  label := ((resAsRV X 0 X.arity rfl).product (resAsRV Y 0 Y.arity rfl)).label
  finite_values := FiniteValues.product X.finite_values Y.finite_values

private def transferRESObject {B C : Base (M := 𝕌)} {n : ℕ}
    (H : ∀ {d : ℕ} (sn : Fin d → SortTag) (A : Set (Fin d → 𝕌)),
      DefinableOverBase B sn A → DefinableOverBase C sn A)
    (U : GammaGroundRESObject ambient.hc B n) : GammaGroundRESObject ambient.hc C n :=
  ⟨sortedTransferRVObject H U.obj, U.property⟩

private theorem transferRESObject_class {B C : Base (M := 𝕌)} {n : ℕ}
    (H : ∀ {d : ℕ} (sn : Fin d → SortTag) (A : Set (Fin d → 𝕌)),
      DefinableOverBase B sn A → DefinableOverBase C sn A)
    (U : GammaGroundRESObject ambient.hc B n) :
    resGroundTransferReduced H (RESDimensionFreeReduction.quotient B (nativeUngradedClass ambient.hc U)) =
      RESDimensionFreeReduction.quotient C (nativeUngradedClass ambient.hc (transferRESObject H U)) := by
  change RESDimensionFreeReduction.fromOrdinary C (resGroundTransferOrdinary H
    (RESOrdinaryRing.objectClass (Section3RVChartBridge.chartRES U))) = _
  rw [resGroundTransferOrdinary_class]
  apply congrArg (RESDimensionFreeReduction.fromOrdinary C)
  apply RESOrdinaryRing.objectClass_iso
  exact RVForgetScissors.ofMap _ _ id
    (RVSharpCharts.identity_graph_definable C _
      (H _ _ (Section3RVChartBridge.chartRES U).domain_definable))
    (Set.bijOn_id _)

private theorem leftRESDefinable (r : Λ) (s : Λ') {d : ℕ}
    (sn : Fin d → SortTag) (A : Set (Fin d → 𝕌)) (hA : DefinableOverBase (Br r.val) sn A) :
    DefinableOverBase (Br (packResidueLabels r s).val) sn A :=
  hA.mono (row_left_base r s) (fun _ h => h)

private theorem rightRESDefinable (r : Λ) (s : Λ') {d : ℕ}
    (sn : Fin d → SortTag) (A : Set (Fin d → 𝕌)) (hA : DefinableOverBase (Br s.val) sn A) :
    DefinableOverBase (Br (packResidueLabels r s).val) sn A :=
  hA.mono (row_right_base r s) (fun _ h => h)

private theorem rowClass_externalProduct (X : LabelledRESSet Λ) (Y : LabelledRESSet Λ')
    (r : Λ) (s : Λ') :
    nativeUngradedClass ambient.hc (resRow (packResidueLabels r s) (X.externalProduct Y)) =
      nativeUngradedClass ambient.hc (transferRESObject (leftRESDefinable r s) (resRow r X)) *
        nativeUngradedClass ambient.hc (transferRESObject (rightRESDefinable r s) (resRow s Y)) := by
  let U := transferRESObject (leftRESDefinable r s) (resRow r X)
  let V := transferRESObject (rightRESDefinable r s) (resRow s Y)
  change _ = nativeUngradedClass ambient.hc U * nativeUngradedClass ambient.hc V
  rw [← nativeUngradedClass_product]
  exact nativeUngradedClass_bijection ambient.hc _ _
    ((GammaGroundBijection.ofCarrierEq rfl).comp
      ((row_product (resAsRV X 0 X.arity rfl) (resAsRV Y 0 Y.arity rfl) r s).comp
        (GammaGroundBijection.ofCarrierEq rfl)))

private theorem packResidueLabels_surjective (t : residueLabelProduct Λ Λ') :
    ∃ (r : Λ) (s : Λ'), packResidueLabels r s = t := by
  obtain ⟨u, hu⟩ := (gammaGroundRVPackBijection Λ.toGammaGroundDefSet
    Λ'.toGammaGroundDefSet).bijective.surjective t
  exact ⟨⟨u.val.1, u.property.1⟩, ⟨u.val.2, u.property.2⟩, hu⟩

private def familyDifference (x : RelRES Λ) :
    {p : LabelledRESSet Λ × LabelledRESSet Λ // x = RelRES.classOf p.1 - RelRES.classOf p.2} :=
  Classical.indefiniteDescription _ (by
    obtain ⟨X, Y, h⟩ := RelRES.exists_classOf_sub x
    exact ⟨(X, Y), h⟩)

/-- Take the external product of relative residue classes over the packed label space. -/
def RelRES.externalProduct (x : RelRES Λ) (y : RelRES Λ') :
    RelRES (residueLabelProduct Λ Λ') :=
  let X := (familyDifference x).val
  let Y := (familyDifference y).val
  (classOf (X.1.externalProduct Y.1) - classOf (X.2.externalProduct Y.1)) -
    (classOf (X.1.externalProduct Y.2) - classOf (X.2.externalProduct Y.2))

private theorem eq_of_pair_germs {x y : RelRES (residueLabelProduct Λ Λ')}
    (h : ∀ r : Λ, ∀ s : Λ', RelRES.germ (packResidueLabels r s) x =
      RelRES.germ (packResidueLabels r s) y) : x = y := by
  apply sub_eq_zero.mp
  apply RelRES.germ_detects_zero
  intro t
  obtain ⟨r, s, rfl⟩ := packResidueLabels_surjective t
  rw [map_sub, h, sub_self]

private theorem eq_of_pair_localizedGerms {x y : RelRES.Localized (residueLabelProduct Λ Λ')}
    (h : ∀ r : Λ, ∀ s : Λ', RelRES.localizedGerm (packResidueLabels r s) x =
      RelRES.localizedGerm (packResidueLabels r s) y) : x = y := by
  apply sub_eq_zero.mp
  apply RelRES.localizedGerm_detects_zero
  intro t
  obtain ⟨r, s, rfl⟩ := packResidueLabels_surjective t
  rw [map_sub, h, sub_self]

private def leftGerm (r : Λ) (s : Λ') :
    RelRES.Germ r →+* RelRES.Germ (packResidueLabels r s) :=
  (Theta (packResidueLabels r s)).comp
    ((resGroundTransferReduced (leftRESDefinable r s)).comp (rowGerm r))

private def rightGerm (r : Λ) (s : Λ') :
    RelRES.Germ s →+* RelRES.Germ (packResidueLabels r s) :=
  (Theta (packResidueLabels r s)).comp
    ((resGroundTransferReduced (rightRESDefinable r s)).comp (rowGerm s))

private theorem germ_familyProduct (X : LabelledRESSet Λ) (Y : LabelledRESSet Λ')
    (r : Λ) (s : Λ') :
    RelRES.germ (packResidueLabels r s) (RelRES.classOf (X.externalProduct Y)) =
      leftGerm r s (RelRES.germ r (RelRES.classOf X)) *
        rightGerm r s (RelRES.germ s (RelRES.classOf Y)) := by
  simp only [leftGerm, rightGerm, RingHom.comp_apply, rowGerm_class, rowValue]
  rw [transferRESObject_class, transferRESObject_class, ← map_mul, ← map_mul,
    ← rowClass_externalProduct]
  exact (Theta_row _ _).symm

private theorem germ_relativeProduct (x : RelRES Λ) (y : RelRES Λ') (r : Λ) (s : Λ') :
    RelRES.germ (packResidueLabels r s) (RelRES.externalProduct x y) =
      leftGerm r s (RelRES.germ r x) * rightGerm r s (RelRES.germ s y) := by
  conv_rhs => rw [(familyDifference x).property, (familyDifference y).property]
  simp only [RelRES.externalProduct, map_sub, germ_familyProduct, sub_mul, mul_sub]

/-- The external product of two family classes is the class of their Cartesian product. -/
theorem RelRES.externalProduct_classOf (X : LabelledRESSet Λ) (Y : LabelledRESSet Λ') :
    externalProduct (classOf X) (classOf Y) = classOf (X.externalProduct Y) := by
  apply eq_of_pair_germs
  intro r s
  rw [germ_relativeProduct, germ_familyProduct]

private def productFactorHom {R : Type*} [CommRing R]
    (f : R → RelRES (residueLabelProduct Λ Λ'))
    (g : ∀ (r : Λ) (s : Λ'), R →+* RelRES.Germ (packResidueLabels r s))
    (h : ∀ (r : Λ) (s : Λ') x, RelRES.germ (packResidueLabels r s) (f x) = g r s x) :
    R →+* RelRES (residueLabelProduct Λ Λ') where
  toFun := f
  map_zero' := eq_of_pair_germs fun r s => by rw [h, map_zero, map_zero]
  map_one' := eq_of_pair_germs fun r s => by rw [h, map_one, map_one]
  map_add' x y := eq_of_pair_germs fun r s => by rw [map_add, h, h, h, map_add]
  map_mul' x y := eq_of_pair_germs fun r s => by rw [map_mul, h, h, h, map_mul]

private def productLeft : RelRES Λ →+* RelRES (residueLabelProduct Λ Λ') :=
  productFactorHom (fun x => RelRES.externalProduct x 1)
    (fun r s => (leftGerm r s).comp (RelRES.germ r))
    (fun r s x => by rw [germ_relativeProduct, map_one, map_one, mul_one]; rfl)

private def productRight : RelRES Λ' →+* RelRES (residueLabelProduct Λ Λ') :=
  productFactorHom (fun y => RelRES.externalProduct 1 y)
    (fun r s => (rightGerm r s).comp (RelRES.germ s))
    (fun r s y => by rw [germ_relativeProduct, map_one, map_one, one_mul]; rfl)

private theorem germ_productLeft (r : Λ) (s : Λ') (x : RelRES Λ) :
    RelRES.germ (packResidueLabels r s) (productLeft x) = leftGerm r s (RelRES.germ r x) := by
  change RelRES.germ (packResidueLabels r s) (RelRES.externalProduct x 1) = _
  rw [germ_relativeProduct, map_one, map_one, mul_one]

private theorem germ_productRight (r : Λ) (s : Λ') (y : RelRES Λ') :
    RelRES.germ (packResidueLabels r s) (productRight y) = rightGerm r s (RelRES.germ s y) := by
  change RelRES.germ (packResidueLabels r s) (RelRES.externalProduct 1 y) = _
  rw [germ_relativeProduct, map_one, map_one, one_mul]

private theorem productLeft_affine (Λ : ResidueLabels e) (Λ' : ResidueLabels e') :
    productLeft (Λ' := Λ') (RelRES.affine Λ) = RelRES.affine (residueLabelProduct Λ Λ') := by
  apply eq_of_pair_germs
  intro r s
  rw [germ_productLeft, ← Theta_affine r, ← Theta_affine (packResidueLabels r s)]
  simp only [leftGerm, RingHom.comp_apply, rowGerm_Theta, transferRES_affine]

private theorem productRight_affine (Λ : ResidueLabels e) (Λ' : ResidueLabels e') :
    productRight (Λ := Λ) (RelRES.affine Λ') = RelRES.affine (residueLabelProduct Λ Λ') := by
  apply eq_of_pair_germs
  intro r s
  rw [germ_productRight, ← Theta_affine s, ← Theta_affine (packResidueLabels r s)]
  simp only [rightGerm, RingHom.comp_apply, rowGerm_Theta, transferRES_affine]

private def localizeProductFactor {Λ₁ : ResidueLabels e} {Λ₂ : ResidueLabels e'}
    (f : RelRES Λ₁ →+* RelRES Λ₂) (h : f (RelRES.affine Λ₁) = RelRES.affine Λ₂) :
    RelRES.Localized Λ₁ →+* RelRES.Localized Λ₂ :=
  IsLocalization.Away.lift (RelRES.affine Λ₁)
    (g := (algebraMap (RelRES Λ₂) (RelRES.Localized Λ₂)).comp f)
    (by rw [RingHom.comp_apply, h]; exact IsLocalization.Away.algebraMap_isUnit _)

private abbrev productLeftLoc (Λ : ResidueLabels e) (Λ' : ResidueLabels e') :=
  localizeProductFactor productLeft (productLeft_affine Λ Λ')

private abbrev productRightLoc (Λ : ResidueLabels e) (Λ' : ResidueLabels e') :=
  localizeProductFactor productRight (productRight_affine Λ Λ')

/-- Take the external product of affine-localized residue classes over the packed label space. -/
def RelRES.localizedExternalProduct (x : RelRES.Localized Λ) (y : RelRES.Localized Λ') :
    RelRES.Localized (residueLabelProduct Λ Λ') :=
  productLeftLoc Λ Λ' x * productRightLoc Λ Λ' y

private theorem localizedGerm_algebraMap (r : Λ) (x : RelRES Λ) :
    RelRES.localizedGerm r (algebraMap (RelRES Λ) (RelRES.Localized Λ) x) =
      algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r) (RelRES.germ r x) := by
  simp [RelRES.localizedGerm, IsLocalization.Away.map]

private theorem localizedFactor_germ {Λ₁ : ResidueLabels e} {Λ₂ : ResidueLabels e'}
    (r : Λ₁) (t : Λ₂)
    (H : ∀ {d : ℕ} (sn : Fin d → SortTag) (A : Set (Fin d → 𝕌)),
      DefinableOverBase (Br r.val) sn A → DefinableOverBase (Br t.val) sn A)
    (f : RelRES Λ₁ →+* RelRES Λ₂) (h : f (RelRES.affine Λ₁) = RelRES.affine Λ₂)
    (hf : ∀ x, RelRES.germ t (f x) =
      Theta t (resGroundTransferReduced H (rowGerm r (RelRES.germ r x))))
    (z : RelRES.Localized Λ₁) :
    RelRES.localizedGerm t (localizeProductFactor f h z) =
      ThetaLoc t (transferRESLoc H (rowLocalizedGerm r (RelRES.localizedGerm r z))) := by
  have he : (RelRES.localizedGerm t).comp (localizeProductFactor f h) =
      (ThetaLoc t).comp ((transferRESLoc H).comp
        ((rowLocalizedGerm r).comp (RelRES.localizedGerm r))) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (RelRES.affine Λ₁))
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply]
    rw [localizeProductFactor, IsLocalization.Away.lift_eq, RingHom.comp_apply,
      localizedGerm_algebraMap, localizedGerm_algebraMap, rowLocalizedGerm_algebraMap,
      transferRESLoc_algebraMap, ThetaLoc_algebraMap, hf]
  exact DFunLike.congr_fun he z

private theorem relativeProduct_factors (x : RelRES Λ) (y : RelRES Λ') :
    RelRES.externalProduct x y = productLeft x * productRight y := by
  apply eq_of_pair_germs
  intro r s
  rw [germ_relativeProduct, map_mul, germ_productLeft, germ_productRight]

/-- Localizing the residue product agrees with taking the product of the localized factors. -/
theorem RelRES.localizedExternalProduct_algebraMap (x : RelRES Λ) (y : RelRES Λ') :
    localizedExternalProduct (algebraMap (RelRES Λ) (Localized Λ) x)
      (algebraMap (RelRES Λ') (Localized Λ') y) =
      algebraMap (RelRES (residueLabelProduct Λ Λ')) (Localized (residueLabelProduct Λ Λ'))
        (externalProduct x y) := by
  rw [localizedExternalProduct, relativeProduct_factors, map_mul]
  unfold productLeftLoc productRightLoc localizeProductFactor
  rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
  rfl

private theorem evaluation_externalProduct {C : Type*} [CommRing C]
    (f : KLabelledRVModP (labelProduct Λ.toGammaGroundDefSet Λ'.toGammaGroundDefSet) →+ C)
    (u : KLabelledRVModP Λ.toGammaGroundDefSet →+ C)
    (v : KLabelledRVModP Λ'.toGammaGroundDefSet →+ C)
    (h : ∀ (n m : ℕ) (X : LabelledRVObject Λ.toGammaGroundDefSet n)
      (Y : LabelledRVObject Λ'.toGammaGroundDefSet m),
      f (externalProduct _ _ (labelledClass X) (labelledClass Y)) =
        u (labelledClass X) * v (labelledClass Y))
    (x : KLabelledRVModP Λ.toGammaGroundDefSet) (y : KLabelledRVModP Λ'.toGammaGroundDefSet) :
    f (externalProduct _ _ x y) = u x * v y := by
  let F := (externalProduct Λ.toGammaGroundDefSet Λ'.toGammaGroundDefSet).compr₂ f
  let G := ((AddMonoidHom.mul : C →+ C →+ C).compl₂ v).comp u
  have he : F = G := by
    apply kLabelledRVModP_addHom_ext
    intro n X
    apply kLabelledRVModP_addHom_ext
    intro m Y
    exact h n m X Y
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

/-- Bounded evaluation takes external products of labelled RV classes to residue products. -/
theorem evalBMod_externalProduct
    (x : KLabelledRVModP Λ.toGammaGroundDefSet) (y : KLabelledRVModP Λ'.toGammaGroundDefSet) :
    evalBMod (residueLabelProduct Λ Λ') (externalProduct _ _ x y) =
      RelRES.externalProduct (evalBMod Λ x) (evalBMod Λ' y) := by
  rw [relativeProduct_factors]
  apply evaluation_externalProduct (evalBMod (residueLabelProduct Λ Λ'))
    (productLeft.toAddMonoidHom.comp (evalBMod Λ)) (productRight.toAddMonoidHom.comp (evalBMod Λ'))
  intro n m X Y
  apply eq_of_pair_germs
  intro r s
  change RelRES.germ (packResidueLabels r s) (evalBMod (residueLabelProduct Λ Λ')
    (externalProduct _ _ (labelledClass X) (labelledClass Y))) =
      RelRES.germ (packResidueLabels r s)
        (productLeft (evalBMod Λ (labelledClass X)) * productRight (evalBMod Λ' (labelledClass Y)))
  rw [germ_evalBMod_externalProduct_class, map_mul, germ_productLeft, germ_productRight,
    germ_evalBMod_labelledClass, germ_evalBMod_labelledClass]
  simp only [leftGerm, rightGerm, RingHom.comp_apply, rowGerm_Theta]
  rw [transferEulerAtRow r (packResidueLabels r s) (leftRESDefinable r s) .bounded
      (row r X) (productRowLeft X r s) (GammaGroundBijection.ofCarrierEq rfl),
    transferEulerAtRow s (packResidueLabels r s) (rightRESDefinable r s) .bounded
      (row s Y) (productRowRight Y r s) (GammaGroundBijection.ofCarrierEq rfl)]

/-- Geometric evaluation takes external products of labelled RV classes to localized residue products. -/
theorem evalGMod_externalProduct
    (x : KLabelledRVModP Λ.toGammaGroundDefSet) (y : KLabelledRVModP Λ'.toGammaGroundDefSet) :
    evalGMod (residueLabelProduct Λ Λ') (externalProduct _ _ x y) =
      RelRES.localizedExternalProduct (evalGMod Λ x) (evalGMod Λ' y) := by
  unfold RelRES.localizedExternalProduct
  apply evaluation_externalProduct (evalGMod (residueLabelProduct Λ Λ'))
    ((productLeftLoc Λ Λ').toAddMonoidHom.comp (evalGMod Λ))
    ((productRightLoc Λ Λ').toAddMonoidHom.comp (evalGMod Λ'))
  intro n m X Y
  apply eq_of_pair_localizedGerms
  intro r s
  change RelRES.localizedGerm (packResidueLabels r s) (evalGMod (residueLabelProduct Λ Λ')
    (externalProduct _ _ (labelledClass X) (labelledClass Y))) =
      RelRES.localizedGerm (packResidueLabels r s)
        (productLeftLoc Λ Λ' (evalGMod Λ (labelledClass X)) *
          productRightLoc Λ Λ' (evalGMod Λ' (labelledClass Y)))
  rw [localizedGerm_evalGMod_externalProduct_class, map_mul,
    localizedFactor_germ r (packResidueLabels r s) (leftRESDefinable r s)
      productLeft (productLeft_affine Λ Λ') (germ_productLeft r s),
    localizedFactor_germ s (packResidueLabels r s) (rightRESDefinable r s)
      productRight (productRight_affine Λ Λ') (germ_productRight r s),
    localizedGerm_evalGMod_labelledClass, localizedGerm_evalGMod_labelledClass,
    rowLocalizedGerm_ThetaLoc, rowLocalizedGerm_ThetaLoc,
    transferGeometricAtRow r (packResidueLabels r s) (leftRESDefinable r s)
      (row r X) (productRowLeft X r s) (GammaGroundBijection.ofCarrierEq rfl),
    transferGeometricAtRow s (packResidueLabels r s) (rightRESDefinable r s)
      (row s Y) (productRowRight Y r s) (GammaGroundBijection.ofCarrierEq rfl)]

/-- The bounded residue evaluation of a product integral is the product of the evaluations. -/
theorem evalBMod_integral_product
    (A : LabelledVFObject Λ.toGammaGroundDefSet) (B : LabelledVFObject Λ'.toGammaGroundDefSet) :
    evalBMod (residueLabelProduct Λ Λ') (integral (A.product B)) =
      RelRES.externalProduct (evalBMod Λ (integral A)) (evalBMod Λ' (integral B)) := by
  rw [integral_product, evalBMod_externalProduct]

/-- The geometric residue evaluation of a product integral is the product of the evaluations. -/
theorem evalGMod_integral_product
    (A : LabelledVFObject Λ.toGammaGroundDefSet) (B : LabelledVFObject Λ'.toGammaGroundDefSet) :
    evalGMod (residueLabelProduct Λ Λ') (integral (A.product B)) =
      RelRES.localizedExternalProduct (evalGMod Λ (integral A)) (evalGMod Λ' (integral B)) := by
  rw [integral_product, evalGMod_externalProduct]

end RelativeProducts

end MotivicDuality.Section2.Labelled
