import MotivicDualitySection2.LabelledVolumeLaws
import MotivicDualitySection2.TwistedPoints
import FubiniTheorems.Fubini.NativeMixedCoordinateMaps

/-! Absolute open balls used in the evaluation of a smooth tube. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Labelled (𝕌 VFU GammaU S_base VFStarObject vfClass liftRV)
open DiamondIntegral.Section2 (tupleRV)
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open GammaDefinableEuler GammaIteratedIntegral
open DiamondIntegral.Section6 (vfLeadingTermMap)
open DiamondIntegral.Section8 DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.PuiseuxValues (uniformizerValue uniformizerValue_val qpow_definable
  gamma_val_npow gamma_val_zpow)
open DiamondIntegral.Section8.GammaCells (qpow qpow_div_pow)
open DiamondIntegral.Section5.PuiseuxOriginal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4

/-- Rational values of the uniformizer are definable over the ground. -/
theorem smoothTube_qpow_definable (r : ℚ) :
    GammaDefinableClosureAtBase S_base (qpow (uniformizerValue ambient) r) :=
  (qpow_definable ambient r).mono (Set.Subset.rfl) (Set.empty_subset _)

/-- The value of an integral power of a uniformizer root is the corresponding rational threshold. -/
theorem smoothTube_twist_value (N : ℕ+) (b : ℤ) {s : VFU}
    (hs : s ^ (N : ℕ) = twistUniformizer) :
    (qpow (uniformizerValue ambient) ((b : ℚ) / (N : ℕ))).val =
      Values.vfValueHom (s ^ b) := by
  let v : VFU →*₀ Values.GammaTop (M := 𝕌) := Values.vfValueHom
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact twistUniformizer_ne_zero (hs.symm.trans (zero_pow N.ne_zero))
  let δ : GammaU := ⟨v (s ^ b), fun h =>
    (map_ne_zero v).mpr (zpow_ne_zero _ hs0) (h.trans Values.infinity_eq_zero)⟩
  suffices he : qpow (uniformizerValue ambient) ((b : ℚ) / (N : ℕ)) = δ from
    congrArg Subtype.val he
  apply HasUniqueRoots.pow_left_injective N.ne_zero
  change qpow (uniformizerValue ambient) ((b : ℚ) / (N : ℕ)) ^ (N : ℕ) = δ ^ (N : ℕ)
  rw [qpow_div_pow _ _ N.ne_zero]
  apply Subtype.ext
  rw [gamma_val_zpow, gamma_val_npow, uniformizerValue_val]
  change v twistUniformizer ^ b = (v (s ^ b)) ^ (N : ℕ)
  rw [← map_zpow₀, ← map_pow]
  congr 1
  rw [← hs]
  calc
    (s ^ (N : ℕ)) ^ b = s ^ (((N : ℕ) : ℤ) * b) := by rw [zpow_mul, zpow_natCast]
    _ = s ^ (b * ((N : ℕ) : ℤ)) := by rw [mul_comm]
    _ = (s ^ b) ^ (N : ℕ) := by rw [zpow_mul, zpow_natCast]

private abbrev upperRay (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) :=
  GammaOrdinaryRadius.upperRay S_base γ hγ

private abbrev upperRayChart (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) :=
  GammaOrdinaryCharts.sharpChart (upperRay γ hγ)

private abbrev upperRayRV (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) :=
  Section3RVChartBridge.native ambient.hc (upperRayChart γ hγ)

private theorem mem_upperRayRV (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ)
    (y : Fin 1 → CanonicalRV.RVSort 𝕌) :
    y ∈ (upperRayRV γ hγ).domain.carrier ↔
      (y 0).val ≠ iRVZero ∧ γ.val < Values.vrv (y 0) := by
  change (Proper (rvValues y) ∧
    γ < codeValue (rvValues y 0)) ↔ _
  have hval (hz : (y 0).val ≠ iRVZero) :
      (codeValue (rvValues y 0)).val = Values.vrv (y 0) := by
    change (codeValue (y 0).val).val = _
    rw [← RVMeasuredBounds.finiteValue_vrv (y 0), RVMeasuredBounds.finiteValue,
      dite_eq_left (mt (Values.vrv_eq_infinity_iff (y 0)).mp hz)]
  constructor
  · rintro ⟨hy, hlt⟩
    have hz : (y 0).val ≠ iRVZero := (hy 0).2
    refine ⟨hz, ?_⟩
    change γ.val < (codeValue (rvValues y 0)).val at hlt
    exact (hval hz) ▸ hlt
  · rintro ⟨hz, hlt⟩
    refine ⟨fun i => ⟨(y i).property, ?_⟩, ?_⟩
    · change (y i).val ≠ iRVZero
      rwa [Subsingleton.elim i (0 : Fin 1)]
    · change γ.val < (codeValue (rvValues y 0)).val
      rwa [hval hz]

private def puncturedBall (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) 1 0) where
  carrier := {z | tupleRV 𝕌 z.1 ∈ (upperRayRV γ hγ).domain.carrier}
  definable := (upperRayRV γ hγ).domain.definable.preimage
    (vfLeadingTermMap (DefSet.univ _ S_base.real))

private def zeroPoint : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) 1 0) where
  carrier := {z | z.1 0 = 0}
  definable := by
    apply GammaGroundDefinable.of_real
    simpa only [MvPolynomial.aeval_X] using
      (ambientPolynomial_zero_definable (MvPolynomial.X (0 : Fin 1)))

private def pureUnary (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) 1 0)) :
    VFStarObject S_base :=
  ⟨1, 0, D, fun _ => Set.toFinite _⟩

/-- The open VF ball of points whose value is strictly above a definable threshold. -/
def smoothTubeOpenBall (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) :
    VFStarObject S_base :=
  pureUnary (zeroPoint.union (puncturedBall γ hγ))

/-- The open VF ball includes zero and is cut out by a strict valuation inequality. -/
theorem mem_smoothTubeOpenBall (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ)
    (z : (rawMixedSpace (M := 𝕌) 1 0).Carrier) :
    z ∈ (smoothTubeOpenBall γ hγ).domain.carrier ↔
      γ.val < Values.vfValueHom (z.1 0) := by
  change (z.1 0 = 0 ∨ tupleRV 𝕌 z.1 ∈ (upperRayRV γ hγ).domain.carrier) ↔ _
  rw [mem_upperRayRV]
  change (z.1 0 = 0 ∨ (CanonicalRV.encodedRv (z.1 0)).val ≠ iRVZero ∧
    γ.val < Values.vfValueHom (z.1 0)) ↔ _
  let x : VFU := z.1 0
  change (x = 0 ∨ (CanonicalRV.encodedRv x).val ≠ iRVZero ∧ γ.val < Values.vfValueHom x) ↔
    γ.val < Values.vfValueHom x
  have hz : (CanonicalRV.encodedRv x).val = iRVZero ↔ x = 0 :=
    CanonicalRV.encodedRv_zero_iff _
  constructor
  · rintro (hx | ⟨_, hv⟩)
    · calc
        γ.val < Values.infinity := lt_of_le_of_ne (Values.le_infinity γ.val) γ.property
        _ = Values.vfValueHom x := (show Values.vfValueHom x = Values.infinity from
          (congrArg Values.vfValueHom hx).trans ((map_zero _).trans Values.infinity_eq_zero.symm)).symm
    · exact hv
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ⟨mt hz.mp hx, h⟩

private theorem upperRayRV_volume (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ)
    (a : (upperRayRV γ hγ).domain) : ((upperRayRV γ hγ).volume a).val = a.val := by
  apply rvValues_injective
  exact Section3RVChartBridge.native_coordinate (upperRayChart γ hγ) a

private def puncturedBallIso (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) :
    GammaGroundBijection (liftRV (upperRayRV γ hγ)).domain (puncturedBall γ hγ) := by
  let U := upperRayRV γ hγ
  let f := nativeMixedCoordinateMap (liftRV U).domain id (Fin.elim0 : Fin 0 → Fin 1)
  have hf (a : (liftRV U).domain) : (f a).val ∈ (puncturedBall γ hγ).carrier := by
    obtain ⟨u, _, hu⟩ := a.property
    change tupleRV 𝕌 a.val.1 ∈ U.domain.carrier
    rw [← hu, upperRayRV_volume γ hγ u]
    exact u.property
  refine ⟨f.corestrict hf, ?_, ?_⟩
  · intro a b h
    obtain ⟨u, hAu, hAf⟩ := a.property
    obtain ⟨v, hBv, hBf⟩ := b.property
    have hab : a.val.1 = b.val.1 := congrArg (fun p => p.val.1) h
    apply Subtype.ext
    refine Prod.ext hab ?_
    rw [← hAu, ← hBv, ← upperRayRV_volume γ hγ u, ← upperRayRV_volume γ hγ v, hAf, hBf,
      hab]
  · intro b
    let u : U.domain := ⟨tupleRV 𝕌 b.val.1, b.property⟩
    refine ⟨⟨(b.val.1, u.val), u, rfl, upperRayRV_volume γ hγ u⟩, ?_⟩
    apply Subtype.ext
    exact Prod.ext rfl (Subsingleton.elim _ _)

private theorem zeroPoint_class : vfClass (pureUnary zeroPoint) = 1 := by
  let f := nativeMixedCoordinateMap zeroPoint (Fin.elim0 : Fin 0 → Fin 1) (Fin.elim0 : Fin 0 → Fin 0)
  have hb : Function.Bijective f := by
    constructor
    · intro a b _
      apply Subtype.ext
      refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
      have ha : a.val.1 0 = 0 := a.property
      have hb : b.val.1 0 = 0 := b.property
      simpa only [Subsingleton.elim i (0 : Fin 1)] using ha.trans hb.symm
    · intro x
      refine ⟨⟨(fun _ => 0, Fin.elim0), rfl⟩, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · funext i
        exact Fin.elim0 i
      · funext i
        exact Fin.elim0 i
  change nativeVFClass (pureUnary zeroPoint) = 1
  rw [nativeVFClass_bijection (pureUnary zeroPoint) (GammaGroundFiniteVFObject.unit ambient.hc S_base)
    (⟨f, hb⟩ : GammaGroundBijection _ _)]
  change Algebra.GrothendieckAddGroup.of
    (gammaGroundVFSemiringClass (GammaGroundFiniteVFObject.unit ambient.hc S_base)) = _
  rw [gammaGroundVFSemiringClass_unit, ← Algebra.GrothendieckAddGroup.one_def]

private theorem openBall_class (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) :
    vfClass (smoothTubeOpenBall γ hγ) = 1 + vfClass (liftRV (upperRayRV γ hγ)) := by
  let A := smoothTubeOpenBall γ hγ
  let D := puncturedBall γ hγ
  have hz : zeroPoint.carrier ⊆ A.domain.carrier := fun _ h => Or.inl h
  have h := groundVFClass_partition A zeroPoint hz
  have hq : (A.domain.sdiff zeroPoint).carrier = D.carrier := by
    ext (x : (rawMixedSpace (M := 𝕌) 1 0).Carrier)
    change ((x.1 0 = 0 ∨ x ∈ D.carrier) ∧ x.1 0 ≠ 0) ↔ x ∈ D.carrier
    have hn (hx : x ∈ D.carrier) : x.1 0 ≠ 0 := by
      have hv := ((mem_upperRayRV γ hγ _).mp hx).1
      exact fun he => hv ((CanonicalRV.encodedRv_zero_iff _).mpr he)
    exact ⟨fun ⟨ha, hzero⟩ => ha.resolve_left hzero, fun ha => ⟨Or.inr ha, hn ha⟩⟩
  have hc := congrArg Algebra.GrothendieckAddGroup.of h.symm
  change vfClass A = _ at hc
  rw [map_add] at hc
  change _ = vfClass (pureUnary zeroPoint) + vfClass (A.restrict (A.domain.sdiff zeroPoint)
    (fun _ h => h.1)) at hc
  have hclass : vfClass (A.restrict (A.domain.sdiff zeroPoint) (fun _ h => h.1)) =
      vfClass (liftRV (upperRayRV γ hγ)) :=
    nativeVFClass_bijection _ _
      ((puncturedBallIso γ hγ).symm.comp (GammaGroundBijection.ofCarrierEq hq))
  rw [zeroPoint_class, hclass] at hc
  exact hc

private theorem upperRay_euler (kind : EulerKind) (γ : GammaU)
    (hγ : GammaDefinableClosureAtBase S_base γ) :
    GammaIteratedIntegral.integrateAll ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated
      S_base ambient.G.small_real ambient.G.small_gamma kind 1
        (GammaIndicators.indicatorFamily S_base (upperRay γ hγ).support
          (upperRay γ hγ).support_definable) = kind.rayValue := by
  have h := integrateAll_unary_from_euler ambient.G.model00 ambient.G.uncountable.le
    ambient.G.saturated S_base ambient.G.small_real ambient.G.small_gamma kind
    (GammaIndicators.indicatorFamily S_base (upperRay γ hγ).support (upperRay γ hγ).support_definable)
    (EulerFunction.ray kind (toPaperGamma γ)) (by
      classical
      intro δ
      rw [EulerFunction.ray_eval]
      have he : ![δ] ∈ (upperRay γ hγ).support ↔ toPaperGamma γ < toPaperGamma δ := by
        change γ < (![δ] : Fin 1 → GammaU) 0 ↔ γ < δ
        simp
      change (if ![δ] ∈ (upperRay γ hγ).support then (1 : ℤ) else 0) = _
      simp only [he])
  exact h.trans (EulerFunction.totalEuler_ray kind _)

private theorem upperRay_integral (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) :
    nativeVFChartIntegral (completed18GroundLiftInput ambient.G ambient.hc)
        (vfClass (liftRV (upperRayRV γ hγ))) =
      RVOrdinaryPNormalization.quotient S_base
        (RVOrdinaryRing.objectClass (upperRayChart γ hγ)) := by
  rw [vfClass, nativeVFChartIntegral_lift_class,
    RVOrdinaryRing.objectClass_iso (Section3RVRoundtripBridge.chart_native (hc := ambient.hc) _)]

private abbrev eulerValue (kind : EulerKind) :=
  nativeRVEvaluation ambient.G.model00 GammaQE.gamma_piecewise_rational_affine
    ambient.G.uncountable.le ambient.G.saturated ambient.hc S_base ambient.G.small_real
    ambient.G.small_gamma ambient.G.nontrivial_definable_gamma kind

private theorem upperRay_value (kind : EulerKind) (γ : GammaU)
    (hγ : GammaDefinableClosureAtBase S_base γ) :
    eulerValue kind (RVOrdinaryRing.objectClass (upperRayChart γ hγ)) =
      (kind.rayValue : RESDimensionFreeReduction.Ring S_base) * nativeTorusClass S_base := by
  rw [upperRayChart, ← GammaOrdinarySharpRingMap.sharp_class, eulerValue, nativeRVEvaluation_gamma,
    upperRay_euler, pow_one]

/-- Every open ball at a ground-definable threshold has bounded volume one. -/
theorem smoothTubeOpenBall_vol_b (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) :
    vol_b (vfClass (smoothTubeOpenBall γ hγ)) = 1 := by
  have h : vol_b (vfClass (liftRV (upperRayRV γ hγ))) = 0 := by
    rw [vol_b, VolComparison.vol_eq]
    change resToVariety (evalBounded (nativeVFChartIntegral
      (completed18GroundLiftInput ambient.G ambient.hc) _)) = _
    rw [upperRay_integral, evalBounded, VolComparison.Eb_quotient]
    change resToVariety (eulerValue .bounded _) = _
    rw [upperRay_value]
    simp [EulerKind.rayValue]
  rw [openBall_class, map_add, map_one, h, add_zero]

private theorem resAffine_eq_torus_add_one : resAffine = nativeTorusClass S_base + 1 := by
  unfold resAffine RESAffineLocalization.dimensionFreeAffine RESAffineLocalization.affineClass
  rw [map_add, RVOrdinaryDimensionFreeEvaluation.point_value_one]
  rfl

private theorem add_geometric_torus :
    (1 : RESAffineLocalization.Target S_base) +
        geometricDegreeValue resAffine (-nativeTorusClass S_base) 1 =
      IsLocalization.Away.invSelf resAffine := by
  have hmul :
      algebraMap _ (RESAffineLocalization.Target S_base) resAffine *
          geometricDegreeValue resAffine (-nativeTorusClass S_base) 1 =
        algebraMap _ (RESAffineLocalization.Target S_base) (-nativeTorusClass S_base) := by
    rw [geometricDegreeValue, IsLocalization.mk'_eq_mul_mk'_one]
    rw [mul_left_comm]
    have hinv : IsLocalization.mk' (RESAffineLocalization.Target S_base) 1
        (⟨resAffine ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers resAffine) =
        IsLocalization.Away.invSelf resAffine := by
      apply congrArg (IsLocalization.mk' (RESAffineLocalization.Target S_base) 1)
        (Subtype.ext (pow_one resAffine))
    rw [hinv, IsLocalization.Away.mul_invSelf, mul_one]
  have h := IsLocalization.Away.mul_invSelf (S := RESAffineLocalization.Target S_base) resAffine
  calc
    _ = IsLocalization.Away.invSelf resAffine *
        (algebraMap _ _ resAffine * (1 + geometricDegreeValue resAffine (-nativeTorusClass S_base) 1)) := by
      rw [← mul_assoc, mul_comm _ (algebraMap _ _ resAffine), h, one_mul]
    _ = _ := by
      have hn : resAffine + -nativeTorusClass S_base = 1 := by
        rw [resAffine_eq_torus_add_one]
        ring
      rw [mul_add, mul_one, hmul, ← map_add, hn, map_one, mul_one]

/-- Every open ball at a ground-definable threshold has geometric volume the inverse Lefschetz class. -/
theorem smoothTubeOpenBall_vol_g (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) :
    vol_g (vfClass (smoothTubeOpenBall γ hγ)) = ((Lunit⁻¹ : Rlocˣ) : Rloc) := by
  have h : vol_g (vfClass (liftRV (upperRayRV γ hγ))) =
      resToVarietyLocalized (geometricDegreeValue resAffine (-nativeTorusClass S_base) 1) := by
    rw [vol_g_apply]
    change resToVarietyLocalized (evalGeometric (nativeVFChartIntegral
      (completed18GroundLiftInput ambient.G ambient.hc) _)) = _
    rw [upperRay_integral, evalGeometric]
    change resToVarietyLocalized (nativeGeometricRetraction ambient.G.model00
      GammaQE.gamma_piecewise_rational_affine ambient.G.uncountable.le ambient.G.saturated ambient.hc
      S_base ambient.G.small_real ambient.G.small_gamma ambient.G.nontrivial_definable_gamma
      (RVOrdinaryPNormalization.quotient S_base (RVOrdinaryRing.objectClass (upperRayChart γ hγ)))) = _
    rw [nativeGeometricRetraction_class]
    change resToVarietyLocalized (geometricDegreeValue resAffine
      (eulerValue .geometric (RVOrdinaryRing.objectClass (upperRayChart γ hγ))) 1) = _
    rw [upperRay_value]
    simp [EulerKind.rayValue]
  rw [openBall_class, map_add, map_one, h, ← map_one resToVarietyLocalized, ← map_add,
    add_geometric_torus, resToVarietyLocalized_invSelf]
  have hL : (Lunit : Rloc) * IsLocalization.Away.invSelf modifiedAffineLineClass = 1 := by
    rw [Lunit_val, IsLocalization.Away.mul_invSelf]
  calc
    _ = ((Lunit⁻¹ : Rlocˣ) : Rloc) * ((Lunit : Rloc) * IsLocalization.Away.invSelf modifiedAffineLineClass) := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = _ := by rw [hL, mul_one]

/-- The Cartesian product of open balls with coordinatewise ground-definable thresholds. -/
def smoothTubeOpenBallProduct {r : ℕ} (γ : Fin r → GammaU)
    (hγ : ∀ i, GammaDefinableClosureAtBase S_base (γ i)) : VFStarObject S_base where
  vfArity := r
  rvArity := 0
  domain :=
    ⟨{z | ∀ i, (γ i).val < Values.vfValueHom (z.1 i)}, by
      let proj (i : Fin r) :=
        universalMixedCoordinateMap S_base.real (fun _ : Fin 1 => i) (Fin.elim0 : Fin 0 → Fin 0)
      let D (i : Fin r) := (smoothTubeOpenBall (γ i) (hγ i)).domain
      have h := GammaGroundDefinable.iInter (fun i : Fin r => (D i).definable.preimage (proj i))
      apply h.congr
      intro z
      rw [Set.mem_iInter]
      exact forall_congr' fun i =>
        mem_smoothTubeOpenBall (γ i) (hγ i) (z.1 ∘ (fun _ : Fin 1 => i), Fin.elim0)⟩
  finite _ := Set.toFinite _

private theorem openBallProduct_class_zero (γ : Fin 0 → GammaU)
    (hγ : ∀ i, GammaDefinableClosureAtBase S_base (γ i)) :
    vfClass (smoothTubeOpenBallProduct γ hγ) = 1 := by
  change nativeVFClass (smoothTubeOpenBallProduct γ hγ) = _
  have e : GammaGroundBijection (smoothTubeOpenBallProduct γ hγ).domain
      (GammaGroundFiniteVFObject.unit ambient.hc S_base).domain :=
    GammaGroundBijection.ofCarrierEq (Set.ext fun z =>
      ⟨fun _ => Set.mem_univ z, fun _ i => Fin.elim0 i⟩)
  rw [nativeVFClass_bijection _ _ e]
  change Algebra.GrothendieckAddGroup.of
    (gammaGroundVFSemiringClass (GammaGroundFiniteVFObject.unit ambient.hc S_base)) = _
  rw [gammaGroundVFSemiringClass_unit, ← Algebra.GrothendieckAddGroup.one_def]

private theorem openBallProduct_class_succ {r : ℕ} (γ : Fin (r + 1) → GammaU)
    (hγ : ∀ i, GammaDefinableClosureAtBase S_base (γ i)) :
    vfClass (smoothTubeOpenBallProduct γ hγ) =
      vfClass (smoothTubeOpenBallProduct (γ ∘ Fin.castSucc) (fun i => hγ i.castSucc)) *
        vfClass (smoothTubeOpenBall (γ (Fin.last r)) (hγ (Fin.last r))) := by
  let A := smoothTubeOpenBallProduct (γ ∘ Fin.castSucc) (fun i => hγ i.castSucc)
  let D := smoothTubeOpenBall (γ (Fin.last r)) (hγ (Fin.last r))
  have e : GammaGroundBijection (smoothTubeOpenBallProduct γ hγ).domain (A.product D).domain := by
    apply GammaGroundBijection.ofCarrierEq
    ext (z : (rawMixedSpace (M := 𝕌) (r + 1) 0).Carrier)
    change (∀ i, (γ i).val < Values.vfValueHom (z.1 i)) ↔
      z ∈ (gammaGroundMixedProductDomain A.domain D.domain).carrier
    rw [mem_gammaGroundMixedProductDomain A.domain D.domain]
    change (∀ i, (γ i).val < Values.vfValueHom (z.1 i)) ↔
      (∀ i : Fin r, (γ i.castSucc).val < Values.vfValueHom (z.1 (Fin.castAdd 1 i))) ∧
        (z.1 ∘ Fin.natAdd r, z.2 ∘ Fin.natAdd 0) ∈ D.domain.carrier
    rw [mem_smoothTubeOpenBall]
    exact Fin.forall_fin_succ' (P := fun i => (γ i).val < Values.vfValueHom (z.1 i))
  change nativeVFClass (smoothTubeOpenBallProduct γ hγ) = _
  rw [nativeVFClass_bijection _ _ e]
  change Algebra.GrothendieckAddGroup.of (gammaGroundVFSemiringClass (A.product D)) =
    (Algebra.GrothendieckAddGroup.of (gammaGroundVFSemiringClass A) *
      Algebra.GrothendieckAddGroup.of (gammaGroundVFSemiringClass D))
  rw [gammaGroundVFSemiringClass_product]
  exact map_mul Algebra.GrothendieckAddGroup.ofRingHom _ _

/-- A finite product of open balls at ground-definable thresholds has bounded volume one. -/
theorem smoothTubeOpenBallProduct_vol_b {r : ℕ} (γ : Fin r → GammaU)
    (hγ : ∀ i, GammaDefinableClosureAtBase S_base (γ i)) :
    vol_b (vfClass (smoothTubeOpenBallProduct γ hγ)) = 1 := by
  induction r with
  | zero => rw [openBallProduct_class_zero, map_one]
  | succ r ih =>
    rw [openBallProduct_class_succ, map_mul, ih, smoothTubeOpenBall_vol_b, mul_one]

/-- The geometric volume of a product of open balls is the inverse Lefschetz class to its arity. -/
theorem smoothTubeOpenBallProduct_vol_g {r : ℕ} (γ : Fin r → GammaU)
    (hγ : ∀ i, GammaDefinableClosureAtBase S_base (γ i)) :
    vol_g (vfClass (smoothTubeOpenBallProduct γ hγ)) = ((Lunit⁻¹ : Rlocˣ) : Rloc) ^ r := by
  induction r with
  | zero => rw [openBallProduct_class_zero, map_one, pow_zero]
  | succ r ih =>
    rw [openBallProduct_class_succ, map_mul, ih, smoothTubeOpenBall_vol_g, pow_succ]

section ResidueLift

open Labelled
open DiamondIntegral.Section4.Section3RVClassCuts
open private eulerData from MotivicDualitySection2.RelativeEvaluation
open private realizeLocalized_affine_pow_mul from MotivicDualitySection2.LabelledVolume

variable {e k : ℕ} {Λ : ResidueLabels e}
variable (X : LabelledRVObject Λ.toGammaGroundDefSet k)
variable (h : ∀ i : Fin X.arity,
  ((fun x : Fin X.arity → RV0U => Values.vrv (x i)) '' X.domain.carrier).Finite)

/-- A finite-valued labelled RV object gives a residue family by forgetting its structural map. -/
def smoothTubeLiftFamily : LabelledRESSet Λ :=
  ⟨X.arity, X.domain, X.label, h⟩

private theorem liftFamily_euler (kind : EulerKind) (hX : IsTotallyFinite X) :
    (eulerData Λ kind).eval X hX = RelRES.classOf (smoothTubeLiftFamily X h) := by
  apply sub_eq_zero.mp
  apply RelRES.germ_detects_zero
  intro r
  rw [map_sub]
  change (eulerData Λ kind).germ r ((eulerData Λ kind).eval X hX) -
    RelRES.germ r (RelRES.classOf (smoothTubeLiftFamily X h)) = _
  rw [WeightedEvaluationData.germ_eval]
  change Theta r (absoluteEulerAtRow r kind (ordinaryClass (row r X))) -
    RelRES.germ r (RelRES.classOf (smoothTubeLiftFamily X h)) = _
  let F := smoothTubeLiftFamily X h
  rw [← Theta_row r F, sub_eq_zero]
  apply congrArg (Theta r)
  have bij : GammaGroundBijection (row r X).domain (resRow r F).obj.domain :=
    GammaGroundBijection.ofCarrierEq rfl
  simp only [absoluteEulerAtRow, absoluteEuler]
  rw [nativeGroundRVEvaluation_bijection _ _ _ _ _ _ _ _ _ _ _ _ bij,
    nativeGroundRVEvaluation_class]
  have he := RVOrdinaryMaps.ofRES_class (Br r.val) (Section3RVChartBridge.chartRES (resRow r F))
  change _ = RVOrdinaryRing.objectClass (Section3RVChartBridge.chart (resRow r F).obj) at he
  rw [← he, nativeRVEvaluation_res]
  rfl

/-- The bounded volume of a finite-valued labelled lift is the realization of its residue family. -/
theorem smoothTubeLift_volB (hX : IsTotallyFinite X) :
    labelledVolB (X.liftObject hX) = RelRES.realize Λ (RelRES.classOf (smoothTubeLiftFamily X h)) := by
  rw [labelledVolB, integral_liftObject, evalBMod_labelledClass_of_totallyFinite X hX, evalB,
    liftFamily_euler X h .bounded hX]

/-- The geometric volume of a finite-valued labelled lift has the inverse Lefschetz power for its degree. -/
theorem smoothTubeLift_volG (hX : IsTotallyFinite X) :
    labelledVolG (X.liftObject hX) =
      (↑(Lunit⁻¹ ^ k) : Rloc) • RS.ofK0 (labelSpace e)
        (RelRES.realize Λ (RelRES.classOf (smoothTubeLiftFamily X h))) := by
  rw [labelledVolG, integral_liftObject, evalGMod_labelledClass_of_totallyFinite X hX, evalG,
    liftFamily_euler X h .geometric hX]
  let a := RelRES.affine Λ
  let x := RelRES.classOf (smoothTubeLiftFamily X h)
  have he : (algebraMap (RelRES Λ) (RelRES.Localized Λ) a) ^ k * geometricDegreeValue a x k =
      algebraMap (RelRES Λ) (RelRES.Localized Λ) x := by
    rw [mul_comm, ← map_pow]
    exact IsLocalization.mk'_spec (M := Submonoid.powers a) (RelRES.Localized Λ) x ⟨a ^ k, k, rfl⟩
  have hrealize := congrArg (RelRES.realizeLocalized Λ) he
  change RelRES.realizeLocalized Λ ((algebraMap (RelRES Λ) _ (RelRES.affine Λ)) ^ k *
       geometricDegreeValue (RelRES.affine Λ) x k) = _ at hrealize
  rw [realizeLocalized_affine_pow_mul, RelRES.realizeLocalized_algebraMap] at hrealize
  rw [← hrealize, smul_smul, ← Units.val_pow_eq_pow_val, inv_pow, Units.inv_mul, one_smul]

/-- Adjoining a finite product of open balls leaves the bounded volume of a residue lift unchanged. -/
theorem smoothTubeLift_ballProduct_volB (hX : IsTotallyFinite X) {r : ℕ} (γ : Fin r → GammaU)
    (hγ : ∀ i, GammaDefinableClosureAtBase S_base (γ i)) :
    labelledVolB ((X.liftObject hX).scale (smoothTubeOpenBallProduct γ hγ)) =
      RelRES.realize Λ (RelRES.classOf (smoothTubeLiftFamily X h)) := by
  rw [labelledVolB_scale, smoothTubeOpenBallProduct_vol_b, one_smul, smoothTubeLift_volB X h hX]

/-- Adjoining open balls adds their arity to the inverse Lefschetz exponent of a residue lift. -/
theorem smoothTubeLift_ballProduct_volG (hX : IsTotallyFinite X) {r : ℕ} (γ : Fin r → GammaU)
    (hγ : ∀ i, GammaDefinableClosureAtBase S_base (γ i)) :
    labelledVolG ((X.liftObject hX).scale (smoothTubeOpenBallProduct γ hγ)) =
      (↑(Lunit⁻¹ ^ (k + r)) : Rloc) • RS.ofK0 (labelSpace e)
        (RelRES.realize Λ (RelRES.classOf (smoothTubeLiftFamily X h))) := by
  rw [labelledVolG_scale, smoothTubeOpenBallProduct_vol_g, smoothTubeLift_volG X h hX, smul_smul]
  simp only [Units.val_pow_eq_pow_val]
  rw [← pow_add, Nat.add_comm r k]

end ResidueLift

end MotivicDuality.Section2
