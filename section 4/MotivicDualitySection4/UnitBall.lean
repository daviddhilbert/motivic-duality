import MotivicDualitySection4.LogTensor
import MotivicDualitySection3.TwistRules

/-!
# The refined volume of an open ball (end of Section 4.2)

The open unit ball has refined volume `a`, and the punctured open unit ball has refined volume `a P`. The same holds for every open
ball whose radius is definable, for example for the balls of rational radius which carry a nontrivial character.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section4

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.Closed (ambient)

open private upperRay upperRayChart upperRayRV puncturedBall mem_upperRayRV puncturedBallIso openBall_class upperRay_euler
  from MotivicDualitySection2.SmoothTubeEvaluation
open private weightedVFAbsolute from MotivicDualitySection2.WeightedVolume

/-- The absolute volume of the lift of an object of `RV` is its evaluation. -/
theorem absoluteVolW_liftRV {C : Type*} [CommRing C] [Algebra Rloc C] (W : GammaWeight C) {n : ℕ} (U : RVObjectOver S_base n) :
    absoluteVolW W (vfClass (liftRV U)) = absoluteWeighted W (rvClass U) := by
  have h : eq_2_3 (vfClass (liftRV U)) = Ideal.Quotient.mk _ (rvClass U) := eq_2_3_lift_class U
  rw [absoluteVolW, weightedVFAbsolute, RingHom.comp_apply]
  refine (congrArg _ h).trans ?_
  exact Ideal.Quotient.lift_mk _ _ _

/-- The refined volume of the annulus of points whose value lies in a ray. -/
private theorem volLogAbs_ray (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) :
    volLogAbs (vfClass (liftRV (upperRayRV γ hγ))) = CoeffAlg.a Lunit * CoeffAlg.P Lunit := by
  have hr : rvClass (upperRayRV γ hγ) = rvClass (GammaGroundGammaObject.single (chartPiece (upperRay γ hγ))).rvLift := by
    refine (Section3RVRingEquivalences.ordinary_class ambient.hc S_base (upperRayChart γ hγ)).symm.trans ?_
    rw [Section3RVRingEquivalences.ordinary_class]
    exact Section3RVClassCuts.ordinary_iso (Section3GammaSharpBridge.ordinary (upperRay γ hγ))
  have he (kind : EulerKind) : gammaEuler small_S kind (chartPiece (upperRay γ hγ)) = kind.rayValue := upperRay_euler kind γ hγ
  rw [volLogAbs, absoluteVolW_liftRV, hr, absoluteWeighted_gamma, logWeight_w, he, he, pow_one]
  exact congrArg _ gammaWeight_ray

/-- The open unit ball has refined volume `a`, and so has the open ball around `0` of any definable radius. -/
theorem volLogAbs_openBall (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) :
    volLogAbs (vfClass (smoothTubeOpenBall γ hγ)) = CoeffAlg.a Lunit := by
  rw [openBall_class, map_add, map_one, volLogAbs_ray]
  exact CoeffAlg.a_eq_one_add_a_mul_P.symm

/-- The punctured open ball `{z ≠ 0 : v(z) > γ}`. -/
def puncturedOpenBall (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) : VFStarObject S_base where
  vfArity := 1
  rvArity := 0
  domain := puncturedBall γ hγ
  finite _ := Set.toFinite _

theorem mem_puncturedOpenBall (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ)
    (z : (rawMixedSpace (M := 𝕌) 1 0).Carrier) :
    z ∈ (puncturedOpenBall γ hγ).domain.carrier ↔ z.1 0 ≠ 0 ∧ γ.val < Values.vfValueHom (z.1 0) := by
  change tupleRV z.1 ∈ (upperRayRV γ hγ).domain.carrier ↔ _
  rw [mem_upperRayRV]
  exact and_congr (not_congr (CanonicalRV.encodedRv_zero_iff (z.1 0))) Iff.rfl

/-- The punctured open unit ball has refined volume `a P`. -/
theorem volLogAbs_puncturedOpenBall (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) :
    volLogAbs (vfClass (puncturedOpenBall γ hγ)) = CoeffAlg.a Lunit * CoeffAlg.P Lunit := by
  rw [← volLogAbs_ray γ hγ]
  exact congrArg _ (nativeVFClass_bijection _ _ (puncturedBallIso γ hγ).symm)

end MotivicDuality.Section4
