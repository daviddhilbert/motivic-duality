import MotivicDualitySection4.LogTensor
import MotivicDualitySection4.RadialBoundary

/-!
# Finite disjoint unions in the value group

An object of `Γ[ℓ]` is a finite disjoint union of definable subsets of `Γ ^ ℓ`. The Euler characteristics and the weight `G_ℓ` are
extended by addition. This file states (4.6), (4.7) and (4.8) for these objects; in (4.7) one radius serves for all pieces.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section4

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.EquivariantVariety DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.Closed (ambient)
open scoped TensorProduct

variable {k l : ℕ}

/-- The Euler characteristic of a finite disjoint union of definable subsets of `Γ ^ ℓ`. -/
def objectEuler (kind : EulerKind) (A : GammaGroundGammaObject ambient.hc S_base l) : ℤ :=
  ∑ i, gammaEuler small_S kind (A.piece i)

theorem objectEuler_single (kind : EulerKind) (I : GammaGroundGammaPiece ambient.hc S_base l) :
    objectEuler kind (GammaGroundGammaObject.single I) = gammaEuler small_S kind I :=
  Fin.sum_univ_one _

/-- The lift of a finite disjoint union is the sum of the lifts of its pieces. -/
theorem rvClass_rvLift (A : GammaGroundGammaObject ambient.hc S_base l) :
    rvClass A.rvLift = ∑ i, rvClass (GammaGroundGammaObject.single (A.piece i)).rvLift := by
  let g := Algebra.GrothendieckAddGroup.ofRingHom.comp (gammaGroundGammaToRVSemiring (hc := ambient.hc) (ground := S_base))
  let pieces (i : Fin A.tags) := gammaGroundGammaSemiringClass (GammaGroundGammaObject.single (A.piece i))
  have hg {n : ℕ} (B : GammaGroundGammaObject ambient.hc S_base n) : g (gammaGroundGammaSemiringClass B) = rvClass B.rvLift :=
    congrArg Algebra.GrothendieckAddGroup.of (gammaGroundGammaToRVSemiring_class B)
  rw [← hg, gammaGroundGammaSemiringClass_tag_sum A]
  change g.toAddMonoidHom (∑ i, pieces i) = _
  rw [_root_.map_sum g.toAddMonoidHom pieces Finset.univ]
  exact Finset.sum_congr rfl fun i _ => hg _

/-- (4.6) for a finite disjoint union: the sum of the weights of the pieces is `G_ℓ` of the two Euler characteristics of the union. -/
theorem sum_logWeight (A : GammaGroundGammaObject ambient.hc S_base l) :
    ∑ i, logWeight.w l (A.piece i) = gammaWeight Lunit l (objectEuler .bounded A) (objectEuler .geometric A) := by
  simp only [logWeight_w]
  cases l with
  | zero => simp [gammaWeight, objectEuler]
  | succ m => simp only [gammaWeight, objectEuler, Int.cast_sum, Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- The value of the lift of a finite disjoint union. -/
theorem absoluteWeighted_gammaObject (A : GammaGroundGammaObject ambient.hc S_base l) :
    absoluteWeighted logWeight (rvClass A.rvLift) =
      CoeffAlg.a Lunit ^ l * gammaWeight Lunit l (objectEuler .bounded A) (objectEuler .geometric A) := by
  rw [rvClass_rvLift, map_sum, ← sum_logWeight, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => absoluteWeighted_gamma logWeight _

/-- (4.7) for a finite disjoint union: one radius `R₀` serves for all pieces. -/
theorem radialBoundary_euler_object (A : GammaGroundGammaObject ambient.hc S_base l) :
    ∃ R₀ : GammaU, 1 < R₀ ∧ ∀ R, R₀ ≤ R →
      ∑ i, gammaEuler (small_radiusBase R) .geometric (radialBoundary (A.piece i) R) =
          objectEuler .bounded A - objectEuler .geometric A ∧
        ∑ i, gammaEuler (small_radiusBase R) .geometric (openBox (A.piece i) R) = objectEuler .geometric A := by
  choose r hr h using fun i => radialBoundary_euler (A.piece i)
  obtain ⟨R₁, h₁, -⟩ := radialBoundary_euler (I := gammaGroundGammaPositiveTail (hc := ambient.hc) (B := S_base))
  obtain ⟨R₂, h₂⟩ := (Set.finite_range r).bddAbove
  refine ⟨max R₁ R₂, h₁.trans_le (le_max_left _ _), fun R hR => ?_⟩
  have hi (i) : r i ≤ R := (h₂ ⟨i, rfl⟩).trans ((le_max_right _ _).trans hR)
  rw [objectEuler, objectEuler, ← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_congr rfl fun i _ => (h i R (hi i)).1, Finset.sum_congr rfl fun i _ => (h i R (hi i)).2⟩

variable {e : ℕ} {Λ : ResidueLabels e}

/-- (4.8) for a residue object and a finite disjoint union of definable subsets of `Γ ^ ℓ`. -/
theorem logEval_tensor_object (V : GammaGroundRESObject ambient.hc S_base k) (h : GammaGroundMap V.obj.domain Λ.toGammaGroundDefSet)
    (A : GammaGroundGammaObject ambient.hc S_base l) :
    logEval Λ (rvClass A.rvLift • labelledClass (residueObject V h)) =
      (CoeffAlg.a Lunit ^ (k + l) * gammaWeight Lunit l (objectEuler .bounded A) (objectEuler .geometric A)) •
        RefinedModule.of Lunit (RS.ofK0 (labelSpace e) (residueCls V h)) := by
  rw [rvClass_rvLift, Finset.sum_smul, map_sum, ← sum_logWeight, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [logEval_tensor, logWeight_w]

end MotivicDuality.Section4
