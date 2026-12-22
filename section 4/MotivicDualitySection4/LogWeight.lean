import MotivicDualitySection2.BaseWeighted
import MotivicDualitySection4.GammaWeights

/-!
# The weight of a value-group set as an evaluation (Section 4.2)

The two Euler characteristics of a definable subset of `Γ ^ ℓ` are ring homomorphisms on the Grothendieck ring of the value group.
The weight `G_ℓ` of (4.6), with the value `a` of the open unit disc, therefore satisfies the conditions of a weight of Section 2:
additivity, multiplicativity, invariance under isomorphisms and translations, the value of a finite set, and the special relation.
This is the part of the proof of Proposition 4.1 which concerns the defining relations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section4

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm (Rloc Lunit)

open private gammaEuler_finite from MotivicDualitySection2.WeightedVolume

instance s4CoeffAlgFree : Module.Free Rloc (CoeffAlg Lunit) := inferInstance

/-! ### The Euler characteristics as ring homomorphisms -/

/-- An Euler characteristic on the Grothendieck ring of the value group. -/
def chiHom (kind : EulerKind) : GammaOrdinaryRing.Ring S_base →+* ℤ :=
  GammaOrdinaryEulerEvaluation.evaluation ambient.G.model00 GammaQE.gamma_piecewise_rational_affine
    ambient.G.uncountable.le ambient.G.saturated S_base small_S.1 small_S.2
    ambient.G.nontrivial_definable_gamma 1 kind

/-- A chart as a value-group piece. -/
def chartPiece {n : ℕ} (a : GammaOrdinaryCharts.Chart S_base n) : GammaGroundGammaPiece ambient.hc S_base n :=
  Section3GammaCodeBridge.native ambient.hc a.support a.support_definable

theorem chart_chartPiece {n : ℕ} (a : GammaOrdinaryCharts.Chart S_base n) :
    Section3GammaChartBridge.chart (chartPiece a) = a := rfl

theorem chiHom_class (kind : EulerKind) {n : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base n) :
    chiHom kind (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) = gammaEuler small_S kind I := by
  rw [chiHom, GammaOrdinaryEulerEvaluation.evaluation_class, one_pow, mul_one]
  rfl

theorem chiHom_finite (kind : EulerKind) {n : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base n)
    (hI : I.carrier.Finite) :
    chiHom kind (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) = I.carrier.ncard :=
  (chiHom_class kind I).trans (gammaEuler_finite small_S ambient.G.nontrivial_definable_gamma kind I hI)

/-- In degree zero the two Euler characteristics agree. -/
theorem chiHom_degreeZero (a : GammaOrdinaryCharts.Chart S_base 0) :
    chiHom .bounded (GammaOrdinaryRing.objectClass a) = chiHom .geometric (GammaOrdinaryRing.objectClass a) := by
  have h : (chartPiece a).carrier.Finite := (Set.subsingleton_of_subsingleton (α := Fin 0 → GammaU)).finite
  exact (chiHom_finite .bounded _ h).trans (chiHom_finite .geometric _ h).symm

/-! ### The weight -/

theorem gammaWeight_zero_zero (l : ℕ) : gammaWeight Lunit l 0 0 = 0 := by
  rw [gammaWeight_finite, Int.cast_zero, zero_mul]

/-- The weight `G_ℓ` as an invariant of value-group sets. -/
def logInvariant : GammaOrdinaryRing.Invariant S_base (CoeffAlg Lunit) where
  value n a := gammaWeight Lunit n (chiHom .bounded (GammaOrdinaryRing.objectClass a))
    (chiHom .geometric (GammaOrdinaryRing.objectClass a))
  unit := by
    rw [GammaOrdinaryRing.class_unit, map_one, map_one, gammaWeight_zero, Int.cast_one]
  product n m a b := by
    rw [GammaOrdinaryRing.class_product, map_mul, map_mul, add_comm n m]
    refine (gammaWeight_mul m n _ _ _ _ ?_ ?_).symm
    · rintro rfl; exact chiHom_degreeZero a
    · rintro rfl; exact chiHom_degreeZero b
  iso n a b f := by rw [GammaOrdinaryRing.class_iso f]
  empty n a ha := by rw [GammaOrdinaryRing.class_empty a ha, map_zero, map_zero, gammaWeight_zero_zero]
  scissor n a b c d h := by
    rw [← gammaWeight_add, ← gammaWeight_add, ← map_add, ← map_add, ← map_add, ← map_add,
      GammaOrdinaryRing.class_scissor a b c d h]

theorem chiHom_ray (kind : EulerKind) :
    chiHom kind (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart
      (gammaGroundGammaPositiveTail (hc := ambient.hc) (B := S_base)))) = kind.rayValue :=
  (chiHom_class kind _).trans (GammaOrdinarySpecialClasses.positiveRay_integral ambient.G.model00
    GammaQE.gamma_piecewise_rational_affine ambient.G.uncountable.le ambient.G.saturated
    S_base small_S.1 small_S.2 ambient.G.nontrivial_definable_gamma kind)

/-- The refined weight: `G_ℓ` on definable subsets of `Γ ^ ℓ`, and the value `a` in degree one. -/
def logWeight : GammaWeight (CoeffAlg Lunit) where
  weight := GammaOrdinaryRing.lift S_base logInvariant
  u := CoeffAlg.a Lunit
  translate {n} a d hd := by
    rw [GammaOrdinaryRing.lift_class, GammaOrdinaryRing.lift_class]
    have h (kind : EulerKind) : chiHom kind (GammaOrdinaryRing.objectClass
        (GammaOrdinaryTranslations.translatedChart S_base d hd a)) = chiHom kind (GammaOrdinaryRing.objectClass a) :=
      GammaOrdinaryTranslations.evaluation_translated ambient.G.model00
        GammaQE.gamma_piecewise_rational_affine ambient.G.uncountable.le ambient.G.saturated
        S_base small_S.1 small_S.2 ambient.G.nontrivial_definable_gamma _ kind d hd a
    change gammaWeight Lunit n _ _ = gammaWeight Lunit n _ _
    rw [h, h]
  points {n} I hI := by
    rw [GammaOrdinaryRing.lift_class]
    change gammaWeight Lunit n _ _ = _
    rw [chiHom_finite _ I hI, chiHom_finite _ I hI, gammaWeight_finite, Int.cast_natCast, map_sub, map_one]
    rfl
  u_unit := (CoeffAlg.aUnit Lunit).isUnit
  sigma := by
    rw [GammaOrdinaryRing.lift_class]
    change CoeffAlg.a Lunit - CoeffAlg.a Lunit * gammaWeight Lunit 1 _ _ - 1 = 0
    rw [chiHom_ray, chiHom_ray]
    change CoeffAlg.a Lunit - CoeffAlg.a Lunit * gammaWeight Lunit 1 0 (-1) - 1 = 0
    rw [gammaWeight_ray]
    linear_combination CoeffAlg.a_eq_one_add_a_mul_P (L := Lunit)

/-- (4.6): the weight of a definable subset of `Γ ^ ℓ` is `G_ℓ` of its two Euler characteristics. -/
theorem logWeight_w {n : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base n) :
    logWeight.w n I = gammaWeight Lunit n (gammaEuler small_S .bounded I) (gammaEuler small_S .geometric I) := by
  rw [← chiHom_class, ← chiHom_class]
  exact GammaOrdinaryRing.lift_class S_base logInvariant _

theorem gammaEuler_degreeZero (I : GammaGroundGammaPiece ambient.hc S_base 0) :
    gammaEuler small_S .bounded I = gammaEuler small_S .geometric I := by
  rw [← chiHom_class, ← chiHom_class]
  exact chiHom_degreeZero _

/-- The Euler characteristics of a bounded set agree. -/
theorem gammaEuler_of_domainBounded {n : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base n)
    (hI : GammaBoundedProducts.DomainBounded I.carrier) :
    gammaEuler small_S .bounded I = gammaEuler small_S .geometric I := by
  obtain ⟨β, hβ⟩ := hI
  refine chi_agree_on_bounded_support n _ β⁻¹ β ?_
  intro z hz i
  have hz' : z ∈ I.carrier := by
    by_contra hn
    exact hz (by simp [GammaIndicators.indicatorFamily, Section3GammaChartBridge.chart, hn])
  exact hβ z hz' i

/-- On a bounded set the second coefficient of (4.6) is zero. -/
theorem logWeight_agreesOnBounded : logWeight.AgreesOnBounded := by
  intro n I hI
  rw [logWeight_w, gammaWeight_bounded _ _ _ (gammaEuler_of_domainBounded I hI), GammaWeight.bounded_w, map_mul,
    map_intCast, map_pow]
  rfl

/-! ### The two specializations -/

/-- The bounded evaluation as a homomorphism of algebras. -/
def ebAlg : CoeffAlg Lunit →ₐ[Rloc] Rloc :=
  { CoeffAlg.eb Lunit with commutes' := fun _ => rfl }

/-- The geometric evaluation as a homomorphism of algebras. -/
def egAlg : CoeffAlg Lunit →ₐ[Rloc] Rloc :=
  { CoeffAlg.eg Lunit with commutes' := fun r => CoeffAlg.eg_ofR r }

theorem bounded_w_eq (n : ℕ) (I : GammaGroundGammaPiece ambient.hc S_base n) :
    GammaWeight.bounded.w n I = ebAlg (logWeight.w n I) := by
  rw [logWeight_w, GammaWeight.bounded_w]
  exact (eb_gammaWeight n _ _).symm

theorem bounded_u_eq : GammaWeight.bounded.u = ebAlg logWeight.u := rfl

theorem geometric_w_eq (n : ℕ) (I : GammaGroundGammaPiece ambient.hc S_base n) :
    GammaWeight.geometric.w n I = egAlg (logWeight.w n I) := by
  rw [logWeight_w, GammaWeight.geometric_w]
  refine (eg_gammaWeight n _ _ ?_).symm
  rintro rfl
  exact gammaEuler_degreeZero I

theorem geometric_u_eq : GammaWeight.geometric.u = egAlg logWeight.u := CoeffAlg.eg_a.symm

end MotivicDuality.Section4
