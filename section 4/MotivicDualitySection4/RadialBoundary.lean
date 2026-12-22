import MotivicDualitySection2.RelativeEvaluation
import «section 4».GammaBoxStabilization

/-!
# The radial boundary of a value-group set (4.7)

For a definable subset `C` of `Γ ^ n` and a radius `R`, the radial boundary `∂_R C` is the set of points of `C` of maximal absolute
value `R`. For all sufficiently large `R` its geometric Euler characteristic is `χ_b(C) - χ_g(C)`, and the part of `C` in the open box
of radius `R` has the geometric Euler characteristic of `C`. The value group is written multiplicatively, so the absolute value of
`γ` is at most `R` when `R⁻¹ ≤ γ ≤ R`.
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

variable {n : ℕ}

/-- The base with the radius `R` named. -/
abbrev radiusBase (R : GammaU) : Base (M := 𝕌) := GammaBoxStabilization.radiusBase S_base R

theorem small_radiusBase (R : GammaU) : SmallBase (radiusBase R) :=
  ⟨small_S.1, GammaParameterExtension.finite_gamma_extension_small ambient.G.uncountable.le S_base small_S.2 ![R]⟩

/-- The points of maximal absolute value `R`. -/
def radialBoundarySet (C : Set (Fin n → GammaU)) (R : GammaU) : Set (Fin n → GammaU) :=
  {x | x ∈ C ∧ (∀ i, R⁻¹ ≤ x i ∧ x i ≤ R) ∧ ∃ i, x i = R ∨ x i = R⁻¹}

/-- The points of the open box of radius `R`. -/
def openBoxSet (C : Set (Fin n → GammaU)) (R : GammaU) : Set (Fin n → GammaU) :=
  {x | x ∈ C ∧ ∀ i, R⁻¹ < x i ∧ x i < R}

/-- The radial boundary is the closed-box part minus the open-box part. -/
private theorem boundary_eq_closed_sdiff_open (C : Set (Fin n → GammaU)) (R : GammaU) :
    radialBoundarySet C R = {x | x ∈ C ∧ ∀ i, R⁻¹ ≤ x i ∧ x i ≤ R} \ openBoxSet C R := by
  ext x
  change (x ∈ C ∧ (∀ i, R⁻¹ ≤ x i ∧ x i ≤ R) ∧ ∃ i, x i = R ∨ x i = R⁻¹) ↔
    (x ∈ C ∧ ∀ i, R⁻¹ ≤ x i ∧ x i ≤ R) ∧ ¬ (x ∈ C ∧ ∀ i, R⁻¹ < x i ∧ x i < R)
  constructor
  · rintro ⟨hx, hb, i, hi | hi⟩
    · exact ⟨⟨hx, hb⟩, fun ho => (ho.2 i).2.ne hi⟩
    · exact ⟨⟨hx, hb⟩, fun ho => (ho.2 i).1.ne hi.symm⟩
  · rintro ⟨⟨hx, hb⟩, ho⟩
    refine ⟨hx, hb, ?_⟩
    by_contra he
    apply ho
    refine ⟨hx, fun i => ⟨?_, ?_⟩⟩
    · exact lt_of_le_of_ne (hb i).1 (fun hi => he ⟨i, Or.inr hi.symm⟩)
    · exact lt_of_le_of_ne (hb i).2 (fun hi => he ⟨i, Or.inl hi⟩)

open GammaOrderLogic GammaRelationLogic GammaDefinableMaps GammaMapOrder

/-- Naming a radius preserves definability of the original set. -/
private theorem piece_definable_radiusBase (I : GammaGroundGammaPiece ambient.hc S_base n) (R : GammaU) :
    GammaDefinable (radiusBase R) I.carrier :=
  GammaBaseExtension.gammaRelation_extend S_base (Set.range ![R])
    ((Section3GammaCodeBridge.native_iff (hc := ambient.hc) I.carrier).mp I.definable)

/-- A definable unary condition restricts each coordinate of a finite tuple. -/
private theorem coordinate_box_definable (B : Base (M := 𝕌)) (P : GammaU → Prop)
    (hP : GammaDefinable B {z : Fin 1 → GammaU | P (z 0)}) :
    GammaDefinable B {x : Fin n → GammaU | ∀ i, P (x i)} := by
  have h := GammaQuantifierLogic.finite_iInter_definable_base B
    (fun i : Fin n => {x : Fin n → GammaU | P (x i)})
    (fun i => preimage_definable_base B _ hP (fun _ => i))
  simpa only [Set.iInter_ofPred] using h

/-- The closed-box part is definable once the radius is named. -/
private theorem closed_box_definable (I : GammaGroundGammaPiece ambient.hc S_base n) (R : GammaU) :
    GammaDefinable (radiusBase R) {x | x ∈ I.carrier ∧ ∀ i, R⁻¹ ≤ x i ∧ x i ≤ R} :=
  inter_definable_base _ _ _ (piece_definable_radiusBase I R)
    (coordinate_box_definable _ (fun t => R⁻¹ ≤ t ∧ t ≤ R) (GammaSymmetricTruncation.interval_definable _ R
      (GammaBoxStabilization.radius_name S_base R)))

/-- The open-box part is definable once the radius is named. -/
private theorem open_box_definable (I : GammaGroundGammaPiece ambient.hc S_base n) (R : GammaU) :
    GammaDefinable (radiusBase R) (openBoxSet I.carrier R) := by
  let B := radiusBase R
  have hR := constant_definable (n := 1) B R (GammaBoxStabilization.radius_name S_base R)
  have hp := projection_definable B (0 : Fin 1)
  have hlo := lt_maps_definable B _ _ (inverse_definable B _ hR) hp
  have hhi := lt_maps_definable B _ _ hp hR
  exact inter_definable_base _ _ _ (piece_definable_radiusBase I R)
    (coordinate_box_definable B (fun t => R⁻¹ < t ∧ t < R) (inter_definable_base B _ _ hlo hhi))

/-- The radial boundary `∂_R C`, definable over the base with `R` named. -/
def radialBoundary (I : GammaGroundGammaPiece ambient.hc S_base n) (R : GammaU) :
    GammaGroundGammaPiece ambient.hc (radiusBase R) n where
  carrier := radialBoundarySet I.carrier R
  definable := by
    apply (Section3GammaCodeBridge.native_iff (hc := ambient.hc) (B := radiusBase R) _).mpr
    rw [boundary_eq_closed_sdiff_open]
    exact inter_definable_base _ _ _ (closed_box_definable I R)
      (GammaRelationLogic.complement_definable_base _ _ (open_box_definable I R))

/-- The part of `C` in the open box of radius `R`, definable over the base with `R` named. -/
def openBox (I : GammaGroundGammaPiece ambient.hc S_base n) (R : GammaU) :
    GammaGroundGammaPiece ambient.hc (radiusBase R) n where
  carrier := openBoxSet I.carrier R
  definable := (Section3GammaCodeBridge.native_iff (hc := ambient.hc) (B := radiusBase R) _).mpr
    (open_box_definable I R)

open GammaRadius GammaRadiusProfiles GammaDefinableEuler GammaHigherPushforward
open GammaIndicators GammaIteratedIntegral EulerFunction

/-- A radius greater than one is a strict bound exactly on the corresponding open box. -/
private theorem radius_lt_iff (x : Fin n → GammaU) (R : GammaU) (hR : 1 < R) :
    radius n x < R ↔ ∀ i, R⁻¹ < x i ∧ x i < R := by
  constructor
  · intro h i
    exact ⟨(inv_lt_inv_iff.mpr h).trans_le (radius_bounds n x i).1, (radius_bounds n x i).2.trans_lt h⟩
  · intro h
    induction n with
    | zero => exact hR
    | succ n ih =>
      apply max_lt
      · exact max_lt (h 0).2 (by simpa only [inv_inv] using inv_lt_inv_iff.mpr (h 0).1)
      · exact ih (Fin.tail x) (fun i => h i.succ)

/-- Above radius one, the radial boundary is the radius fibre within the set. -/
private theorem boundary_eq_radius_fibre (C : Set (Fin n → GammaU)) (R : GammaU) (hR : 1 < R) :
    radialBoundarySet C R = {x | radius n x = R ∧ x ∈ C} := by
  rw [boundary_eq_closed_sdiff_open]
  ext x
  change ((x ∈ C ∧ ∀ i, R⁻¹ ≤ x i ∧ x i ≤ R) ∧ ¬ (x ∈ C ∧ ∀ i, R⁻¹ < x i ∧ x i < R)) ↔
    radius n x = R ∧ x ∈ C
  rw [← radius_le_iff n x R hR.le, ← radius_lt_iff x R hR]
  constructor
  · rintro ⟨⟨hx, hle⟩, hnot⟩
    exact ⟨hle.antisymm (le_of_not_gt (fun h => hnot ⟨hx, h⟩)), hx⟩
  · rintro ⟨he, hx⟩
    exact ⟨⟨hx, he.le⟩, fun h => h.2.ne he⟩

/-- For a step function vanishing below a bound, its eventual value is the bounded integral minus the geometric integral. -/
private theorem upper_tail_eq_euler_difference {Γ : Type*} [LinearOrder Γ] [DenselyOrdered Γ]
    [NoMinOrder Γ] [NoMaxOrder Γ] [AddCommGroup Γ] (g : EulerFunction .geometric Γ) (a : Γ)
    (hg : ∀ x < a, g x = 0) :
    ∃ b : Γ, ∀ r, b ≤ r → g r =
      totalEuler .bounded (changeKind .geometric .bounded g) - totalEuler .geometric g := by
  let v := (coefficientEquiv .geometric).symm g
  let S := v.2.1.support ∪ v.2.2.support
  obtain ⟨l, hl⟩ := S.bddBelow
  obtain ⟨u, hu⟩ := S.bddAbove
  obtain ⟨x, hx⟩ := exists_lt (min a l)
  have hv : v.1 = 0 := by
    rw [← stepEval_below v x (fun y hy => (hx.trans_le (min_le_right a l)).trans_le (hl hy)),
      coefficients_eval]
    exact hg x (hx.trans_le (min_le_left a l))
  obtain ⟨b, hb⟩ := exists_gt u
  refine ⟨b, fun r hr => ?_⟩
  rw [← coefficients_eval .geometric g r]
  rw [stepEval_above v r (fun y hy => (hu hy).trans_lt (hb.trans_le hr)),
    totalEuler_coefficients .bounded, changeKind_coefficients, totalEuler_coefficients .geometric]
  change v.1 + coefficientSum v.2.2 =
    EulerKind.bounded.lineValue * v.1 + coefficientSum v.2.1 + EulerKind.bounded.rayValue * coefficientSum v.2.2 -
      (EulerKind.geometric.lineValue * v.1 + coefficientSum v.2.1 + EulerKind.geometric.rayValue * coefficientSum v.2.2)
  simp [hv, EulerKind.rayValue, sub_eq_add_neg, add_comm]

/-- The closed-box integral is the sum of the boundary and open-box integrals. -/
private theorem integrate_box_split (I : GammaGroundGammaPiece ambient.hc S_base n) (R : GammaU) (hR : 1 ≤ R) :
    integrateAll ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated (radiusBase R)
      (small_radiusBase R).1 (small_radiusBase R).2 .geometric n
      (GammaBoxStabilization.boxTruncation S_base
        (indicatorFamily S_base I.carrier (Section3GammaChartBridge.chart I).support_definable) R) =
    gammaEuler (small_radiusBase R) .geometric (radialBoundary I R) +
      gammaEuler (small_radiusBase R) .geometric (openBox I R) := by
  unfold gammaEuler
  rw [← map_add]
  congr 1
  apply Subtype.ext
  funext x
  rw [GammaBoxStabilization.boxTruncation_eval _ _ _ hR]
  change (if ∀ i, R⁻¹ ≤ x i ∧ x i ≤ R then (if x ∈ I.carrier then (1 : ℤ) else 0) else 0) =
    (if x ∈ radialBoundarySet I.carrier R then 1 else 0) + (if x ∈ openBoxSet I.carrier R then 1 else 0)
  rw [boundary_eq_closed_sdiff_open]
  by_cases hx : x ∈ I.carrier
  · by_cases ho : ∀ i, R⁻¹ < x i ∧ x i < R
    · have hc (i : Fin n) : R⁻¹ ≤ x i ∧ x i ≤ R := ⟨(ho i).1.le, (ho i).2.le⟩
      simp [openBoxSet, hx, ho, hc]
    · by_cases hc : ∀ i, R⁻¹ ≤ x i ∧ x i ≤ R <;> simp [openBoxSet, hx, ho, hc]
  · simp [openBoxSet, hx]

/-- (4.7): for all sufficiently large `R`, the geometric Euler characteristic of the radial boundary is `χ_b(C) - χ_g(C)`, and that of
the part in the open box is `χ_g(C)`. -/
theorem radialBoundary_euler (I : GammaGroundGammaPiece ambient.hc S_base n) :
    ∃ R₀ : GammaU, 1 < R₀ ∧ ∀ R, R₀ ≤ R →
      gammaEuler (small_radiusBase R) .geometric (radialBoundary I R) =
          gammaEuler small_S .bounded I - gammaEuler small_S .geometric I ∧
        gammaEuler (small_radiusBase R) .geometric (openBox I R) = gammaEuler small_S .geometric I := by
  let f := indicatorFamily S_base I.carrier (Section3GammaChartBridge.chart I).support_definable
  let profile (k : EulerKind) := (radiusProfile ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated
    S_base small_S.1 small_S.2 k n f).val
  let g := profile .geometric
  have hprofile_eval (r : GammaU) : g (toPaperGamma r) =
      integrateAll ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated
        (radiusBase r) (small_radiusBase r).1 (small_radiusBase r).2 .geometric n
        (fibreFamily S_base (radius n) (radius_graph_definable S_base n) f r) :=
    pushforward_eval ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated
      S_base small_S.1 small_S.2 .geometric _ _ f r
  have hlow (t : PaperGamma (M := 𝕌)) (ht : t < 0) : g t = 0 := by
    obtain ⟨r, rfl⟩ := toPaperGamma.surjective t
    change r < 1 at ht
    have hfibre : fibreFamily S_base (radius n) (radius_graph_definable S_base n) f r = 0 := by
      apply Subtype.ext
      funext x
      rw [fibreFamily_eval]
      exact ite_eq_right (ne_of_gt (ht.trans_le (one_le_radius n x)))
    rw [hprofile_eval, hfibre, map_zero]
  have htotal (k : EulerKind) : totalEuler k (profile k) = gammaEuler small_S k I :=
    pushforward_integral ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated
      S_base small_S.1 small_S.2 k GammaQE.gamma_piecewise_rational_affine ambient.G.nontrivial_definable_gamma _ _ f
  obtain ⟨a, ha⟩ := upper_tail_eq_euler_difference g 0 hlow
  have hchange : changeKind .geometric .bounded g = profile .bounded :=
    radiusProfile_changeKind ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated
      S_base small_S.1 small_S.2 .geometric .bounded n f
  obtain ⟨b, hb, hbox⟩ := GammaBoxStabilization.box_stabilization ambient.G.model00
    GammaQE.gamma_piecewise_rational_affine ambient.G.uncountable.le ambient.G.saturated
    S_base small_S.1 small_S.2 ambient.G.nontrivial_definable_gamma n f
  refine ⟨max b (toPaperGamma.symm a), hb.trans_le (le_max_left _ _), fun R hR => ?_⟩
  have hbR := (le_max_left b (toPaperGamma.symm a)).trans hR
  have hpos := hb.trans_le hbR
  have haR : a ≤ toPaperGamma R := by
    have h := (toPaperGamma_le _ _).mpr ((le_max_right b (toPaperGamma.symm a)).trans hR)
    simpa only [Equiv.apply_symm_apply] using h
  have hboundary : g (toPaperGamma R) = gammaEuler (small_radiusBase R) .geometric (radialBoundary I R) := by
    rw [hprofile_eval]
    apply congrArg (integrateAll ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated
      (radiusBase R) (small_radiusBase R).1 (small_radiusBase R).2 .geometric n)
    apply Subtype.ext
    funext x
    rw [fibreFamily_eval]
    change (if radius n x = R then (if x ∈ I.carrier then (1 : ℤ) else 0) else 0) =
      (if x ∈ radialBoundarySet I.carrier R then 1 else 0)
    rw [boundary_eq_radius_fibre I.carrier R hpos]
    by_cases hx : radius n x = R <;> simp [hx]
  have htail := ha (toPaperGamma R) haR
  have htotal_g : totalEuler .geometric g = gammaEuler small_S .geometric I := htotal .geometric
  rw [hboundary, hchange, htotal .bounded, htotal_g] at htail
  have hsplit := (hbox R hbR).symm.trans (integrate_box_split I R hpos.le)
  change gammaEuler small_S .bounded I = _ at hsplit
  exact ⟨htail, by omega⟩

end MotivicDuality.Section4
