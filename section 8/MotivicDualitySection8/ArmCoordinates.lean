import MotivicDualitySection8.EscapingPoints
import MotivicDualitySection8.CyclicThree

/-!
# Coordinates on the cells

On the central cell the coordinates `X = x / s`, `Y = y / s`, with `s ^ 3 = t`, are integral and reduce to a point of
`{XY(X + Y) = 1}`. On an arm the ratio `u` of the two coordinates lies in a residue disc, on which `v = u(1 + u)` is a bijection onto the
maximal ideal, and the equation of the tube is `ξ³ v ≡ t` in leading terms. The same holds for the thickened tube, with `t` replaced by
`t ω³`; the joint shear of leading terms removes the dependence on `ω`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open Classical
open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open DiamondIntegral.Section2 (rv)
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3

/-! ### Hensel coordinates -/

/-- `u ↦ u(1 + u)` is a bijection of the maximal ideal. -/
theorem bijOn_hensel_zero : Set.BijOn (fun u : VFU => u * (1 + u)) {u | w u < 1} {v | w v < 1} := by
  have h (u : VFU) : cubic 1 u = u * (1 + u) := by simp only [cubic, one_mul]
  have h1 {z : VFU} (hz : w z < 1) : ∃! u, w u < 1 ∧ u * (1 + u) = z := by
    have h2 := existsUnique_arm (x := 1) (z := z) one_ne_zero (by rwa [map_one, one_pow])
    simpa only [map_one, h] using h2
  have hm {u : VFU} (hu : w u < 1) : w (u * (1 + u)) < 1 := by
    rw [map_mul, w.map_add_eq_of_lt_left (by rwa [map_one]), map_one, mul_one]
    exact hu
  exact ⟨fun u hu => hm hu, fun u hu u' hu' he => (h1 (hm hu')).unique ⟨hu, he⟩ ⟨hu', rfl⟩, fun v hv => (h1 hv).exists⟩

/-- `u ↦ u(1 + u)` is a bijection from `-1 + 𝔪` onto the maximal ideal. -/
theorem bijOn_hensel_neg_one : Set.BijOn (fun u : VFU => u * (1 + u)) {u | w (u + 1) < 1} {v | w v < 1} := by
  have h : Set.BijOn (fun u : VFU => -(u + 1)) {u | w (u + 1) < 1} {u | w u < 1} := by
    refine ⟨fun u hu => ?_, fun u _ u' _ he => ?_, fun v hv => ⟨-(v + 1), ?_, ?_⟩⟩
    · change w (-(u + 1)) < 1
      rwa [w.map_neg]
    · have he' : -(u + 1) = -(u' + 1) := he
      linear_combination -he'
    · change w (-(v + 1) + 1) < 1
      rw [show -(v + 1) + 1 = -v by ring, w.map_neg]
      exact hv
    · change -(-(v + 1) + 1) = v
      ring
  refine (bijOn_hensel_zero.comp h).congr fun u _ => ?_
  change -(u + 1) * (1 + -(u + 1)) = u * (1 + u)
  ring

/-! ### The arms -/

/-- With `x = ξ`, `y = ξ u`, the conditions `v(y) > v(x) > 0` and `rv f = rv τ` say that `u` is in the maximal ideal, that `ξ` has positive
value less than a third of that of `τ`, and that `rv (ξ³ v) = rv τ` for `v = u(1 + u)`. -/
theorem arm_iff {τ : VFU} (hτ : τ ≠ 0) (ξ u : VFU) :
    ((w ξ < 1 ∧ w (ξ * u) < w ξ) ∧ rv 𝕌 (cubic ξ (ξ * u)) = rv 𝕌 τ) ↔
      w u < 1 ∧ (w ξ < 1 ∧ w τ < w ξ ^ 3) ∧ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 τ := by
  have hc : cubic ξ (ξ * u) = ξ ^ 3 * (u * (1 + u)) := by
    simp only [cubic]
    ring
  rw [hc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hξ : 0 < w ξ := lt_of_le_of_lt zero_le h2
    have hu : w u < 1 := by
      rw [map_mul] at h2
      exact (mul_lt_iff_lt_one_right hξ).mp h2
    refine ⟨hu, ⟨h1, ?_⟩, h3⟩
    rw [← w_eq_of_rv hτ h3, map_mul, map_pow]
    exact mul_lt_of_lt_one_right (pow_pos hξ 3) (bijOn_hensel_zero.mapsTo hu)
  · rintro ⟨hu, ⟨h1, h2⟩, h3⟩
    have hξ : 0 < w ξ := zero_lt_iff.mpr fun h => by
      rw [h, zero_pow three_ne_zero] at h2
      exact not_lt_zero h2
    refine ⟨⟨h1, ?_⟩, h3⟩
    rw [map_mul]
    exact mul_lt_of_lt_one_right hξ hu

/-- The same for the direction `[1:-1]`, where `u + 1` is in the maximal ideal. -/
theorem arm_iff_neg_one {τ : VFU} (hτ : τ ≠ 0) (ξ u : VFU) :
    ((w ξ < 1 ∧ w (ξ + ξ * u) < w ξ) ∧ rv 𝕌 (cubic ξ (ξ * u)) = rv 𝕌 τ) ↔
      w (u + 1) < 1 ∧ (w ξ < 1 ∧ w τ < w ξ ^ 3) ∧ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 τ := by
  have h := arm_iff hτ ξ (-(u + 1))
  have h1 : ξ * -(u + 1) = -(ξ + ξ * u) := by ring
  have h2 : cubic ξ (ξ * -(u + 1)) = cubic ξ (ξ * u) := by
    simp only [cubic]
    ring
  have h3 : -(u + 1) * (1 + -(u + 1)) = u * (1 + u) := by ring
  rwa [h2, h1, h3, w.map_neg, w.map_neg] at h

theorem cubic_swap (x y : VFU) : cubic x y = cubic y x := by
  simp only [cubic]
  ring

/-- The cell of `A_o` in the direction `[1:0]`: `x = ξ`, `y = ξ u` with `u ∈ 𝔪`. -/
theorem mem_armOne_iff (ξ u : VFU) : ![ξ, ξ * u] ∈ armOne ↔
    w u < 1 ∧ (w ξ < 1 ∧ w tU < w ξ ^ 3) ∧ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 tU := arm_iff tU_ne_zero ξ u

/-- The cell of `A_o` in the direction `[0:1]`: `y = ξ`, `x = ξ u` with `u ∈ 𝔪`. -/
theorem mem_armTwo_iff (ξ u : VFU) : ![ξ * u, ξ] ∈ armTwo ↔
    w u < 1 ∧ (w ξ < 1 ∧ w tU < w ξ ^ 3) ∧ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 tU := by
  refine Iff.trans ?_ (arm_iff tU_ne_zero ξ u)
  rw [cubic_swap ξ]
  rfl

/-- The cell of `A_o` in the direction `[1:-1]`: `x = ξ`, `y = ξ u` with `u + 1 ∈ 𝔪`. -/
theorem mem_armThree_iff (ξ u : VFU) : ![ξ, ξ * u] ∈ armThree ↔
    w (u + 1) < 1 ∧ (w ξ < 1 ∧ w tU < w ξ ^ 3) ∧ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 tU := arm_iff_neg_one tU_ne_zero ξ u

theorem thickEquation_ne_zero {ω : VFU} (hω : ω ≠ 0) : tU * ω ^ 3 ≠ 0 := mul_ne_zero tU_ne_zero (pow_ne_zero 3 hω)

/-- The cells of the thickened tube in the three directions. -/
theorem mem_thickArmOne_iff (ξ u : VFU) {ω : VFU} (hω : ω ≠ 0) : ![ξ, ξ * u, ω] ∈ thickArmOne ↔
    w u < 1 ∧ (w ξ < 1 ∧ w (tU * ω ^ 3) < w ξ ^ 3) ∧ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 (tU * ω ^ 3) := by
  refine Iff.trans ?_ (arm_iff (thickEquation_ne_zero hω) ξ u)
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hω, h.2⟩⟩

theorem mem_thickArmTwo_iff (ξ u : VFU) {ω : VFU} (hω : ω ≠ 0) : ![ξ * u, ξ, ω] ∈ thickArmTwo ↔
    w u < 1 ∧ (w ξ < 1 ∧ w (tU * ω ^ 3) < w ξ ^ 3) ∧ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 (tU * ω ^ 3) := by
  refine Iff.trans ?_ (arm_iff (thickEquation_ne_zero hω) ξ u)
  rw [cubic_swap ξ]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hω, h.2⟩⟩

theorem mem_thickArmThree_iff (ξ u : VFU) {ω : VFU} (hω : ω ≠ 0) : ![ξ, ξ * u, ω] ∈ thickArmThree ↔
    w (u + 1) < 1 ∧ (w ξ < 1 ∧ w (tU * ω ^ 3) < w ξ ^ 3) ∧ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 (tU * ω ^ 3) := by
  refine Iff.trans ?_ (arm_iff_neg_one (thickEquation_ne_zero hω) ξ u)
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hω, h.2⟩⟩

/-! ### The central cells -/

/-- On the locus `v(x) = v(y) = v(x + y)`, `rv f = rv (σ³)`, the coordinates `x / σ` and `y / σ` are integral, and satisfy
`XY(X + Y) = 1` in the residue field. -/
theorem central_iff {σ : VFU} (hσ : σ ≠ 0) (x y : VFU) :
    ((w x = w y ∧ w (x + y) = w x) ∧ rv 𝕌 (cubic x y) = rv 𝕌 (σ ^ 3)) ↔
      ∃ X Y : 𝒪U, x = σ * X ∧ y = σ * Y ∧ IsLocalRing.residue 𝒪U (X * Y * (X + Y)) = 1 := by
  have hs : σ ^ 3 ≠ 0 := pow_ne_zero 3 hσ
  have hwσ : w σ ≠ 0 := w.ne_zero_iff.mpr hσ
  have hcub (X Y : VFU) : cubic (σ * X) (σ * Y) = σ ^ 3 * cubic X Y := by
    simp only [cubic]
    ring
  have hrv (r : VFU) : rv 𝕌 (σ ^ 3 * r) = rv 𝕌 (σ ^ 3) ↔ w (r - 1) < 1 := by
    rw [rv_eq_iff hs, show σ ^ 3 * r - σ ^ 3 = σ ^ 3 * (r - 1) by ring, map_mul]
    exact mul_lt_iff_lt_one_right (zero_lt_iff.mpr (w.ne_zero_iff.mpr hs))
  have hres (X Y : 𝒪U) : IsLocalRing.residue 𝒪U (X * Y * (X + Y)) = 1 ↔ w (cubic (X : VFU) Y - 1) < 1 := by
    rw [← map_one (IsLocalRing.residue 𝒪U), ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_𝒪U_iff,
      ← map_one Values.vfValueHom, val_lt_iff, map_one]
    rfl
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : w x = w σ := by
      have h5 : w x ^ 3 = w σ ^ 3 := by rw [← w_central h1 h2, w_eq_of_rv hs h3, map_pow]
      exact (pow_left_inj₀ zero_le zero_le three_ne_zero).mp h5
    have hx : x / σ ∈ 𝒪U := by rw [mem_integers, map_div₀, h4, div_self hwσ]
    have hy : y / σ ∈ 𝒪U := by rw [mem_integers, map_div₀, ← h1, h4, div_self hwσ]
    have hx' : σ * (x / σ) = x := mul_div_cancel₀ _ hσ
    have hy' : σ * (y / σ) = y := mul_div_cancel₀ _ hσ
    refine ⟨⟨x / σ, hx⟩, ⟨y / σ, hy⟩, hx'.symm, hy'.symm, (hres _ _).mpr ?_⟩
    rw [← hrv, ← hcub]
    change rv 𝕌 (cubic (σ * (x / σ)) (σ * (y / σ))) = _
    rw [hx', hy']
    exact h3
  · rintro ⟨X, Y, rfl, rfl, h⟩
    have hu := (hres X Y).mp h
    have h1 : w (cubic (X : VFU) Y) = 1 := by
      rw [show cubic (X : VFU) Y = 1 + (cubic (X : VFU) Y - 1) by ring, w.map_add_eq_of_lt_left (by rwa [map_one]), map_one]
    have hX : w (X : VFU) ≤ 1 := (mem_integers _).mp X.2
    have hY : w (Y : VFU) ≤ 1 := (mem_integers _).mp Y.2
    have hXY : w ((X : VFU) + Y) ≤ 1 := (w.map_add _ _).trans (max_le hX hY)
    have h2 : w (X : VFU) * w (Y : VFU) * w ((X : VFU) + Y) = 1 := by rw [← map_mul, ← map_mul]; exact h1
    have hX1 : w (X : VFU) = 1 := le_antisymm hX (by
      rw [← h2, mul_assoc]
      exact mul_le_of_le_one_right' (mul_le_one' hY hXY))
    have hY1 : w (Y : VFU) = 1 := le_antisymm hY (by
      rw [← h2, mul_comm (w (X : VFU)), mul_assoc]
      exact mul_le_of_le_one_right' (mul_le_one' hX hXY))
    have hXY1 : w ((X : VFU) + Y) = 1 := by rwa [hX1, hY1, one_mul, one_mul] at h2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [map_mul, map_mul, hX1, hY1]
    · rw [← mul_add, map_mul, map_mul, hX1, hXY1]
    · rw [hcub, hrv]
      exact hu

/-- The central cell of `A_o`: `x = s X`, `y = s Y` with `s ^ 3 = t`. -/
theorem mem_centralCell_iff {s : VFU} (hs : s ^ 3 = tU) (x y : VFU) : ![x, y] ∈ centralCell ↔
    ∃ X Y : 𝒪U, x = s * X ∧ y = s * Y ∧ IsLocalRing.residue 𝒪U (X * Y * (X + Y)) = 1 := by
  rw [← central_iff (ne_zero_of_pow_eq hs) x y, hs]
  rfl

/-- The central cell of the thickened tube: `x = s ω X`, `y = s ω Y` with `s ^ 3 = t`. -/
theorem mem_thickCentral_iff {s : VFU} (hs : s ^ 3 = tU) (x y : VFU) {ω : VFU} (hω : ω ≠ 0) : ![x, y, ω] ∈ thickCentral ↔
    w (s * ω) < 1 ∧ ∃ X Y : 𝒪U, x = s * ω * X ∧ y = s * ω * Y ∧ IsLocalRing.residue 𝒪U (X * Y * (X + Y)) = 1 := by
  have h0 : s * ω ≠ 0 := mul_ne_zero (ne_zero_of_pow_eq hs) hω
  have h1 : (s * ω) ^ 3 = tU * ω ^ 3 := by rw [mul_pow, hs]
  have h2 := central_iff h0 x y
  rw [h1] at h2
  rw [← h2]
  have h3 (h : (w x = w y ∧ w (x + y) = w x) ∧ rv 𝕌 (cubic x y) = rv 𝕌 (tU * ω ^ 3)) : w x = w (s * ω) := by
    have h5 : w x ^ 3 = w (s * ω) ^ 3 := by rw [← w_central h.1.1 h.1.2, w_eq_of_rv (thickEquation_ne_zero hω) h.2, ← h1, map_pow]
    exact (pow_left_inj₀ zero_le zero_le three_ne_zero).mp h5
  constructor
  · intro h
    have h4 : (w x = w y ∧ w (x + y) = w x) ∧ rv 𝕌 (cubic x y) = rv 𝕌 (tU * ω ^ 3) := ⟨h.1.2, h.2.2⟩
    exact ⟨h3 h4 ▸ h.1.1, h4⟩
  · rintro ⟨h, h4⟩
    exact ⟨⟨(h3 h4).symm ▸ h, h4.1⟩, hω, h4.2⟩

/-- The range of the radius on `A_o`: `0 < max |x|, |y| < 1` and `max(|x|, |y|)³ ≥ |t|`, that is `0 < r ≤ 1/3`, with equality on the central
cell. -/
theorem radius_range {p : Fin 2 → VFU} (h : p ∈ nearOrigin) :
    (p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 0) ∧ max (w (p 0)) (w (p 1)) < 1 ∧ w tU ≤ max (w (p 0)) (w (p 1)) ^ 3 ∧
      (p ∈ centralCell ↔ max (w (p 0)) (w (p 1)) ^ 3 = w tU) := by
  have h0 : w (cubic (p 0) (p 1)) = w tU := w_eq_of_rv tU_ne_zero h.2
  have hne : cubic (p 0) (p 1) ≠ 0 := w.ne_zero_iff.mp (h0 ▸ w_tU_pos.ne')
  have hle : w (cubic (p 0) (p 1)) ≤ max (w (p 0)) (w (p 1)) ^ 3 := by
    rw [cubic, map_mul, map_mul, pow_succ, pow_two]
    exact mul_le_mul' (mul_le_mul' (le_max_left _ _) (le_max_right _ _)) (w.map_add _ _)
  refine ⟨⟨left_ne_zero_of_mul (left_ne_zero_of_mul hne), right_ne_zero_of_mul (left_ne_zero_of_mul hne), right_ne_zero_of_mul hne⟩,
    max_lt h.1.1 h.1.2, h0 ▸ hle, ⟨fun hc => ?_, fun he => ?_⟩⟩
  · rw [← hc.1.1, max_self, ← w_central hc.1.1 hc.1.2, h0]
  · have h1 : p ∈ centralCell ∨ p ∈ armOne ∪ (armTwo ∪ armThree) := by rwa [nearOrigin_eq] at h
    refine h1.resolve_right ?_
    have ha {x y : VFU} (hxy : w y < w x) (hc : w (cubic x y) = w tU) (he : w x ^ 3 = w tU) : False := by
      rw [w_cubic hxy, ← he, pow_succ (w x) 2] at hc
      exact (mul_lt_mul_of_pos_left hxy (pow_pos (lt_of_le_of_lt zero_le hxy) 2)).ne hc
    rintro (h2 | h2 | h2)
    · exact ha h2.1.2 h0 (by rwa [max_eq_left h2.1.2.le] at he)
    · exact ha h2.1.2 ((congrArg w (cubic_swap _ _)).trans h0) (by rwa [max_eq_right h2.1.2.le] at he)
    · have h3 : cubic (p 0) (-(p 0 + p 1)) = cubic (p 0) (p 1) := by
        simp only [cubic]
        ring
      refine ha (x := p 0) (y := -(p 0 + p 1)) (by rw [w.map_neg]; exact h2.1.2) (by rw [h3]; exact h0) ?_
      rwa [← w_eq_of_add_lt h2.1.2, max_self] at he

/-! ### The shear on the group of leading terms -/

/-- The group of leading terms of nonzero elements. -/
abbrev LeadingTerms : Type := VFUˣ ⧸ 𝒪U.principalUnitGroup

/-- The leading term of a nonzero element. -/
abbrev lead (x : VFUˣ) : LeadingTerms := QuotientGroup.mk x

theorem lead_eq_iff (x y : VFUˣ) : lead x = lead y ↔ rv 𝕌 (x : VFU) = rv 𝕌 (y : VFU) := by
  rw [eq_comm, QuotientGroup.eq, rv_eq_iff y.ne_zero, ValuationSubring.mem_principalUnitGroup_iff]
  have h : 𝒪U.valuation (((y⁻¹ * x : VFUˣ) : VFU) - 1) < 1 ↔ w (((y⁻¹ * x : VFUˣ) : VFU) - 1) < 1 :=
    (Valuation.isEquiv_iff_val_lt_one.mp (Valuation.isEquiv_valuation_valuationSubring w)).symm
  have h1 : (x : VFU) - y = y * (((y⁻¹ * x : VFUˣ) : VFU) - 1) := by
    rw [mul_sub, mul_one, ← Units.val_mul, mul_inv_cancel_left]
  rw [h, h1, map_mul]
  exact (mul_lt_iff_lt_one_right (zero_lt_iff.mpr (w.ne_zero_iff.mpr y.ne_zero))).symm

/-- The shear `(α, β, ω) ↦ (α, α³ β ω⁻³, ω)` of leading terms takes the equation `rv (ξ³ v) = rv (t ω³)` to: the middle coordinate is
`rv t`. -/
theorem jointShear_lead (ξ v ω t : VFUˣ) :
    rv 𝕌 ((ξ : VFU) ^ 3 * v) = rv 𝕌 ((t : VFU) * (ω : VFU) ^ 3) ↔ (jointShear (lead ξ, lead v, lead ω)).2.1 = lead t := by
  rw [← jointShear_equation]
  exact (lead_eq_iff (ξ ^ 3 * v) (t * ω ^ 3)).symm

end MotivicDuality.Section8
