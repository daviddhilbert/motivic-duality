import MotivicDualitySection8.ArmCoordinates
import MotivicDualitySection8.CyclicThree
import MotivicDualitySection8.ValueCells

/-!
# Geometry of the cells and of the thickened tube

The derivative of the coordinate `v = u(1 + u)` and the value of `v` on an arm, the radius of the points of the thickened tube, the shear of leading
terms read on the coordinates of an arm, the product decomposition `B₃ ≅ C₃ × (1 + 𝔪)` as an explicit bijection of points, the quadrant form of
the cone of values, and the smoothness of `f` outside the origin.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section7
open Classical MvPolynomial
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6 (rv_eq_iff_value_close)
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Milnor (piV)
open DiamondIntegral.Section8.PuiseuxValues (one_lt_uniformizerValue)

/-! ### The Hensel coordinate -/

/-- Nonzero complex constants have value zero. -/
theorem w_constant {z : ℂ} (hz : z ≠ 0) : w (algebraMap ℂ VFU z) = 1 := by
  have h (z : ℂ) : w (algebraMap ℂ VFU z) ≤ 1 := (mem_integers _).mp (algebraMap ℂ 𝒪U z).2
  refine le_antisymm (h z) ?_
  have h1 : w (algebraMap ℂ VFU z) * w (algebraMap ℂ VFU z⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hz, map_one, map_one]
  rw [← h1]
  exact mul_le_of_le_one_right' (h z⁻¹)

theorem w_two : w (2 : VFU) = 1 := by
  have h := w_constant (two_ne_zero (α := ℂ))
  rwa [map_ofNat] at h

/-- The derivative `1 + 2u` of `v = u(1 + u)` reduces to `1` on `𝔪` and to `-1` on `-1 + 𝔪`. -/
theorem hensel_derivative (u : VFU) : (w u < 1 → w ((1 + 2 * u) - 1) < 1) ∧ (w (u + 1) < 1 → w ((1 + 2 * u) - -1) < 1) := by
  constructor <;> intro h
  · rwa [show 1 + 2 * u - 1 = 2 * u by ring, map_mul, w_two, one_mul]
  · rwa [show 1 + 2 * u - -1 = 2 * (u + 1) by ring, map_mul, w_two, one_mul]

/-- On an arm the value of `v` is `v(t) - 3 v(ξ)`. -/
theorem w_hensel_coordinate {ξ v τ : VFU} (hτ : τ ≠ 0) (h : rv 𝕌 (ξ ^ 3 * v) = rv 𝕌 τ) : w v = w τ / w ξ ^ 3 := by
  have h1 : w ξ ^ 3 * w v = w τ := by
    rw [← map_pow, ← map_mul]
    exact w_eq_of_rv hτ h
  have h2 : w ξ ^ 3 ≠ 0 := left_ne_zero_of_mul (h1 ▸ w.ne_zero_iff.mpr hτ)
  exact (eq_div_iff h2).mpr ((mul_comm _ _).trans h1)

/-- On the arm along the line `y = 0` over `x ≠ 0`, `y ↦ f(x, y)` is a bijection of `𝔪`, with derivative a unit. -/
theorem bijOn_branch {x : VFU} (hx : w x = 1) : Set.BijOn (fun y => cubic x y) {y | w y < 1} {z | w z < 1} ∧
    ∀ y, w y < 1 → w (x ^ 2 + 2 * x * y) = 1 := by
  have hx0 : x ≠ 0 := w.ne_zero_iff.mp (hx ▸ one_ne_zero)
  have h1 {z : VFU} (hz : w z < 1) : ∃! y, w y < 1 ∧ cubic x y = z := by
    have h2 := existsUnique_arm hx0 (z := z) (by rwa [hx, one_pow])
    simpa only [hx] using h2
  have hm {y : VFU} (hy : w y < 1) : w (cubic x y) < 1 := by
    rw [w_cubic (hx.symm ▸ hy), hx, one_pow, one_mul]
    exact hy
  refine ⟨⟨fun y hy => hm hy, fun y hy y' hy' he => (h1 (hm hy')).unique ⟨hy, he⟩ ⟨hy', rfl⟩, fun z hz => (h1 hz).exists⟩, fun y hy => ?_⟩
  have h3 : w (2 * x * y) < w (x ^ 2) := by rwa [map_mul, map_mul, map_pow, w_two, hx, one_pow, one_mul, one_mul]
  rw [w.map_add_eq_of_lt_left h3, map_pow, hx, one_pow]

/-! ### The radius on the thickened tube -/

/-- On the thickened tube none of `x`, `y`, `x + y` vanishes, `v(ω) > -1/3`, and `0 < r ≤ v(ω) + 1/3`, with equality exactly on the central
cell. -/
theorem thick_radius_range {p : Fin 3 → VFU} (h : p ∈ thickOrigin) :
    (p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 0) ∧ w (tU * p 2 ^ 3) < 1 ∧
      max (w (p 0)) (w (p 1)) < 1 ∧ w (tU * p 2 ^ 3) ≤ max (w (p 0)) (w (p 1)) ^ 3 ∧
      (p ∈ thickCentral ↔ max (w (p 0)) (w (p 1)) ^ 3 = w (tU * p 2 ^ 3)) := by
  have hτ : tU * p 2 ^ 3 ≠ 0 := mul_ne_zero tU_ne_zero (pow_ne_zero 3 h.2.1)
  have h0 : w (cubic (p 0) (p 1)) = w (tU * p 2 ^ 3) := w_eq_of_rv hτ h.2.2
  have hne : cubic (p 0) (p 1) ≠ 0 := w.ne_zero_iff.mp (h0 ▸ w.ne_zero_iff.mpr hτ)
  have hle : w (cubic (p 0) (p 1)) ≤ max (w (p 0)) (w (p 1)) ^ 3 := by
    rw [cubic, map_mul, map_mul, pow_succ, pow_two]
    exact mul_le_mul' (mul_le_mul' (le_max_left _ _) (le_max_right _ _)) (w.map_add _ _)
  have hlt : max (w (p 0)) (w (p 1)) < 1 := max_lt h.1.1 h.1.2
  refine ⟨⟨left_ne_zero_of_mul (left_ne_zero_of_mul hne), right_ne_zero_of_mul (left_ne_zero_of_mul hne), right_ne_zero_of_mul hne⟩,
    (h0 ▸ hle).trans_lt (pow_lt_one₀ zero_le hlt three_ne_zero), hlt, h0 ▸ hle, ⟨fun hc => ?_, fun he => ?_⟩⟩
  · have hc' : w (p 0) = w (p 1) ∧ w (p 0 + p 1) = w (p 0) := ⟨hc.1.2.1, hc.1.2.2⟩
    rw [← hc'.1, max_self, ← w_central hc'.1 hc'.2, h0]
  · have ha {x y : VFU} (hxy : w y < w x) (hc : w (cubic x y) = w (tU * p 2 ^ 3)) (he : w x ^ 3 = w (tU * p 2 ^ 3)) : False := by
      rw [w_cubic hxy, ← he, pow_succ (w x) 2] at hc
      exact (mul_lt_mul_of_pos_left hxy (pow_pos (lt_of_le_of_lt zero_le hxy) 2)).ne hc
    rcases cell_cases (p 0) (p 1) with h1 | h1 | h1 | ⟨h1, h2⟩
    · exact ⟨⟨h.1.1, h1⟩, h.2⟩
    · exact (ha h1 h0 (by rwa [max_eq_left h1.le] at he)).elim
    · exact (ha h1 ((congrArg w (cubic_swap _ _)).trans h0) (by rwa [max_eq_right h1.le] at he)).elim
    · have h3 : cubic (p 0) (-(p 0 + p 1)) = cubic (p 0) (p 1) := by
        simp only [cubic]
        ring
      refine (ha (x := p 0) (y := -(p 0 + p 1)) (by rw [w.map_neg]; exact h2) (by rw [h3]; exact h0) ?_).elim
      rwa [← h1, max_self] at he

/-! ### The shear on the coordinates of an arm -/

/-- For `ω = 1` the shear is `(α, β) ↦ (α, α³ β)`. -/
theorem jointShear_one {G : Type*} [CommGroup G] (α β : G) : jointShear (α, β, 1) = (α, α ^ 3 * β, 1) := by
  rw [jointShear_apply, one_pow, inv_one, mul_one]

/-- The leading terms of `(ξ, v, ω)`, where `v = u(1 + u)`, are taken by the shear to those of `(ξ, f(ξ, ξu) ω⁻³, ω)`: the coordinate change
`(x, y, ω) ↦ (x, f(x, y) ω⁻³, ω)` of the cell induces the shear. -/
theorem jointShear_arm (ξ ω v z : VFUˣ) (u : VFU) (hv : (v : VFU) = u * (1 + u)) (hz : (z : VFU) * (ω : VFU) ^ 3 = cubic ξ (ξ * u)) :
    jointShear (lead ξ, lead v, lead ω) = (lead ξ, lead z, lead ω) := by
  have h : ξ ^ 3 * v * (ω ^ 3)⁻¹ = z := by
    rw [mul_inv_eq_iff_eq_mul]
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hz, hv]
    simp only [cubic]
    ring
  rw [jointShear_apply]
  exact Prod.ext rfl (Prod.ext (congrArg lead h) rfl)

/-! ### The product with the principal units -/

/-- A principal unit has exactly one principal cube root. -/
theorem principal_cubeRoot {a : VFU} (ha : w (a - 1) < 1) : ∃! h : VFU, w (h - 1) < 1 ∧ h ^ 3 = a := by
  have _ : IsAlgClosed VFU := VFAlgClosed.isAlgClosed_vfType
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ ^ 2 + ζ + 1 = 0 := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) two_pos
    exact ⟨(r - 1) / 2, by linear_combination hr / 4⟩
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  let c : VFU := algebraMap ℂ VFU ζ
  have hc : c ^ 2 + c + 1 = 0 := by
    have h := congrArg (algebraMap ℂ VFU) hζ
    simpa only [map_add, map_pow, map_one, map_zero] using h
  have hc3 : c ^ 3 = 1 := by linear_combination (c - 1) * hc
  have hwc : w c = 1 := w_constant hζ0
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq a three_pos
  have hprod : (q - 1) * (q - c) * (q - c ^ 2) = a - 1 := by
    linear_combination hq + (-q ^ 2 + q * c) * hc - hc3
  have hex : ∃ h : VFU, w (h - 1) < 1 ∧ h ^ 3 = a := by
    by_cases h1 : w (q - 1) < 1
    · exact ⟨q, h1, hq⟩
    by_cases h2 : w (q - c) < 1
    · refine ⟨q * c ^ 2, ?_, by rw [mul_pow, hq, ← pow_mul, mul_comm 2 3, pow_mul, hc3, one_pow, mul_one]⟩
      rw [show q * c ^ 2 - 1 = (q - c) * c ^ 2 by linear_combination hc3, map_mul, map_pow, hwc, one_pow, mul_one]
      exact h2
    · refine ⟨q * c, ?_, by rw [mul_pow, hq, hc3, mul_one]⟩
      rw [show q * c - 1 = (q - c ^ 2) * c by linear_combination hc3, map_mul, hwc, mul_one]
      by_contra h3
      rw [← hprod, map_mul, map_mul] at ha
      exact absurd ha (not_lt.mpr (one_le_mul (one_le_mul (not_lt.mp h1) (not_lt.mp h2)) (not_lt.mp h3)))
  obtain ⟨h, h1, h2⟩ := hex
  refine ⟨h, ⟨h1, h2⟩, fun h' ⟨h1', h2'⟩ => ?_⟩
  have h3 : (h' - h) * (h' ^ 2 + h' * h + h ^ 2) = 0 := by linear_combination h2' - h2
  refine sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right fun h4 => ?_)
  have h5 : (3 : VFU) = -((h' - 1) * (h' + 1) + (h' - 1) * h + (h - 1) + (h - 1) * (h + 1)) := by linear_combination h4
  have h6 : w (3 : VFU) = 1 := by
    have h := w_constant (three_ne_zero (α := ℂ))
    rwa [map_ofNat] at h
  have hu {h : VFU} (hh : w (h - 1) < 1) : w h ≤ 1 := by
    have := w.map_add (h - 1) 1
    rw [sub_add_cancel, map_one] at this
    exact this.trans (max_le hh.le le_rfl)
  have hu' {h : VFU} (hh : w (h - 1) < 1) : w (h + 1) ≤ 1 := (w.map_add h 1).trans (max_le (hu hh) (map_one w).le)
  have h7 : w (3 : VFU) < 1 := by
    rw [h5, w.map_neg]
    refine w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ ?_) h1) ?_
    · rw [map_mul]
      exact mul_lt_one_of_lt_of_le h1' (hu' h1')
    · rw [map_mul]
      exact mul_lt_one_of_lt_of_le h1' (hu h1)
    · rw [map_mul]
      exact mul_lt_one_of_lt_of_le h1 (hu' h1)
  exact h7.ne h6

/-- The points `(x, y, ω)` of `B₃` over the integral points where `f` reduces to zero. -/
def thickPoints : Set (Fin 3 → VFU) :=
  {p | (w (p 0) ≤ 1 ∧ w (p 1) ≤ 1 ∧ w (cubic (p 0) (p 1)) < 1) ∧ p 2 ≠ 0 ∧ rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 (tU * p 2 ^ 3)}

/-- The points `(x, y, ω)` of `C₃`: those of `B₃` with `xy(x + y) = t ω³`. -/
def cyclicPoints : Set (Fin 3 → VFU) :=
  {p | (w (p 0) ≤ 1 ∧ w (p 1) ≤ 1 ∧ w (cubic (p 0) (p 1)) < 1) ∧ p 2 ≠ 0 ∧ cubic (p 0) (p 1) = tU * p 2 ^ 3}

/-- For each point of `B₃` there is exactly one principal unit `h` with `f = t (ω h)³`. -/
theorem thickPoints_root {p : Fin 3 → VFU} (hp : p ∈ thickPoints) :
    ∃! h : VFU, w (h - 1) < 1 ∧ cubic (p 0) (p 1) = tU * (p 2 * h) ^ 3 := by
  have hτ : tU * p 2 ^ 3 ≠ 0 := mul_ne_zero tU_ne_zero (pow_ne_zero 3 hp.2.1)
  have h1 : w (cubic (p 0) (p 1) / (tU * p 2 ^ 3) - 1) < 1 := by
    have h2 := (rv_eq_iff hτ).mp hp.2.2
    rw [show cubic (p 0) (p 1) / (tU * p 2 ^ 3) - 1 = (cubic (p 0) (p 1) - tU * p 2 ^ 3) / (tU * p 2 ^ 3) by
      rw [sub_div, div_self hτ], map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.mpr (w.ne_zero_iff.mpr hτ))).mpr h2
  have h3 (h : VFU) : h ^ 3 = cubic (p 0) (p 1) / (tU * p 2 ^ 3) ↔ cubic (p 0) (p 1) = tU * (p 2 * h) ^ 3 := by
    rw [eq_div_iff hτ, mul_pow, eq_comm, show h ^ 3 * (tU * p 2 ^ 3) = tU * (p 2 ^ 3 * h ^ 3) by ring]
  simpa only [h3] using principal_cubeRoot h1

/-- `((x, y, ω'), h) ↦ (x, y, ω' h⁻¹)` is a bijection from `C₃ × (1 + 𝔪)` onto `B₃`; the coordinates `x`, `y`, hence the specialization, are
unchanged. -/
theorem bijOn_thickPoints : Set.BijOn (fun q : (Fin 3 → VFU) × VFU => (![q.1 0, q.1 1, q.1 2 * q.2⁻¹] : Fin 3 → VFU))
    (cyclicPoints ×ˢ {h | w (h - 1) < 1}) thickPoints := by
  have hne {h : VFU} (hh : w (h - 1) < 1) : h ≠ 0 := by
    rintro rfl
    rw [zero_sub, w.map_neg, map_one] at hh
    exact lt_irrefl _ hh
  have hmaps : Set.MapsTo (fun q : (Fin 3 → VFU) × VFU => (![q.1 0, q.1 1, q.1 2 * q.2⁻¹] : Fin 3 → VFU))
      (cyclicPoints ×ˢ {h | w (h - 1) < 1}) thickPoints := by
    rintro ⟨p, h⟩ ⟨⟨h1, h2, h3⟩, hh⟩
    have hh0 := hne hh
    have h4 : p 2 * h⁻¹ ≠ 0 := mul_ne_zero h2 (inv_ne_zero hh0)
    refine ⟨h1, h4, ?_⟩
    change rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 (tU * (p 2 * h⁻¹) ^ 3)
    have h5 : cubic (p 0) (p 1) = tU * (p 2 * h⁻¹) ^ 3 * h ^ 3 := by
      rw [h3, mul_assoc, ← mul_pow, mul_assoc, inv_mul_cancel₀ hh0, mul_one]
    have hτ : tU * (p 2 * h⁻¹) ^ 3 ≠ 0 := mul_ne_zero tU_ne_zero (pow_ne_zero 3 h4)
    rw [rv_eq_iff hτ, h5, show tU * (p 2 * h⁻¹) ^ 3 * h ^ 3 - tU * (p 2 * h⁻¹) ^ 3 =
      tU * (p 2 * h⁻¹) ^ 3 * ((h - 1) * (h ^ 2 + h + 1)) by ring, map_mul w (tU * (p 2 * h⁻¹) ^ 3), map_mul w (h - 1)]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr (w.ne_zero_iff.mpr hτ)) (mul_lt_one_of_lt_of_le hh ?_)
    have h6 : w h ≤ 1 := by
      have := w.map_add (h - 1) 1
      rw [sub_add_cancel, map_one] at this
      exact this.trans (max_le hh.le le_rfl)
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ h6)) (map_one w).le)
    rw [map_pow]
    exact pow_le_one₀ zero_le h6
  refine ⟨hmaps, ?_, ?_⟩
  · rintro ⟨p, h⟩ ⟨hp, hh⟩ ⟨p', h'⟩ ⟨hp', hh'⟩ he
    have e0 : p 0 = p' 0 := congrFun he 0
    have e1 : p 1 = p' 1 := congrFun he 1
    have e2 : p 2 * h⁻¹ = p' 2 * h'⁻¹ := congrFun he 2
    have hq : (![p 0, p 1, p 2 * h⁻¹] : Fin 3 → VFU) ∈ thickPoints := hmaps (Set.mk_mem_prod hp hh)
    have h1 : h = h' := by
      refine (thickPoints_root hq).unique ⟨hh, ?_⟩ ⟨hh', ?_⟩
      · change cubic (p 0) (p 1) = tU * (p 2 * h⁻¹ * h) ^ 3
        rw [mul_assoc, inv_mul_cancel₀ (hne hh), mul_one]
        exact hp.2.2
      · change cubic (p 0) (p 1) = tU * (p 2 * h⁻¹ * h') ^ 3
        rw [e2, mul_assoc, inv_mul_cancel₀ (hne hh'), mul_one, e0, e1]
        exact hp'.2.2
    subst h1
    refine Prod.ext ?_ rfl
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact mul_right_cancel₀ (inv_ne_zero (hne hh)) e2
  · intro p hp
    obtain ⟨h, hh, he⟩ := (thickPoints_root hp).exists
    refine ⟨(![p 0, p 1, p 2 * h], h), ⟨⟨hp.1, mul_ne_zero hp.2.1 (hne hh), he⟩, hh⟩, ?_⟩
    change ![p 0, p 1, p 2 * h * h⁻¹] = p
    rw [mul_assoc, mul_inv_cancel₀ (hne hh), mul_one, vec_three]

/-! ### The values on the cells -/

private theorem exists_of_disc {τ ξ : VFU} (hξ : ξ ≠ 0) {A : Set VFU}
    (hA : Set.BijOn (fun u : VFU => u * (1 + u)) A {v | w v < 1}) :
    (∃ u, u ∈ A ∧ (w ξ < 1 ∧ w τ < w ξ ^ 3) ∧ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 τ) ↔ w ξ < 1 ∧ w τ < w ξ ^ 3 := by
  refine ⟨fun ⟨_, _, h, _⟩ => h, fun h => ?_⟩
  have h1 : w (τ / ξ ^ 3) < 1 := by
    rw [map_div₀, map_pow]
    exact (div_lt_one₀ (pow_pos (zero_lt_iff.mpr (w.ne_zero_iff.mpr hξ)) 3)).mpr h.2
  obtain ⟨u, hu, he⟩ := hA.surjOn h1
  refine ⟨u, hu, h, congrArg (rv 𝕌) ?_⟩
  exact (congrArg (ξ ^ 3 * ·) he).trans (mul_div_cancel₀ _ (pow_ne_zero 3 hξ))

private theorem exists_coordinate {ξ : VFU} (hξ : ξ ≠ 0) (p : VFU → Prop) : (∃ y, p y) ↔ ∃ u, p (ξ * u) :=
  ⟨fun ⟨y, hy⟩ => ⟨y / ξ, by rwa [mul_div_cancel₀ _ hξ]⟩, fun ⟨u, hu⟩ => ⟨_, hu⟩⟩

/-- The interval `(0, 1/3)` is the set of values of the long coordinate on each arm of `A_o`. -/
theorem valueInterval_image {ξ : VFU} (hξ : ξ ≠ 0) : (![valueOf ξ hξ] ∈ valueInterval ↔ ∃ y, ![ξ, y] ∈ armOne) ∧
    (![valueOf ξ hξ] ∈ valueInterval ↔ ∃ x, ![x, ξ] ∈ armTwo) ∧ (![valueOf ξ hξ] ∈ valueInterval ↔ ∃ y, ![ξ, y] ∈ armThree) := by
  simp only [mem_valueInterval_iff hξ]
  refine ⟨?_, ?_, ?_⟩
  · rw [exists_coordinate hξ, ← exists_of_disc hξ bijOn_hensel_zero]
    exact exists_congr fun u => (mem_armOne_iff ξ u).symm
  · rw [exists_coordinate hξ, ← exists_of_disc hξ bijOn_hensel_zero]
    exact exists_congr fun u => (mem_armTwo_iff ξ u).symm
  · rw [exists_coordinate hξ, ← exists_of_disc hξ bijOn_hensel_neg_one]
    exact exists_congr fun u => (mem_armThree_iff ξ u).symm

/-- The cone `Q` is the set of values of `(ω, ξ)` on each arm of `B_{3,o}`. -/
theorem valueCone_image {ω ξ : VFU} (hω : ω ≠ 0) (hξ : ξ ≠ 0) :
    (![valueOf ω hω, valueOf ξ hξ] ∈ valueCone ↔ ∃ y, ![ξ, y, ω] ∈ thickArmOne) ∧
      (![valueOf ω hω, valueOf ξ hξ] ∈ valueCone ↔ ∃ x, ![x, ξ, ω] ∈ thickArmTwo) ∧
      (![valueOf ω hω, valueOf ξ hξ] ∈ valueCone ↔ ∃ y, ![ξ, y, ω] ∈ thickArmThree) := by
  simp only [mem_valueCone_iff hω hξ]
  refine ⟨?_, ?_, ?_⟩
  · rw [exists_coordinate hξ, ← exists_of_disc hξ bijOn_hensel_zero]
    exact exists_congr fun u => (mem_thickArmOne_iff ξ u hω).symm
  · rw [exists_coordinate hξ, ← exists_of_disc hξ bijOn_hensel_zero]
    exact exists_congr fun u => (mem_thickArmTwo_iff ξ u hω).symm
  · rw [exists_coordinate hξ, ← exists_of_disc hξ bijOn_hensel_neg_one]
    exact exists_congr fun u => (mem_thickArmThree_iff ξ u hω).symm

/-- The ray `H` is the set of values of `ω` on the central cell of `B_{3,o}`. -/
theorem valueRay_image {ω : VFU} (hω : ω ≠ 0) : ![valueOf ω hω] ∈ valueRay ↔ ∃ x y, ![x, y, ω] ∈ thickCentral := by
  obtain ⟨s, hs⟩ := exists_cubeRoot
  rw [mem_valueRay_iff hs hω]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 2 : ℂ) three_pos
    let X : 𝒪U := algebraMap ℂ 𝒪U b
    refine ⟨s * ω * X, s * ω * X, (mem_thickCentral_iff hs _ _ hω).mpr ⟨h, X, X, rfl, rfl, ?_⟩⟩
    have h1 : X * X * (X + X) = 1 := by
      have h2 : b * b * (b + b) = 1 := by linear_combination 2 * hb
      simpa only [map_mul, map_add, map_one] using congrArg (algebraMap ℂ 𝒪U) h2
    rw [h1, map_one]
  · rintro ⟨x, y, h⟩
    exact ((mem_thickCentral_iff hs x y hω).mp h).1

/-- Every element of the value group is the value of a nonzero element. -/
theorem valueOf_surjective (γ : GammaU) : ∃ (x : VFU) (hx : x ≠ 0), valueOf x hx = γ := by
  obtain ⟨x, hx⟩ := DiamondIntegral.Section2.vfValue_surjective γ.val
  have h0 : x ≠ 0 := fun h => γ.property (hx.symm.trans ((DiamondIntegral.Section2.vfValue_eq_infinity_iff x).mpr h))
  exact ⟨x, h0, Subtype.ext hx⟩

private theorem image_one {A : Set (Fin 1 → GammaU)} {p : VFU → VFU → Prop} (h : ∀ (ξ : VFU) (hξ : ξ ≠ 0), ![valueOf ξ hξ] ∈ A ↔ ∃ y, p ξ y) :
    A = {z | ∃ (ξ : VFU) (hξ : ξ ≠ 0) (y : VFU), p ξ y ∧ z = ![valueOf ξ hξ]} := by
  ext z
  constructor
  · intro hz
    obtain ⟨ξ, hξ, he⟩ := valueOf_surjective (z 0)
    have he' : z = ![valueOf ξ hξ] := by
      funext i
      rw [Subsingleton.elim i 0]
      exact he.symm
    obtain ⟨y, hy⟩ := (h ξ hξ).mp (he' ▸ hz)
    exact ⟨ξ, hξ, y, hy, he'⟩
  · rintro ⟨ξ, hξ, y, hy, rfl⟩
    exact (h ξ hξ).mpr ⟨y, hy⟩

private theorem image_two {A : Set (Fin 2 → GammaU)} {p : VFU → VFU → VFU → Prop}
    (h : ∀ (ω ξ : VFU) (hω : ω ≠ 0) (hξ : ξ ≠ 0), ![valueOf ω hω, valueOf ξ hξ] ∈ A ↔ ∃ y, p ω ξ y) :
    A = {z | ∃ (ω ξ : VFU) (hω : ω ≠ 0) (hξ : ξ ≠ 0) (y : VFU), p ω ξ y ∧ z = ![valueOf ω hω, valueOf ξ hξ]} := by
  ext z
  constructor
  · intro hz
    obtain ⟨ω, hω, h0⟩ := valueOf_surjective (z 0)
    obtain ⟨ξ, hξ, h1⟩ := valueOf_surjective (z 1)
    have he : z = ![valueOf ω hω, valueOf ξ hξ] := by
      funext i
      fin_cases i
      · exact h0.symm
      · exact h1.symm
    obtain ⟨y, hy⟩ := (h ω ξ hω hξ).mp (he ▸ hz)
    exact ⟨ω, ξ, hω, hξ, y, hy, he⟩
  · rintro ⟨ω, ξ, hω, hξ, y, hy, rfl⟩
    exact (h ω ξ hω hξ).mpr ⟨y, hy⟩

/-- The interval is the image of each arm of `A_o` under the value of the long coordinate. -/
theorem valueInterval_eq_image :
    valueInterval = {z | ∃ (ξ : VFU) (hξ : ξ ≠ 0) (y : VFU), ![ξ, y] ∈ armOne ∧ z = ![valueOf ξ hξ]} ∧
      valueInterval = {z | ∃ (ξ : VFU) (hξ : ξ ≠ 0) (x : VFU), ![x, ξ] ∈ armTwo ∧ z = ![valueOf ξ hξ]} ∧
      valueInterval = {z | ∃ (ξ : VFU) (hξ : ξ ≠ 0) (y : VFU), ![ξ, y] ∈ armThree ∧ z = ![valueOf ξ hξ]} :=
  ⟨image_one fun _ hξ => (valueInterval_image hξ).1, image_one fun _ hξ => (valueInterval_image hξ).2.1,
    image_one fun _ hξ => (valueInterval_image hξ).2.2⟩

/-- The ray is the image of the central cell of `B_{3,o}` under the value of `ω`. -/
theorem valueRay_eq_image : valueRay = {z | ∃ (ω : VFU) (hω : ω ≠ 0) (x : VFU), (∃ y, ![x, y, ω] ∈ thickCentral) ∧ z = ![valueOf ω hω]} :=
  image_one fun _ hω => valueRay_image hω

/-- The cone is the image of each arm of `B_{3,o}` under the values of `ω` and of the long coordinate. -/
theorem valueCone_eq_image :
    valueCone = {z | ∃ (ω ξ : VFU) (hω : ω ≠ 0) (hξ : ξ ≠ 0) (y : VFU), ![ξ, y, ω] ∈ thickArmOne ∧ z = ![valueOf ω hω, valueOf ξ hξ]} ∧
      valueCone = {z | ∃ (ω ξ : VFU) (hω : ω ≠ 0) (hξ : ξ ≠ 0) (x : VFU), ![x, ξ, ω] ∈ thickArmTwo ∧ z = ![valueOf ω hω, valueOf ξ hξ]} ∧
      valueCone = {z | ∃ (ω ξ : VFU) (hω : ω ≠ 0) (hξ : ξ ≠ 0) (y : VFU), ![ξ, y, ω] ∈ thickArmThree ∧ z = ![valueOf ω hω, valueOf ξ hξ]} :=
  ⟨image_two fun _ _ hω hξ => (valueCone_image hω hξ).1, image_two fun _ _ hω hξ => (valueCone_image hω hξ).2.1,
    image_two fun _ _ hω hξ => (valueCone_image hω hξ).2.2⟩

/-- The arm equation in terms of leading terms. -/
theorem lead_arm_equation (ξ v : VFUˣ) : rv 𝕌 ((ξ : VFU) ^ 3 * v) = rv 𝕌 tU ↔ lead ξ ^ 3 * lead v = lead (Units.mk0 tU tU_ne_zero) :=
  (lead_eq_iff (ξ ^ 3 * v) (Units.mk0 tU tU_ne_zero)).symm

/-! ### The cone of values -/

/-- With `a = 1/3`, the map `(γ, r) ↦ (r, γ + a - r)` is a bijection from `Q` onto the open quadrant. -/
theorem bijOn_valueCone {a : GammaU} (ha : a ^ 3 = piV ambient) :
    Set.BijOn (fun z : Fin 2 → GammaU => ![z 1, z 0 * a / z 1]) valueCone {z | 1 < z 0 ∧ 1 < z 1} := by
  have hlt {x y : GammaU} : x ^ 3 < y ^ 3 ↔ x < y := (pow_left_strictMono three_ne_zero).lt_iff_lt
  have hmem (z : Fin 2 → GammaU) : z ∈ valueCone ↔ 1 < z 1 ∧ z 1 < z 0 * a := by
    change 1 < piV ambient * z 0 ^ 3 ∧ 1 < z 1 ∧ z 1 ^ 3 < piV ambient * z 0 ^ 3 ↔ _
    have h1 : piV ambient * z 0 ^ 3 = (z 0 * a) ^ 3 := by rw [mul_pow, ha, mul_comm]
    rw [h1, hlt]
    exact ⟨fun h => h.2, fun h => ⟨one_lt_pow' (h.1.trans h.2) three_ne_zero, h⟩⟩
  refine ⟨fun z hz => ?_, fun z _ z' _ he => ?_, fun q hq => ⟨![q 0 * q 1 / a, q 0], ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (hmem z).mp hz
    exact ⟨h1, one_lt_div'.mpr h2⟩
  · have e0 : z 1 = z' 1 := congrFun he 0
    have e1 : z 0 * a / z 1 = z' 0 * a / z' 1 := congrFun he 1
    rw [e0] at e1
    funext i
    fin_cases i
    · exact mul_right_cancel (div_left_injective e1)
    · exact e0
  · refine (hmem _).mpr ⟨hq.1, ?_⟩
    change q 0 < q 0 * q 1 / a * a
    rw [div_mul_cancel]
    exact lt_mul_of_one_lt_right' _ hq.2
  · funext i
    fin_cases i
    · rfl
    · change q 0 * q 1 / a * a / q 0 = q 1
      rw [div_mul_cancel, mul_div_cancel_left]

/-! ### Smoothness outside the origin -/

/-- The two partial derivatives of `f` vanish together only at the origin. -/
theorem triplePoly_smooth {F : Type} [Field F] [Algebra ℂ F] (a : Fin 2 → F) :
    (aeval a (pderiv 0 triplePoly) = 0 ∧ aeval a (pderiv 1 triplePoly) = 0) ↔ a 0 = 0 ∧ a 1 = 0 := by
  have h0 : aeval a (pderiv 0 triplePoly) = a 1 * (2 * a 0 + a 1) := by
    simp [triplePoly]
    ring
  have h1 : aeval a (pderiv 1 triplePoly) = a 0 * (a 0 + 2 * a 1) := by
    simp [triplePoly]
    ring
  have h3 : (3 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap ℂ F)).mpr (three_ne_zero (α := ℂ))
    rwa [map_ofNat] at h
  rw [h0, h1]
  constructor
  · rintro ⟨e0, e1⟩
    rcases mul_eq_zero.mp e0 with h | h <;> rcases mul_eq_zero.mp e1 with h' | h'
    · exact ⟨h', h⟩
    · rw [h, mul_zero, add_zero] at h'
      exact ⟨h', h⟩
    · rw [h', mul_zero, zero_add] at h
      exact ⟨h', h⟩
    · have h4 : a 0 = 0 := by
        apply mul_left_cancel₀ h3
        linear_combination 2 * h - h'
      refine ⟨h4, ?_⟩
      rw [h4, mul_zero, zero_add] at h
      exact h
  · rintro ⟨e0, e1⟩
    simp [e0, e1]

end MotivicDuality.Section8
