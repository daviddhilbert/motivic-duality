import MotivicDualitySection8.TubeVolumes

/-!
# The part of the thickened cyclic tube of order three over the origin

`thickOrigin` is the set of the triples `(x, y, ω)` with `x`, `y` in the maximal ideal, `ω ≠ 0` and `rv (xy(x + y)) = rv (t ω³)`. It is cut into
a central cell and three arms, in the same way as `nearOrigin`.

* On the central cell the coordinates `x / ω`, `y / ω` identify it with the product of the central cell of `nearOrigin` and the punctured disc
  `3 v(ω) > -1`.
* On the arm along `y = 0`, the Hensel coordinate `z = xy(x + y)` and the monomial change `(z, x, ω) ↦ (z ω⁻³, x, ω)` leave the equation
  `rv z = rv t` and the range `{0 < v(x) < v(ω) + 1/3}`, which is the product of two punctured discs in the coordinates `(x, ω / x)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section4
open Classical
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section8.Hm (Rloc Lunit)

/-- The part over the origin of the thickened cyclic tube of order three of `xy(x + y)`. -/
def thickOrigin : Set (Fin 3 → VFU) :=
  {p | (w (p 0) < 1 ∧ w (p 1) < 1) ∧ p 2 ≠ 0 ∧ rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 (tU * p 2 ^ 3)}

/-- The central cell. -/
def thickCentral : Set (Fin 3 → VFU) :=
  {p | (w (p 0) < 1 ∧ w (p 0) = w (p 1) ∧ w (p 0 + p 1) = w (p 0)) ∧ p 2 ≠ 0 ∧ rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 (tU * p 2 ^ 3)}

/-- The arm along `y = 0`. -/
def thickArmOne : Set (Fin 3 → VFU) :=
  {p | (w (p 0) < 1 ∧ w (p 1) < w (p 0)) ∧ p 2 ≠ 0 ∧ rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 (tU * p 2 ^ 3)}

/-- The arm along `x = 0`. -/
def thickArmTwo : Set (Fin 3 → VFU) :=
  {p | (w (p 1) < 1 ∧ w (p 0) < w (p 1)) ∧ p 2 ≠ 0 ∧ rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 (tU * p 2 ^ 3)}

/-- The arm along `x + y = 0`. -/
def thickArmThree : Set (Fin 3 → VFU) :=
  {p | (w (p 0) < 1 ∧ w (p 0 + p 1) < w (p 0)) ∧ p 2 ≠ 0 ∧ rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 (tU * p 2 ^ 3)}

theorem thickEquation_def : Def {p : Fin 3 → VFU | p 2 ≠ 0 ∧ rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 (tU * p 2 ^ 3)} := by
  refine Def.and ?_ ?_
  · exact ((def_eq (Z 2) 0).not).congr fun z => by
      change ¬ tval _ z.1 = tval _ z.1 ↔ _
      rw [tval_Z, tval_zero]
      rfl
  · exact (def_rv (cubicPolyAt 0 1) (T * Z 2 ^ 3)).congr fun z => by
      change rv 𝕌 (tval _ z.1) = rv 𝕌 (tval _ z.1) ↔ _
      simp only [tval_mul, tval_add, tval_Z, tval_T, tval_pow]
      rfl

theorem thickOrigin_def : Def thickOrigin :=
  ((def_lt' (Z 0) 1 _ (by simp)).and (def_lt' (Z 1) 1 _ (by simp))).inter thickEquation_def

theorem thickCentral_def : Def thickCentral :=
  ((def_lt' (Z 0) 1 _ (by simp)).and ((def_eq' (Z 0) (Z 1) _ (by simp)).and (def_eq' (Z 0 + Z 1) (Z 0) _ (by simp)))).inter thickEquation_def

theorem thickArmOne_def : Def thickArmOne :=
  ((def_lt' (Z 0) 1 _ (by simp)).and (def_lt' (Z 1) (Z 0) _ (by simp))).inter thickEquation_def

theorem thickArmTwo_def : Def thickArmTwo :=
  ((def_lt' (Z 1) 1 _ (by simp)).and (def_lt' (Z 0) (Z 1) _ (by simp))).inter thickEquation_def

theorem thickArmThree_def : Def thickArmThree :=
  ((def_lt' (Z 0) 1 _ (by simp)).and (def_lt' (Z 0 + Z 1) (Z 0) _ (by simp))).inter thickEquation_def

theorem thickOrigin_eq : thickOrigin = thickCentral ∪ (thickArmOne ∪ (thickArmTwo ∪ thickArmThree)) := by
  ext p
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    rcases cell_cases (p 0) (p 1) with h1 | h1 | h1 | h1
    · exact Or.inl ⟨⟨hx, h1⟩, h⟩
    · exact Or.inr (Or.inl ⟨⟨hx, h1⟩, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨hy, h1⟩, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨hx, h1.2⟩, h⟩))
  · rintro (⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩)
    · exact ⟨⟨h1.1, h1.2.1 ▸ h1.1⟩, h⟩
    · exact ⟨⟨h1.1, h1.2.trans h1.1⟩, h⟩
    · exact ⟨⟨h1.2.trans h1.1, h1.1⟩, h⟩
    · exact ⟨⟨h1.1, w_eq_of_add_lt h1.2 ▸ h1.1⟩, h⟩

theorem vol_thickOrigin_cells : vol thickOrigin thickOrigin_def = vol thickCentral thickCentral_def +
    (vol thickArmOne thickArmOne_def + (vol thickArmTwo thickArmTwo_def + vol thickArmThree thickArmThree_def)) := by
  have h1 : Disjoint thickArmTwo thickArmThree :=
    Set.disjoint_left.mpr fun _ h h' => h.1.2.ne (w_eq_of_add_lt h'.1.2)
  have h2 : Disjoint thickArmOne (thickArmTwo ∪ thickArmThree) :=
    Set.disjoint_left.mpr fun _ h h' => h'.elim (fun h1 => lt_asymm h.1.2 h1.1.2) fun h1 => h.1.2.ne (w_eq_of_add_lt h1.1.2).symm
  have h3 : Disjoint thickCentral (thickArmOne ∪ (thickArmTwo ∪ thickArmThree)) :=
    Set.disjoint_left.mpr fun _ h h' => h'.elim (fun h1 => h1.1.2.ne h.1.2.1.symm) fun h1 =>
      h1.elim (fun h2 => h2.1.2.ne h.1.2.1) fun h2 => h2.1.2.ne h.1.2.2
  rw [vol_union thickOrigin_def thickCentral_def (thickArmOne_def.union (thickArmTwo_def.union thickArmThree_def)) thickOrigin_eq h3,
    vol_union _ thickArmOne_def (thickArmTwo_def.union thickArmThree_def) rfl h2,
    vol_union _ thickArmTwo_def thickArmThree_def rfl h1]

/-- The punctured disc `W_3 = {ω ≠ 0 : v(ω) > -1/3}`. -/
abbrev puncturedDisc : Set (Fin 1 → VFU) := puncturedBall 3 (-1)

theorem mem_puncturedDisc (x : Fin 1 → VFU) : x ∈ puncturedDisc ↔ x 0 ≠ 0 ∧ w tU * w (x 0) ^ 3 < 1 := by
  refine and_congr Iff.rfl ?_
  change w (x 0) ^ 3 < w tU ^ (-1 : ℤ) ↔ _
  rw [zpow_neg_one, ← mul_lt_mul_iff_right₀ w_tU_pos, mul_inv_cancel₀ w_tU_pos.ne']

theorem cubic_smul (a x y : VFU) : cubic (x * a) (y * a) = cubic x y * a ^ 3 := by simp only [cubic]; ring

theorem rv_mul_right_iff {a b c : VFU} (hb : b ≠ 0) (hc : c ≠ 0) : rv 𝕌 (a * c) = rv 𝕌 (b * c) ↔ rv 𝕌 a = rv 𝕌 b := by
  rw [rv_eq_iff (mul_ne_zero hb hc), rv_eq_iff hb, ← sub_mul, map_mul, map_mul]
  exact mul_lt_mul_iff_left₀ (zero_lt_iff.mpr (w.ne_zero_iff.mpr hc))

/-- The central cell is the product of the central cell of `nearOrigin` and the punctured disc, by `(x, y, ω) ↦ (x ω, y ω, ω)`. -/
theorem vol_thickCentral : vol thickCentral thickCentral_def = CoeffAlg.a Lunit * CoeffAlg.P Lunit * vol centralCell centralCell_def := by
  rw [← vol_puncturedBall 3 (-1), mul_comm, ← vol_pair]
  symm
  refine vol_bijOn _ _ ![Z 0 * Z 2, Z 1 * Z 2, Z 2] ?_
  have h (p : Fin 3 → VFU) : polyMap ![Z 0 * Z 2, Z 1 * Z 2, Z 2] p = ![p 0 * p 2, p 1 * p 2, p 2] := by simp [polyMap_three]
  have hm (p : Fin 3 → VFU) : p ∈ pair centralCell puncturedDisc ↔
      ((w (p 0) = w (p 1) ∧ w (p 0 + p 1) = w (p 0)) ∧ rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 tU) ∧ p 2 ≠ 0 ∧ w tU * w (p 2) ^ 3 < 1 :=
    (mem_pair).trans (and_congr Iff.rfl (mem_puncturedDisc _))
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun u hu => ?_⟩
  · rw [h]
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := (hm p).mp hp
    refine ⟨⟨?_, ?_, ?_⟩, h4, ?_⟩
    · change w (p 0 * p 2) < 1
      refine (pow_lt_one_iff_of_nonneg zero_le three_ne_zero).mp ?_
      rw [map_mul, mul_pow, ← w_central h1 h2, w_eq_of_rv tU_ne_zero h3]
      exact h5
    · change w (p 0 * p 2) = w (p 1 * p 2)
      rw [map_mul, map_mul, h1]
    · change w (p 0 * p 2 + p 1 * p 2) = w (p 0 * p 2)
      rw [← add_mul, map_mul, map_mul, h2]
    · change rv 𝕌 (cubic (p 0 * p 2) (p 1 * p 2)) = rv 𝕌 (tU * p 2 ^ 3)
      rw [cubic_smul, rv_mul_right_iff tU_ne_zero (pow_ne_zero 3 h4)]
      exact h3
  · rw [h, h] at hpq
    have h2 : p 2 = q 2 := congrFun hpq 2
    have h0 : p 0 * p 2 = q 0 * q 2 := congrFun hpq 0
    have h1 : p 1 * p 2 = q 1 * q 2 := congrFun hpq 1
    have h4 : p 2 ≠ 0 := ((hm p).mp hp).2.1
    rw [← h2] at h0 h1
    funext i
    fin_cases i
    · exact mul_right_cancel₀ h4 h0
    · exact mul_right_cancel₀ h4 h1
    · exact h2
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hu
    have hw4 : w (u 2) ≠ 0 := w.ne_zero_iff.mpr h4
    have hz (i : Fin 3) : u i / u 2 * u 2 = u i := div_mul_cancel₀ _ h4
    have h6 : rv 𝕌 (cubic (u 0 / u 2) (u 1 / u 2)) = rv 𝕌 tU := by
      rw [← rv_mul_right_iff tU_ne_zero (pow_ne_zero 3 h4), ← cubic_smul, hz, hz]
      exact h5
    have h7 : w (u 0 / u 2) = w (u 1 / u 2) := by rw [map_div₀, map_div₀, h2]
    have h8 : w (u 0 / u 2 + u 1 / u 2) = w (u 0 / u 2) := by rw [← add_div, map_div₀, map_div₀, h3]
    refine ⟨![u 0 / u 2, u 1 / u 2, u 2], (hm _).mpr ⟨⟨⟨h7, h8⟩, h6⟩, h4, ?_⟩, ?_⟩
    · change w tU * w (u 2) ^ 3 < 1
      rw [← w_eq_of_rv tU_ne_zero h6, w_central h7 h8, ← mul_pow, ← map_mul, hz]
      exact pow_lt_one₀ zero_le h1 three_ne_zero
    · rw [h]
      change ![u 0 / u 2 * u 2, u 1 / u 2 * u 2, u 2] = u
      rw [hz, hz, vec_three]

/-- The range `0 < v(x) < v(ω) + 1/3`, `ω ≠ 0`. -/
def thickRange : Set (Fin 2 → VFU) := {p | w (p 0) < 1 ∧ p 1 ≠ 0 ∧ w (tU * p 1 ^ 3) < w (p 0 ^ 3)}

theorem thickRange_def : Def thickRange :=
  (def_lt' (Z 0) 1 _ (by simp)).and (Def.and (((def_eq (Z 1) 0).not).congr fun z => by
    change ¬ tval _ z.1 = tval _ z.1 ↔ _
    rw [tval_Z, tval_zero]
    rfl) (def_lt' (T * Z 1 ^ 3) (Z 0 ^ 3) _ (by simp)))

/-- The range is the product of two punctured discs, by `(x, u) ↦ (x, x u)`. -/
theorem vol_thickRange : vol thickRange thickRange_def = (CoeffAlg.a Lunit * CoeffAlg.P Lunit) * (CoeffAlg.a Lunit * CoeffAlg.P Lunit) := by
  nth_rw 1 [← vol_puncturedBall 1 0]
  rw [← vol_puncturedBall 3 (-1), ← vol_pair]
  symm
  refine vol_bijOn _ _ ![Z 0, Z 0 * Z 1] ?_
  have h (p : Fin 2 → VFU) : polyMap ![Z 0, Z 0 * Z 1] p = ![p 0, p 0 * p 1] := by simp [polyMap_two]
  have hm (p : Fin 2 → VFU) : p ∈ pair (puncturedBall 1 0) puncturedDisc ↔ (p 0 ≠ 0 ∧ w (p 0) < 1) ∧ p 1 ≠ 0 ∧ w tU * w (p 1) ^ 3 < 1 := by
    refine (mem_pair).trans (and_congr (and_congr Iff.rfl ?_) (mem_puncturedDisc _))
    change w (p 0) ^ ((1 : ℕ+) : ℕ) < w tU ^ (0 : ℤ) ↔ _
    rw [PNat.one_coe, pow_one, zpow_zero]
  have hv (x u : VFU) (hx : x ≠ 0) : w (tU * (x * u) ^ 3) < w (x ^ 3) ↔ w tU * w u ^ 3 < 1 := by
    rw [show tU * (x * u) ^ 3 = x ^ 3 * (tU * u ^ 3) by ring, map_mul, map_mul w tU, map_pow w u]
    exact mul_lt_iff_lt_one_right (zero_lt_iff.mpr (w.ne_zero_iff.mpr (pow_ne_zero 3 hx)))
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun u hu => ?_⟩
  · rw [h]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (hm p).mp hp
    exact ⟨h2, mul_ne_zero h1 h3, (hv _ _ h1).mpr h4⟩
  · rw [h, h] at hpq
    have h0 : p 0 = q 0 := congrFun hpq 0
    have h1 : p 0 * p 1 = q 0 * q 1 := congrFun hpq 1
    rw [← h0] at h1
    funext i
    fin_cases i
    · exact h0
    · exact mul_left_cancel₀ ((hm p).mp hp).1.1 h1
  · obtain ⟨h1, h2, h3⟩ := hu
    have hx : u 0 ≠ 0 := fun h0 => by
      rw [h0, zero_pow three_ne_zero, map_zero] at h3
      exact not_lt_zero h3
    have hz : u 0 * (u 1 / u 0) = u 1 := mul_div_cancel₀ _ hx
    refine ⟨![u 0, u 1 / u 0], (hm _).mpr ⟨⟨hx, h1⟩, div_ne_zero h2 hx, (hv _ _ hx).mp ?_⟩, ?_⟩
    · change w (tU * (u 0 * (u 1 / u 0)) ^ 3) < w (u 0 ^ 3)
      rw [hz]
      exact h3
    · rw [h]
      change ![u 0, u 0 * (u 1 / u 0)] = u
      rw [hz, vec_two]

/-- The arm in the coordinates `(z, x, ω)`, `z = xy(x + y)`. -/
def thickArmImage : Set (Fin 3 → VFU) :=
  {p | (w (p 1) < 1 ∧ p 2 ≠ 0 ∧ w (tU * p 2 ^ 3) < w (p 1 ^ 3)) ∧ rv 𝕌 (p 0) = rv 𝕌 (tU * p 2 ^ 3)}

theorem thickArmImage_def : Def thickArmImage := by
  refine Def.and ((def_lt' (Z 1) 1 _ (by simp)).and (Def.and (((def_eq (Z 2) 0).not).congr fun z => ?_)
    (def_lt' (T * Z 2 ^ 3) (Z 1 ^ 3) _ (by simp)))) ((def_rv (Z 0) (T * Z 2 ^ 3)).congr fun z => ?_)
  · change ¬ tval _ z.1 = tval _ z.1 ↔ _
    rw [tval_Z, tval_zero]
    rfl
  · change rv 𝕌 (tval _ z.1) = rv 𝕌 (tval _ z.1) ↔ _
    rw [tval_Z, tval_mul, tval_pow, tval_Z, tval_T]
    rfl

/-- The Hensel coordinate on the arm along `y = 0`. -/
theorem vol_thickArmOne_image : vol thickArmOne thickArmOne_def = vol thickArmImage thickArmImage_def := by
  refine vol_bijOn _ _ ![cubicPolyAt 0 1, Z 0, Z 2] ?_
  have h (p : Fin 3 → VFU) : polyMap ![cubicPolyAt 0 1, Z 0, Z 2] p = ![cubic (p 0) (p 1), p 0, p 2] := by simp [polyMap_three]
  have hn (r : VFU) (hr : r ≠ 0) : tU * r ^ 3 ≠ 0 := mul_ne_zero tU_ne_zero (pow_ne_zero 3 hr)
  have hv (p : Fin 3 → VFU) (hp : p ∈ thickArmOne) : w (tU * p 2 ^ 3) < w (p 0) ^ 3 := by
    have h0 : 0 < w (p 0) := lt_of_le_of_lt zero_le hp.1.2
    rw [← w_eq_of_rv (hn _ hp.2.1) hp.2.2, w_cubic hp.1.2, pow_succ (w (p 0)) 2]
    exact mul_lt_mul_of_pos_left hp.1.2 (pow_pos h0 2)
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun u hu => ?_⟩
  · rw [h]
    exact ⟨⟨hp.1.1, hp.2.1, (hv p hp).trans_eq (map_pow w _ _).symm⟩, hp.2.2⟩
  · rw [h, h] at hpq
    have h0 : p 0 = q 0 := congrFun hpq 1
    have h1 : cubic (p 0) (p 1) = cubic (q 0) (q 1) := congrFun hpq 0
    have h2 : p 2 = q 2 := congrFun hpq 2
    have hx : p 0 ≠ 0 := w.ne_zero_iff.mp (lt_of_le_of_lt zero_le hp.1.2).ne'
    have hz : w (cubic (p 0) (p 1)) < w (p 0) ^ 3 := by rw [w_eq_of_rv (hn _ hp.2.1) hp.2.2]; exact hv p hp
    have h3 := (existsUnique_arm hx hz).unique ⟨hp.1.2, rfl⟩ ⟨h0 ▸ hq.1.2, by rw [h1, h0]⟩
    funext i
    fin_cases i
    · exact h0
    · exact h3
    · exact h2
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hu
    have hx : u 1 ≠ 0 := fun h0 => by
      rw [h0, zero_pow three_ne_zero, map_zero] at h3
      exact not_lt_zero h3
    obtain ⟨y, ⟨hy, hz⟩, _⟩ := existsUnique_arm (z := u 0) hx (by rw [w_eq_of_rv (hn _ h2) h4, ← map_pow]; exact h3)
    refine ⟨![u 1, y, u 2], ⟨⟨h1, hy⟩, h2, ?_⟩, ?_⟩
    · change rv 𝕌 (cubic (u 1) y) = rv 𝕌 (tU * u 2 ^ 3)
      rw [hz, h4]
    · rw [h]
      change ![cubic (u 1) y, u 1, u 2] = u
      rw [hz, vec_three]

/-- The monomial change `(z, x, ω) ↦ (z ω³, x, ω)` straightens the angular equation. -/
theorem vol_thickArmImage : vol thickArmImage thickArmImage_def = CoeffAlg.a Lunit * vol thickRange thickRange_def := by
  rw [← vol_leadingBall, ← vol_pair]
  symm
  refine vol_bijOn _ _ ![Z 0 * Z 2 ^ 3, Z 1, Z 2] ?_
  have h (p : Fin 3 → VFU) : polyMap ![Z 0 * Z 2 ^ 3, Z 1, Z 2] p = ![p 0 * p 2 ^ 3, p 1, p 2] := by simp [polyMap_three]
  have hm (p : Fin 3 → VFU) : p ∈ pair leadingBall thickRange ↔
      rv 𝕌 (p 0) = rv 𝕌 tU ∧ w (p 1) < 1 ∧ p 2 ≠ 0 ∧ w (tU * p 2 ^ 3) < w (p 1 ^ 3) := mem_pair
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun u hu => ?_⟩
  · rw [h]
    obtain ⟨h1, h2, h3, h4⟩ := (hm p).mp hp
    exact ⟨⟨h2, h3, h4⟩, (rv_mul_right_iff tU_ne_zero (pow_ne_zero 3 h3)).mpr h1⟩
  · rw [h, h] at hpq
    have h2 : p 2 = q 2 := congrFun hpq 2
    have h0 : p 0 * p 2 ^ 3 = q 0 * q 2 ^ 3 := congrFun hpq 0
    rw [← h2] at h0
    funext i
    fin_cases i
    · exact mul_right_cancel₀ (pow_ne_zero 3 ((hm p).mp hp).2.2.1) h0
    · exact congrFun hpq 1
    · exact h2
  · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hu
    have hz : u 0 / u 2 ^ 3 * u 2 ^ 3 = u 0 := div_mul_cancel₀ _ (pow_ne_zero 3 h2)
    refine ⟨![u 0 / u 2 ^ 3, u 1, u 2], (hm _).mpr ⟨(rv_mul_right_iff tU_ne_zero (pow_ne_zero 3 h2)).mp ?_, h1, h2, h3⟩, ?_⟩
    · change rv 𝕌 (u 0 / u 2 ^ 3 * u 2 ^ 3) = rv 𝕌 (tU * u 2 ^ 3)
      rw [hz, h4]
    · rw [h]
      change ![u 0 / u 2 ^ 3 * u 2 ^ 3, u 1, u 2] = u
      rw [hz, vec_three]

theorem vol_thickArmTwo : vol thickArmTwo thickArmTwo_def = vol thickArmOne thickArmOne_def := by
  refine vol_bijOn _ _ ![Z 1, Z 0, Z 2] ?_
  have h (p : Fin 3 → VFU) : polyMap ![Z 1, Z 0, Z 2] p = ![p 1, p 0, p 2] := by simp [polyMap_three]
  have h1 (x y : VFU) : cubic x y = cubic y x := by simp only [cubic]; ring
  refine ⟨fun p hp => ?_, fun p _ q _ hpq => ?_, fun u hu => ⟨![u 1, u 0, u 2], ?_, ?_⟩⟩
  · rw [h]
    exact ⟨hp.1, hp.2.1, (congrArg (rv 𝕌) (h1 _ _)).trans hp.2.2⟩
  · rw [h, h] at hpq
    funext i
    fin_cases i
    · exact congrFun hpq 1
    · exact congrFun hpq 0
    · exact congrFun hpq 2
  · exact ⟨hu.1, hu.2.1, (congrArg (rv 𝕌) (h1 _ _)).trans hu.2.2⟩
  · rw [h]
    exact vec_three u

theorem vol_thickArmThree : vol thickArmThree thickArmThree_def = vol thickArmOne thickArmOne_def := by
  refine vol_bijOn _ _ ![Z 0, -(Z 0 + Z 1), Z 2] ?_
  have h (p : Fin 3 → VFU) : polyMap ![Z 0, -(Z 0 + Z 1), Z 2] p = ![p 0, -(p 0 + p 1), p 2] := by simp [polyMap_three]
  have h1 (x y : VFU) : cubic x (-(x + y)) = cubic x y := by simp only [cubic]; ring
  refine ⟨fun p hp => ?_, fun p _ q _ hpq => ?_, fun u hu => ⟨![u 0, -(u 0 + u 1), u 2], ?_, ?_⟩⟩
  · rw [h]
    refine ⟨⟨hp.1.1, ?_⟩, hp.2.1, (congrArg (rv 𝕌) (h1 _ _)).trans hp.2.2⟩
    change w (-(p 0 + p 1)) < w (p 0)
    rw [w.map_neg]
    exact hp.1.2
  · rw [h, h] at hpq
    have h2 : p 0 = q 0 := congrFun hpq 0
    have h3 : -(p 0 + p 1) = -(q 0 + q 1) := congrFun hpq 1
    funext i
    fin_cases i
    · exact h2
    · change p 1 = q 1
      linear_combination -h3 - h2
    · exact congrFun hpq 2
  · refine ⟨⟨hu.1.1, ?_⟩, hu.2.1, (congrArg (rv 𝕌) (h1 _ _)).trans hu.2.2⟩
    change w (u 0 + -(u 0 + u 1)) < w (u 0)
    rw [show u 0 + -(u 0 + u 1) = -u 1 by ring, w.map_neg]
    exact hu.1.2
  · rw [h]
    change ![u 0, -(u 0 + -(u 0 + u 1)), u 2] = u
    rw [show -(u 0 + -(u 0 + u 1)) = u 1 by ring, vec_three]

/-- The refined volume of an arm is `-a³ (𝕃 - 1) P`. -/
theorem vol_thickArmOne : vol thickArmOne thickArmOne_def =
    -(CoeffAlg.a Lunit ^ 3 * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) * CoeffAlg.P Lunit) := by
  rw [vol_thickArmOne_image, vol_thickArmImage, vol_thickRange]
  have h := CoeffAlg.P_mul_P (L := Lunit)
  linear_combination CoeffAlg.a Lunit ^ 3 * h

/-- The refined volume of the part of the thickened tube over the origin is `a P` times that of the part of the nearby tube. -/
theorem vol_thickOrigin : vol thickOrigin thickOrigin_def = CoeffAlg.a Lunit * CoeffAlg.P Lunit * vol nearOrigin nearOrigin_def := by
  rw [vol_thickOrigin_cells, vol_nearOrigin_cells, vol_thickCentral, vol_thickArmTwo, vol_thickArmThree, vol_thickArmOne, vol_armTwo, vol_armThree,
    vol_armOne, vol_armRange, vol_annulus]
  ring

end MotivicDuality.Section8
