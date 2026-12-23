import MotivicDualitySection8.LocalVolumes
import MotivicDualitySection4.PaperStatements

/-!
# The part of the tubes of `xy(x + y)` over the origin

`nearOrigin` is the set of the pairs `(x, y)` in the maximal ideal with `rv (xy(x + y)) = rv t`. It is cut into a central cell, where `x`, `y`
and `x + y` have the same value, and three arms, where two of these have the same value and the third is smaller. On the arm where `y` is the
small one the map `(x, y) ↦ (xy(x + y), x)` is a bijection with inverse given by Hensel's lemma for `u ↦ u(1 + u)`, `y = x u`.

`thickOrigin` is the corresponding set for the thickened cyclic tube of order three, `rv (xy(x + y)) = rv (t w³)`. It is cut in the same way.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section4
open Classical
open DiamondIntegral.Section2 (rv)
open SpecialTransformations.Milestone0 SpecialTransformations.Section3
open DiamondIntegral.Section8.Hm (Rloc Lunit)

/-- The function `xy(x + y)` on the ambient field. -/
abbrev cubic (x y : VFU) : VFU := x * y * (x + y)

theorem w_cubic {x y : VFU} (h : w y < w x) : w (cubic x y) = w x ^ 2 * w y := by
  rw [cubic, map_mul, map_mul, w.map_add_eq_of_lt_left h, pow_two, mul_right_comm]

/-- Hensel's lemma for `u ↦ u(1 + u)`. -/
theorem existsUnique_arm {x z : VFU} (hx : x ≠ 0) (hz : w z < w x ^ 3) : ∃! y, w y < w x ∧ cubic x y = z := by
  have _ : IsAlgClosed VFU := VFAlgClosed.isAlgClosed_vfType
  have hwx : 0 < w x := zero_lt_iff.mpr (w.ne_zero_iff.mpr hx)
  have hq : w (z / x ^ 3) < 1 := by
    rw [map_div₀, map_pow]
    exact (div_lt_one₀ (pow_pos hwx 3)).mpr hz
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 + 4 * (z / x ^ 3)) two_pos
  have hr : ∃ r : VFU, w r < 1 ∧ r * (1 + r) = z / x ^ 3 := by
    let r := (s - 1) / 2
    have h1 : r * (1 + r) = z / x ^ 3 := by
      have h2 : (2 : VFU) ≠ 0 := by
        have h3 := (map_ne_zero (algebraMap ℂ VFU)).mpr (two_ne_zero (α := ℂ))
        rwa [map_ofNat] at h3
      have h4 : 4 * (r * (1 + r)) = s ^ 2 - 1 := by
        have h5 : 2 * r = s - 1 := mul_div_cancel₀ _ h2
        linear_combination (2 * r + s + 1) * h5
      have h6 : (4 : VFU) ≠ 0 := by
        rw [show (4 : VFU) = 2 * 2 by norm_num]
        exact mul_ne_zero h2 h2
      apply mul_left_cancel₀ h6
      rw [h4, hs, add_sub_cancel_left]
    by_cases h : w r < 1
    · exact ⟨r, h, h1⟩
    · refine ⟨-1 - r, ?_, by rw [← h1]; ring⟩
      have h2 : w r * w (1 + r) < 1 := by rw [← map_mul, h1]; exact hq
      rw [show -1 - r = -(1 + r) by ring, w.map_neg]
      by_contra h3
      exact absurd h2 (not_lt.mpr (one_le_mul (not_lt.mp h) (not_lt.mp h3)))
  obtain ⟨r, hr, hrz⟩ := hr
  refine ⟨x * r, ⟨?_, ?_⟩, ?_⟩
  · rw [map_mul]
    exact mul_lt_of_lt_one_right hwx hr
  · rw [cubic, show x * (x * r) * (x + x * r) = x ^ 3 * (r * (1 + r)) by ring, hrz, mul_div_cancel₀ _ (pow_ne_zero 3 hx)]
  · rintro y ⟨hy, hyz⟩
    have h1 : cubic x (x * r) = z := by
      rw [cubic, show x * (x * r) * (x + x * r) = x ^ 3 * (r * (1 + r)) by ring, hrz, mul_div_cancel₀ _ (pow_ne_zero 3 hx)]
    have h2 : x * ((y - x * r) * (x + (y + x * r))) = 0 := by
      have h3 := hyz.trans h1.symm
      simp only [cubic] at h3
      linear_combination h3
    have h3 : x + (y + x * r) ≠ 0 := by
      refine w.ne_zero_iff.mp ?_
      rw [w.map_add_eq_of_lt_left (w.map_add_lt hy (by rw [map_mul]; exact mul_lt_of_lt_one_right hwx hr))]
      exact hwx.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hx)).resolve_right h3)

theorem polyMap_two {n : ℕ} (p q : MvPolynomial (Fin (n + 1)) ℂ) (x : Fin n → VFU) : polyMap ![p, q] x = ![tval p x, tval q x] := by
  funext i
  fin_cases i <;> rfl

theorem polyMap_three {n : ℕ} (p q r : MvPolynomial (Fin (n + 1)) ℂ) (x : Fin n → VFU) :
    polyMap ![p, q, r] x = ![tval p x, tval q x, tval r x] := by
  funext i
  fin_cases i <;> rfl

theorem vec_two (x : Fin 2 → VFU) : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
theorem vec_three (x : Fin 3 → VFU) : ![x 0, x 1, x 2] = x := by funext i; fin_cases i <;> rfl

/-- The polynomial `xy(x + y)` in the coordinates `i` and `j`. -/
abbrev cubicPolyAt {n : ℕ} (i j : Fin n) : MvPolynomial (Fin (n + 1)) ℂ := Z i * Z j * (Z i + Z j)

/-! ### The central cell and the three arms -/

/-- The part over the origin of the nearby tube of `xy(x + y)`. -/
def nearOrigin : Set (Fin 2 → VFU) := {p | (w (p 0) < 1 ∧ w (p 1) < 1) ∧ rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 tU}

/-- The central cell: `x`, `y` and `x + y` have the same value, `1/3`. -/
def centralCell : Set (Fin 2 → VFU) := {p | (w (p 0) = w (p 1) ∧ w (p 0 + p 1) = w (p 0)) ∧ rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 tU}

/-- The arm along `y = 0`. -/
def armOne : Set (Fin 2 → VFU) := {p | (w (p 0) < 1 ∧ w (p 1) < w (p 0)) ∧ rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 tU}

/-- The arm along `x = 0`. -/
def armTwo : Set (Fin 2 → VFU) := {p | (w (p 1) < 1 ∧ w (p 0) < w (p 1)) ∧ rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 tU}

/-- The arm along `x + y = 0`. -/
def armThree : Set (Fin 2 → VFU) := {p | (w (p 0) < 1 ∧ w (p 0 + p 1) < w (p 0)) ∧ rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 tU}

/-- The values of the long coordinate on an arm: `0 < v(x) < 1/3`. -/
def armRange : Set (Fin 1 → VFU) := {x | w (x 0) < 1 ∧ w tU < w (x 0) ^ 3}

/-- The annulus `v(x) = 1/3`. -/
def annulus : Set (Fin 1 → VFU) := {x | w (x 0) ^ 3 = w tU}

theorem cubicTube_def : Def {p : Fin 2 → VFU | rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 tU} :=
  (def_rv (cubicPolyAt 0 1) T).congr fun z => by
    change rv 𝕌 (tval _ z.1) = rv 𝕌 (tval _ z.1) ↔ _
    simp only [tval_mul, tval_add, tval_Z, tval_T]
    rfl

/-- Conditions `w p < w q` on polynomials are definable. -/
theorem def_lt' {n : ℕ} (p q : MvPolynomial (Fin (n + 1)) ℂ) (F : (Fin n → VFU) → Prop) (h : ∀ x, F x ↔ w (tval p x) < w (tval q x)) :
    Def {x | F x} :=
  (def_wlt p q).congr fun z => (h z.1).symm

/-- Conditions `w p = w q` on polynomials are definable. -/
theorem def_eq' {n : ℕ} (p q : MvPolynomial (Fin (n + 1)) ℂ) (F : (Fin n → VFU) → Prop) (h : ∀ x, F x ↔ w (tval p x) = w (tval q x)) :
    Def {x | F x} :=
  (def_weq p q).congr fun z => (h z.1).symm

theorem nearOrigin_def : Def nearOrigin :=
  ((def_lt' (Z 0) 1 _ (by simp)).and (def_lt' (Z 1) 1 _ (by simp))).inter cubicTube_def

theorem centralCell_def : Def centralCell :=
  ((def_eq' (Z 0) (Z 1) _ (by simp)).and (def_eq' (Z 0 + Z 1) (Z 0) _ (by simp))).inter cubicTube_def

theorem armOne_def : Def armOne :=
  ((def_lt' (Z 0) 1 _ (by simp)).and (def_lt' (Z 1) (Z 0) _ (by simp))).inter cubicTube_def

theorem armTwo_def : Def armTwo :=
  ((def_lt' (Z 1) 1 _ (by simp)).and (def_lt' (Z 0) (Z 1) _ (by simp))).inter cubicTube_def

theorem armThree_def : Def armThree :=
  ((def_lt' (Z 0) 1 _ (by simp)).and (def_lt' (Z 0 + Z 1) (Z 0) _ (by simp))).inter cubicTube_def

theorem armRange_def : Def armRange :=
  (def_lt' (Z 0) 1 _ (by simp)).and (def_lt' T (Z 0 ^ 3) _ (by simp))

theorem annulus_def : Def annulus := def_eq' (Z 0 ^ 3) T _ (by simp)

/-- Two of the three values `v(x)`, `v(y)`, `v(x + y)` are equal, and the third is at least as small an element. -/
theorem cell_cases (x y : VFU) : (w x = w y ∧ w (x + y) = w x) ∨ w y < w x ∨ w x < w y ∨ (w x = w y ∧ w (x + y) < w x) := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases (w.map_add x y).trans_eq (by rw [h, max_self, ← h]) |>.lt_or_eq with h1 | h1
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
    · exact Or.inl ⟨h, h1⟩
  · exact Or.inr (Or.inl h)

theorem w_eq_of_add_lt {x y : VFU} (h : w (x + y) < w x) : w x = w y := by
  have h1 : w (x + y - x) = w x := by
    rw [w.map_sub_swap, w.map_sub_eq_of_lt_left h]
  rw [← h1, add_sub_cancel_left]

theorem w_central {x y : VFU} (h1 : w x = w y) (h2 : w (x + y) = w x) : w (cubic x y) = w x ^ 3 := by
  rw [cubic, map_mul, map_mul, h2, ← h1, pow_three']

theorem w_tU_lt_one : w tU < 1 := (one_lt_val tU).mp (DiamondIntegral.Section8.PuiseuxValues.one_lt_uniformizerValue _)

/-- The four cells of the part over the origin. -/
theorem nearOrigin_eq : nearOrigin = centralCell ∪ (armOne ∪ (armTwo ∪ armThree)) := by
  ext p
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    rcases cell_cases (p 0) (p 1) with h1 | h1 | h1 | h1
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr (Or.inl ⟨⟨hx, h1⟩, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨hy, h1⟩, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨hx, h1.2⟩, h⟩))
  · rintro (⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩)
    · have h2 : w (p 0) ^ 3 < 1 := by
        rw [← w_central h1.1 h1.2, w_eq_of_rv tU_ne_zero h]
        exact w_tU_lt_one
      have h3 : w (p 0) < 1 := (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h2
      exact ⟨⟨h3, h1.1 ▸ h3⟩, h⟩
    · exact ⟨⟨h1.1, h1.2.trans h1.1⟩, h⟩
    · exact ⟨⟨h1.2.trans h1.1, h1.1⟩, h⟩
    · exact ⟨⟨h1.1, w_eq_of_add_lt h1.2 ▸ h1.1⟩, h⟩

theorem disjoint_armTwo_armThree : Disjoint armTwo armThree :=
  Set.disjoint_left.mpr fun _ h h' => h.1.2.ne (w_eq_of_add_lt h'.1.2)

theorem disjoint_armOne : Disjoint armOne (armTwo ∪ armThree) :=
  Set.disjoint_left.mpr fun _ h h' => h'.elim (fun h1 => lt_asymm h.1.2 h1.1.2) fun h1 => h.1.2.ne (w_eq_of_add_lt h1.1.2).symm

theorem disjoint_centralCell : Disjoint centralCell (armOne ∪ (armTwo ∪ armThree)) :=
  Set.disjoint_left.mpr fun _ h h' => h'.elim (fun h1 => h1.1.2.ne h.1.1.symm) fun h1 =>
    h1.elim (fun h2 => h2.1.2.ne h.1.1) fun h2 => h2.1.2.ne h.1.2

theorem vol_nearOrigin_cells : vol nearOrigin nearOrigin_def = vol centralCell centralCell_def +
    (vol armOne armOne_def + (vol armTwo armTwo_def + vol armThree armThree_def)) := by
  rw [vol_union nearOrigin_def centralCell_def (armOne_def.union (armTwo_def.union armThree_def)) nearOrigin_eq disjoint_centralCell,
    vol_union _ armOne_def (armTwo_def.union armThree_def) rfl disjoint_armOne,
    vol_union _ armTwo_def armThree_def rfl disjoint_armTwo_armThree]

/-- The map `(x, y) ↦ (xy(x + y), x)` is a bijection from the arm along `y = 0`. -/
theorem vol_armOne : vol armOne armOne_def = CoeffAlg.a Lunit * vol armRange armRange_def := by
  rw [← vol_leadingBall, ← vol_pair]
  refine vol_bijOn _ _ ![cubicPolyAt 0 1, Z 0] ?_
  have h (p : Fin 2 → VFU) : polyMap ![cubicPolyAt 0 1, Z 0] p = ![cubic (p 0) (p 1), p 0] := by simp [polyMap_two]
  have hv (p : Fin 2 → VFU) (hp : p ∈ armOne) : w tU < w (p 0) ^ 3 := by
    have h0 : 0 < w (p 0) := lt_of_le_of_lt zero_le hp.1.2
    rw [← w_eq_of_rv tU_ne_zero hp.2, w_cubic hp.1.2, pow_succ (w (p 0)) 2]
    exact mul_lt_mul_of_pos_left hp.1.2 (pow_pos h0 2)
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun u hu => ?_⟩
  · rw [h]
    exact ⟨hp.2, hp.1.1, hv p hp⟩
  · rw [h, h] at hpq
    have h0 : p 0 = q 0 := congrFun hpq 1
    have h1 : cubic (p 0) (p 1) = cubic (q 0) (q 1) := congrFun hpq 0
    have hx : p 0 ≠ 0 := w.ne_zero_iff.mp (lt_of_le_of_lt zero_le hp.1.2).ne'
    have hz : w (cubic (p 0) (p 1)) < w (p 0) ^ 3 := by rw [w_eq_of_rv tU_ne_zero hp.2]; exact hv p hp
    have h2 := (existsUnique_arm hx hz).unique ⟨hp.1.2, rfl⟩ ⟨h0 ▸ hq.1.2, by rw [h1, h0]⟩
    funext i
    fin_cases i
    · exact h0
    · exact h2
  · obtain ⟨h1, h2, h3⟩ := hu
    change rv 𝕌 (u 0) = rv 𝕌 tU at h1
    change w (u 1) < 1 at h2
    change w tU < w (u 1) ^ 3 at h3
    have hx : u 1 ≠ 0 := fun h0 => by
      rw [h0, map_zero, zero_pow three_ne_zero] at h3
      exact not_lt_zero h3
    obtain ⟨y, ⟨hy, hz⟩, _⟩ := existsUnique_arm (z := u 0) hx (by rw [w_eq_of_rv tU_ne_zero h1]; exact h3)
    refine ⟨![u 1, y], ⟨⟨h2, hy⟩, ?_⟩, ?_⟩
    · change rv 𝕌 (cubic (u 1) y) = _
      rw [hz, h1]
    · rw [h]
      change ![cubic (u 1) y, u 1] = u
      rw [hz, vec_two]

theorem vol_armTwo : vol armTwo armTwo_def = vol armOne armOne_def := by
  refine vol_bijOn _ _ ![Z 1, Z 0] ?_
  have h (p : Fin 2 → VFU) : polyMap ![Z 1, Z 0] p = ![p 1, p 0] := by simp [polyMap_two]
  have h1 (x y : VFU) : cubic x y = cubic y x := by simp only [cubic]; ring
  refine ⟨fun p hp => ?_, fun p _ q _ hpq => ?_, fun u hu => ⟨![u 1, u 0], ?_, ?_⟩⟩
  · rw [h]
    exact ⟨hp.1, (congrArg (rv 𝕌) (h1 _ _)).trans hp.2⟩
  · rw [h, h] at hpq
    funext i
    fin_cases i
    · exact congrFun hpq 1
    · exact congrFun hpq 0
  · exact ⟨hu.1, (congrArg (rv 𝕌) (h1 _ _)).trans hu.2⟩
  · rw [h]
    exact vec_two u

theorem vol_armThree : vol armThree armThree_def = vol armOne armOne_def := by
  refine vol_bijOn _ _ ![Z 0, -(Z 0 + Z 1)] ?_
  have h (p : Fin 2 → VFU) : polyMap ![Z 0, -(Z 0 + Z 1)] p = ![p 0, -(p 0 + p 1)] := by simp [polyMap_two]
  have h1 (x y : VFU) : cubic x (-(x + y)) = cubic x y := by simp only [cubic]; ring
  refine ⟨fun p hp => ?_, fun p _ q _ hpq => ?_, fun u hu => ⟨![u 0, -(u 0 + u 1)], ?_, ?_⟩⟩
  · rw [h]
    refine ⟨⟨hp.1.1, ?_⟩, (congrArg (rv 𝕌) (h1 _ _)).trans hp.2⟩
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
  · refine ⟨⟨hu.1.1, ?_⟩, (congrArg (rv 𝕌) (h1 _ _)).trans hu.2⟩
    change w (u 0 + -(u 0 + u 1)) < w (u 0)
    rw [show u 0 + -(u 0 + u 1) = -u 1 by ring, w.map_neg]
    exact hu.1.2
  · rw [h]
    change ![u 0, -(u 0 + -(u 0 + u 1))] = u
    rw [show -(u 0 + -(u 0 + u 1)) = u 1 by ring, vec_two]

/-- The volume of the range of the arms from that of the annulus: the punctured ball `v(x) > 0` is the union of the range `0 < v(x) < 1/3`, of
the annulus `v(x) = 1/3` and of the punctured ball `v(x) > 1/3`. -/
theorem vol_armRange : vol armRange armRange_def = -vol annulus annulus_def := by
  have h1 : puncturedBall 1 0 = armRange ∪ (annulus ∪ puncturedBall 3 1) := by
    ext x
    have h0 : x ∈ puncturedBall 1 0 ↔ x 0 ≠ 0 ∧ w (x 0) < 1 := by
      change _ ∧ w (x 0) ^ ((1 : ℕ+) : ℕ) < w tU ^ (0 : ℤ) ↔ _
      rw [PNat.one_coe, pow_one, zpow_zero]
    have h3 : x ∈ puncturedBall 3 1 ↔ x 0 ≠ 0 ∧ w (x 0) ^ 3 < w tU := by
      change _ ∧ w (x 0) ^ ((3 : ℕ+) : ℕ) < w tU ^ (1 : ℤ) ↔ _
      rw [zpow_one]
      rfl
    have h4 : w (x 0) ^ 3 ≤ w tU → w (x 0) < 1 := fun h => 
      (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp (h.trans_lt w_tU_lt_one)
    rw [h0, Set.mem_union, Set.mem_union, h3]
    constructor
    · rintro ⟨hx, hx1⟩
      rcases lt_trichotomy (w tU) (w (x 0) ^ 3) with h | h | h
      · exact Or.inl ⟨hx1, h⟩
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr ⟨hx, h⟩)
    · have h5 : w tU ≤ w (x 0) ^ 3 → x 0 ≠ 0 := fun h h6 => by
        rw [h6, map_zero, zero_pow three_ne_zero] at h
        exact absurd h (not_le.mpr w_tU_pos)
      rintro (⟨h, h'⟩ | h | ⟨h, h'⟩)
      · exact ⟨h5 h'.le, h⟩
      · exact ⟨h5 (le_of_eq (Eq.symm h)), h4 (le_of_eq h)⟩
      · exact ⟨h, h4 h'.le⟩
  have hd1 : Disjoint armRange (annulus ∪ puncturedBall 3 1) := Set.disjoint_left.mpr fun x h h' => h'.elim
    (fun h2 => h.2.ne (Eq.symm h2)) fun h2 => lt_asymm h.2 (by have h3 := h2.2; rwa [zpow_one] at h3)
  have hd2 : Disjoint annulus (puncturedBall 3 1) := Set.disjoint_left.mpr fun x h h' => by
    have h3 := h'.2
    rw [zpow_one] at h3
    exact h3.ne h
  have h2 := vol_union (puncturedBall_def 1 0) armRange_def (annulus_def.union (puncturedBall_def 3 1)) h1 hd1
  rw [vol_union _ annulus_def (puncturedBall_def 3 1) rfl hd2, vol_puncturedBall, vol_puncturedBall] at h2
  linear_combination -h2

end MotivicDuality.Section8
