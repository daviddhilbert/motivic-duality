import Batteries.Tactic.OpenPrivate
import MotivicDualitySection7.PowerCheck
import MotivicDualitySection8.ExplicitSets

/-!
# Refined volumes of explicit subsets of the valued field

Volumes of balls, punctured balls and annuli with radii in the divisible hull of the value group of `ℂ((t))`.

`w` is the valuation of the ambient field, written multiplicatively: `w x < 1` says that `x` is in the maximal ideal.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section7
open Classical
open DiamondIntegral.Section2 (rv vfValue)
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6 (rv_eq_iff_value_close)
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.GammaCells (qpow)
open DiamondIntegral.Section8.PuiseuxValues (uniformizerValue)
open DiamondIntegral.Section8.Hm (Rloc Lunit)
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4

/-- The valuation of the ambient field, written multiplicatively. -/
abbrev w : Valuation VFU (Values.presentationType (M := 𝕌)) := Values.presentationValuation (M := 𝕌)

theorem val_le_iff (x y : VFU) : val x ≤ val y ↔ w y ≤ w x :=
  (Values.vf_pred_iff_gamma_le y x).symm.trans (Values.presentation_compatible y x)

theorem val_lt_iff (x y : VFU) : val x < val y ↔ w y < w x := by
  rw [lt_iff_not_ge, lt_iff_not_ge, val_le_iff]

theorem one_lt_val (x : VFU) : 1 < val x ↔ w x < 1 := by
  rw [← map_one Values.vfValueHom, ← map_one w]
  exact val_lt_iff 1 x

theorem mem_integers (x : VFU) : x ∈ 𝒪U ↔ w x ≤ 1 := by
  rw [mem_𝒪U_iff, ← map_one Values.vfValueHom, ← map_one w]
  exact val_le_iff 1 x

theorem rv_eq_iff {a b : VFU} (hb : b ≠ 0) : rv 𝕌 a = rv 𝕌 b ↔ w (a - b) < w b :=
  (rv_eq_iff_value_close hb).trans (val_lt_iff b (a - b))

theorem w_eq_of_rv {a b : VFU} (hb : b ≠ 0) (h : rv 𝕌 a = rv 𝕌 b) : w a = w b := by
  have h1 := (rv_eq_iff hb).mp h
  rw [show a = b + (a - b) by ring]
  exact w.map_add_eq_of_lt_left h1

/-- The uniformizer `t` of `ℂ((t))` in the ambient field. -/
abbrev tU : VFU := twistUniformizer

theorem tU_ne_zero : tU ≠ 0 := twistUniformizer_ne_zero

theorem w_tU_pos : 0 < w tU := zero_lt_iff.mpr ((w.ne_zero_iff).mpr tU_ne_zero)

/-! ### Definability -/

section Def

variable {n : ℕ}

theorem def_wlt (p q : MvPolynomial (Fin (n + 1)) ℂ) : Def {x | w (tval p x) < w (tval q x)} :=
  (def_lt q p).congr fun z => val_lt_iff (tval q z.1) (tval p z.1)

theorem def_wle (p q : MvPolynomial (Fin (n + 1)) ℂ) : Def {x | w (tval p x) ≤ w (tval q x)} :=
  (def_le q p).congr fun z => val_le_iff (tval q z.1) (tval p z.1)

theorem def_weq (p q : MvPolynomial (Fin (n + 1)) ℂ) : Def {x | w (tval p x) = w (tval q x)} :=
  ((def_wle p q).inter (def_wle q p)).congr fun _ => le_antisymm_iff.symm

/-- The variable `t`. -/
abbrev T : MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X 0

/-- The variable of the `i`-th coordinate. -/
abbrev Z (i : Fin n) : MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X i.succ

@[simp] theorem tval_T (x : Fin n → VFU) : tval T x = tU := by simp [tval]
@[simp] theorem tval_Z (x : Fin n → VFU) (i : Fin n) : tval (Z i) x = x i := by simp [tval]
@[simp] theorem tval_add (p q : MvPolynomial (Fin (n + 1)) ℂ) (x : Fin n → VFU) : tval (p + q) x = tval p x + tval q x := map_add _ _ _
@[simp] theorem tval_mul (p q : MvPolynomial (Fin (n + 1)) ℂ) (x : Fin n → VFU) : tval (p * q) x = tval p x * tval q x := map_mul _ _ _
@[simp] theorem tval_neg (p : MvPolynomial (Fin (n + 1)) ℂ) (x : Fin n → VFU) : tval (-p) x = -tval p x := map_neg _ _
@[simp] theorem tval_sub (p q : MvPolynomial (Fin (n + 1)) ℂ) (x : Fin n → VFU) : tval (p - q) x = tval p x - tval q x := map_sub _ _ _
@[simp] theorem tval_pow (p : MvPolynomial (Fin (n + 1)) ℂ) (k : ℕ) (x : Fin n → VFU) : tval (p ^ k) x = tval p x ^ k := map_pow _ _ _
@[simp] theorem tval_one (x : Fin n → VFU) : tval 1 x = 1 := map_one _
@[simp] theorem tval_zero (x : Fin n → VFU) : tval 0 x = 0 := map_zero _

end Def

/-! ### Balls -/

/-- The refined volume of a definable set of tuples. -/
def vol {n : ℕ} (A : Set (Fin n → VFU)) (hA : Def A) : CoeffAlg Lunit := volLogAbs (cl A hA)

theorem radius_lt_iff (m : ℕ+) (z : ℤ) (x : VFU) :
    (qpow (uniformizerValue ambient) ((z : ℚ) / (m : ℕ))).val < val x ↔ w x ^ (m : ℕ) < w tU ^ z := by
  have h : (qpow (uniformizerValue ambient) ((z : ℚ) / (m : ℕ))).val = val (tRoot m ^ z) := smoothTube_twist_value m z (tRoot_pow m)
  have h1 : w tU ^ z = (w (tRoot m ^ z)) ^ (m : ℕ) := by
    rw [← map_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, tRoot_pow, map_zpow₀]
  rw [h, val_lt_iff, h1]
  exact (pow_lt_pow_iff_left₀ zero_le zero_le m.ne_zero).symm

/-- The condition `m v(x) > z` with `x ≠ 0`. -/
def puncturedBall (m : ℕ+) (z : ℤ) : Set (Fin 1 → VFU) := {x | x 0 ≠ 0 ∧ w (x 0) ^ (m : ℕ) < w tU ^ z}

theorem puncturedBall_def (m : ℕ+) (z : ℤ) : Def (puncturedBall m z) :=
  (puncturedOpenBall (qpow (uniformizerValue ambient) ((z : ℚ) / (m : ℕ))) (smoothTube_qpow_definable _)).domain.definable.congr fun u : Tup 1 =>
    (mem_puncturedOpenBall _ _ u).trans (and_congr Iff.rfl (radius_lt_iff m z (u.1 0)))

/-- The refined volume of a punctured ball is `a P`. -/
theorem vol_puncturedBall (m : ℕ+) (z : ℤ) : vol (puncturedBall m z) (puncturedBall_def m z) = CoeffAlg.a Lunit * CoeffAlg.P Lunit := by
  have h : vfClass (puncturedOpenBall (qpow (uniformizerValue ambient) ((z : ℚ) / (m : ℕ))) (smoothTube_qpow_definable _)) =
      cl (puncturedBall m z) (puncturedBall_def m z) :=
    vfClass_eq_cl (A := puncturedOpenBall _ _) rfl _ _ fun u : Tup 1 =>
      (mem_puncturedOpenBall _ _ u).trans (and_congr Iff.rfl (radius_lt_iff m z (u.1 0)))
  rw [vol, ← volLogAbs_puncturedOpenBall _ (smoothTube_qpow_definable ((z : ℚ) / (m : ℕ))), h]

/-- The condition `m v(x) > z`. -/
def ball (m : ℕ+) (z : ℤ) : Set (Fin 1 → VFU) := {x | w (x 0) ^ (m : ℕ) < w tU ^ z}

theorem ball_def (m : ℕ+) (z : ℤ) : Def (ball m z) :=
  (smoothTubeOpenBall (qpow (uniformizerValue ambient) ((z : ℚ) / (m : ℕ))) (smoothTube_qpow_definable _)).domain.definable.congr fun u : Tup 1 =>
    (mem_smoothTubeOpenBall _ _ u).trans (radius_lt_iff m z (u.1 0))

/-- The refined volume of an open ball is `a`. -/
theorem vol_ball (m : ℕ+) (z : ℤ) : vol (ball m z) (ball_def m z) = CoeffAlg.a Lunit := by
  have h : vfClass (smoothTubeOpenBall (qpow (uniformizerValue ambient) ((z : ℚ) / (m : ℕ))) (smoothTube_qpow_definable _)) =
      cl (ball m z) (ball_def m z) :=
    vfClass_eq_cl (A := smoothTubeOpenBall _ _) rfl _ _ fun u : Tup 1 => (mem_smoothTubeOpenBall _ _ u).trans (radius_lt_iff m z (u.1 0))
  rw [vol, ← volLogAbs_openBall _ (smoothTube_qpow_definable ((z : ℚ) / (m : ℕ))), h]

theorem vol_congr {n : ℕ} {A B : Set (Fin n → VFU)} (hA : Def A) (hB : Def B) (h : A = B) : vol A hA = vol B hB :=
  congrArg volLogAbs (cl_congr hA hB h)

theorem vol_union {n : ℕ} {A B C : Set (Fin n → VFU)} (hA : Def A) (hB : Def B) (hC : Def C) (h : A = B ∪ C) (hd : Disjoint B C) :
    vol A hA = vol B hB + vol C hC := by
  rw [vol, vol, vol, cl_union hA hB hC h hd, map_add]

theorem vol_bijOn {n m : ℕ} {A : Set (Fin n → VFU)} (hA : Def A) {B : Set (Fin m → VFU)} (hB : Def B)
    (P : Fin m → MvPolynomial (Fin (n + 1)) ℂ) (h : Set.BijOn (polyMap P) A B) : vol A hA = vol B hB :=
  congrArg volLogAbs (cl_bijOn hA hB P h)

theorem vol_pair {n m : ℕ} {A : Set (Fin n → VFU)} (hA : Def A) {B : Set (Fin m → VFU)} (hB : Def B) :
    vol (pair A B) (pair_def hA hB) = vol A hA * vol B hB := by
  rw [vol, vol, vol, cl_pair, map_mul]

/-- The condition `rv z = rv t`. -/
def leadingBall : Set (Fin 1 → VFU) := {x | rv 𝕌 (x 0) = rv 𝕌 tU}

theorem leadingBall_def : Def leadingBall :=
  (def_rv (Z 0) T).congr fun z => by
    change rv 𝕌 (tval _ z.1) = rv 𝕌 (tval _ z.1) ↔ _
    rw [tval_Z, tval_T]
    rfl

/-- The set `rv z = rv t` is a ball, of refined volume `a`. -/
theorem vol_leadingBall : vol leadingBall leadingBall_def = CoeffAlg.a Lunit := by
  rw [← vol_ball 1 1]
  refine vol_bijOn _ _ ![Z 0 - T] ?_
  have h (x : Fin 1 → VFU) : polyMap ![Z 0 - T] x = fun _ => x 0 - tU := by
    funext i
    fin_cases i
    simp [polyMap]
  have h1 (x : Fin 1 → VFU) : x ∈ leadingBall ↔ w (x 0 - tU) < w tU := rv_eq_iff tU_ne_zero
  have h2 (x : Fin 1 → VFU) : x ∈ ball 1 1 ↔ w (x 0) < w tU := by
    change w (x 0) ^ ((1 : ℕ+) : ℕ) < w tU ^ (1 : ℤ) ↔ _
    rw [PNat.one_coe, pow_one, zpow_one]
  refine ⟨fun x hx => ?_, fun x _ y _ hxy => ?_, fun y hy => ⟨fun _ => y 0 + tU, ?_, ?_⟩⟩
  · rw [h, h2]
    exact (h1 x).mp hx
  · rw [h, h] at hxy
    funext i
    fin_cases i
    exact sub_left_injective (congrFun hxy 0)
  · rw [h1, add_sub_cancel_right]
    exact (h2 y).mp hy
  · rw [h]
    funext i
    fin_cases i
    exact add_sub_cancel_right _ _

end MotivicDuality.Section8
