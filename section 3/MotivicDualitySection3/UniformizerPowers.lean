import MotivicDualitySection2.TwistedPoints
import FubiniTheorems.Comparison.PuiseuxModels.PuiseuxRV

/-!
# Rational powers of the uniformizer (Section 3.1)

A compatible choice of roots of `t` in the ambient field. Twisted points are framed with it. The sets of twisted
points do not depend on the choice.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.PuiseuxValues

/-- The image of the Puiseux monomial `t ^ a` in the ambient field. -/
def tPow (a : ℚ) : VFU := ambientPuiseuxFieldHom ambient.e (puiseuxMonomial a 1)

theorem tPow_zero : tPow 0 = 1 := by
  rw [tPow, show puiseuxMonomial (0 : ℚ) (1 : ℂ) = 1 from Subtype.ext rfl, map_one]

theorem tPow_add (a b : ℚ) : tPow (a + b) = tPow a * tPow b := by
  rw [tPow, tPow, tPow, ← map_mul]
  congr 1
  apply Subtype.ext
  change HahnSeries.single (a + b) (1 : ℂ) = HahnSeries.single a 1 * HahnSeries.single b 1
  rw [HahnSeries.single_mul_single, one_mul]

theorem tPow_one : tPow 1 = twistUniformizer := by
  change ambientPuiseuxFieldHom ambient.e _ = ambientPuiseuxFieldHom ambient.e tSeries
  congr 1
  exact Subtype.ext tSeries_coe.symm

theorem tPow_ne_zero (a : ℚ) : tPow a ≠ 0 := by
  intro h
  have h1 : tPow (a + -a) = 1 := by rw [add_neg_cancel, tPow_zero]
  rw [tPow_add, h, zero_mul] at h1
  exact zero_ne_one h1

theorem tPow_neg (a : ℚ) : tPow (-a) = (tPow a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← tPow_add, neg_add_cancel, tPow_zero]

theorem tPow_nsmul (n : ℕ) (a : ℚ) : tPow (n * a) = tPow a ^ n := by
  induction n with
  | zero => simp [tPow_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, tPow_add, ih, pow_succ]

theorem tPow_zsmul (n : ℤ) (a : ℚ) : tPow (n * a) = tPow a ^ n := by
  cases n with
  | ofNat n => simpa using tPow_nsmul n a
  | negSucc n =>
    rw [zpow_negSucc, ← tPow_nsmul, ← tPow_neg]
    congr 1
    push_cast
    ring

/-- The chosen root of `t` of level `N`. -/
def tRoot (N : ℕ+) : VFU := tPow (1 / (N : ℕ))

theorem tRoot_pow (N : ℕ+) : tRoot N ^ (N : ℕ) = twistUniformizer := by
  rw [tRoot, ← tPow_nsmul, mul_one_div_cancel (Nat.cast_ne_zero.mpr N.ne_zero), tPow_one]

/-- Fractional powers are integral powers of the chosen root. -/
theorem tPow_eq_zpow {a : ℚ} (N : ℕ+) (b : ℤ) (h : a = (b : ℚ) / (N : ℕ)) :
    tPow a = tRoot N ^ b := by
  rw [tRoot, ← tPow_zsmul, h, mul_one_div]

end MotivicDuality.Section3
