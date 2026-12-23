import MotivicDualitySection4.GammaWeights

/-!
# The refined weight of a cone

Multiplication by `P` sends the refined weight of a value-group set of dimension `ℓ` with Euler characteristics `(b, g)` to the
weight of a set of dimension `ℓ + 1` with Euler characteristics `(0, -g)`, the values of the cone over it (Lemma 7.3). This uses
`P² = -c P` in the coefficient algebra, where `c = 𝕃 - 1`, and needs no boundedness: in dimension `0` the two Euler
characteristics agree.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicDuality.Section7

open MotivicDuality.Section4 CoeffAlg

variable {R : Type*} [CommRing R] {L : Rˣ}

/-- `P · G_ℓ(b, g) = G_{ℓ+1}(0, -g)`. -/
theorem P_mul_gammaWeight (l : ℕ) (b g : ℤ) (h : l = 0 → b = g) :
    P L * gammaWeight L l b g = gammaWeight L (l + 1) 0 (-g) := by
  have hP := P_mul_P (L := L)
  cases l with
  | zero =>
    obtain rfl := h rfl
    rw [gammaWeight_zero, gammaWeight_succ]
    push_cast
    ring
  | succ l =>
    rw [gammaWeight_succ, gammaWeight_succ]
    push_cast
    linear_combination (ofR L ((L : R) - 1) ^ l * ((b : CoeffAlg L) - g)) * hP

/-- The same, with the refined value `a^{d+1}` of a piece of degree `d + 1` against `a^d` of a piece of degree `d`. -/
theorem aP_mul_piece (d l : ℕ) (b g : ℤ) (h : l = 0 → b = g) :
    a L * P L * (a L ^ d * gammaWeight L l b g) = a L ^ (d + 1) * gammaWeight L (l + 1) 0 (-g) := by
  rw [← P_mul_gammaWeight l b g h]
  ring

end MotivicDuality.Section7
