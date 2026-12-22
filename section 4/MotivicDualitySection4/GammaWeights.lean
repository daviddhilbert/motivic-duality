import MotivicDualitySection4.CoefficientAlgebra

/-!
# The refined weight of a value-group set (Section 4.2)

A definable subset `C` of `Γ ^ ℓ` enters the refined evaluation only through its two Euler
characteristics. `gammaWeight L ℓ b g` is the value `G_ℓ(C)` of (4.6) when `χ_b(C) = b` and
`χ_g(C) = g`. This file proves the algebraic identities in the proof of Proposition 4.1 and the
factorization (7.7) used for the punctured cone. The Euler characteristics themselves come from the
integration library.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicDuality.Section4

variable {R : Type*} [CommRing R] {L : Rˣ}

open CoeffAlg

/-- (4.6): `G_ℓ = χ_b c ^ ℓ + (χ_b - χ_g) c ^ (ℓ - 1) P` for `ℓ > 0`, and the ordinary integer class in
degree zero. -/
def gammaWeight (L : Rˣ) (l : ℕ) (b g : ℤ) : CoeffAlg L :=
  match l with
  | 0 => (b : CoeffAlg L)
  | l + 1 => (b : CoeffAlg L) * ofR L ((L : R) - 1) ^ (l + 1) +
      ((b - g : ℤ) : CoeffAlg L) * ofR L ((L : R) - 1) ^ l * P L

theorem gammaWeight_zero (b g : ℤ) : gammaWeight L 0 b g = (b : CoeffAlg L) := rfl

theorem gammaWeight_succ (l : ℕ) (b g : ℤ) :
    gammaWeight L (l + 1) b g = ofR L ((L : R) - 1) ^ l *
      ((b : CoeffAlg L) * (ofR L ((L : R) - 1) + P L) - (g : CoeffAlg L) * P L) := by
  rw [gammaWeight]; push_cast; ring

/-- The two weights `c + P` and `-P` have zero product, and each squares to `c` times itself. -/
theorem weights_orthogonal :
    (ofR L ((L : R) - 1) + P L) * -P L = 0 ∧
      (ofR L ((L : R) - 1) + P L) ^ 2 = ofR L ((L : R) - 1) * (ofR L ((L : R) - 1) + P L) ∧
      (-P L) ^ 2 = ofR L ((L : R) - 1) * -P L := by
  have hP := P_mul_P (L := L)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -hP
  · linear_combination hP
  · linear_combination hP

/-- Additivity in the pair of Euler characteristics. -/
theorem gammaWeight_add (l : ℕ) (b g b' g' : ℤ) :
    gammaWeight L l (b + b') (g + g') = gammaWeight L l b g + gammaWeight L l b' g' := by
  cases l with
  | zero => simp [gammaWeight_zero]
  | succ l => simp only [gammaWeight_succ]; push_cast; ring

/-- Multiplicativity. In degree zero the two Euler characteristics agree, which is the hypothesis
on each factor. -/
theorem gammaWeight_mul (l l' : ℕ) (b g b' g' : ℤ) (h : l = 0 → b = g) (h' : l' = 0 → b' = g') :
    gammaWeight L l b g * gammaWeight L l' b' g' = gammaWeight L (l + l') (b * b') (g * g') := by
  have hP := P_mul_P (L := L)
  match l, l', h, h' with
  | 0, 0, _, _ => simp [gammaWeight_zero]
  | 0, l' + 1, h, _ =>
    obtain rfl := h rfl
    rw [Nat.zero_add, gammaWeight_zero, gammaWeight_succ, gammaWeight_succ]; push_cast; ring
  | l + 1, 0, _, h' =>
    obtain rfl := h' rfl
    rw [Nat.add_zero, gammaWeight_zero, gammaWeight_succ, gammaWeight_succ]; push_cast; ring
  | l + 1, l' + 1, _, _ =>
    rw [show l + 1 + (l' + 1) = (l + l' + 1) + 1 by ring, gammaWeight_succ, gammaWeight_succ,
      gammaWeight_succ]
    push_cast
    linear_combination (ofR L ((L : R) - 1) ^ (l + l') * ((b : CoeffAlg L) - g) *
      ((b' : CoeffAlg L) - g')) * hP

/-- A finite value-group set has the weight of its lift, a union of tori. -/
theorem gammaWeight_finite (l : ℕ) (n : ℤ) :
    gammaWeight L l n n = (n : CoeffAlg L) * ofR L ((L : R) - 1) ^ l := by
  cases l with
  | zero => simp [gammaWeight_zero]
  | succ l => simp [gammaWeight]

/-- The weight of a set whose Euler characteristics agree, such as a bounded set. -/
theorem gammaWeight_bounded (l : ℕ) (b g : ℤ) (h : b = g) :
    gammaWeight L l b g = (b : CoeffAlg L) * ofR L ((L : R) - 1) ^ l := by
  subst h; exact gammaWeight_finite l b

/-- The positive ray, with `χ_b = 0` and `χ_g = -1`, has weight `P`. -/
theorem gammaWeight_ray : gammaWeight L 1 0 (-1) = P L := by
  rw [gammaWeight_succ]; simp

/-- The special relation `1_1 - [RV_{>0}] - 1_0` has value zero. -/
theorem special_relation :
    a L * gammaWeight L 0 1 1 - a L * gammaWeight L 1 0 (-1) - 1 = 0 := by
  rw [gammaWeight_ray, gammaWeight_zero]
  linear_combination a_eq_one_add_a_mul_P (L := L)

/-- The bounded specialization of the refined weight. -/
theorem eb_gammaWeight (l : ℕ) (b g : ℤ) :
    eb L (gammaWeight L l b g) = (b : R) * ((L : R) - 1) ^ l := by
  have h1 : eb L (P L) = 0 := rfl
  have h2 : ∀ r : R, eb L (ofR L r) = r := fun _ => rfl
  cases l with
  | zero => rw [gammaWeight_zero, map_intCast, pow_zero, mul_one]
  | succ l =>
    rw [gammaWeight_succ]
    simp only [map_mul, map_pow, map_sub, map_add, map_intCast, map_one, h1, h2]
    ring

/-- The geometric specialization of the refined weight. -/
theorem eg_gammaWeight (l : ℕ) (b g : ℤ) (h : l = 0 → b = g) :
    eg L (gammaWeight L l b g) = (g : R) * ((L : R) - 1) ^ l := by
  cases l with
  | zero => rw [gammaWeight_zero, map_intCast, pow_zero, mul_one, h rfl]
  | succ l =>
    rw [gammaWeight_succ]
    simp only [map_mul, map_pow, map_sub, map_add, map_intCast, map_one, eg_P, eg_ofR]
    ring

/-- (7.7): the refined weight of the cone over a bounded section. If the section has Euler
characteristic `χ` in degree `ℓ`, the cone has `χ_b = 0` and `χ_g = -χ` in degree `ℓ + 1`. -/
theorem gammaWeight_cone (l : ℕ) (χ : ℤ) :
    gammaWeight L (l + 1) 0 (-χ) = gammaWeight L 1 0 (-1) * gammaWeight L l χ χ := by
  rw [gammaWeight_ray, gammaWeight_finite, gammaWeight_succ]; push_cast; ring

end MotivicDuality.Section4
