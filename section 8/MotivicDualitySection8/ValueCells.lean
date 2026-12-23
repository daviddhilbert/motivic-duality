import MotivicDualitySection7.ConeEuler
import MotivicDualitySection8.ArmCoordinates
import FubiniTheorems.Prerequisites.Euler.GammaMapOrder

/-!
# The value-group cells and their Euler characteristics

The values of the long coordinate on an arm of `A_o` form the open interval `(0, 1/3)`, with both Euler characteristics `-1`. For the thickened
tube, the values of `ω` on the central cell form the open ray `H = {γ > -1/3}`, with Euler characteristics `(0, -1)`, and the values of
`(ω, ξ)` on an arm form the open cone `Q = {γ > -1/3, 0 < r < γ + 1/3}`, with Euler characteristics `(0, 1)`. The corresponding weights are `-c`, `P`
and `-c P`. The value group is written multiplicatively, and `π` is the value of `t`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open Classical
open MotivicDuality.Section2.Labelled (𝕌 VFU GammaU S_base)
open MotivicDuality.Section4 MotivicDuality.Section7
open DiamondIntegral.Section4
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm (Rloc Lunit)
open DiamondIntegral.Section8.Milnor (piV)
open DiamondIntegral.Section8.PuiseuxValues (uniformizerValue_definable one_lt_uniformizerValue)
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open GammaOrderLogic GammaIntegerFamilies GammaIndicators GammaIteratedIntegral
open GammaDefinableEuler GammaDefinableMaps GammaMapOrder
open GammaRelationLogic (inter_definable_base)
open GammaGroupNames (one_definable_base)

/-- The value of `t` is definable over the base. -/
theorem uniformizer_definable : GammaDefinableClosureAtBase S_base (piV ambient) :=
  (uniformizerValue_definable ambient).mono Set.Subset.rfl (Set.empty_subset _)

/-- The interval `0 < r < 1/3`. -/
def valueInterval : Set (Fin 1 → GammaU) := {z | 1 < z 0 ∧ z 0 ^ 3 < piV ambient}

/-- The ray `H = {γ > -1/3}`. -/
def valueRay : Set (Fin 1 → GammaU) := {z | 1 < piV ambient * z 0 ^ 3}

/-- The cone `Q = {(γ, r) : γ > -1/3, 0 < r < γ + 1/3}`. -/
def valueCone : Set (Fin 2 → GammaU) := {z | 1 < piV ambient * z 0 ^ 3 ∧ 1 < z 1 ∧ z 1 ^ 3 < piV ambient * z 0 ^ 3}

theorem valueInterval_def : GammaDefinable S_base valueInterval :=
  inter_definable_base S_base _ _
    (lt_maps_definable S_base _ _ (constant_definable S_base 1 (one_definable_base S_base)) (projection_definable S_base 0))
    (lt_maps_definable S_base _ _ (nat_power_definable S_base _ (projection_definable S_base 0) 3)
      (constant_definable S_base _ uniformizer_definable))

theorem valueRay_def : GammaDefinable S_base valueRay :=
  lt_maps_definable S_base _ _ (constant_definable S_base 1 (one_definable_base S_base))
    (mul_definable S_base _ _ (constant_definable S_base _ uniformizer_definable)
      (nat_power_definable S_base _ (projection_definable S_base 0) 3))

/-- The family over `ℂ` whose cone is `Q`, and whose fibre at the value of `t` is the interval. -/
def intervalFamily : Set (Fin 2 → GammaU) := {z | 1 < z 0 ∧ 1 < z 1 ∧ z 1 ^ 3 < z 0}

theorem intervalFamily_def : GammaDefinable baseC intervalFamily :=
  inter_definable_base baseC _ _
    (lt_maps_definable baseC _ _ (constant_definable baseC 1 (one_definable_base baseC)) (projection_definable baseC 0))
    (inter_definable_base baseC _ _
      (lt_maps_definable baseC _ _ (constant_definable baseC 1 (one_definable_base baseC)) (projection_definable baseC 1))
      (lt_maps_definable baseC _ _ (nat_power_definable baseC _ (projection_definable baseC 1) 3) (projection_definable baseC 0)))

theorem gammaFibre_intervalFamily : gammaFibre intervalFamily (piV ambient) = valueInterval := by
  ext η
  exact ⟨fun h => h.2, fun h => ⟨one_lt_uniformizerValue ambient, h⟩⟩

theorem coneSet_intervalFamily : coneSet intervalFamily 3 = valueCone := rfl

theorem valueCone_def : GammaDefinable S_base valueCone := by
  obtain ⟨hQ, _⟩ := lemma_7_3_general intervalFamily intervalFamily_def (fun _ h => h.1) 3 (by norm_num)
  exact hQ

/-! ### Euler characteristics -/

/-- The Euler characteristics of the interval are `χ_b = χ_g = -1`. -/
theorem euler_valueInterval (k : EulerKind) : χ k 1 valueInterval valueInterval_def = -1 := by
  obtain ⟨a, ha⟩ := Values.gamma_pow_surjective 3 three_ne_zero (piV ambient)
  change a ^ 3 = piV ambient at ha
  have hlt {x y : GammaU} : x ^ 3 < y ^ 3 ↔ x < y := (pow_left_strictMono three_ne_zero).lt_iff_lt
  have ha1 : 1 < a := by
    rw [← hlt, ha, one_pow]
    exact one_lt_uniformizerValue ambient
  have h : χ k 1 valueInterval valueInterval_def =
      EulerFunction.totalEuler k (EulerFunction.ray k (toPaperGamma 1) + -EulerFunction.ray k (toPaperGamma a) +
        -EulerFunction.point k (toPaperGamma a)) := by
    refine integrateAll_unary_from_euler ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated
      S_base ambient.G.small_real ambient.G.small_gamma k _ _ fun ρ => ?_
    change (if (![ρ] : Fin 1 → GammaU) ∈ valueInterval then (1 : ℤ) else 0) = _
    have h1 : (![ρ] : Fin 1 → GammaU) ∈ valueInterval ↔ 1 < ρ ∧ ρ < a := by
      change 1 < ρ ∧ ρ ^ 3 < piV ambient ↔ _
      rw [← ha, hlt]
    have h2 (b : GammaU) : toPaperGamma b < toPaperGamma ρ ↔ b < ρ := Iff.rfl
    have h3 : toPaperGamma ρ = toPaperGamma a ↔ ρ = a := Iff.rfl
    simp only [EulerFunction.eval_add, EulerFunction.eval_neg, EulerFunction.ray_eval, EulerFunction.point_eval, h1, h2, h3]
    rcases lt_trichotomy ρ a with h4 | h4 | h4
    · simp [h4, h4.ne, not_lt.mpr h4.le]
    · subst h4
      simp [ha1]
    · simp [h4, h4.ne', not_lt.mpr h4.le, ha1.trans h4]
  rw [h, map_add, map_add, map_neg, map_neg, EulerFunction.totalEuler_ray, EulerFunction.totalEuler_ray, EulerFunction.totalEuler_point]
  ring

/-- The Euler characteristics of the ray are `χ_b = 0` and `χ_g = -1`. -/
theorem euler_valueRay : χ .bounded 1 valueRay valueRay_def = 0 ∧ χ .geometric 1 valueRay valueRay_def = -1 := by
  obtain ⟨a, ha⟩ := Values.gamma_pow_surjective 3 three_ne_zero (piV ambient)⁻¹
  change a ^ 3 = (piV ambient)⁻¹ at ha
  have h (k : EulerKind) : χ k 1 valueRay valueRay_def = k.rayValue := by
    rw [← EulerFunction.totalEuler_ray k (toPaperGamma a)]
    refine integrateAll_unary_from_euler ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated
      S_base ambient.G.small_real ambient.G.small_gamma k _ _ fun ρ => ?_
    change (if (![ρ] : Fin 1 → GammaU) ∈ valueRay then (1 : ℤ) else 0) = _
    have h1 : (![ρ] : Fin 1 → GammaU) ∈ valueRay ↔ a < ρ := by
      change 1 < piV ambient * ρ ^ 3 ↔ _
      rw [← (pow_left_strictMono three_ne_zero).lt_iff_lt (a := a) (b := ρ), ha]
      exact inv_lt_iff_one_lt_mul'.symm
    have h2 : toPaperGamma a < toPaperGamma ρ ↔ a < ρ := Iff.rfl
    simp only [EulerFunction.ray_eval, h1, h2]
  constructor
  · rw [h]
    simp [EulerKind.rayValue]
  · rw [h]
    simp [EulerKind.rayValue]

/-- The Euler characteristics of the cone are `χ_b = 0` and `χ_g = 1`. -/
theorem euler_valueCone : χ .bounded 2 valueCone valueCone_def = 0 ∧ χ .geometric 2 valueCone valueCone_def = 1 := by
  obtain ⟨hQ, hP, h1, h2⟩ := lemma_7_3_general intervalFamily intervalFamily_def (fun _ h => h.1) 3 (by norm_num)
  refine ⟨h1, h2.trans ?_⟩
  have h3 : χ .geometric 1 (gammaFibre intervalFamily (piV ambient)) hP = χ .geometric 1 valueInterval valueInterval_def := by
    congr 2
    exact gammaFibre_intervalFamily
  rw [h3, euler_valueInterval]
  rfl

/-- The weights of the three cells: `G₁(0, 1/3) = -c`, `G₁(H) = P`, `G₂(Q) = -c P`. -/
theorem weights_valueCells :
    gammaWeight Lunit 1 (χ .bounded 1 valueInterval valueInterval_def) (χ .geometric 1 valueInterval valueInterval_def) =
        -CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) ∧
      gammaWeight Lunit 1 (χ .bounded 1 valueRay valueRay_def) (χ .geometric 1 valueRay valueRay_def) = CoeffAlg.P Lunit ∧
      gammaWeight Lunit 2 (χ .bounded 2 valueCone valueCone_def) (χ .geometric 2 valueCone valueCone_def) =
        -(CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) * CoeffAlg.P Lunit) := by
  rw [euler_valueInterval, euler_valueInterval, euler_valueRay.1, euler_valueRay.2, euler_valueCone.1, euler_valueCone.2]
  refine ⟨?_, gammaWeight_ray, ?_⟩
  · rw [gammaWeight]
    push_cast
    ring
  · rw [gammaWeight]
    push_cast
    ring

/-! ### The cells as sets of values -/

/-- The value of a nonzero element. -/
def valueOf (x : VFU) (hx : x ≠ 0) : GammaU :=
  ⟨DiamondIntegral.Section2.vfValue x, fun h => hx ((DiamondIntegral.Section2.vfValue_eq_infinity_iff x).mp h)⟩

theorem valueOf_lt {x y : VFU} (hx : x ≠ 0) (hy : y ≠ 0) : valueOf x hx < valueOf y hy ↔ w y < w x := val_lt_iff x y

theorem valueOf_one : valueOf 1 one_ne_zero = 1 := Subtype.ext (map_one Values.vfValueHom)

theorem valueOf_mul {x y : VFU} (hx : x ≠ 0) (hy : y ≠ 0) : valueOf (x * y) (mul_ne_zero hx hy) = valueOf x hx * valueOf y hy :=
  Subtype.ext (map_mul Values.vfValueHom x y)

theorem valueOf_pow {x : VFU} (hx : x ≠ 0) (n : ℕ) : valueOf (x ^ n) (pow_ne_zero n hx) = valueOf x hx ^ n := by
  induction n with
  | zero =>
    refine Eq.trans ?_ (valueOf_one.trans (pow_zero _).symm)
    exact Subtype.ext (by change DiamondIntegral.Section2.vfValue (x ^ 0) = _; rw [pow_zero]; rfl)
  | succ n ih =>
    rw [pow_succ (valueOf x hx), ← ih, ← valueOf_mul]
    exact Subtype.ext (by change DiamondIntegral.Section2.vfValue (x ^ (n + 1)) = _; rw [pow_succ]; rfl)

theorem valueOf_uniformizer : valueOf tU tU_ne_zero = piV ambient := rfl

/-- The range of `ξ` on an arm of `A_o` is `v(ξ) ∈ (0, 1/3)`. -/
theorem mem_valueInterval_iff {ξ : VFU} (hξ : ξ ≠ 0) : ![valueOf ξ hξ] ∈ valueInterval ↔ w ξ < 1 ∧ w tU < w ξ ^ 3 := by
  change 1 < valueOf ξ hξ ∧ valueOf ξ hξ ^ 3 < piV ambient ↔ _
  rw [← valueOf_one, ← valueOf_uniformizer, ← valueOf_pow, valueOf_lt, valueOf_lt, map_one, map_pow]

/-- The range of `ω` on the central cell of `B_{3,o}` is `v(ω) ∈ H`. -/
theorem mem_valueRay_iff {s ω : VFU} (hs : s ^ 3 = tU) (hω : ω ≠ 0) : ![valueOf ω hω] ∈ valueRay ↔ w (s * ω) < 1 := by
  change 1 < piV ambient * valueOf ω hω ^ 3 ↔ _
  rw [← valueOf_one, ← valueOf_uniformizer, ← valueOf_pow, ← valueOf_mul, valueOf_lt, map_one, ← hs, ← mul_pow, map_pow]
  exact pow_lt_one_iff_of_nonneg zero_le three_ne_zero

/-- The range of `(ω, ξ)` on an arm of `B_{3,o}` is `(v(ω), v(ξ)) ∈ Q`. -/
theorem mem_valueCone_iff {ω ξ : VFU} (hω : ω ≠ 0) (hξ : ξ ≠ 0) : ![valueOf ω hω, valueOf ξ hξ] ∈ valueCone ↔
    w ξ < 1 ∧ w (tU * ω ^ 3) < w ξ ^ 3 := by
  change 1 < piV ambient * valueOf ω hω ^ 3 ∧ 1 < valueOf ξ hξ ∧ valueOf ξ hξ ^ 3 < piV ambient * valueOf ω hω ^ 3 ↔ _
  rw [← valueOf_one, ← valueOf_uniformizer, ← valueOf_pow, ← valueOf_pow, ← valueOf_mul, valueOf_lt, valueOf_lt, valueOf_lt, map_one, map_pow w ξ]
  exact ⟨fun h => h.2, fun h => ⟨h.2.trans (pow_lt_one₀ zero_le h.1 three_ne_zero), h⟩⟩

end MotivicDuality.Section8
