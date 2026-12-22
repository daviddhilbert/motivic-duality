import MotivicDualitySection4.CoefficientAlgebra

/-!
# Refined involutions (Section 4.3)

The formal part of Proposition 4.2: the consequences of the properties of the refined involution.
The properties are bundled in two structures:

* `RefinedInvolution L`: a ring involution `F` of the coefficient algebra with `F(P) = -L⁻¹ P`;
* `RefinedInvolution.OnModule Φ M`: an `F`-semilinear involution of `M ⊕ P M`.

They are interfaces, not hypotheses on the literature: `RefinedTheorem` constructs them for the Grothendieck
groups of varieties, with `F` and `F_S` the refined volume of the twist.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace MotivicDuality.Section4

variable {R : Type*} [CommRing R] {L : Rˣ}

open CoeffAlg

/-- A refined involution of the coefficient algebra (Proposition 4.2, the case of a point). -/
structure RefinedInvolution (L : Rˣ) where
  /-- The ring endomorphism `F`. -/
  F : CoeffAlg L →+* CoeffAlg L
  /-- (4.15). -/
  F_P : F (P L) = -(ofR L ((L⁻¹ : Rˣ) : R) * P L)
  /-- (4.14). -/
  F_L : F (ofR L (L : R)) = ofR L (L : R) * a L ^ 2
  /-- `F` is an involution. -/
  F_F : ∀ z, F (F z) = z
  /-- (4.16), first identity. -/
  eb_F : ∀ r : R, eb L (F (ofR L r)) = r

namespace RefinedInvolution

variable (Φ : RefinedInvolution L)

theorem F_aInv : Φ.F (((aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) = a L := by
  rw [coe_aUnit_inv, map_sub, map_one, Φ.F_P, a_eq]; ring

theorem F_a : Φ.F (a L) = (((aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) := by
  rw [← Φ.F_aInv, Φ.F_F]

theorem F_a_pow (n : ℕ) :
    Φ.F (a L ^ n) = (((aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) ^ n := by
  rw [map_pow, F_a]

/-- Ordinary duality on the coefficient ring: the geometric evaluation of `F`. -/
def D : R →+* R := (eg L).comp (Φ.F.comp (ofR L))

theorem D_apply (r : R) : Φ.D r = eg L (Φ.F (ofR L r)) := rfl

/-- (3.7): `D(L) = L⁻¹`. -/
theorem D_L : Φ.D (L : R) = ((L⁻¹ : Rˣ) : R) := by
  rw [D_apply, Φ.F_L, map_mul, map_pow, eg_ofR, eg_a, pow_two, ← mul_assoc, Units.mul_inv, one_mul]

theorem D_L_inv : Φ.D ((L⁻¹ : Rˣ) : R) = (L : R) := by
  have h : Φ.D (L : R) * Φ.D ((L⁻¹ : Rˣ) : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  rw [D_L] at h
  calc Φ.D ((L⁻¹ : Rˣ) : R) = (L : R) * (((L⁻¹ : Rˣ) : R) * Φ.D ((L⁻¹ : Rˣ) : R)) := by
        rw [← mul_assoc, Units.mul_inv, one_mul]
    _ = _ := by rw [h, mul_one]

/-- The geometric evaluation carries `F` to `D` on the whole coefficient algebra. -/
theorem eg_F (z : CoeffAlg L) : eg L (Φ.F z) = Φ.D (eg L z) := by
  conv_lhs => rw [eq_ofR_add z]
  rw [map_add, map_mul, Φ.F_P, map_add, map_mul, map_neg, map_mul, eg_ofR, eg_P, ← D_apply,
    ← D_apply, eg_apply, map_add, map_mul, map_sub, map_one, D_L]
  linear_combination Φ.D z.im * L.inv_mul

/-- `D` is an involution (Theorem 3.3, the case of a point). -/
theorem D_D (r : R) : Φ.D (Φ.D r) = r := by
  rw [Φ.D_apply r, ← eg_F, Φ.F_F, eg_ofR]

/-- The bounded evaluation of `F` is the bounded evaluation. -/
theorem eb_F' (z : CoeffAlg L) : eb L (Φ.F z) = eb L z := by
  conv_lhs => rw [eq_ofR_add z]
  rw [map_add, map_mul, Φ.F_P, map_add, Φ.eb_F, map_mul, map_neg, map_mul]
  simp

/-- An `F`-semilinear involution of `M ⊕ P M` (Proposition 4.2, for a base `S`). -/
structure OnModule (M : Type*) [AddCommGroup M] [Module R M] where
  /-- The additive map `F_S`. -/
  F : RefinedModule L M →+ RefinedModule L M
  /-- External semilinearity. -/
  F_smul : ∀ (t : CoeffAlg L) (z : RefinedModule L M), F (t • z) = Φ.F t • F z
  /-- `F_S` is an involution. -/
  F_F : ∀ z, F (F z) = z
  /-- (4.16), first identity. -/
  eb_F : ∀ x : M, RefinedModule.eb L M (F (RefinedModule.of L x)) = x

namespace OnModule

open RefinedModule

variable {Φ} {M : Type*} [AddCommGroup M] [Module R M] (Ψ : Φ.OnModule M)

/-- Ordinary duality over the base: the geometric evaluation of `F_S`. -/
def D : M →+ M := (eg L M).comp (Ψ.F.comp (of L))

theorem D_apply (x : M) : Ψ.D x = eg L M (Ψ.F (of L x)) := rfl

theorem F_ofP (x : M) :
    Ψ.F (ofP L x) = -(ofP L (((L⁻¹ : Rˣ) : R) • Ψ.D x)) := by
  rw [← P_smul_of, Ψ.F_smul, Φ.F_P, neg_smul, mul_smul, P_smul, ofR_smul_ofP, ← D_apply]

/-- (5.4): `F_S (P α) = -L⁻¹ P D_S α`. -/
theorem F_P_smul_of (x : M) :
    Ψ.F (CoeffAlg.P L • of L x) = -(CoeffAlg.P L • of L (((L⁻¹ : Rˣ) : R) • Ψ.D x)) := by
  rw [P_smul_of, F_ofP, P_smul_of]

/-- Semilinearity of the ordinary duality. -/
theorem D_smul (r : R) (x : M) : Ψ.D (r • x) = Φ.D r • Ψ.D x := by
  rw [D_apply, ← ofR_smul_of, Ψ.F_smul, eg_smul]; rfl

/-- The geometric evaluation carries `F_S` to `D_S`. -/
theorem eg_F (z : RefinedModule L M) : eg L M (Ψ.F z) = Ψ.D (eg L M z) := by
  conv_lhs => rw [eq_of_add_ofP z]
  rw [map_add, F_ofP, map_add, map_neg, eg_ofP, ← D_apply, RefinedModule.eg_apply, map_add, D_smul, map_sub,
    map_one, Φ.D_L, smul_smul, ← sub_eq_add_neg, sub_eq_add_neg, ← neg_smul]
  congr 2
  linear_combination L.inv_mul

/-- `D_S` is an involution (Theorem 3.3). -/
theorem D_D (x : M) : Ψ.D (Ψ.D x) = x := by
  rw [Ψ.D_apply x, ← eg_F, Ψ.F_F, eg_of]

/-- The bounded evaluation of `F_S` is the bounded evaluation. -/
theorem eb_F' (z : RefinedModule L M) : eb L M (Ψ.F z) = eb L M z := by
  conv_lhs => rw [eq_of_add_ofP z]
  rw [map_add, F_ofP, map_add, Ψ.eb_F]
  simp

/-- A refined eigenclass of index `n` is an ordinary one. -/
theorem D_of_F_eq {n : ℕ} {x : M} (h : Ψ.F (of L x) = a L ^ n • of L x) :
    Ψ.D x = ((L⁻¹ : Rˣ) : R) ^ n • x := by
  rw [D_apply, h, eg_smul, map_pow, eg_a, eg_of]

end OnModule

end RefinedInvolution

end MotivicDuality.Section4
