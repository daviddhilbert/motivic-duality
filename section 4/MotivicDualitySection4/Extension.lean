import MotivicDualitySection4.RefinedInvolution

/-!
# Extension of a refined map to the coefficient algebra (the algebra in Proposition 4.2)

A ring homomorphism `φ : R → 𝓡` with `φ L = L a ^ 2` extends to the coefficient algebra by
`P ↦ -L⁻¹ P`, and a `φ`-semilinear map `M → M ⊕ P M` extends in the same way. If the extensions are involutive on
`R` and on `M`, they are involutions.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicDuality.Section4

variable {R : Type*} [CommRing R] {L : Rˣ}

open CoeffAlg

/-- The image `-L⁻¹ P` of `P`. -/
def FP (L : Rˣ) : CoeffAlg L := -(ofR L ((L⁻¹ : Rˣ) : R) * P L)

theorem ofR_inv_mul : ofR L ((L⁻¹ : Rˣ) : R) * ofR L (L : R) = 1 := by
  rw [← map_mul, L.inv_mul, map_one]

theorem FP_relation : (1 - ofR L (L : R) * a L ^ 2) * FP L = FP L * FP L := by
  have hm := ofR_inv_mul (L := L)
  have ha := a_mul_P (L := L)
  have hp := P_mul_P (L := L)
  rw [map_sub, map_one] at hp
  rw [FP]
  linear_combination ofR L (L : R) * ofR L ((L⁻¹ : Rˣ) : R) * (a L + ofR L ((L⁻¹ : Rˣ) : R)) * ha +
    (ofR L ((L⁻¹ : Rˣ) : R) ^ 2 * P L + ofR L ((L⁻¹ : Rˣ) : R) * P L) * hm -
    ofR L ((L⁻¹ : Rˣ) : R) ^ 2 * hp

/-- The extension of `φ` to the coefficient algebra. -/
def extendF (φ : R →+* CoeffAlg L) (hL : φ (L : R) = ofR L (L : R) * a L ^ 2) :
    CoeffAlg L →+* CoeffAlg L where
  toFun z := φ z.re + φ z.im * FP L
  map_one' := by simp
  map_zero' := by simp
  map_add' z w := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring
  map_mul' z w := by
    have h := FP_relation (L := L)
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, map_sub, map_one, hL,
      zero_mul, add_zero]
    linear_combination φ z.im * φ w.im * h

variable (φ : R →+* CoeffAlg L) (hL : φ (L : R) = ofR L (L : R) * a L ^ 2)

theorem extendF_apply (z : CoeffAlg L) : extendF φ hL z = φ z.re + φ z.im * FP L := rfl

theorem extendF_ofR (r : R) : extendF φ hL (ofR L r) = φ r := by simp [extendF_apply]

theorem extendF_P : extendF φ hL (P L) = FP L := by simp [extendF_apply]

theorem extendF_FP : extendF φ hL (FP L) = P L := by
  have h1 : φ ((L⁻¹ : Rˣ) : R) * φ (L : R) = 1 := by rw [← map_mul, L.inv_mul, map_one]
  have hm := ofR_inv_mul (L := L)
  have ha := a_mul_P (L := L)
  rw [hL] at h1
  rw [FP, map_neg, map_mul, extendF_ofR, extendF_P, FP]
  linear_combination P L * h1 - φ ((L⁻¹ : Rˣ) : R) * ofR L (L : R) * (a L + ofR L ((L⁻¹ : Rˣ) : R)) * ha -
    φ ((L⁻¹ : Rˣ) : R) * ofR L ((L⁻¹ : Rˣ) : R) * P L * hm

/-- The refined involution of the coefficient algebra determined by `φ`. -/
def refinedOfHom (heb : ∀ r, eb L (φ r) = r) (hinv : ∀ r, extendF φ hL (φ r) = ofR L r) :
    RefinedInvolution L where
  F := extendF φ hL
  F_P := extendF_P φ hL
  F_L := by rw [extendF_ofR, hL]
  F_F z := by
    conv_lhs => rw [eq_ofR_add z]
    conv_rhs => rw [eq_ofR_add z]
    simp only [map_add, map_mul, extendF_ofR, extendF_P, extendF_FP, hinv]
  eb_F r := by rw [extendF_ofR, heb]

section Module

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The extension of a semilinear map to `M ⊕ P M`. -/
def extendModule (f : M →+ RefinedModule L M) : RefinedModule L M →+ RefinedModule L M where
  toFun z := f z.re + FP L • f z.im
  map_zero' := by simp
  map_add' z w := by simp only [RefinedModule.add_re, RefinedModule.add_im, map_add, smul_add]; abel

theorem extendModule_of (f : M →+ RefinedModule L M) (x : M) :
    extendModule f (RefinedModule.of L x) = f x := by
  change f x + FP L • f 0 = f x
  rw [map_zero, smul_zero, add_zero]

theorem extendModule_smul {f : M →+ RefinedModule L M} (hf : ∀ (r : R) x, f (r • x) = φ r • f x)
    (t : CoeffAlg L) (z : RefinedModule L M) :
    extendModule f (t • z) = extendF φ hL t • extendModule f z := by
  change f (t • z).re + FP L • f (t • z).im = (φ t.re + φ t.im * FP L) • (f z.re + FP L • f z.im)
  have hq : FP L • (φ ((1 - (L : R)) * t.im) • f z.im) = (φ t.im * FP L * FP L) • f z.im := by
    rw [smul_smul, map_mul, map_sub, map_one, hL]
    congr 1
    linear_combination φ t.im * FP_relation (L := L)
  rw [RefinedModule.smul_re, RefinedModule.smul_im, map_add, map_add, hf, hf, hf, hf, smul_add, hq]
  module

/-- The semilinear involution of `M ⊕ P M` determined by a semilinear map on `M`. -/
def onModuleOfHom (heb : ∀ r, eb L (φ r) = r) (hinv : ∀ r, extendF φ hL (φ r) = ofR L r)
    (f : M →+ RefinedModule L M) (hf : ∀ (r : R) x, f (r • x) = φ r • f x)
    (hfeb : ∀ x, RefinedModule.eb L M (f x) = x)
    (hfinv : ∀ x, extendModule f (f x) = RefinedModule.of L x) :
    (refinedOfHom φ hL heb hinv).OnModule M where
  F := extendModule f
  F_smul := extendModule_smul φ hL hf
  F_F z := by
    conv_rhs => rw [RefinedModule.eq_of_add_ofP z, ← RefinedModule.P_smul_of]
    change extendModule f (f z.re + FP L • f z.im) = _
    rw [map_add, extendModule_smul φ hL hf, extendF_FP, hfinv, hfinv]
  eb_F x := by rw [extendModule_of, hfeb]

end Module

end MotivicDuality.Section4
