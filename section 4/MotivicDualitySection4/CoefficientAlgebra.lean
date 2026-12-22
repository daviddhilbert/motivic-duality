import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The coefficient algebra (Section 4.1)

Let `R` be a commutative ring with a unit `L` (the Lefschetz class) and put `c = L - 1`. The
coefficient algebra is `𝓡 = R[P] / (P (P + c))`. It is implemented as the quadratic algebra on the
basis `1, P` with `P ^ 2 = -c P`; `CoeffAlg.adjoinRootEquiv` identifies it with the quotient of the
polynomial ring in the paper.

For an `R`-module `M`, the module `𝓡 ⊗ M = M ⊕ P M` is implemented as `RefinedModule L M`, whose
elements are pairs `(x, y)` standing for `x + P y`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace MotivicDuality.Section4

variable {R : Type*} [CommRing R]

/-- The coefficient algebra `𝓡 = R[P] / (P (P + L - 1))` of (4.1), on the basis `1, P`. -/
abbrev CoeffAlg (L : Rˣ) : Type _ := QuadraticAlgebra R 0 (1 - (L : R))

namespace CoeffAlg

variable (L : Rˣ)

/-- The punctured direction `P`. -/
def P : CoeffAlg L := ⟨0, 1⟩

/-- The constant coefficients. -/
def ofR : R →+* CoeffAlg L := algebraMap R (CoeffAlg L)

/-- The value `a = 1 + L⁻¹ P` of an infinitesimal disc. -/
def a : CoeffAlg L := ⟨1, ((L⁻¹ : Rˣ) : R)⟩

variable {L}

@[simp] theorem P_re : (P L).re = 0 := rfl
@[simp] theorem P_im : (P L).im = 1 := rfl
@[simp] theorem one_re' : (1 : CoeffAlg L).re = 1 := rfl
@[simp] theorem one_im' : (1 : CoeffAlg L).im = 0 := rfl
@[simp] theorem ofR_re (r : R) : (ofR L r).re = r := rfl
@[simp] theorem ofR_im (r : R) : (ofR L r).im = 0 := rfl
@[simp] theorem a_re : (a L).re = 1 := rfl
@[simp] theorem a_im : (a L).im = ((L⁻¹ : Rˣ) : R) := rfl

/-- The defining relation `P (P + c) = 0`. -/
theorem P_mul_P_add : P L * (P L + ofR L ((L : R) - 1)) = 0 := by
  ext <;> simp

theorem P_mul_P : P L * P L = -(ofR L ((L : R) - 1) * P L) := by
  ext <;> simp

/-- Every element is `r + P h` for unique `r` and `h`: the direct sum in (4.1). -/
theorem eq_ofR_add (z : CoeffAlg L) : z = ofR L z.re + P L * ofR L z.im := by
  ext <;> simp

theorem a_eq : a L = 1 + ofR L ((L⁻¹ : Rˣ) : R) * P L := by
  ext <;> simp

/-- The scissors decomposition of a disc into its center and its punctured part. -/
theorem a_eq_one_add_a_mul_P : a L = 1 + a L * P L := by
  ext
  · simp
  · simp; linear_combination L.mul_inv

/-- (4.3): the inverse of `a` is `1 - P`. -/
theorem a_mul_one_sub_P : a L * (1 - P L) = 1 := by
  ext
  · simp
  · simp; linear_combination L.mul_inv

/-- (4.3): `a P = L⁻¹ P`. -/
theorem a_mul_P : a L * P L = ofR L ((L⁻¹ : Rˣ) : R) * P L := by
  ext
  · simp
  · simp; linear_combination -L.mul_inv

variable (L) in
/-- `a` as a unit of the coefficient algebra. -/
def aUnit : (CoeffAlg L)ˣ where
  val := a L
  inv := 1 - P L
  val_inv := a_mul_one_sub_P
  inv_val := by rw [mul_comm]; exact a_mul_one_sub_P

@[simp] theorem coe_aUnit : ((aUnit L : (CoeffAlg L)ˣ) : CoeffAlg L) = a L := rfl

theorem coe_aUnit_inv : (((aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) = 1 - P L := rfl

theorem P_eq_one_sub : P L = 1 - (((aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) := by
  rw [coe_aUnit_inv]; ring

/-- The relation of the disc presentation (4.5). -/
theorem disc_relation : (a L - 1) * (ofR L (L : R) * a L - 1) = 0 := by
  ext
  · simp
  · simp; ring

theorem P_eq : P L = ofR L (L : R) * (a L - 1) := by
  ext <;> simp

/-- (4.14), second equality: `a (L + 1) - 1 = L a ^ 2`. -/
theorem a_mul_L_add_one : a L * (ofR L (L : R) + 1) - 1 = ofR L (L : R) * a L ^ 2 := by
  linear_combination -(disc_relation (L := L))

theorem aInv_mul_P :
    (((aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) * P L = ofR L (L : R) * P L := by
  rw [coe_aUnit_inv]; ext <;> simp

/-- `a⁻¹ ^ q P = L ^ q P`. -/
theorem aInv_pow_mul_P (q : ℕ) :
    (((aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) ^ q * P L = ofR L ((L : R) ^ q) * P L := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, mul_assoc, aInv_mul_P, mul_left_comm, ih, pow_succ, map_mul]
    ring

/-- The identity `1 - a ^ (-r) = P (1 + L + ⋯ + L ^ (r - 1))`, used in Section 6. -/
theorem one_sub_aInv_pow (r : ℕ) :
    1 - (((aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) ^ r =
      P L * ofR L (∑ q ∈ Finset.range r, (L : R) ^ q) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, map_add, mul_add, ← ih, mul_comm (P L), ← aInv_pow_mul_P,
      P_eq_one_sub]
    ring

/-! ### The two evaluations -/

variable (L) in
/-- The bounded evaluation `P ↦ 0`. -/
def eb : CoeffAlg L →+* R where
  toFun z := z.re
  map_one' := rfl
  map_mul' z w := by simp
  map_zero' := rfl
  map_add' _ _ := rfl

variable (L) in
/-- The geometric evaluation `P ↦ 1 - L`. -/
def eg : CoeffAlg L →+* R where
  toFun z := z.re + (1 - (L : R)) * z.im
  map_one' := by simp
  map_mul' z w := by simp; ring
  map_zero' := by simp
  map_add' z w := by simp; ring

@[simp] theorem eb_apply (z : CoeffAlg L) : eb L z = z.re := rfl
theorem eg_apply (z : CoeffAlg L) : eg L z = z.re + (1 - (L : R)) * z.im := rfl

@[simp] theorem eg_ofR (r : R) : eg L (ofR L r) = r := by simp [eg_apply]
@[simp] theorem eg_P : eg L (P L) = 1 - (L : R) := by simp [eg_apply]
@[simp] theorem eb_a : eb L (a L) = 1 := rfl

@[simp] theorem eg_a : eg L (a L) = ((L⁻¹ : Rˣ) : R) := by
  rw [eg_apply, a_re, a_im, sub_mul, Units.mul_inv]; ring

/-- The kernel of the pair of evaluations (4.11), for the coefficient algebra. -/
theorem eb_eg_eq_zero_iff (z : CoeffAlg L) :
    eb L z = 0 ∧ eg L z = 0 ↔ ∃ h : R, ((L : R) - 1) * h = 0 ∧ z = P L * ofR L h := by
  constructor
  · rintro ⟨h0, h1⟩
    rw [eb_apply] at h0
    rw [eg_apply, h0, zero_add] at h1
    refine ⟨z.im, by linear_combination -h1, ?_⟩
    conv_lhs => rw [eq_ofR_add z, h0]
    simp
  · rintro ⟨h, hh, rfl⟩
    refine ⟨by simp, ?_⟩
    rw [map_mul, eg_P, eg_ofR]
    linear_combination -hh

/-! ### The presentation in the paper -/

open Polynomial in
/-- The quotient `R[P] / (P (P + c))`, as written in (4.1). -/
abbrev Quotient (L : Rˣ) : Type _ := AdjoinRoot (X * (X + C ((L : R) - 1)) : R[X])

open Polynomial in
/-- The quadratic algebra is the quotient `R[P] / (P (P + c))` of the paper. -/
def adjoinRootEquiv (L : Rˣ) : Quotient L ≃ₐ[R] CoeffAlg L := by
  have hrel : (aeval (P L)) (X * (X + C ((L : R) - 1)) : R[X]) = 0 := by
    have h := P_mul_P_add (L := L)
    simpa [ofR] using h
  have hroot : AdjoinRoot.root (X * (X + C ((L : R) - 1)) : R[X]) *
      AdjoinRoot.root (X * (X + C ((L : R) - 1)) : R[X]) =
      (0 : R) • 1 + (1 - (L : R)) • AdjoinRoot.root (X * (X + C ((L : R) - 1)) : R[X]) := by
    have h := AdjoinRoot.eval₂_root (X * (X + C ((L : R) - 1)) : R[X])
    simp only [eval₂_mul, eval₂_X, eval₂_add, eval₂_C] at h
    rw [Algebra.smul_def, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_zero]
    have h1 : (1 - (L : R)) = -((L : R) - 1) := by ring
    rw [h1, map_neg]
    linear_combination h
  refine AlgEquiv.ofAlgHom (AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (P L) ?_)
    (QuadraticAlgebra.lift ⟨AdjoinRoot.root _, hroot⟩) ?_ ?_
  · simpa [aeval_def] using hrel
  · ext <;> simp [P, QuadraticAlgebra.omega]
  · ext; simp [P]

end CoeffAlg

/-! ### Refined modules -/

/-- The module `𝓡 ⊗ M = M ⊕ P M` of (4.1). The pair `(re, im)` stands for `re + P im`. -/
@[ext] structure RefinedModule (L : Rˣ) (M : Type*) where
  /-- The constant coefficient. -/
  re : M
  /-- The coefficient of `P`. -/
  im : M

namespace RefinedModule

section AddGroup

variable {L : Rˣ} {M : Type*}

/-- The underlying pair. -/
def equivProd : RefinedModule L M ≃ M × M where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [AddCommGroup M]

instance : AddCommGroup (RefinedModule L M) := equivProd.addCommGroup

@[simp] theorem add_re (z w : RefinedModule L M) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : RefinedModule L M) : (z + w).im = z.im + w.im := rfl
@[simp] theorem zero_re : (0 : RefinedModule L M).re = 0 := rfl
@[simp] theorem zero_im : (0 : RefinedModule L M).im = 0 := rfl
@[simp] theorem neg_re (z : RefinedModule L M) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : RefinedModule L M) : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : RefinedModule L M) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : RefinedModule L M) : (z - w).im = z.im - w.im := rfl

end AddGroup

variable {L : Rˣ} {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- `(r + P s) (x + P y) = r x + P (r y + s x - c s y)`. -/
instance : SMul (CoeffAlg L) (RefinedModule L M) where
  smul t z := ⟨t.re • z.re, t.re • z.im + t.im • z.re + ((1 - (L : R)) * t.im) • z.im⟩

@[simp] theorem smul_re (t : CoeffAlg L) (z : RefinedModule L M) : (t • z).re = t.re • z.re := rfl
@[simp] theorem smul_im (t : CoeffAlg L) (z : RefinedModule L M) :
    (t • z).im = t.re • z.im + t.im • z.re + ((1 - (L : R)) * t.im) • z.im := rfl

instance : Module (CoeffAlg L) (RefinedModule L M) where
  one_smul z := by ext <;> simp
  mul_smul s t z := by
    ext
    · simp [mul_smul]
    · simp only [smul_im, smul_re, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      module
  smul_zero t := by ext <;> simp
  smul_add t z w := by
    ext
    · simp
    · simp only [smul_im, add_re, add_im]; module
  add_smul s t z := by
    ext
    · simp [add_smul]
    · simp only [smul_im, add_im, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; module
  zero_smul z := by ext <;> simp

variable (L) in
/-- The inclusion of the constant coefficients. -/
def of : M →+ RefinedModule L M where
  toFun x := ⟨x, 0⟩
  map_zero' := rfl
  map_add' x y := by ext <;> simp

variable (L) in
/-- The inclusion `x ↦ P x` of the puncture summand. -/
def ofP : M →+ RefinedModule L M where
  toFun x := ⟨0, x⟩
  map_zero' := rfl
  map_add' x y := by ext <;> simp

@[simp] theorem of_re (x : M) : (of L x).re = x := rfl
@[simp] theorem of_im (x : M) : (of L x).im = 0 := rfl
@[simp] theorem ofP_re (x : M) : (ofP L x).re = 0 := rfl
@[simp] theorem ofP_im (x : M) : (ofP L x).im = x := rfl

theorem P_smul_of (x : M) : CoeffAlg.P L • of L x = ofP L x := by ext <;> simp

theorem ofR_smul_of (r : R) (x : M) : CoeffAlg.ofR L r • of L x = of L (r • x) := by ext <;> simp

theorem ofR_smul_ofP (r : R) (x : M) : CoeffAlg.ofR L r • ofP L x = ofP L (r • x) := by
  ext <;> simp

theorem eq_of_add_ofP (z : RefinedModule L M) : z = of L z.re + ofP L z.im := by ext <;> simp

theorem of_injective : Function.Injective (of L : M → RefinedModule L M) :=
  fun _ _ h => congrArg re h

/-- (4.2): multiplication by `P` is injective on constant coefficients. -/
theorem ofP_injective : Function.Injective (ofP L : M → RefinedModule L M) :=
  fun _ _ h => congrArg im h

variable (L M) in
/-- The bounded evaluation `x + P y ↦ x`. -/
def eb : RefinedModule L M →+ M where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

variable (L M) in
/-- The geometric evaluation `x + P y ↦ x + (1 - L) y`. -/
def eg : RefinedModule L M →+ M where
  toFun z := z.re + (1 - (L : R)) • z.im
  map_zero' := by simp
  map_add' z w := by simp only [add_re, add_im]; module

@[simp] theorem eb_apply (z : RefinedModule L M) : eb L M z = z.re := rfl
theorem eg_apply (z : RefinedModule L M) : eg L M z = z.re + (1 - (L : R)) • z.im := rfl

@[simp] theorem eg_of (x : M) : eg L M (of L x) = x := by simp [eg_apply]
@[simp] theorem eg_ofP (x : M) : eg L M (ofP L x) = (1 - (L : R)) • x := by simp [eg_apply]

theorem eb_smul (t : CoeffAlg L) (z : RefinedModule L M) :
    eb L M (t • z) = CoeffAlg.eb L t • eb L M z := rfl

theorem eg_smul (t : CoeffAlg L) (z : RefinedModule L M) :
    eg L M (t • z) = CoeffAlg.eg L t • eg L M z := by
  simp only [eg_apply, CoeffAlg.eg_apply, smul_re, smul_im]; module

/-- (4.4): `P z = P e_g(z)`. -/
theorem P_smul (z : RefinedModule L M) : CoeffAlg.P L • z = ofP L (eg L M z) := by
  ext
  · simp
  · simp [eg_apply]

/-- The kernel of the bounded evaluation is the puncture summand. -/
theorem eb_eq_zero_iff (z : RefinedModule L M) : eb L M z = 0 ↔ z = ofP L z.im := by
  constructor
  · intro h; ext
    · simpa using h
    · rfl
  · intro h; rw [h]; rfl

/-- (4.11): the kernel of the pair of evaluations is `P {h : c h = 0}`. -/
theorem eb_eg_eq_zero_iff (z : RefinedModule L M) :
    eb L M z = 0 ∧ eg L M z = 0 ↔ ∃ h : M, ((L : R) - 1) • h = 0 ∧ z = ofP L h := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨z.im, ?_, (eb_eq_zero_iff z).mp h0⟩
    rw [eb_apply] at h0
    rw [eg_apply, h0, zero_add] at h1
    rw [← neg_sub, neg_smul, h1, neg_zero]
  · rintro ⟨h, hh, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [eg_ofP, ← neg_sub, neg_smul, hh, neg_zero]

/-- The map induced on refined modules by an `R`-linear map. -/
def map (f : M →ₗ[R] N) : RefinedModule L M →ₗ[CoeffAlg L] RefinedModule L N where
  toFun z := ⟨f z.re, f z.im⟩
  map_add' z w := by ext <;> simp
  map_smul' t z := by ext <;> simp

@[simp] theorem map_re (f : M →ₗ[R] N) (z : RefinedModule L M) : (map f z).re = f z.re := rfl
@[simp] theorem map_im (f : M →ₗ[R] N) (z : RefinedModule L M) : (map f z).im = f z.im := rfl

theorem map_of (f : M →ₗ[R] N) (x : M) : map f (of L x) = of L (f x) := by ext <;> simp

theorem map_ofP (f : M →ₗ[R] N) (x : M) : map f (ofP L x) = ofP L (f x) := by ext <;> simp

theorem eb_map (f : M →ₗ[R] N) (z : RefinedModule L M) : eb L N (map f z) = f (eb L M z) := rfl

theorem eg_map (f : M →ₗ[R] N) (z : RefinedModule L M) : eg L N (map f z) = f (eg L M z) := by
  simp [eg_apply]

instance : Module R (RefinedModule L M) := Module.compHom _ (CoeffAlg.ofR L)

theorem algebra_smul (r : R) (z : RefinedModule L M) : r • z = CoeffAlg.ofR L r • z := rfl

instance : IsScalarTower R (CoeffAlg L) (RefinedModule L M) where
  smul_assoc r t z := by
    rw [algebra_smul, ← mul_smul]
    congr 1
    rw [Algebra.smul_def]; rfl

open scoped TensorProduct in
/-- `RefinedModule L M` is the base change `𝓡 ⊗ M` of (4.1). -/
def tensorEquiv : CoeffAlg L ⊗[R] M ≃ₗ[R] RefinedModule L M := by
  refine LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun t =>
          { toFun := fun x => t • of L x
            map_add' := fun x y => by rw [map_add, smul_add]
            map_smul' := fun r x => by
              rw [RingHom.id_apply, algebra_smul, ← ofR_smul_of, smul_smul, smul_smul, mul_comm] }
        map_add' := fun s t => by ext1 x; exact add_smul s t _
        map_smul' := fun r t => by ext1 x; exact smul_assoc r t _ })
    { toFun := fun z => (1 : CoeffAlg L) ⊗ₜ[R] z.re + CoeffAlg.P L ⊗ₜ[R] z.im
      map_add' := fun z w => by
        simp only [add_re, add_im, TensorProduct.tmul_add]; abel
      map_smul' := fun r z => by
        simp only [algebra_smul, smul_re, smul_im, CoeffAlg.ofR_re, CoeffAlg.ofR_im, mul_zero,
          zero_smul, add_zero, TensorProduct.tmul_smul, smul_add, RingHom.id_apply] } ?_ ?_
  · ext z <;> simp
  · ext t x
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.comp_apply,
      TensorProduct.curry_apply, LinearMap.coe_restrictScalars, TensorProduct.lift.tmul,
      LinearMap.coe_mk, AddHom.coe_mk, smul_re, smul_im, of_re, of_im, smul_zero, add_zero,
      zero_add, LinearMap.id_apply]
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    ext <;> simp

end RefinedModule

end MotivicDuality.Section4
