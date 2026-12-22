import MotivicDualitySection4.CoefficientAlgebra
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Pairings and base change of refined modules (Section 4.1)

A bilinear map `M × N → Q` extends to a bilinear map of the refined modules `M ⊕ P M`, `N ⊕ P N`, `Q ⊕ P Q` over the coefficient
algebra. The identification `𝓡 ⊗ M = M ⊕ P M` is linear over the coefficient algebra, natural in `M`, and carries the two
evaluations to those induced by the evaluations of the coefficient algebra.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicDuality.Section4

open scoped TensorProduct

variable {R : Type*} [CommRing R] {L : Rˣ} {M N Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup Q] [Module R Q]

namespace RefinedModule

/-- Two additive maps on a refined module agree if they agree on `x` and on `P x`. -/
theorem addHom_ext {G : Type*} [AddCommGroup G] {f g : RefinedModule L M →+ G} (h : ∀ x, f (of L x) = g (of L x))
    (h' : ∀ x, f (ofP L x) = g (ofP L x)) : f = g := by
  ext1 z
  rw [eq_of_add_ofP z, map_add, map_add, h, h']

/-- The extension of a bilinear map to the refined modules, `(x + P y) (x' + P y') = x x' + P (x y' + y x' - c y y')`. -/
def map₂ (b : M →ₗ[R] N →ₗ[R] Q) :
    RefinedModule L M →ₗ[CoeffAlg L] RefinedModule L N →ₗ[CoeffAlg L] RefinedModule L Q :=
  LinearMap.mk₂ (CoeffAlg L)
    (fun z w => ⟨b z.re w.re, b z.re w.im + b z.im w.re + (1 - (L : R)) • b z.im w.im⟩)
    (fun z z' w => by
      ext
      · simp
      · simp only [add_re, add_im, map_add, LinearMap.add_apply]; module)
    (fun t z w => by
      ext
      · simp
      · simp only [smul_re, smul_im, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]; module)
    (fun z w w' => by
      ext
      · simp
      · simp only [add_re, add_im, map_add]; module)
    (fun t z w => by
      ext
      · simp
      · simp only [smul_re, smul_im, map_add, map_smul]; module)

theorem map₂_apply (b : M →ₗ[R] N →ₗ[R] Q) (z : RefinedModule L M) (w : RefinedModule L N) :
    map₂ b z w = ⟨b z.re w.re, b z.re w.im + b z.im w.re + (1 - (L : R)) • b z.im w.im⟩ := rfl

theorem map₂_of_of (b : M →ₗ[R] N →ₗ[R] Q) (x : M) (y : N) : map₂ b (of L x) (of L y) = of L (b x y) := by
  ext <;> simp [map₂_apply]

/-- The bounded evaluation is multiplicative. -/
theorem eb_map₂ (b : M →ₗ[R] N →ₗ[R] Q) (z : RefinedModule L M) (w : RefinedModule L N) :
    eb L Q (map₂ b z w) = b (eb L M z) (eb L N w) := rfl

/-- The geometric evaluation is multiplicative. -/
theorem eg_map₂ (b : M →ₗ[R] N →ₗ[R] Q) (z : RefinedModule L M) (w : RefinedModule L N) :
    eg L Q (map₂ b z w) = b (eg L M z) (eg L N w) := by
  simp only [eg_apply, map₂_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  module

variable (L) in
/-- The refined module of the coefficient ring is the coefficient algebra. -/
def selfEquiv : RefinedModule L R ≃ₗ[CoeffAlg L] CoeffAlg L where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' t z := by
    ext
    · simp
    · simp only [smul_im, smul_eq_mul, RingHom.id_apply, QuadraticAlgebra.im_mul]

@[simp] theorem selfEquiv_re (z : RefinedModule L R) : (selfEquiv L z).re = z.re := rfl
@[simp] theorem selfEquiv_im (z : RefinedModule L R) : (selfEquiv L z).im = z.im := rfl

theorem selfEquiv_of (r : R) : selfEquiv L (of L r) = CoeffAlg.ofR L r := rfl

/-- Maps of refined modules compose. -/
theorem map_comp (g : N →ₗ[R] Q) (f : M →ₗ[R] N) (z : RefinedModule L M) : map (g ∘ₗ f) z = map g (map f z) := rfl

theorem map_id (z : RefinedModule L M) : map (LinearMap.id : M →ₗ[R] M) z = z := rfl

/-- An isomorphism of modules induces an isomorphism of the refined modules. -/
def mapEquiv (f : M ≃ₗ[R] N) : RefinedModule L M ≃ₗ[CoeffAlg L] RefinedModule L N :=
  { map f.toLinearMap with
    invFun := map f.symm.toLinearMap
    left_inv := fun z => by ext <;> simp
    right_inv := fun z => by ext <;> simp }

theorem mapEquiv_apply (f : M ≃ₗ[R] N) (z : RefinedModule L M) : mapEquiv f z = map f.toLinearMap z := rfl

/-! ### The base change `𝓡 ⊗ M` -/

@[simp] theorem tensorEquiv_tmul (t : CoeffAlg L) (x : M) : tensorEquiv (t ⊗ₜ[R] x) = t • of L x := rfl

theorem tensorEquiv_smul (t : CoeffAlg L) (z : CoeffAlg L ⊗[R] M) : tensorEquiv (t • z) = t • tensorEquiv z := by
  induction z using TensorProduct.inductionOn with
  | tmul s x => rw [TensorProduct.smul_tmul', tensorEquiv_tmul, tensorEquiv_tmul, smul_eq_mul, mul_smul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem tensorEquiv_lTensor (f : M →ₗ[R] N) (z : CoeffAlg L ⊗[R] M) :
    tensorEquiv (f.lTensor (CoeffAlg L) z) = map f (tensorEquiv z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s x => rw [LinearMap.lTensor_tmul, tensorEquiv_tmul, tensorEquiv_tmul, map_smul, map_of]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end RefinedModule

end MotivicDuality.Section4
