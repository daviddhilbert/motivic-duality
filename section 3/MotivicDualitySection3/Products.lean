import MotivicDualitySection3.SmoothProper
import FubiniTheorems.Decomposition.ComplexPointNilpotence

/-!
# Products of smooth proper sources

Products of reduced varieties over the complex numbers are reduced, so the reduced fibre product of two smooth
varieties is their fibre product and is smooth. External products of smooth proper sources are smooth proper.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open scoped TensorProduct

/-- The tensor product of reduced complex algebras, the first of finite type, is reduced. -/
theorem isReduced_tensorProduct (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ A] [_root_.IsReduced A] [_root_.IsReduced B] : _root_.IsReduced (A ⊗[ℂ] B) := by
  let b := Module.Free.chooseBasis ℂ B
  let e := TensorProduct.equivFinsuppOfBasisRight (R := ℂ) (M := A) b
  refine ⟨fun t ht => ?_⟩
  apply e.injective
  rw [map_zero]
  ext i
  rw [Finsupp.zero_apply]
  apply complex_points_separate_zero
  intro φ
  let ψ : A ⊗[ℂ] B →ₐ[ℂ] B := Algebra.TensorProduct.lift ((Algebra.ofId ℂ B).comp φ) (AlgHom.id ℂ B)
    (fun _ _ => Commute.all _ _)
  have h0 : ψ t = 0 := (ht.map ψ).eq_zero
  have key : ∀ s : A ⊗[ℂ] B, b.repr (ψ s) i = φ (e s i) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul x y =>
      have h1 : ψ (x ⊗ₜ y) = φ x • y := by
        simp [ψ, Algebra.ofId_apply, Algebra.smul_def]
      rw [h1]
      simp [e, mul_comm]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  rw [← key, h0, map_zero, Finsupp.zero_apply]

/-- The fibre product of two varieties over the complex numbers is reduced. -/
theorem pullback_isReduced (X Y : Object) : AlgebraicGeometry.IsReduced (pullback X.toC Y.toC) := by
  have := X.reduced
  have := Y.reduced
  have := X.locally_finite_type
  let U := X.scheme.affineOpenCover
  let V := Y.scheme.affineOpenCover
  let c := Scheme.Pullback.openCoverOfLeftRight U.openCover V.openCover X.toC Y.toC
  have (k : c.I₀) : AlgebraicGeometry.IsReduced (c.X k) := by
    obtain ⟨i, j⟩ := k
    change AlgebraicGeometry.IsReduced (pullback (U.f i ≫ X.toC) (V.f j ≫ Y.toC))
    have hX : AlgebraicGeometry.IsReduced (Spec (U.X i)) := isReduced_of_isOpenImmersion (U.f i)
    have hY : AlgebraicGeometry.IsReduced (Spec (V.X j)) := isReduced_of_isOpenImmersion (V.f j)
    have hX' : _root_.IsReduced (U.X i) := (affine_isReduced_iff _).mp hX
    have hY' : _root_.IsReduced (V.X j) := (affine_isReduced_iff _).mp hY
    have hft : LocallyOfFiniteType (U.f i ≫ X.toC) := inferInstance
    generalize U.f i ≫ X.toC = f at hft ⊢
    generalize V.f j ≫ Y.toC = g
    obtain ⟨u, rfl⟩ := Spec.map_surjective f
    obtain ⟨v, rfl⟩ := Spec.map_surjective g
    let := u.hom.toAlgebra
    let := v.hom.toAlgebra
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hft
    have : Algebra.FiniteType ℂ (U.X i) := hft
    have := isReduced_tensorProduct (U.X i) (V.X j)
    exact isReduced_of_isOpenImmersion (pullbackSpecIso ℂ (U.X i) (V.X j)).hom
  exact AlgebraicGeometry.IsReduced.of_openCover _ c

/-- A product presentation is a presentation of the fibre product. -/
theorem exists_iso_pullback {P X Y : Object} (c : ProductPresentation P X Y) :
    ∃ e : P.scheme ≅ pullback X.toC Y.toC,
      e.hom ≫ pullback.fst X.toC Y.toC = c.fst.hom ∧ e.hom ≫ pullback.snd X.toC Y.toC = c.snd.hom := by
  have := pullback_isReduced X Y
  have : IsIso (schemeReductionMap (pullback X.toC Y.toC)) := by
    have := schemeReductionMap_isClosedImmersion (pullback X.toC Y.toC)
    refine ⟨schemeReductionLift (𝟙 _), ?_, schemeReductionLift_fac _⟩
    apply (cancel_mono (schemeReductionMap (pullback X.toC Y.toC))).mp
    rw [Category.assoc, schemeReductionLift_fac, Category.comp_id, Category.id_comp]
  refine ⟨c.iso ≪≫ asIso (schemeReductionMap (pullback X.toC Y.toC)), ?_, ?_⟩
  · exact Category.assoc _ _ _
  · exact Category.assoc _ _ _

/-- A product of smooth varieties of pure dimensions `m` and `n` is smooth of pure dimension `m + n`. -/
theorem product_smooth {P X Y : Object} (c : ProductPresentation P X Y) {m n : ℕ}
    (hX : SmoothOfRelativeDimension m X.toC) (hY : SmoothOfRelativeDimension n Y.toC) :
    SmoothOfRelativeDimension (m + n) P.toC := by
  obtain ⟨e, h1, -⟩ := exists_iso_pullback c
  have h : P.toC = e.hom ≫ pullback.fst X.toC Y.toC ≫ X.toC := by
    rw [← Category.assoc, h1, c.fst.overC]
  rw [h, add_comm]
  have : SmoothOfRelativeDimension (n + m) (pullback.fst X.toC Y.toC ≫ X.toC) := inferInstance
  have : SmoothOfRelativeDimension (0 + (n + m)) (e.hom ≫ pullback.fst X.toC Y.toC ≫ X.toC) := inferInstance
  rwa [zero_add] at this

/-- The projection from a product with a proper variety is proper. -/
theorem product_snd_proper {P X Y : Object} (c : ProductPresentation P X Y) (hX : IsProper X.toC) :
    IsProper c.snd.hom := by
  obtain ⟨e, -, h2⟩ := exists_iso_pullback c
  rw [← h2]
  infer_instance

/-- The external product of a smooth proper variety and a smooth proper source. -/
theorem _root_.MotivicDuality.Section2.Rel.IsSmoothProper.ext {B : Object} {m n : ℕ} {W : Object} {X : Rel B}
    (hW : SmoothOfRelativeDimension m W.toC) (hW' : IsProper W.toC) (hX : X.IsSmoothProper n) :
    (X.ext W).IsSmoothProper (m + n) where
  smooth := product_smooth (prodPres W X.source) hW hX.smooth
  proper := by
    have := hX.proper
    have := product_snd_proper (prodPres W X.source) hW'
    change IsProper ((prodPres W X.source).snd.hom ≫ X.map.hom)
    infer_instance

end MotivicDuality.Section3
