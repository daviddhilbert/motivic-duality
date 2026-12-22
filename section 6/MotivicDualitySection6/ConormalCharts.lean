import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import MotivicDualitySection6.ConormalRank
import MotivicDualitySection6.SymmetricProj

/-!
# Charts for the conormal module of a smooth subvariety

Let `i : S → X` be a closed immersion of schemes smooth over `k`, of relative dimensions `e` and `d`. Then `S` is covered by affine opens `U` of `X` on which the conormal module is free of
rank `d - e`, and on such an open `Proj Sym (I / I ^ 2)` is the product of `S ∩ U` with projective space over `k`.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicDuality.Section6

open AlgebraicGeometry CategoryTheory Module
open AlgebraicGeometry.Scheme (AffineZariskiSite)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a free module with a finite basis the projective spectrum of the symmetric algebra is the base change of projective space over `k`. -/
theorem exists_isPullback_of_basis {k R M κ : Type} [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup M] [Module R M] [Finite κ] (b : Basis κ R M) :
    ∃ q : Proj (symGrading R M) ⟶ Proj (MvPolynomial.homogeneousSubmodule κ k),
      IsPullback q (symToSpec R M) (projToSpec κ k) (Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
  obtain ⟨e, he⟩ := exists_projIso_of_basis b
  refine ⟨e.hom ≫ Proj.map (coeffMap κ k R) (coeffMap_irrelevant κ k R), ?_⟩
  refine (projectiveSpace_isPullback κ k R).of_iso' e (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · simp
  · simpa using he
  · simp
  · simp

variable {S X : Scheme.{0}} (i : S ⟶ X) [IsClosedImmersion i]

/-- The part of a closed subscheme in an affine open `U` is the spectrum of the quotient by the ideal on `U`. -/
theorem exists_isPullback_quotient (U : X.AffineZariskiSite) :
    ∃ g : Spec (.of (Γ(X, U.1) ⧸ i.ker.ideal ⟨U.1, U.2⟩)) ⟶ S,
      IsPullback g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal ⟨U.1, U.2⟩)))) i (IsAffineOpen.fromSpec U.2) := by
  let V : X.affineOpens := ⟨U.1, U.2⟩
  let j : Spec (.of (Γ(X, U.1) ⧸ i.ker.ideal V)) ⟶ i.image := i.ker.subschemeCover.f V
  let jOpen : IsOpenImmersion j := i.ker.subschemeCover.map_prop V
  have h : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (i.ker.ideal V))))
      j U.2.fromSpec i.imageι := by
    refine IsOpenImmersion.isPullback _ j _ _ ?_ ?_
    · exact (i.ker.subschemeCover_map_subschemeι V).trans (i.ker.glueDataObjι_ι V)
    · rw [IsAffineOpen.opensRange_fromSpec]
      exact (i.ker.opensRange_subschemeCover_map V).symm
  refine ⟨j ≫ inv i.toImage, ?_⟩
  exact (h.of_iso' (Iso.refl _) (Iso.refl _) (asIso i.toImage) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)).flip

/-- Every point of a smooth closed subscheme of a smooth scheme has an affine open neighborhood in the ambient scheme on which the conormal module is free of rank `d - e`. -/
theorem exists_affine_basis_cotangent {k : Type} [CommRing k] (x : X ⟶ Spec (.of k)) {d e : ℕ} (hX : SmoothOfRelativeDimension d x)
    (hS : SmoothOfRelativeDimension e (i ≫ x)) (s : S) :
    e ≤ d ∧ ∃ U : X.AffineZariskiSite, i s ∈ U.1 ∧
      Nonempty (Basis (Fin (d - e)) (Γ(X, U.1) ⧸ i.ker.ideal ⟨U.1, U.2⟩) (i.ker.ideal ⟨U.1, U.2⟩).Cotangent) := by
  obtain ⟨U₀, hU₀, hs, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := i s) (by simp)
  let V : X.AffineZariskiSite := ⟨U₀, hU₀⟩
  let A := Γ(X, U₀)
  let I : Ideal A := i.ker.ideal ⟨U₀, hU₀⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hU₀.fromSpec ≫ x)
  let algebraA : Algebra k A := φ.hom.toAlgebra
  have hA : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, hφ]
    simpa using (smoothOfRelativeDimension_comp (n := 0) (m := d) hU₀.fromSpec x)
  obtain ⟨g, hg⟩ := exists_isPullback_quotient i V
  let gOpen : IsOpenImmersion g :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hg.flip inferInstance
  have hB : SmoothOfRelativeDimension e (Spec.map (CommRingCat.ofHom (algebraMap k (A ⧸ I)))) := by
    rw [IsScalarTower.algebraMap_eq k A (A ⧸ I), CommRingCat.ofHom_comp, Spec.map_comp,
      RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, hφ, ← Category.assoc]
    change SmoothOfRelativeDimension e ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ hU₀.fromSpec) ≫ x)
    rw [← hg.w, Category.assoc]
    simpa using (smoothOfRelativeDimension_comp (n := 0) (m := e) g (i ≫ x))
  let p := hU₀.primeIdealOf ⟨i s, hs⟩
  have hI : I ≤ p.asIdeal := by
    change p ∈ PrimeSpectrum.zeroLocus (I : Set A)
    rw [← hU₀.fromSpec_preimage_zeroLocus]
    change hU₀.fromSpec p ∈ X.zeroLocus (I : Set A)
    rw [hU₀.fromSpec_primeIdealOf]
    exact (Scheme.IdealSheafData.mem_support_iff.mp (i.range_subset_ker_support ⟨s, rfl⟩)) ⟨U₀, hU₀⟩
  obtain ⟨hed, f, hf, hb⟩ := exists_basis_cotangent I hA hB p.asIdeal p.isPrime hI
  let U := V.basicOpen f
  have hsU : i s ∈ U.1 := by
    change i s ∈ X.basicOpen f
    have hp : p ∈ hU₀.fromSpec ⁻¹ᵁ X.basicOpen f := by
      rwa [hU₀.fromSpec_preimage_basicOpen]
    change hU₀.fromSpec p ∈ X.basicOpen f at hp
    simpa only [p, hU₀.fromSpec_primeIdealOf] using hp
  have localization : IsLocalization.Away f Γ(X, X.basicOpen f) := hU₀.isLocalization_basicOpen f
  have basis := hb Γ(X, X.basicOpen f)
  have hmap : I.map (algebraMap A Γ(X, X.basicOpen f)) = i.ker.ideal ⟨U.1, U.2⟩ :=
    i.ker.map_ideal_basicOpen ⟨U₀, hU₀⟩ f
  rw [hmap] at basis
  exact ⟨hed, U, hsU, basis⟩

end MotivicDuality.Section6
