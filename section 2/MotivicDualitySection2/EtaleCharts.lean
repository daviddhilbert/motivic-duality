import MotivicDualitySection2.VarietyPoints
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Etale.Locus
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Kaehler.JacobiZariski
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Unramified.LocalStructure

/-! # Étale coordinate projections on affine charts -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory KaehlerDifferential Topology TopologicalSpace
open scoped AlgebraicGeometry TensorProduct
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

namespace MotivicDuality.Section2

attribute [local instance] chartAlgebra

private theorem formallyEtale_of_coordinate_basis {R S : Type} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FormallySmooth R S] {n : ℕ} (z : Fin n → S)
    (b : Module.Basis (Fin n) S Ω[S⁄R]) (hb : ∀ j, b j = D R S (z j)) :
    letI : Algebra (MvPolynomial (Fin n) R) S :=
      (MvPolynomial.aeval (R := R) z).toRingHom.toAlgebra
    Algebra.FormallyEtale (MvPolynomial (Fin n) R) S := by
  let P := MvPolynomial (Fin n) R
  let selected : Algebra P S := (MvPolynomial.aeval (R := R) z).toRingHom.toAlgebra
  let tower : IsScalarTower R P S := IsScalarTower.of_algebraMap_eq' <|
    ((MvPolynomial.aeval (R := R) z).comp_algebraMap).symm
  change Algebra.FormallyEtale P S
  let c := (mvPolynomialBasis R (Fin n)).baseChange S
  let e := c.equiv b (Equiv.refl _)
  have hc (j : Fin n) : c j = 1 ⊗ₜ D R P (MvPolynomial.X j) := by
    simp only [c, Module.Basis.baseChange_apply, mvPolynomialBasis_apply, P]
  have hmap : mapBaseChange R P S = e.toLinearMap := by
    apply c.ext
    intro j
    rw [hc j]
    rw [mapBaseChange_tmul, map_D, one_smul]
    have he : e (c j) = b j := by simp [e]
    change D R S (algebraMap P S (MvPolynomial.X j)) = e (1 ⊗ₜ D R P (MvPolynomial.X j))
    rw [← hc j, he, hb]
    congr 1
    exact MvPolynomial.aeval_X z j
  have hbij : Function.Bijective (mapBaseChange R P S) := hmap.symm ▸ e.bijective
  have hΩ : Subsingleton Ω[S⁄P] := by
    have hzero : map R P S S = 0 :=
      (LinearMap.surjective_iff_eq_zero_of_exact (exact_mapBaseChange_map R P S)).mp hbij.2
    refine ⟨fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := map_surjective R P S x
    obtain ⟨y, rfl⟩ := map_surjective R P S y
    simp [hzero]
  have hH : Subsingleton (Algebra.H1Cotangent P S) := by
    have hzero : Algebra.H1Cotangent.δ R P S = 0 :=
      (LinearMap.injective_iff_eq_zero_of_exact (Algebra.H1Cotangent.exact_δ_mapBaseChange R P S)).mp
        hbij.1
    have hsurj : Function.Surjective (Algebra.H1Cotangent.map R P S S) :=
      (LinearMap.surjective_iff_eq_zero_of_exact (Algebra.H1Cotangent.exact_map_δ R P S)).mpr hzero
    exact hsurj.subsingleton
  exact ⟨hΩ, hH⟩

private theorem span_coordinate_differentials {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] {m : ℕ} (z : Fin m → A)
    (hz : Function.Surjective (MvPolynomial.aeval (R := R) z)) :
    Submodule.span A (Set.range (D R A ∘ z)) = ⊤ := by
  rw [eq_top_iff, ← span_range_derivation R A, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Algebra.adjoin R (Set.range z) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact hz x
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact Submodule.subset_span (Set.mem_range_self j)
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy =>
      rw [Derivation.leibniz]
      exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)

private theorem exists_etale_coordinates_atPrime {R A : Type} [CommRing R] [CommRing A]
    [Algebra R A] {m n : ℕ} (z : Fin m → A)
    (hz : Function.Surjective (MvPolynomial.aeval (R := R) z)) (p : PrimeSpectrum A)
    [Algebra.FormallySmooth R (Localization.AtPrime p.asIdeal)]
    (hdim : Module.finrank (Localization.AtPrime p.asIdeal) Ω[Localization.AtPrime p.asIdeal⁄R] = n) :
    ∃ β : Fin n ↪ Fin m,
      letI : Algebra (MvPolynomial (Fin n) R) A :=
        (MvPolynomial.aeval (R := R) (z ∘ β)).toRingHom.toAlgebra
      Algebra.IsEtaleAt (MvPolynomial (Fin n) R) p.asIdeal := by
  classical
  let T := Localization.AtPrime p.asIdeal
  have hgen : Algebra.FiniteType R A := .of_surjective (MvPolynomial.aeval z) hz
  have hs : Submodule.span T (Set.range (fun j => D R T (algebraMap A T (z j)))) = ⊤ := by
    simpa only [← Set.range_comp, Function.comp_def, map_D] using
      span_eq_top_of_isLocalizedModule T p.asIdeal.primeCompl (map R R A T)
        (span_coordinate_differentials z hz)
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat _ hs
  have hfinite : Finite κ := Module.Finite.finite_basis b
  have hcard : Nat.card κ = n := (Module.finrank_eq_nat_card_basis b).symm.trans hdim
  let e : Fin n ≃ κ := (Finite.equivFinOfCardEq hcard).symm
  have hinj : Function.Injective a := by
    intro i j hij
    exact b.injective (by rw [hb i, hb j, hij])
  let β : Fin n ↪ Fin m := e.toEmbedding.trans ⟨a, hinj⟩
  refine ⟨β, ?_⟩
  let q := MvPolynomial.aeval (R := R) (z ∘ β)
  let selected : Algebra (MvPolynomial (Fin n) R) A := q.toRingHom.toAlgebra
  let z' : Fin n → T := fun j => algebraMap A T (z (β j))
  have hcomp : algebraMap (MvPolynomial (Fin n) R) T =
      (MvPolynomial.aeval (R := R) z').toRingHom := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin n) R) A T]
    change ((IsScalarTower.toAlgHom R A T).comp q).toRingHom = _
    congr 1
    ext j
    simp [q, z']
  change Algebra.FormallyEtale (MvPolynomial (Fin n) R) T
  have hb' (j : Fin n) : b.reindex e.symm j = D R T (z' j) := by
    simpa [z', β] using hb (e j)
  have het := formallyEtale_of_coordinate_basis z' (b.reindex e.symm) hb'
  rw [← RingHom.formallyEtale_algebraMap, hcomp]
  exact het

private theorem finite_algHom_of_etale {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.Etale k A] : Finite (A →ₐ[k] k) := by
  let := Algebra.QuasiFinite.finite_primeSpectrum (R := k) (S := A)
  refine Finite.of_injective
    (fun f : A →ₐ[k] k => PrimeSpectrum.comap f.toRingHom (IsLocalRing.closedPoint k)) ?_
  intro f g h
  change PrimeSpectrum.comap f.toRingHom (IsLocalRing.closedPoint k) =
    PrimeSpectrum.comap g.toRingHom (IsLocalRing.closedPoint k) at h
  ext a
  have hmem : a - algebraMap k A (f a) ∈
      (PrimeSpectrum.comap f.toRingHom (IsLocalRing.closedPoint k)).asIdeal := by
    change f (a - algebraMap k A (f a)) ∈ IsLocalRing.maximalIdeal k
    simp
  rw [h] at hmem
  change g (a - algebraMap k A (f a)) ∈ IsLocalRing.maximalIdeal k at hmem
  exact (sub_eq_zero.mp (by simpa [IsLocalRing.maximalIdeal_eq_bot] using hmem)).symm

private def scaleVariables {n : ℕ} (c : Fin n → ℂ) (hc : ∀ j, c j ≠ 0) :
    MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ := by
  let f := MvPolynomial.aeval (R := ℂ) (fun j => c j • (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
  let g := MvPolynomial.aeval (R := ℂ) (fun j => (c j)⁻¹ • (MvPolynomial.X j : MvPolynomial (Fin n) ℂ))
  refine AlgEquiv.ofAlgHom f g ?_ ?_ <;> ext j <;> simp [f, g, smul_smul, hc j]

universe u

private theorem formallyEtale_respectsIso : RingHom.RespectsIso.{u} @RingHom.FormallyEtale := by
  have h (R S : Type u) [CommRing R] [CommRing S] (f : R →+* S) :
      f.FormallyEtale ↔ f.FormallyUnramified ∧ f.FormallySmooth := by
    let := f.toAlgebra
    exact Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth
  use fun f e hf => (h _ _ _).mpr ((RingHom.FormallyUnramified.respectsIso.and
    RingHom.FormallySmooth.respectsIso).1 f e ((h _ _ _).mp hf))
  exact fun f e hf => (h _ _ _).mpr ((RingHom.FormallyUnramified.respectsIso.and
    RingHom.FormallySmooth.respectsIso).2 f e ((h _ _ _).mp hf))

namespace AffineCoordinates

variable {X : Object} (a : AffineCoordinates X) (i : Fin a.m)
variable {n : ℕ} (β : Fin n ↪ Fin (a.n i))

/-- The coordinate projection pulls back each variable to its selected generator. -/
def selectedPolynomialMap : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(X.scheme, a.U i) :=
  MvPolynomial.aeval (R := ℂ) (a.coord i ∘ β)

/-- The algebra structure on the chart induced by the selected coordinates. -/
@[instance_reducible] def selectedAlgebra : Algebra (MvPolynomial (Fin n) ℂ) Γ(X.scheme, a.U i) :=
  (a.selectedPolynomialMap i β).toRingHom.toAlgebra

/-- The coordinate projection from the affine chart to affine space. -/
def etaleProjection : Spec Γ(X.scheme, a.U i) ⟶ Spec (.of (MvPolynomial (Fin n) ℂ)) :=
  Spec.map (CommRingCat.ofHom (a.selectedPolynomialMap i β).toRingHom)

/-- Evaluate the selected coordinates at a point of the chart. -/
def selectedCoords {R : Type} [CommRing R] [Algebra ℂ R] (x : X.Points R)
    (hx : a.InChart i x) : Fin n → R :=
  fun j => a.coords i x hx (β j)

private theorem selected_finitePresentation :
    letI := a.selectedAlgebra i β
    Algebra.FinitePresentation (MvPolynomial (Fin n) ℂ) Γ(X.scheme, a.U i) := by
  let := a.selectedAlgebra i β
  have : Algebra.FiniteType ℂ Γ(X.scheme, a.U i) :=
    Algebra.FiniteType.of_surjective (a.polynomialMap i) (a.polynomialMap_surjective i)
  have : IsScalarTower ℂ (MvPolynomial (Fin n) ℂ) Γ(X.scheme, a.U i) :=
    IsScalarTower.of_algebraMap_eq fun c => ((a.selectedPolynomialMap i β).commutes c).symm
  exact Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.of_restrictScalars_finiteType ℂ (MvPolynomial (Fin n) ℂ) _)

/-- The chart projection at an algebra-valued point is classified by the selected coordinate tuple. -/
theorem selectedCoords_spec {R : Type} [CommRing R] [Algebra ℂ R] (x : X.Points R)
    (hx : a.InChart i x) :
    Spec.map (CommRingCat.ofHom (a.eval i x hx).toRingHom) ≫ a.etaleProjection i β =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (a.selectedCoords i β x hx)).toRingHom) := by
  have h : (a.eval i x hx).comp (a.selectedPolynomialMap i β) =
      MvPolynomial.aeval (a.selectedCoords i β x hx) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [selectedPolynomialMap, selectedCoords, coords]
  rw [etaleProjection, ← Spec.map_comp]
  exact congrArg (fun f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] R =>
    Spec.map (CommRingCat.ofHom f.toRingHom)) h

/-- The étale locus of the coordinate projection, viewed as an open of the variety. -/
def etaleLocus : X.scheme.Opens :=
  letI := a.selectedAlgebra i β
  haveI := a.selected_finitePresentation i β
  (a.affine i).fromSpec ''ᵁ ⟨Algebra.etaleLocus (MvPolynomial (Fin n) ℂ) Γ(X.scheme, a.U i),
    Algebra.isOpen_etaleLocus⟩

/-- The étale locus is contained in the chart. -/
theorem etaleLocus_le : a.etaleLocus i β ≤ a.U i := by
  rw [← (a.affine i).opensRange_fromSpec]
  exact Set.image_subset_range _ _

/-- A prime of the chart maps into the locus exactly when its local ring is formally étale. -/
theorem fromSpec_mem_etaleLocus_iff (q : PrimeSpectrum Γ(X.scheme, a.U i)) :
    letI := a.selectedAlgebra i β
    (a.affine i).fromSpec q ∈ a.etaleLocus i β ↔
      Algebra.IsEtaleAt (MvPolynomial (Fin n) ℂ) q.asIdeal := by
  let := a.selectedAlgebra i β
  have hinj := (a.affine i).fromSpec.isOpenEmbedding.injective
  change (a.affine i).fromSpec q ∈ (a.affine i).fromSpec ''
    Algebra.etaleLocus (MvPolynomial (Fin n) ℂ) Γ(X.scheme, a.U i) ↔ _
  exact ⟨fun ⟨r, hr, he⟩ => hinj he ▸ hr, fun h => ⟨q, h, rfl⟩⟩

/-- Every point of the étale locus has a polynomial principal neighborhood with étale coordinate algebra. -/
theorem exists_etale_basicOpen {x : X.scheme} (hx : x ∈ a.etaleLocus i β) :
    letI := a.selectedAlgebra i β
    ∃ p : MvPolynomial (Fin (a.n i)) ℂ, x ∈ X.scheme.basicOpen (a.polynomialMap i p) ∧
      X.scheme.basicOpen (a.polynomialMap i p) ≤ a.etaleLocus i β ∧
      Algebra.Etale (MvPolynomial (Fin n) ℂ) (Localization.Away (a.polynomialMap i p)) := by
  let := a.selectedAlgebra i β
  have := a.selected_finitePresentation i β
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hqf, hf⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hq Algebra.isOpen_etaleLocus
  obtain ⟨p, rfl⟩ := a.polynomialMap_surjective i f
  refine ⟨p, ?_, ?_, Algebra.basicOpen_subset_etaleLocus_iff_etale.mp hf⟩
  · rw [← (a.affine i).fromSpec_image_basicOpen]
    exact ⟨q, hqf, rfl⟩
  · rw [← (a.affine i).fromSpec_image_basicOpen]
    exact Set.image_mono hf

private theorem local_smooth_and_finrank {n : ℕ} [SmoothOfRelativeDimension n X.toC]
    (p : PrimeSpectrum Γ(X.scheme, a.U i)) :
    Algebra.FormallySmooth ℂ (Localization.AtPrime p.asIdeal) ∧
      Module.finrank (Localization.AtPrime p.asIdeal) Ω[Localization.AtPrime p.asIdeal⁄ℂ] = n := by
  let A := Γ(X.scheme, a.U i)
  let T := Localization.AtPrime p.asIdeal
  have hspec : SmoothOfRelativeDimension n (Spec.map (chartToC X (a.U i))) := by
    rw [chartToC_spec X (a.affine i)]
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + n) ((a.affine i).fromSpec ≫ X.toC))
  have hloc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap ℂ A) :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).mp hspec
  obtain ⟨s, hs, hstd⟩ := hloc
  obtain ⟨f, hfs, hfp⟩ : ∃ f ∈ s, f ∉ p.asIdeal := by
    by_contra! h
    exact p.isPrime.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.mpr h))
  let B := Localization.Away f
  have hB : Algebra.IsStandardSmoothOfRelativeDimension n ℂ B := by
    apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := n)).mp
    rw [IsScalarTower.algebraMap_eq ℂ A B]
    exact hstd f hfs
  have hle : Submonoid.powers f ≤ p.asIdeal.primeCompl := Submonoid.powers_le.mpr hfp
  let algebraBT : Algebra B T :=
    IsLocalization.localizationAlgebraOfSubmonoidLe B T _ _ hle
  have towerABT : IsScalarTower A B T :=
    IsLocalization.localization_isScalarTower_of_submonoid_le B T _ _ hle
  have towerCBT : IsScalarTower ℂ B T := IsScalarTower.to₁₃₄ ℂ A B T
  have hlocal : IsLocalization (p.asIdeal.primeCompl.map (algebraMap A B)) T :=
    IsLocalization.isLocalization_of_submonoid_le B T _ _ hle
  have hEtale : Algebra.FormallyEtale B T :=
    Algebra.FormallyEtale.of_isLocalization (p.asIdeal.primeCompl.map (algebraMap A B))
  have hStd : Algebra.IsStandardSmooth ℂ B := hB.isStandardSmooth n
  have hSm : Algebra.FormallySmooth ℂ B := inferInstance
  refine ⟨Algebra.FormallySmooth.comp ℂ B T, ?_⟩
  have hNontriv : Nontrivial B := (algebraMap B T).domain_nontrivial
  have hrank : Module.rank B Ω[B⁄ℂ] = n :=
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n
  calc
    Module.finrank T Ω[T⁄ℂ] = Module.finrank T (T ⊗[B] Ω[B⁄ℂ]) :=
      (tensorKaehlerEquivOfFormallyEtale ℂ B T).symm.finrank_eq
    _ = Module.finrank B Ω[B⁄ℂ] := Module.finrank_baseChange
    _ = n := Module.finrank_eq_of_rank_eq hrank

/-- The étale loci of the projections to the relative number of coordinates cover the chart. -/
theorem exists_mem_etaleLocus {n : ℕ} [SmoothOfRelativeDimension n X.toC]
    {x : X.scheme} (hx : x ∈ a.U i) :
    ∃ β : Fin n ↪ Fin (a.n i), x ∈ a.etaleLocus i β := by
  change x ∈ (a.U i : Set X.scheme) at hx
  rw [← (a.affine i).range_fromSpec] at hx
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨hsmooth, hrank⟩ := local_smooth_and_finrank a i p (n := n)
  obtain ⟨β, hβ⟩ := exists_etale_coordinates_atPrime (a.coord i) (a.generates i) p hrank
  exact ⟨β, (a.fromSpec_mem_etaleLocus_iff i β p).mpr hβ⟩

/-- The union of the selected étale loci is the entire affine chart. -/
theorem iSup_etaleLocus {n : ℕ} [SmoothOfRelativeDimension n X.toC] :
    ⨆ β : Fin n ↪ Fin (a.n i), a.etaleLocus i β = a.U i := by
  apply le_antisymm (iSup_le fun β => a.etaleLocus_le i β)
  intro x hx
  obtain ⟨β, hβ⟩ := exists_mem_etaleLocus a i hx (n := n)
  exact le_iSup (a.etaleLocus i) β hβ

/-- The coordinate étale locus is invariant under an automorphism scaling the chart generators. -/
theorem etaleLocus_preimage_eq (σ : X.scheme ≅ X.scheme) (hσ : σ.hom ≫ X.toC = X.toC)
    (hU : σ.hom ''ᵁ a.U i = a.U i) (c : Fin (a.n i) → ℂ) (hc : ∀ j, c j ≠ 0)
    (heigen : ∀ j, σ.hom.appLE (a.U i) (a.U i)
      (by
        have h := σ.hom.preimage_image_eq (a.U i)
        rw [hU] at h
        exact h.ge) (a.coord i j) = c j • a.coord i j) :
    σ.hom ⁻¹ᵁ a.etaleLocus i β = a.etaleLocus i β := by
  let U := a.U i
  let A := Γ(X.scheme, U)
  let P := MvPolynomial (Fin n) ℂ
  have hpre : σ.hom ⁻¹ᵁ U = U := by
    have h := σ.hom.preimage_image_eq (a.U i)
    rw [hU] at h
    exact h
  let pull : A ⟶ A := σ.hom.appLE U U hpre.ge
  have : IsIso (homOfLE hpre.ge : U ⟶ σ.hom ⁻¹ᵁ U) := isIso_homOfLE hpre.symm
  have hpull : IsIso pull := by
    dsimp [pull, Scheme.Hom.appLE]
    infer_instance
  have hconst : chartToC X U ≫ pull = chartToC X U := by
    simp only [chartToC, Category.assoc, pull, Scheme.Hom.appLE_comp_appLE, hσ]
  let e : A ≃ₐ[ℂ] A :=
    { (asIso pull).commRingCatIsoToRingEquiv with
      commutes' := fun z => congrArg (fun f : CommRingCat.of ℂ ⟶ A => f z) hconst }
  let s : P ≃ₐ[ℂ] P := scaleVariables (c ∘ β) (fun j => hc (β j))
  let f := a.selectedPolynomialMap i β
  have hcomm : e.toAlgHom.comp f = f.comp s.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    change e (f (MvPolynomial.X j)) = f (s (MvPolynomial.X j))
    rw [show f (MvPolynomial.X j) = a.coord i (β j) from MvPolynomial.aeval_X _ _,
      show s (MvPolynomial.X j) = c (β j) • MvPolynomial.X j from MvPolynomial.aeval_X _ _]
    change pull (a.coord i (β j)) = f (c (β j) • MvPolynomial.X j)
    rw [heigen (β j), map_smul]
    simp [f, selectedPolynomialMap]
  have hSpec : Spec.map pull ≫ (a.affine i).fromSpec = (a.affine i).fromSpec ≫ σ.hom :=
    IsAffineOpen.SpecMap_appLE_fromSpec σ.hom (a.affine i) (a.affine i) hpre.ge
  have hloc (q : PrimeSpectrum A) :
      (a.affine i).fromSpec (Spec.map pull q) ∈ a.etaleLocus i β ↔
        (a.affine i).fromSpec q ∈ a.etaleLocus i β := by
    rw [a.fromSpec_mem_etaleLocus_iff i β, a.fromSpec_mem_etaleLocus_iff i β]
    let q' : PrimeSpectrum A := PrimeSpectrum.comap pull.hom q
    let t := Localization.localRingEquiv q'.asIdeal q.asIdeal e.toRingEquiv rfl
    let := a.selectedAlgebra i β
    let F (p : PrimeSpectrum A) := (algebraMap A (Localization.AtPrime p.asIdeal)).comp f.toRingHom
    change Algebra.FormallyEtale P (Localization.AtPrime q'.asIdeal) ↔
      Algebra.FormallyEtale P (Localization.AtPrime q.asIdeal)
    rw [← RingHom.formallyEtale_algebraMap, ← RingHom.formallyEtale_algebraMap]
    change (F q').FormallyEtale ↔ (F q).FormallyEtale
    have ht : t.toRingHom.comp (F q') = (F q).comp s.toRingEquiv.toRingHom := by
      apply RingHom.ext
      intro p
      change t (algebraMap A (Localization.AtPrime q'.asIdeal) (f p)) =
        algebraMap A (Localization.AtPrime q.asIdeal) (f (s p))
      calc
        _ = algebraMap A (Localization.AtPrime q.asIdeal) (e (f p)) :=
          Localization.localRingHom_to_map q'.asIdeal q.asIdeal e.toRingEquiv.toRingHom rfl (f p)
        _ = _ := congrArg (algebraMap A (Localization.AtPrime q.asIdeal))
          (AlgHom.congr_fun hcomm p)
    calc
      (F q').FormallyEtale ↔ (t.toRingHom.comp (F q')).FormallyEtale :=
        (formallyEtale_respectsIso.cancel_right_isIso (CommRingCat.ofHom (F q'))
          t.toCommRingCatIso.hom).symm
      _ ↔ (F q).FormallyEtale := by
        rw [ht]
        exact formallyEtale_respectsIso.cancel_left_isIso s.toRingEquiv.toCommRingCatIso.hom
          (CommRingCat.ofHom (F q))
  ext x
  change σ.hom x ∈ a.etaleLocus i β ↔ x ∈ a.etaleLocus i β
  by_cases hx : x ∈ U
  · obtain ⟨q, rfl⟩ : x ∈ Set.range (a.affine i).fromSpec := (a.affine i).range_fromSpec ▸ hx
    have hq := congrArg (fun f : Spec A ⟶ X.scheme => f q) hSpec
    change (a.affine i).fromSpec (Spec.map pull q) = σ.hom ((a.affine i).fromSpec q) at hq
    rw [← hq]
    exact hloc q
  · constructor
    · intro h
      have hm : x ∈ σ.hom ⁻¹ᵁ U := a.etaleLocus_le i β h
      exact False.elim (hx (hpre ▸ hm))
    · exact fun h => False.elim (hx (a.etaleLocus_le i β h))

section PrincipalFibre

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

private def pointOfEval (e : Γ(X.scheme, a.U i) →ₐ[ℂ] S) :
    {y : X.Points S // a.InChart i y} := by
  let y : X.Points S :=
    ⟨Spec.map (CommRingCat.ofHom e.toRingHom) ≫ (a.affine i).fromSpec, by
      rw [Category.assoc, ← chartToC_spec X (a.affine i), ← Spec.map_comp]
      congr 1
      ext c
      exact e.commutes c⟩
  refine ⟨y, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact (IsAffineOpen.range_fromSpec (a.affine i)) ▸
    Set.mem_range_self (Spec.map (CommRingCat.ofHom e.toRingHom) p)

private theorem eval_pointOfEval (e : Γ(X.scheme, a.U i) →ₐ[ℂ] S) :
    a.eval i (a.pointOfEval i e).val (a.pointOfEval i e).property = e := by
  apply specMapAlgHom_injective
  apply (cancel_mono (a.affine i).fromSpec).mp
  exact a.eval_spec i _ _

local notation "P" => MvPolynomial (Fin n) ℂ
variable (h : Γ(X.scheme, a.U i)) (x : Fin n → R) (φ : R →ₐ[ℂ] S)

private def fibreEvalEquiv : {y : X.Points S // ∃ hy : a.InChart i y,
    IsUnit (a.eval i y hy h) ∧ a.selectedCoords i β y hy = φ ∘ x} ≃
    {e : Γ(X.scheme, a.U i) →ₐ[ℂ] S // IsUnit (e h) ∧
      e.comp (a.selectedPolynomialMap i β) = MvPolynomial.aeval (φ ∘ x)} where
  toFun y := ⟨a.eval i y.val y.property.choose, y.property.choose_spec.1, by
    apply MvPolynomial.algHom_ext
    intro j
    simpa [selectedPolynomialMap, selectedCoords, coords] using
      congrFun y.property.choose_spec.2 j⟩
  invFun e := ⟨(a.pointOfEval i e.val).val, (a.pointOfEval i e.val).property, by
    rw [a.eval_pointOfEval]
    exact e.property.1, by
    funext j
    have hj := DFunLike.congr_fun e.property.2 (MvPolynomial.X j)
    simpa [selectedPolynomialMap, selectedCoords, coords, a.eval_pointOfEval] using hj⟩
  left_inv y := by
    apply Subtype.ext
    apply Object.Points.ext
    exact a.eval_spec i _ _
  right_inv e := Subtype.ext (a.eval_pointOfEval i e.val)

private def fibreLocalizeEquiv :
    letI := a.selectedAlgebra i β
    letI := (MvPolynomial.aeval (R := ℂ) (φ ∘ x)).toRingHom.toAlgebra
    {e : Γ(X.scheme, a.U i) →ₐ[ℂ] S // IsUnit (e h) ∧
      e.comp (a.selectedPolynomialMap i β) = MvPolynomial.aeval (φ ∘ x)}
        ≃ (Localization.Away h →ₐ[P] S) := by
  letI := a.selectedAlgebra i β
  letI : Algebra P S := (MvPolynomial.aeval (R := ℂ) (φ ∘ x)).toRingHom.toAlgebra
  refine ⟨fun e => ?_, fun f => ?_, ?_, ?_⟩
  · let f : Γ(X.scheme, a.U i) →ₐ[P] S :=
      { __ := e.val.toRingHom
        commutes' := fun p => DFunLike.congr_fun e.property.2 p }
    exact IsLocalization.Away.liftAlgHom h (f := f) e.property.1
  · let fA : Γ(X.scheme, a.U i) →ₐ[P] S := f.comp (Algebra.ofId Γ(X.scheme, a.U i) (Localization.Away h) |>.restrictScalars P)
    let e : Γ(X.scheme, a.U i) →ₐ[ℂ] S :=
      { __ := fA.toRingHom
        commutes' := fun c => by
          have hc := fA.commutes (MvPolynomial.C c)
          simpa [selectedAlgebra, selectedPolynomialMap, RingHom.algebraMap_toAlgebra] using hc }
    exact ⟨e, IsUnit.map f (IsLocalization.Away.algebraMap_isUnit h), by
      apply AlgHom.ext
      intro p
      exact fA.commutes p⟩
  · intro e
    apply Subtype.ext
    apply AlgHom.ext
    intro g
    exact IsLocalization.Away.lift_eq h e.property.1 g
  · intro f
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers h)
    apply RingHom.ext
    intro g
    exact IsLocalization.Away.lift_eq h (S := Localization.Away h)
      (IsUnit.map f (IsLocalization.Away.algebraMap_isUnit h)) g

/-- Points in a principal open above the given tuple are homomorphisms from its base-changed algebra. -/
def basicOpenFibreEquiv :
    letI := a.selectedAlgebra i β
    letI : Algebra P R := (MvPolynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
    letI : Algebra R S := φ.toRingHom.toAlgebra
    {y : X.Points S // ∃ hy : a.InChart i y,
    IsUnit (a.eval i y hy h) ∧ a.selectedCoords i β y hy = φ ∘ x} ≃ (R ⊗[P] Localization.Away h →ₐ[R] S) := by
  letI := a.selectedAlgebra i β
  letI : Algebra P R := (MvPolynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  letI : Algebra R S := φ.toRingHom.toAlgebra
  letI : Algebra P S := (MvPolynomial.aeval (R := ℂ) (φ ∘ x)).toRingHom.toAlgebra
  haveI : IsScalarTower P R S := IsScalarTower.of_algebraMap_eq fun p => by
    change MvPolynomial.aeval (φ ∘ x) p = φ (MvPolynomial.aeval x p)
    exact (MvPolynomial.comp_aeval_apply x φ p).symm
  exact (a.fibreEvalEquiv i β h x φ).trans <|
    (a.fibreLocalizeEquiv i β h x φ).trans <|
      Algebra.TensorProduct.liftEquivRight P R (Localization.Away h) S

/-- On a pure tensor from the chart ring, the fibre map evaluates the chart function. -/
theorem basicOpenFibreEquiv_tmul
    (y : {y : X.Points S // ∃ hy : a.InChart i y,
      IsUnit (a.eval i y hy h) ∧ a.selectedCoords i β y hy = φ ∘ x})
    (r : R) (g : Γ(X.scheme, a.U i)) :
    letI := a.selectedAlgebra i β
    letI : Algebra P R := (MvPolynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
    a.basicOpenFibreEquiv i β h x φ y (r ⊗ₜ[P] algebraMap _ (Localization.Away h) g) =
      φ r * a.eval i y.val y.property.choose g := by
  simp only [basicOpenFibreEquiv, Equiv.trans_apply,
    Algebra.TensorProduct.liftEquivRight_apply, Algebra.TensorProduct.lift_tmul]
  congr 1
  exact IsLocalization.Away.lift_eq h y.property.choose_spec.1 g

end PrincipalFibre

section FieldFibre

variable {k : Type} [Field k] [Algebra ℂ k]

/-- Each coordinate fibre in an étale locus has finitely many points over any field extension. -/
theorem finite_etaleLocus_fibre (c : Fin n → k) :
    {y : X.Points k | y.closedImage ∈ a.etaleLocus i β ∧
      ∃ hy : a.InChart i y, a.selectedCoords i β y hy = c}.Finite := by
  classical
  let := X.locally_finite_type
  let := X.compact
  let : IsNoetherian X.scheme := { __ := LocallyOfFiniteType.isLocallyNoetherian X.toC }
  let := a.selectedAlgebra i β
  let : Algebra (MvPolynomial (Fin n) ℂ) k :=
    (MvPolynomial.aeval (R := ℂ) c).toRingHom.toAlgebra
  let W := {p : MvPolynomial (Fin (a.n i)) ℂ //
    Algebra.Etale (MvPolynomial (Fin n) ℂ) (Localization.Away (a.polynomialMap i p))}
  let U (p : W) := X.scheme.basicOpen (a.polynomialMap i p.1)
  obtain ⟨s, hs⟩ := (NoetherianSpace.isCompact (a.etaleLocus i β : Set X.scheme)).elim_finite_subcover
    (fun p : W => (U p : Set X.scheme)) (fun p => (U p).isOpen) (by
      intro x hx
      obtain ⟨p, hp, _, he⟩ := a.exists_etale_basicOpen i β hx
      exact Set.mem_iUnion.mpr ⟨⟨p, he⟩, hp⟩)
  let F (p : W) : Set (X.Points k) := {y | ∃ hy : a.InChart i y,
    IsUnit (a.eval i y hy (a.polynomialMap i p.1)) ∧ a.selectedCoords i β y hy = c}
  refine (s.finite_toSet.biUnion (t := F) (fun p _ => ?_)).subset ?_
  · have := p.2
    have : Algebra.Etale k (k ⊗[MvPolynomial (Fin n) ℂ]
        Localization.Away (a.polynomialMap i p.1)) := inferInstance
    have := finite_algHom_of_etale (k := k)
      (A := k ⊗[MvPolynomial (Fin n) ℂ] Localization.Away (a.polynomialMap i p.1))
    refine @Set.toFinite _ _ ?_
    exact
      (a.basicOpenFibreEquiv i β (a.polynomialMap i p.1) c (AlgHom.id ℂ k)).finite_iff.mpr this
  · rintro y ⟨hyV, hy, hcoord⟩
    obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.mp (hs hyV)
    exact Set.mem_iUnion₂.mpr ⟨p, hp, hy,
      by simpa only [a.aeval_coords, AlgHom.comp_apply] using
        (a.closedImage_mem_basicOpen_iff i y hy p.1).mp hyp, hcoord⟩

end FieldFibre

end AffineCoordinates

end MotivicDuality.Section2
