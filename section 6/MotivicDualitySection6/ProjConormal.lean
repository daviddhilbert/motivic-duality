import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.RelativeGluing
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import MotivicDualitySection6.ConormalModule
import MotivicDualitySection6.SymmetricProj

/-!
# The projectivized normal bundle of an ideal sheaf

Let `I` be a quasi-coherent ideal sheaf on `X`, with closed subscheme `S`. On an affine open `U` the conormal module `I / I ^ 2` is a module over `Γ(X, U) / I(U)`, the ring of
functions on `S ∩ U`. The schemes `Proj Sym (I / I ^ 2)` over the affine opens glue to a scheme over `X`. When `S` is a smooth subvariety of a smooth variety, this scheme is the
projectivization `ℙ(N_{S/X})` of the normal bundle: the geometric points of its fibre at a point of `S` are the lines in the normal space.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicDuality.Section6

open AlgebraicGeometry CategoryTheory HomogeneousIdeal Limits
open AlgebraicGeometry.Scheme (AffineZariskiSite)

section Algebra

variable {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A'']

/-- The graded homomorphism of symmetric algebras of the conormal modules of a ring homomorphism `φ` with `φ I ⊆ I'`. -/
def conormalSymMap (φ : A →+* A') (I : Ideal A) (I' : Ideal A') (h : I ≤ I'.comap φ) :
    symGrading (A ⧸ I) I.Cotangent →+*ᵍ symGrading (A' ⧸ I') I'.Cotangent := symMap (Ideal.quotientMap I' φ h) (conormalMap φ I I' h)

theorem conormalSymMap_id (I : Ideal A) (h : I ≤ I.comap (RingHom.id A)) : conormalSymMap (RingHom.id A) I I h = GradedRingHom.id _ := by
  apply GradedRingHom.toRingHom_injective
  apply symmetricAlgebra_ringHom_ext
  · intro r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    change conormalSymMap (RingHom.id A) I I h (algebraMap _ _ (Ideal.Quotient.mk I a)) = algebraMap _ _ (Ideal.Quotient.mk I a)
    simp only [conormalSymMap, symMap_algebraMap, Ideal.quotientMap_mk, RingHom.id_apply]
  · intro x
    change conormalSymMap (RingHom.id A) I I h (SymmetricAlgebra.ι _ _ x) = SymmetricAlgebra.ι _ _ x
    simp only [conormalSymMap, symMap_ι, conormalMap_id]

theorem conormalSymMap_comp (φ : A →+* A') (ψ : A' →+* A'') (I : Ideal A) (I' : Ideal A') (I'' : Ideal A'') (h : I ≤ I'.comap φ) (h' : I' ≤ I''.comap ψ)
    (h'' : I ≤ I''.comap (ψ.comp φ)) : conormalSymMap (ψ.comp φ) I I'' h'' = (conormalSymMap ψ I' I'' h').comp (conormalSymMap φ I I' h) := by
  apply GradedRingHom.toRingHom_injective
  apply symmetricAlgebra_ringHom_ext
  · intro r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    change conormalSymMap (ψ.comp φ) I I'' h'' (algebraMap _ _ (Ideal.Quotient.mk I a)) =
      conormalSymMap ψ I' I'' h' (conormalSymMap φ I I' h (algebraMap _ _ (Ideal.Quotient.mk I a)))
    simp only [conormalSymMap, symMap_algebraMap, Ideal.quotientMap_mk, RingHom.comp_apply]
  · intro x
    change conormalSymMap (ψ.comp φ) I I'' h'' (SymmetricAlgebra.ι _ _ x) =
      conormalSymMap ψ I' I'' h' (conormalSymMap φ I I' h (SymmetricAlgebra.ι _ _ x))
    simp only [conormalSymMap, symMap_ι]
    exact congrArg (SymmetricAlgebra.ι _ _) (conormalMap_comp φ ψ I I' I'' h h' h'' x)

set_option backward.isDefEq.respectTransparency false in
/-- For a localization at one element the square of the affine pieces is a pullback. -/
theorem conormal_isPullback (φ : A →+* A') (f : A) (hφ : @IsLocalization.Away A _ f A' _ φ.toAlgebra) (I : Ideal A) (I' : Ideal A') (hI : I' = I.map φ)
    (h : I ≤ I'.comap φ) (hirr : irrelevant (symGrading (A' ⧸ I') I'.Cotangent) ≤ (irrelevant (symGrading (A ⧸ I) I.Cotangent)).map (conormalSymMap φ I I' h)) :
    IsPullback (Proj.map (conormalSymMap φ I I' h) hirr)
      (symToSpec (A' ⧸ I') I'.Cotangent ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I')))
      (symToSpec (A ⧸ I) I.Cotangent ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) (Spec.map (CommRingCat.ofHom φ)) := by
  let σ := Ideal.quotientMap I' φ h
  let fQuot := Ideal.Quotient.mk I f
  have hσ := quotientMap_isLocalization φ f hφ I I' hI h
  refine (symToSpec_isPullback σ (conormalMap φ I I' h) fQuot hσ
    (conormalMap_exists_smul φ f hφ I I' hI h) (conormalMap_eq_zero φ f hφ I I' hI h) hirr).paste_vert ?_
  let sourceAlgebra : Algebra A A' := φ.toAlgebra
  let sourceLocalization : IsLocalization.Away f A' := hφ
  let quotientAlgebra : Algebra (A ⧸ I) (A' ⧸ I') := σ.toAlgebra
  let quotientLocalization : IsLocalization.Away fQuot (A' ⧸ I') := hσ
  have sourceOpenImmersion : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) :=
    IsOpenImmersion.of_isLocalization f
  have quotientOpenImmersion : IsOpenImmersion (Spec.map (CommRingCat.ofHom σ)) :=
    IsOpenImmersion.of_isLocalization fQuot
  have sourceRange : (Spec.map (CommRingCat.ofHom φ)).opensRange = PrimeSpectrum.basicOpen f := by
    rw [SetLike.ext'_iff]
    exact PrimeSpectrum.localization_away_comap_range A' f
  have quotientRange : (Spec.map (CommRingCat.ofHom σ)).opensRange = PrimeSpectrum.basicOpen fQuot := by
    rw [SetLike.ext'_iff]
    exact PrimeSpectrum.localization_away_comap_range (A' ⧸ I') fQuot
  refine (IsOpenImmersion.isPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I')))
    (Spec.map (CommRingCat.ofHom σ)) (Spec.map (CommRingCat.ofHom φ))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ?_ ?_).flip
  · rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun k => Spec.map (CommRingCat.ofHom k)) (Ideal.quotientMap_comp_mk h)
  · rw [sourceRange, quotientRange, SpecMap_preimage_basicOpen]
    rfl

end Algebra

section Gluing

variable {X : Scheme.{0}} (I : X.IdealSheafData)

/-- The piece over an affine open `U`: `Proj Sym (I / I ^ 2)`, over the ring `Γ(X, U) / I(U)`. -/
def conormalPiece (U : X.AffineZariskiSite) : Scheme.{0} := Proj (symGrading (Γ(X, U.1) ⧸ I.ideal ⟨U.1, U.2⟩) (I.ideal ⟨U.1, U.2⟩).Cotangent)

/-- The structure map of the piece over `U`. -/
def conormalPieceToSpec (U : X.AffineZariskiSite) : conormalPiece I U ⟶ Spec Γ(X, U.1) :=
  symToSpec (Γ(X, U.1) ⧸ I.ideal ⟨U.1, U.2⟩) (I.ideal ⟨U.1, U.2⟩).Cotangent ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal ⟨U.1, U.2⟩)))

/-- Restriction of sections along an arrow of the affine Zariski site. -/
private abbrev conormalSections {U V : X.AffineZariskiSite} (f : U ⟶ V) :
    Γ(X, V.1) ⟶ Γ(X, U.1) :=
  X.presheaf.map ((AffineZariskiSite.toOpensFunctor X).map f).op

/-- The graded map on the symmetric algebras induced by restriction of sections. -/
private abbrev conormalGradedRestrict {U V : X.AffineZariskiSite} (f : U ⟶ V) :=
  conormalSymMap (conormalSections f).hom (I.ideal ⟨V.1, V.2⟩) (I.ideal ⟨U.1, U.2⟩)
    (I.ideal_le_comap_ideal (U := ⟨U.1, U.2⟩) (V := ⟨V.1, V.2⟩)
      (AffineZariskiSite.toOpens_mono f.le))

/-- Restriction to a principal open generates the irrelevant ideal of the target algebra. -/
private theorem conormalGradedRestrict_irrelevant {U V : X.AffineZariskiSite} (f : U ⟶ V) :
    irrelevant (symGrading (Γ(X, U.1) ⧸ I.ideal ⟨U.1, U.2⟩) (I.ideal ⟨U.1, U.2⟩).Cotangent) ≤
      (irrelevant (symGrading (Γ(X, V.1) ⧸ I.ideal ⟨V.1, V.2⟩) (I.ideal ⟨V.1, V.2⟩).Cotangent)).map
        (conormalGradedRestrict I f) := by
  obtain ⟨s, hs⟩ := f.le
  have hloc := V.2.isLocalization_of_eq_basicOpen s ((AffineZariskiSite.toOpensFunctor X).map f) hs.symm
  have hI := (I.map_ideal' (U := ⟨U.1, U.2⟩) (V := ⟨V.1, V.2⟩)
    ((AffineZariskiSite.toOpensFunctor X).map f).op).symm
  let φ := (conormalSections f).hom
  let J := I.ideal ⟨V.1, V.2⟩
  let J' := I.ideal ⟨U.1, U.2⟩
  have h : J ≤ J'.comap φ := Ideal.map_le_iff_le_comap.mp hI.ge
  let r := Ideal.Quotient.mk J s
  have hzero : algebraMap (Γ(X, V.1) ⧸ J) (SymmetricAlgebra (Γ(X, V.1) ⧸ J) J.Cotangent) r ∈
      symGrading (Γ(X, V.1) ⧸ J) J.Cotangent 0 :=
    (algebraMap (Γ(X, V.1) ⧸ J) (symGrading (Γ(X, V.1) ⧸ J) J.Cotangent 0) r).2
  exact irrelevant_le_map_of_localization _ _ (conormalGradedRestrict I f) _ hzero
    (symMap_isLocalization (Ideal.quotientMap J' φ h) (conormalMap φ J J' h) r
      (quotientMap_isLocalization φ s hloc J J' hI h)
      (conormalMap_exists_smul φ s hloc J J' hI h)
      (conormalMap_eq_zero φ s hloc J J' hI h))

/-- The restriction maps of the pieces: for `U = D(f) ⊆ V` the projective spectrum of the map of symmetric algebras induced by `Γ(X, V) → Γ(X, U)`. -/
def conormalRestrict (I : X.IdealSheafData) {U V : X.AffineZariskiSite} (f : U ⟶ V) : conormalPiece I U ⟶ conormalPiece I V :=
  Proj.map (conormalGradedRestrict I f) (conormalGradedRestrict_irrelevant I f)

/-- Equal graded ring homomorphisms induce the same morphism of projective spectra. -/
private theorem conormalProj_map_congr {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] {f g : 𝒜 →+*ᵍ ℬ}
    (h : f = g) {hf : irrelevant ℬ ≤ (irrelevant 𝒜).map f} {hg : irrelevant ℬ ≤ (irrelevant 𝒜).map g} :
    Proj.map f hf = Proj.map g hg := by
  subst g
  rfl

/-- Equal ring homomorphisms induce equal graded maps of the conormal symmetric algebras. -/
private theorem conormalSymMap_congr {A A' : Type} [CommRing A] [CommRing A']
    {I : Ideal A} {I' : Ideal A'} {φ ψ : A →+* A'} (e : φ = ψ)
    {h : I ≤ I'.comap φ} {h' : I ≤ I'.comap ψ} :
    conormalSymMap φ I I' h = conormalSymMap ψ I I' h' := by
  subst ψ
  rfl

/-- The pieces over the affine opens, with the restriction maps. -/
def conormalFunctor (I : X.IdealSheafData) : X.AffineZariskiSite ⥤ Scheme.{0} where
  obj := conormalPiece I
  map := conormalRestrict I
  map_id := by
    intro U
    unfold conormalRestrict
    refine (conormalProj_map_congr ?_).trans Proj.map_id
    rw [← conormalSymMap_id (I.ideal ⟨U.1, U.2⟩) le_rfl]
    apply conormalSymMap_congr
    exact congrArg CommRingCat.Hom.hom (X.presheaf.map_id (Opposite.op U.1))
  map_comp := by
    intro U V W f g
    unfold conormalRestrict
    refine (conormalProj_map_congr ?_).trans (Proj.map_comp _ _ _ _)
    have e : (conormalSections (f ≫ g)).hom = (conormalSections f).hom.comp (conormalSections g).hom :=
      congrArg CommRingCat.Hom.hom (X.presheaf.map_comp ((AffineZariskiSite.toOpensFunctor X).map g).op
        ((AffineZariskiSite.toOpensFunctor X).map f).op)
    have h : I.ideal ⟨W.1, W.2⟩ ≤ (I.ideal ⟨U.1, U.2⟩).comap
        ((conormalSections f).hom.comp (conormalSections g).hom) :=
      e ▸ I.ideal_le_comap_ideal (U := ⟨U.1, U.2⟩) (V := ⟨W.1, W.2⟩)
        (AffineZariskiSite.toOpens_mono (f ≫ g).le)
    exact (conormalSymMap_congr e (h' := h)).trans (conormalSymMap_comp _ _ _ _ _ _ _ h)

/-- The affine chart over a principal open is obtained by base change. -/
private theorem conormalRestrict_isPullback {U V : X.AffineZariskiSite} (f : U ⟶ V) :
    IsPullback (conormalRestrict I f) (conormalPieceToSpec I U) (conormalPieceToSpec I V)
      (Spec.map (conormalSections f)) := by
  obtain ⟨s, hs⟩ := f.le
  have hloc := V.2.isLocalization_of_eq_basicOpen s ((AffineZariskiSite.toOpensFunctor X).map f) hs.symm
  have hI := (I.map_ideal' (U := ⟨U.1, U.2⟩) (V := ⟨V.1, V.2⟩)
    ((AffineZariskiSite.toOpensFunctor X).map f).op).symm
  exact conormal_isPullback (conormalSections f).hom s hloc _ _ hI _
    (conormalGradedRestrict_irrelevant I f)

/-- The structure maps form a pullback square over every principal open inclusion. -/
private theorem conormalGluing_isPullback {U V : X.AffineZariskiSite} (f : U ⟶ V) :
    IsPullback (conormalRestrict I f) (conormalPieceToSpec I U ≫ U.2.isoSpec.inv)
      (conormalPieceToSpec I V ≫ V.2.isoSpec.inv) ((AffineZariskiSite.directedCover X).functorOfLocallyDirected.map f) :=
  (conormalRestrict_isPullback I f).paste_vert
    (IsPullback.of_vert_isIso ⟨(AffineZariskiSite.restrictIsoSpec X).inv.naturality f⟩)

/-- The gluing data of the pieces over the affine opens, with the structure maps `conormalPieceToSpec`. -/
def conormalGluing (I : X.IdealSheafData) : (AffineZariskiSite.directedCover X).RelativeGluingData where
  functor := conormalFunctor I
  natTrans :=
    { app := fun U => conormalPieceToSpec I U ≫ U.2.isoSpec.inv
      naturality := by
        intro U V f
        exact (conormalGluing_isPullback I f).w }
  equifibered := by
    intro U V f
    exact conormalGluing_isPullback I f

/-- The projectivized normal bundle `ℙ(I / I ^ 2)`, glued from the pieces `Proj Sym (I / I ^ 2)` over the affine opens. -/
def projConormal : Scheme.{0} := (conormalGluing I).glued

/-- The structure map to `X`. -/
def projConormalToBase : projConormal I ⟶ X := (conormalGluing I).toBase

/-- The inclusion of the piece over `U`. -/
def projConormalChart (U : X.AffineZariskiSite) : conormalPiece I U ⟶ projConormal I := (conormalGluing I).cover.f U

/-- The part over an affine open `U` is `Proj Sym (I / I ^ 2)`. -/
theorem projConormal_isPullback (U : X.AffineZariskiSite) :
    IsPullback (projConormalChart I U) (conormalPieceToSpec I U) (projConormalToBase I) (IsAffineOpen.fromSpec U.2) := by
  have h : IsPullback (projConormalChart I U) (conormalPieceToSpec I U ≫ U.2.isoSpec.inv)
      (projConormalToBase I) U.1.ι := ((conormalGluing I).isPullback_natTrans_ι_toBase U).flip
  refine h.of_iso (Iso.refl _) (Iso.refl _) U.2.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp

/-- The symmetric algebra of a finite module is finitely generated over the scalar ring. -/
private theorem symFiniteType (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Algebra.FiniteType R (SymmetricAlgebra R M) := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R M).FG)
  let ι := SymmetricAlgebra.ι R M
  refine ⟨⟨s.image ι, ?_⟩⟩
  let B := Algebra.adjoin R (↑(s.image ι) : Set (SymmetricAlgebra R M))
  apply eq_top_iff.mpr
  intro a ha
  clear ha
  change a ∈ B
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => exact B.algebraMap_mem r
  | ι m =>
    change m ∈ B.toSubmodule.comap ι
    have hspan : Submodule.span R (↑s : Set M) ≤ B.toSubmodule.comap ι := by
      apply Submodule.span_le.mpr
      intro x hx
      exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    exact hspan (hs ▸ Submodule.mem_top)
  | mul a b ha hb => exact B.mul_mem ha hb
  | add a b ha hb => exact B.add_mem ha hb

/-- The projective spectrum of the symmetric algebra of a finite module is proper over the scalar ring. -/
private theorem symToSpec_proper (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsProper (symToSpec R M) := by
  let degreeZero := symGrading R M 0
  have scalar_iso : Function.Bijective (algebraMap R degreeZero) := by
    constructor
    · intro x y h
      exact (SymmetricAlgebra.algebraMap_leftInverse M).injective (congrArg Subtype.val h)
    · intro x
      have hx : (x : SymmetricAlgebra R M) ∈ (1 : Submodule R (SymmetricAlgebra R M)) := by
        simpa only [degreeZero, symGrading, pow_zero] using x.2
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp hx
      exact ⟨r, Subtype.ext hr⟩
  let scalarEquiv := RingEquiv.ofBijective (algebraMap R degreeZero) scalar_iso
  have scalarIsIso : IsIso (CommRingCat.ofHom (algebraMap R degreeZero)) :=
    scalarEquiv.toCommRingCatIso.isIso_hom
  have symmetricFiniteType : Algebra.FiniteType R (SymmetricAlgebra R M) := symFiniteType R M
  have degreeZeroTower : IsScalarTower R degreeZero (SymmetricAlgebra R M) :=
    IsScalarTower.of_algebraMap_eq (S := degreeZero) fun _ => rfl
  have degreeZeroFiniteType : Algebra.FiniteType degreeZero (SymmetricAlgebra R M) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R degreeZero (SymmetricAlgebra R M)
  rw [symToSpec]
  infer_instance

/-- The projectivized normal bundle of an ideal sheaf on a locally noetherian scheme is proper. -/
theorem projConormalToBase_proper [IsLocallyNoetherian X] : IsProper (projConormalToBase I) := by
  let cover := (Scheme.AffineOpenCover.ofIsOpenCover (fun U : X.AffineZariskiSite => U.1)
    (iSup_affineOpens_eq_top X) (fun U => U.2)).openCover
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsProper) (f := projConormalToBase I) cover fun U => ?_
  have h := projConormal_isPullback I U
  change IsProper (pullback.snd (projConormalToBase I) (IsAffineOpen.fromSpec U.2))
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) h.isoPullback.hom,
    h.isoPullback_hom_snd]
  let J := I.ideal ⟨U.1, U.2⟩
  have sectionsNoetherian : IsNoetherianRing Γ(X, U.1) :=
    IsLocallyNoetherian.component_noetherian ⟨U.1, U.2⟩
  have cotangentFinite : Module.Finite (Γ(X, U.1) ⧸ J) J.Cotangent :=
    Module.Finite.of_restrictScalars_finite Γ(X, U.1) (Γ(X, U.1) ⧸ J) J.Cotangent
  have projProper : IsProper (symToSpec (Γ(X, U.1) ⧸ J) J.Cotangent) :=
    symToSpec_proper _ _
  have quotientClosed : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  change IsProper (symToSpec (Γ(X, U.1) ⧸ J) J.Cotangent ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
  infer_instance

/-- The projectivized normal bundle lies over the support of the ideal sheaf. -/
theorem range_projConormalToBase : Set.range (projConormalToBase I) ⊆ (I.support : Set X) := by
  rintro _ ⟨x, rfl⟩
  have hx : ∃ (U : X.AffineZariskiSite) (z : conormalPiece I U), projConormalChart I U z = x :=
    (conormalGluing I).cover.exists_eq x
  obtain ⟨U, z, rfl⟩ := hx
  have h := congrArg (fun m : conormalPiece I U ⟶ X => m z) (projConormal_isPullback I U).w
  change projConormalToBase I (projConormalChart I U z) = U.2.fromSpec (conormalPieceToSpec I U z) at h
  rw [h]
  let J := I.ideal ⟨U.1, U.2⟩
  have hz : conormalPieceToSpec I U z ∈ PrimeSpectrum.zeroLocus (J : Set Γ(X, U.1)) := by
    let p : PrimeSpectrum (Γ(X, U.1) ⧸ J) := symToSpec (Γ(X, U.1) ⧸ J) J.Cotangent z
    change PrimeSpectrum.comap (Ideal.Quotient.mk J) p ∈ PrimeSpectrum.zeroLocus (J : Set Γ(X, U.1))
    intro a ha
    change Ideal.Quotient.mk J a ∈ p.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact p.asIdeal.zero_mem
  have himage : U.2.fromSpec (conormalPieceToSpec I U z) ∈
      U.2.fromSpec '' PrimeSpectrum.zeroLocus (J : Set Γ(X, U.1)) := ⟨_, hz, rfl⟩
  rw [U.2.fromSpec_image_zeroLocus, ← I.coe_support_inter ⟨U.1, U.2⟩] at himage
  exact himage.1

end Gluing

end MotivicDuality.Section6
