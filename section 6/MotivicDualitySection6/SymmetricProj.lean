import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Localization.Module
import MotivicDualitySection6.ProjLocalization
import MotivicDualitySection6.ProjectiveBaseChange

/-!
# The projective spectrum of a symmetric algebra

The symmetric algebra of a module `M` over `R` is graded by the powers of the image of `M`, and `Proj (Sym M)` is a scheme over `Spec R`. It is functorial in `(R, M)`, compatible with
localization of `R`, and it is projective space when `M` is free.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicDuality.Section6

open AlgebraicGeometry CategoryTheory HomogeneousIdeal Module

attribute [local instance] MvPolynomial.gradedAlgebra

section Grading

variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]

/-- The part of degree `n` of the symmetric algebra: the span of the products of `n` elements of `M`. -/
def symGrading (n : ℕ) : Submodule R (SymmetricAlgebra R M) := LinearMap.range (SymmetricAlgebra.ι R M) ^ n

/-- The symmetric algebra is graded by the powers of the image of `M`. -/
instance symGradedAlgebra : GradedAlgebra (symGrading R M) := by
  letI gradingMonoid : SetLike.GradedMonoid (symGrading R M) :=
    Submodule.nat_power_gradedMonoid (LinearMap.range (SymmetricAlgebra.ι R M))
  have degreeOne_mem (m : M) : SymmetricAlgebra.ι R M m ∈ symGrading R M 1 := by
    simpa only [symGrading, pow_one] using LinearMap.mem_range_self (SymmetricAlgebra.ι R M) m
  let degreeOne : M →ₗ[R] DirectSum ℕ (fun n => ↥(symGrading R M n)) :=
    DirectSum.lof R ℕ (fun n => ↥(symGrading R M n)) 1 ∘ₗ
      (SymmetricAlgebra.ι R M).codRestrict _ degreeOne_mem
  have degreeOne_apply (m : M) : degreeOne m = DirectSum.of (fun n => ↥(symGrading R M n)) 1
      ⟨SymmetricAlgebra.ι R M m, degreeOne_mem m⟩ := rfl
  refine GradedAlgebra.ofAlgHom _ (SymmetricAlgebra.lift degreeOne) ?_ ?_
  · apply SymmetricAlgebra.algHom_ext
    ext m
    change DirectSum.coeAlgHom (symGrading R M) (SymmetricAlgebra.lift degreeOne (SymmetricAlgebra.ι R M m)) = _
    rw [SymmetricAlgebra.lift_ι_apply, degreeOne_apply, DirectSum.coeAlgHom_of]
    rfl
  · intro n x
    obtain ⟨x, hx⟩ := x
    change SymmetricAlgebra.lift degreeOne x = DirectSum.of (fun n => ↥(symGrading R M n)) n ⟨x, hx⟩
    unfold symGrading at hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r => rw [AlgHom.commutes, DirectSum.algebraMap_apply]; rfl
    | add x y n hx hy ihx ihy => rw [map_add, ihx, ihy, ← map_add]; rfl
    | mem_mul m hm n x hx ih =>
      obtain ⟨m, rfl⟩ := hm
      rw [map_mul, ih, SymmetricAlgebra.lift_ι_apply, degreeOne_apply, DirectSum.of_mul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm _ _) rfl)

theorem ι_mem_symGrading (m : M) : SymmetricAlgebra.ι R M m ∈ symGrading R M 1 := by
  simpa only [symGrading, pow_one] using LinearMap.mem_range_self (SymmetricAlgebra.ι R M) m

/-- The structure map of the projective spectrum of the symmetric algebra. -/
def symToSpec : Proj (symGrading R M) ⟶ Spec (.of R) :=
  Proj.toSpecZero (symGrading R M) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (symGrading R M 0)))

end Grading

section Functoriality

variable {R M R' M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [CommRing R'] [AddCommGroup M'] [Module R' M']

/-- Two ring homomorphisms from a symmetric algebra agree if they agree on the scalars and on `M`. -/
theorem symmetricAlgebra_ringHom_ext {B : Type} [CommRing B] {f g : SymmetricAlgebra R M →+* B}
    (h0 : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r)) (h1 : ∀ m, f (SymmetricAlgebra.ι R M m) = g (SymmetricAlgebra.ι R M m)) : f = g := by
  apply RingHom.ext
  intro x
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => exact h0 r
  | ι m => exact h1 m
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The ring homomorphism on symmetric algebras induced by a semilinear map. -/
private def symMapRingHom (σ : R →+* R') (g : M →ₛₗ[σ] M') : SymmetricAlgebra R M →+* SymmetricAlgebra R' M' :=
  letI targetAlgebra : Algebra R (SymmetricAlgebra R' M') := ((algebraMap R' _).comp σ).toAlgebra
  let generators : M →ₗ[R] SymmetricAlgebra R' M' :=
    { toFun := fun m => SymmetricAlgebra.ι R' M' (g m)
      map_add' := fun m n => by rw [map_add, map_add]
      map_smul' := fun r m => by
        rw [map_smulₛₗ, map_smul, Algebra.smul_def, Algebra.smul_def]
        rfl }
  (SymmetricAlgebra.lift generators).toRingHom

/-- The homomorphism on symmetric algebras sends scalars along the base ring homomorphism. -/
private theorem symMapRingHom_algebraMap (σ : R →+* R') (g : M →ₛₗ[σ] M') (r : R) :
    symMapRingHom σ g (algebraMap R _ r) = algebraMap R' _ (σ r) := by
  let targetAlgebra : Algebra R (SymmetricAlgebra R' M') := ((algebraMap R' _).comp σ).toAlgebra
  unfold symMapRingHom
  exact AlgHom.commutes _ r

/-- The homomorphism on symmetric algebras sends each generator to the image of its vector. -/
private theorem symMapRingHom_ι (σ : R →+* R') (g : M →ₛₗ[σ] M') (m : M) :
    symMapRingHom σ g (SymmetricAlgebra.ι R M m) = SymmetricAlgebra.ι R' M' (g m) := by
  let targetAlgebra : Algebra R (SymmetricAlgebra R' M') := ((algebraMap R' _).comp σ).toAlgebra
  unfold symMapRingHom
  exact SymmetricAlgebra.lift_ι_apply _ m

/-- The graded homomorphism of symmetric algebras of a semilinear map. -/
def symMap (σ : R →+* R') (g : M →ₛₗ[σ] M') : symGrading R M →+*ᵍ symGrading R' M' where
  toRingHom := symMapRingHom σ g
  map_mem := by
    intro n x hx
    unfold symGrading at hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [symMapRingHom_algebraMap, symGrading, pow_zero]
      exact Submodule.algebraMap_mem _
    | add x y n hx hy ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | mem_mul m hm n x hx ih =>
      obtain ⟨m, rfl⟩ := hm
      rw [map_mul, symMapRingHom_ι]
      have hmul := SetLike.mul_mem_graded (ι_mem_symGrading R' M' (g m)) ih
      simpa only [Nat.add_comm 1 n, Nat.succ_eq_add_one] using hmul

theorem symMap_algebraMap (σ : R →+* R') (g : M →ₛₗ[σ] M') (r : R) : symMap σ g (algebraMap R _ r) = algebraMap R' _ (σ r) :=
  symMapRingHom_algebraMap σ g r

theorem symMap_ι (σ : R →+* R') (g : M →ₛₗ[σ] M') (m : M) : symMap σ g (SymmetricAlgebra.ι R M m) = SymmetricAlgebra.ι R' M' (g m) :=
  symMapRingHom_ι σ g m

/-- If the scalars and the module are localizations at `f`, then so is the symmetric algebra. -/
theorem symMap_isLocalization (σ : R →+* R') (g : M →ₛₗ[σ] M') (f : R) (hσ : @IsLocalization.Away R _ f R' _ σ.toAlgebra)
    (h1 : ∀ m' : M', ∃ (m : M) (k : ℕ), σ f ^ k • m' = g m) (h2 : ∀ m : M, g m = 0 → ∃ k : ℕ, f ^ k • m = 0) :
    @IsLocalization.Away (SymmetricAlgebra R M) _ (algebraMap R _ f) (SymmetricAlgebra R' M') _
      (symMap σ g : SymmetricAlgebra R M →+* SymmetricAlgebra R' M').toAlgebra := by
  let scalarAlgebra : Algebra R R' := σ.toAlgebra
  let scalarLocalization : IsLocalization.Away f R' := hσ
  let moduleRestriction : Module R M' := Module.compHom M' σ
  let moduleTower : IsScalarTower R R' M' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let gR : M →ₗ[R] M' :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := g.map_smulₛₗ }
  let moduleLocalization : IsLocalizedModule (Submonoid.powers f) gR :=
    { map_units := fun s => by
        rw [← (Algebra.lsmul R (A := R') R M').commutes]
        exact (IsLocalization.map_units R' s).map (Algebra.lsmul R R M')
      surj := fun m' => by
        obtain ⟨m, k, hk⟩ := h1 m'
        refine ⟨⟨m, ⟨f ^ k, k, rfl⟩⟩, ?_⟩
        change σ (f ^ k) • m' = g m
        rwa [map_pow]
      exists_of_eq := fun {x y} h => by
        have hxy : g (x - y) = 0 := by rw [map_sub, show g x = g y from h, sub_self]
        obtain ⟨k, hk⟩ := h2 _ hxy
        refine ⟨⟨f ^ k, k, rfl⟩, ?_⟩
        change f ^ k • x = f ^ k • y
        rwa [smul_sub, sub_eq_zero] at hk }
  let S := SymmetricAlgebra R M
  let T := SymmetricAlgebra R' M'
  let F : S := algebraMap R S f
  let L := Localization.Away F
  have hF : IsUnit (algebraMap R L f) := IsLocalization.Away.algebraMap_isUnit F
  let scalars : R' →+* L := IsLocalization.Away.lift f hF
  have hscalars (r : R) : scalars (σ r) = algebraMap R L r := IsLocalization.Away.lift_eq f hF r
  let extendedAlgebra : Algebra R' L := scalars.toAlgebra
  let localizationTower : IsScalarTower R R' L := IsScalarTower.of_algebraMap_eq fun r => (hscalars r).symm
  let incl : M →ₗ[R] L :=
    { toFun := fun m => algebraMap S L (SymmetricAlgebra.ι R M m)
      map_add' := by simp
      map_smul' := by
        intro r m
        rw [map_smul, Algebra.smul_def, map_mul]
        change _ = r • _
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R S L] }
  have localizationUnits (s : Submonoid.powers f) : IsUnit (algebraMap R (Module.End R L) s) := by
    obtain ⟨k, hk⟩ := s.property
    rw [← hk, map_pow]
    exact ((Algebra.lsmul R (A := L) R L).commutes f ▸ hF.map (Algebra.lsmul R (A := L) R L)).pow k
  let incl' : M' →ₗ[R'] L :=
    (IsLocalizedModule.lift (Submonoid.powers f) gR incl localizationUnits).extendScalarsOfIsLocalization
      (Submonoid.powers f) R'
  let reverse : T →+* L := (SymmetricAlgebra.lift incl').toRingHom
  have hreverse_scalars (r : R') : reverse (algebraMap R' T r) = scalars r :=
    (SymmetricAlgebra.lift incl').commutes r
  have hreverse_generators (m : M) :
      reverse (SymmetricAlgebra.ι R' M' (g m)) = algebraMap S L (SymmetricAlgebra.ι R M m) := by
    change SymmetricAlgebra.lift incl' (SymmetricAlgebra.ι R' M' (g m)) = _
    rw [SymmetricAlgebra.lift_ι_apply]
    exact IsLocalizedModule.lift_apply (Submonoid.powers f) gR incl localizationUnits m
  let φ : S →+* T := symMap σ g
  have hf_unit : IsUnit (σ f) := IsLocalization.Away.algebraMap_isUnit f
  have hφF : IsUnit (φ F) := by
    change IsUnit (symMap σ g (algebraMap R S f))
    rw [symMap_algebraMap]
    exact hf_unit.map (algebraMap R' T)
  let forward : L →+* T := IsLocalization.Away.lift F hφF
  have hforward (s : S) : forward (algebraMap S L s) = φ s := IsLocalization.Away.lift_eq F hφF s
  have hleft : reverse.comp forward = RingHom.id L := by
    apply IsLocalization.ringHom_ext (Submonoid.powers F)
    apply RingHom.ext
    intro s
    change reverse (forward (algebraMap S L s)) = algebraMap S L s
    rw [hforward]
    have h : reverse.comp φ = algebraMap S L := by
      apply symmetricAlgebra_ringHom_ext
      · intro r
        change reverse (symMap σ g (algebraMap R S r)) = algebraMap R L r
        rw [symMap_algebraMap, hreverse_scalars, hscalars]
      · intro m
        change reverse (symMap σ g (SymmetricAlgebra.ι R M m)) = _
        rw [symMap_ι, hreverse_generators]
    exact RingHom.congr_fun h s
  have hforward_scalars : forward.comp scalars = algebraMap R' T := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    apply RingHom.ext
    intro r
    change forward (scalars (σ r)) = algebraMap R' T (σ r)
    rw [hscalars]
    change forward (algebraMap S L (algebraMap R S r)) = _
    rw [hforward]
    exact symMap_algebraMap σ g r
  let composite := forward.comp reverse
  have hcomposite_scalars (r : R') : composite (algebraMap R' T r) = algebraMap R' T r := by
    change forward (reverse (algebraMap R' T r)) = _
    rw [hreverse_scalars]
    exact RingHom.congr_fun hforward_scalars r
  have hright : composite = RingHom.id T := by
    apply symmetricAlgebra_ringHom_ext hcomposite_scalars
    intro m'
    change composite (SymmetricAlgebra.ι R' M' m') = SymmetricAlgebra.ι R' M' m'
    obtain ⟨m, k, hk⟩ := h1 m'
    have hm : algebraMap R' T (σ f ^ k) * SymmetricAlgebra.ι R' M' m' = SymmetricAlgebra.ι R' M' (g m) := by
      rw [← Algebra.smul_def, ← map_smul, hk]
    have hgen : composite (SymmetricAlgebra.ι R' M' (g m)) = SymmetricAlgebra.ι R' M' (g m) := by
      change forward (reverse (SymmetricAlgebra.ι R' M' (g m))) = _
      rw [hreverse_generators, hforward]
      exact symMap_ι σ g m
    apply ((hf_unit.pow k).map (algebraMap R' T)).mul_left_cancel
    rw [← hcomposite_scalars (σ f ^ k), ← map_mul, hcomposite_scalars, hm, hgen]
  let targetAlgebra : Algebra S T := φ.toAlgebra
  let e : L ≃+* T := RingEquiv.ofRingHom forward reverse hright hleft
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers F)
    (AlgEquiv.ofRingEquiv (f := e) hforward)

set_option backward.isDefEq.respectTransparency false in
/-- A graded ring map induces a commutative square over the spectra of the degree-zero rings. -/
private theorem projMap_toSpecZero_natural {A B S T : Type} [CommRing A] [CommRing B]
    [SetLike S A] [AddSubgroupClass S A] [SetLike T B] [AddSubgroupClass T B]
    {𝒜 : ℕ → S} {ℬ : ℕ → T} [GradedRing 𝒜] [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (h : irrelevant ℬ ≤ (irrelevant 𝒜).map φ) :
    Proj.map φ h ≫ Proj.toSpecZero 𝒜 =
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom φ.gradedZeroRingHom) := by
  refine (Proj.mapAffineOpenCover φ h).openCover.hom_ext _ _ fun s ↦ ?_
  change ((i : ℕ+) × ↥(𝒜 i)) at s
  change Proj.awayι ℬ (φ s.2) (φ.map_mem s.2.2) s.1.2 ≫ (Proj.map φ h ≫ Proj.toSpecZero 𝒜) =
    Proj.awayι ℬ (φ s.2) (φ.map_mem s.2.2) s.1.2 ≫
      (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom φ.gradedZeroRingHom))
  simp only [← Category.assoc]
  rw [Proj.awayι_comp_map φ h s.1.2 _ s.2.2, Category.assoc,
    Proj.awayι_toSpecZero, Proj.awayι_toSpecZero, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change HomogeneousLocalization.Away.map φ s.2 (HomogeneousLocalization.fromZeroRingHom 𝒜 _ x) =
    HomogeneousLocalization.fromZeroRingHom ℬ _ (φ.gradedZeroRingHom x)
  change HomogeneousLocalization.map φ _
    (HomogeneousLocalization.mk ⟨0, x, 1, one_mem (Submonoid.powers (s.2 : A))⟩) =
      HomogeneousLocalization.mk ⟨0, φ.gradedZeroRingHom x, 1, one_mem (Submonoid.powers (φ s.2))⟩
  rw [HomogeneousLocalization.map_mk]
  congr 1
  exact HomogeneousLocalization.NumDenSameDeg.ext _ rfl rfl (map_one φ)

/-- The map of projective spectra is compatible with the structure maps. -/
theorem projMap_symMap_toSpec (σ : R →+* R') (g : M →ₛₗ[σ] M') (h : irrelevant (symGrading R' M') ≤ (irrelevant (symGrading R M)).map (symMap σ g)) :
    Proj.map (symMap σ g) h ≫ symToSpec R M = symToSpec R' M' ≫ Spec.map (CommRingCat.ofHom σ) := by
  rw [symToSpec, symToSpec, ← Category.assoc, projMap_toSpecZero_natural (symMap σ g) h]
  simp only [Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  apply Subtype.ext
  exact symMap_algebraMap σ g r

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero structure map pulls a principal open back to the corresponding projective open. -/
private theorem toSpecZero_preimage_basicOpen {A S : Type} [CommRing A] [SetLike S A] [AddSubgroupClass S A]
    (𝒜 : ℕ → S) [GradedRing 𝒜] (a : 𝒜 0) :
    Proj.toSpecZero 𝒜 ⁻¹ᵁ PrimeSpectrum.basicOpen a = Proj.basicOpen 𝒜 (a : A) := by
  rw [Proj.toSpecZero]
  simp only [Scheme.Hom.comp_preimage]
  ext p
  let q := (Scheme.isoOfEq _ (Proj.basicOpen_one 𝒜)).inv ((Scheme.topIso (Proj 𝒜)).inv p)
  change HomogeneousLocalization.fromZeroRingHom 𝒜 _ a ∉ (Proj.basicOpenToSpec 𝒜 1 q).asIdeal ↔
    (a : A) ∉ p.asHomogeneousIdeal
  change HomogeneousLocalization.mk
    (x := Submonoid.powers (1 : A)) ⟨0, a, 1, ⟨0, pow_zero _⟩⟩ ∉
    ((ProjectiveSpectrum.Proj.toSpec 𝒜 1).base q).asIdeal ↔ (a : A) ∉ p.asHomogeneousIdeal
  have hq : (Proj.basicOpen 𝒜 1).ι q = p := by
    dsimp only [q]
    rw [← Scheme.Hom.comp_apply, Scheme.isoOfEq_inv_ι, ← Scheme.Hom.comp_apply, Scheme.toIso_inv_ι]
    rfl
  rw [← hq]
  exact (ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜 q ⟨0, a, 1, ⟨0, pow_zero _⟩⟩).not

set_option backward.isDefEq.respectTransparency false in
/-- For a localization the square of structure maps is a pullback. -/
theorem symToSpec_isPullback (σ : R →+* R') (g : M →ₛₗ[σ] M') (f : R) (hσ : @IsLocalization.Away R _ f R' _ σ.toAlgebra)
    (h1 : ∀ m' : M', ∃ (m : M) (k : ℕ), σ f ^ k • m' = g m) (h2 : ∀ m : M, g m = 0 → ∃ k : ℕ, f ^ k • m = 0)
    (h : irrelevant (symGrading R' M') ≤ (irrelevant (symGrading R M)).map (symMap σ g)) :
    IsPullback (Proj.map (symMap σ g) h) (symToSpec R' M') (symToSpec R M) (Spec.map (CommRingCat.ofHom σ)) := by
  let scalarAlgebra : Algebra R R' := σ.toAlgebra
  let scalarLocalization : IsLocalization.Away f R' := hσ
  have hzero : algebraMap R (SymmetricAlgebra R M) f ∈ symGrading R M 0 :=
    (algebraMap R (symGrading R M 0) f).2
  obtain ⟨projOpenImmersion, hproj⟩ := projMap_openImmersion_of_localization
    (symGrading R M) (symGrading R' M') (symMap σ g) _ hzero (symMap_isLocalization σ g f hσ h1 h2) h
  have specOpenImmersion : IsOpenImmersion (Spec.map (CommRingCat.ofHom σ)) :=
    IsOpenImmersion.of_isLocalization f
  have hspec : (Spec.map (CommRingCat.ofHom σ)).opensRange = PrimeSpectrum.basicOpen f := by
    rw [SetLike.ext'_iff]
    exact PrimeSpectrum.localization_away_comap_range R' f
  have hprojOpen : (Proj.map (symMap σ g) h).opensRange = Proj.basicOpen (symGrading R M) (algebraMap R _ f) :=
    SetLike.coe_injective hproj
  refine (IsOpenImmersion.isPullback (symToSpec R' M') (Proj.map (symMap σ g) h)
    (Spec.map (CommRingCat.ofHom σ)) (symToSpec R M) (projMap_symMap_toSpec σ g h) ?_).flip
  rw [hspec, hprojOpen, symToSpec, Scheme.Hom.comp_preimage, SpecMap_preimage_basicOpen]
  exact toSpecZero_preimage_basicOpen _ _

end Functoriality

/-- The basis equivalence maps each graded piece onto the homogeneous polynomials of that degree. -/
private theorem symBasis_map_grading {R M κ : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis κ R M) (n : ℕ) :
    (symGrading R M n).map (SymmetricAlgebra.equivMvPolynomial b).toLinearMap =
      MvPolynomial.homogeneousSubmodule κ R n := by
  let e := SymmetricAlgebra.equivMvPolynomial b
  change Submodule.map e.toAlgHom.toLinearMap (_ ^ n) = _
  rw [Submodule.map_pow, ← MvPolynomial.homogeneousSubmodule_one_pow,
    MvPolynomial.homogeneousSubmodule_one_eq_span_X, LinearMap.range_eq_map, ← b.span_eq,
    Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp]
  exact congrArg (fun f : κ → MvPolynomial κ R => Submodule.span R (Set.range f) ^ n)
    (funext fun i => SymmetricAlgebra.equivMvPolynomial_ι_apply b i)

/-- A graded homomorphism with a graded right inverse maps onto the irrelevant ideal. -/
private theorem irrelevant_le_map_of_graded_rightInverse {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R B}
    [GradedRing 𝒜] [GradedRing ℬ] (φ : 𝒜 →+*ᵍ ℬ) (ψ : ℬ →+*ᵍ 𝒜) (h : Function.RightInverse ψ φ) :
    irrelevant ℬ ≤ (irrelevant 𝒜).map φ := by
  rw [irrelevant_le]
  intro n hn p hp
  rw [← h p]
  exact Ideal.mem_map_of_mem φ.toRingHom (mem_irrelevant_of_mem 𝒜 hn (ψ.map_mem hp))

/-- For a free module with basis `b` the projective spectrum of the symmetric algebra is projective space. -/
theorem exists_projIso_of_basis {R M κ : Type} [CommRing R] [AddCommGroup M] [Module R M] (b : Basis κ R M) :
    ∃ e : Proj (symGrading R M) ≅ Proj (MvPolynomial.homogeneousSubmodule κ R), e.hom ≫ projToSpec κ R = symToSpec R M := by
  let e := SymmetricAlgebra.equivMvPolynomial b
  let toPoly : symGrading R M →+*ᵍ MvPolynomial.homogeneousSubmodule κ R :=
    { __ := e.toRingHom
      map_mem := fun {n p} hp => by
        rw [← symBasis_map_grading b n]
        exact ⟨p, hp, rfl⟩ }
  let fromPoly : MvPolynomial.homogeneousSubmodule κ R →+*ᵍ symGrading R M :=
    { __ := e.symm.toRingHom
      map_mem := fun {n p} hp => by
        rw [← symBasis_map_grading b n] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        change e.symm (e q) ∈ _
        rw [e.symm_apply_apply]
        exact hq }
  have hto := irrelevant_le_map_of_graded_rightInverse toPoly fromPoly e.apply_symm_apply
  have hfrom := irrelevant_le_map_of_graded_rightInverse fromPoly toPoly e.symm_apply_apply
  have to_from : toPoly.comp fromPoly = GradedRingHom.id _ := GradedRingHom.ext e.apply_symm_apply
  have from_to : fromPoly.comp toPoly = GradedRingHom.id _ := GradedRingHom.ext e.symm_apply_apply
  refine ⟨{ hom := Proj.map fromPoly hfrom, inv := Proj.map toPoly hto, hom_inv_id := ?_, inv_hom_id := ?_ }, ?_⟩
  · simp [← Proj.map_comp, from_to, Proj.map_id]
  · simp [← Proj.map_comp, to_from, Proj.map_id]
  · change Proj.map fromPoly hfrom ≫ projToSpec κ R = symToSpec R M
    rw [projToSpec, symToSpec, ← Category.assoc, projMap_toSpecZero_natural, Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    ext r : 1
    exact Subtype.ext (e.symm.commutes r)

end MotivicDuality.Section6
