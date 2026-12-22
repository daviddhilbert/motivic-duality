import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.Kaehler
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Localization.Algebra

/-!
# The conormal module of a smooth subvariety

Let `A` be an algebra over `k`, smooth of relative dimension `d`, and `I` an ideal such that `A / I` is smooth over `k` of relative dimension `e`. Then `I / I ^ 2` is locally free over
`A / I`, of rank `d - e`.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicDuality.Section6

open AlgebraicGeometry CategoryTheory Module

open scoped TensorProduct

/-- A smooth affine morphism gives a smooth algebra. -/
private theorem algebraSmooth {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {d : ℕ}
    (hA : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k A)))) :
    Algebra.Smooth k A := by
  have h : (algebraMap k A).Smooth :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp (hA.smooth d _)
  exact RingHom.smooth_algebraMap.mp h

/-- Differentials have the relative dimension as their rank at every prime. -/
private theorem rankAtStalk_kaehlerDifferential {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ}
    (hA : SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom (algebraMap k A))))
    (p : PrimeSpectrum A) : Module.rankAtStalk Ω[A⁄k] p = n := by
  let smoothA : Algebra.Smooth k A := algebraSmooth hA
  obtain ⟨s, hs, hss⟩ :=
    (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).mp hA
  obtain ⟨f, hfs, hfp⟩ : ∃ f ∈ s, f ∉ p.asIdeal := by
    by_contra! H
    exact p.isPrime.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.mpr H))
  let Af := Localization.Away f
  have hstd : (algebraMap k Af).IsStandardSmoothOfRelativeDimension n := by
    rw [IsScalarTower.algebraMap_eq k A Af]
    exact hss f hfs
  let stdAf : Algebra.IsStandardSmoothOfRelativeDimension n k Af :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := n)).mp hstd
  let std'Af : Algebra.IsStandardSmooth k Af :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A Af)) := by
    rw [PrimeSpectrum.localization_away_comap_range Af f]
    exact hfp
  let nontrivAf : Nontrivial Af := q.nontrivial
  let etaleAf : Algebra.FormallyEtale A Af := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers f)
  have hbase := KaehlerDifferential.isBaseChange_of_formallyEtale k A Af
  rw [← Module.rankAtStalk_isBaseChange hbase, Module.rankAtStalk_eq_finrank_of_free]
  exact Module.finrank_eq_of_rank_eq (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n)

/-- The conormal sequence of a formally smooth quotient of a formally smooth algebra splits. -/
private def cotangent_split {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (I : Ideal A) [Algebra.FormallySmooth k A] [Algebra.FormallySmooth k (A ⧸ I)] :
    (I.Cotangent × Ω[(A ⧸ I)⁄k]) ≃ₗ[A ⧸ I] ((A ⧸ I) ⊗[A] Ω[A⁄k]) := by
  let B := A ⧸ I
  have hsurj : Function.Surjective (algebraMap A B) := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (algebraMap A B) = I := Ideal.mk_ker
  let e := Ideal.Cotangent.equivOfEq _ _ hker
  let f := KaehlerDifferential.kerCotangentToTensor k A B
  let g := KaehlerDifferential.mapBaseChange k A B
  let f' := (f ∘ₗ e.symm.toLinearMap).extendScalarsOfSurjective hsurj
  have hex : Function.Exact f' g := by
    intro y
    change g y = 0 ↔ ∃ x, f (e.symm x) = y
    have h : g y = 0 ↔ ∃ x, f x = y :=
      KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange k A B hsurj y
    exact h.trans (e.symm.surjective.exists (p := fun x ↦ f x = y))
  let hr := (Algebra.FormallySmooth.iff_split_injection (R := k) hsurj).mp
    (inferInstance : Algebra.FormallySmooth k B)
  let r := hr.choose
  let r' := (e.toLinearMap ∘ₗ r).extendScalarsOfSurjective hsurj
  have hretract : r' ∘ₗ f' = LinearMap.id := by
    ext x
    change e (r (f (e.symm x))) = x
    simpa [f] using congrArg e (LinearMap.congr_fun hr.choose_spec (e.symm x))
  exact (hex.splitInjectiveEquiv (KaehlerDifferential.mapBaseChange_surjective k A B hsurj) ⟨r', hretract⟩).1.symm

/-- The conormal module is finite projective by the splitting of its conormal sequence. -/
private lemma cotangent_finite_projective {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (I : Ideal A) [Algebra.Smooth k A]
    (split : (I.Cotangent × Ω[(A ⧸ I)⁄k]) ≃ₗ[A ⧸ I] (A ⧸ I) ⊗[A] Ω[A⁄k]) :
    Module.Finite (A ⧸ I) I.Cotangent ∧ Module.Projective (A ⧸ I) I.Cotangent := by
  let projection := (LinearMap.fst (A ⧸ I) I.Cotangent Ω[(A ⧸ I)⁄k]) ∘ₗ split.symm.toLinearMap
  let inclusion := split.toLinearMap ∘ₗ LinearMap.inl (A ⧸ I) I.Cotangent Ω[(A ⧸ I)⁄k]
  have hsplit : projection ∘ₗ inclusion = LinearMap.id := by
    ext x
    simp [projection, inclusion]
  exact ⟨Module.Finite.of_surjective projection (fun x ↦ ⟨inclusion x, LinearMap.congr_fun hsplit x⟩),
    Module.Projective.of_split inclusion projection hsplit⟩

/-- At a prime where a finite projective module has rank `n`, some principal neighborhood admits a basis indexed by `Fin n`. -/
private lemma exists_basis_away_of_rank {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (p : PrimeSpectrum R) {n : ℕ}
    (h : Module.rankAtStalk M p = n) :
    ∃ g ∉ p.asIdeal, Nonempty (Basis (Fin n) (Localization.Away g) (LocalizedModule.Away g M)) := by
  let finitePresentation : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  let S := p.asIdeal.primeCompl
  let Rₚ := Localization.AtPrime p.asIdeal
  let free : Module.Free Rₚ (LocalizedModule S M) := Module.free_of_flat_of_isLocalRing
  let b : Basis (Fin n) Rₚ (LocalizedModule S M) := Module.finBasisOfFinrankEq Rₚ (LocalizedModule S M) h
  obtain ⟨g, hg, bg, _⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers S
    (LocalizedModule.mkLinearMap S M) Rₚ b
  exact ⟨g, hg, ⟨bg⟩⟩

/-- The ranks in the split conormal sequence add at the quotient prime. -/
private lemma cotangent_rankAtStalk {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (I : Ideal A) [Algebra.Smooth k A] [Algebra.Smooth k (A ⧸ I)] [Module.Finite (A ⧸ I) I.Cotangent]
    [Module.Projective (A ⧸ I) I.Cotangent] {d e : ℕ} (q : PrimeSpectrum (A ⧸ I))
    (split : (I.Cotangent × Ω[(A ⧸ I)⁄k]) ≃ₗ[A ⧸ I] (A ⧸ I) ⊗[A] Ω[A⁄k])
    (hd : Module.rankAtStalk Ω[A⁄k] (q.comap (algebraMap A (A ⧸ I))) = d)
    (he : Module.rankAtStalk Ω[(A ⧸ I)⁄k] q = e) :
    e ≤ d ∧ Module.rankAtStalk I.Cotangent q = d - e := by
  have h := congrFun (Module.rankAtStalk_eq_of_equiv split) q
  rw [Module.rankAtStalk_prod, Pi.add_apply, Module.rankAtStalk_baseChange, hd, he] at h
  omega

/-- Localizing an ideal commutes with passing to its conormal module. -/
private lemma isLocalizedModule_cotangentMap {A A' : Type} [CommRing A] [CommRing A']
    [Algebra A A'] (I : Ideal A) (M : Submonoid A) [IsLocalization M A'] :
    IsLocalizedModule M
      (Ideal.mapCotangent I (I.map (algebraMap A A')) (Algebra.ofId A A') Ideal.le_comap_map) := by
  let J := I.map (algebraMap A A')
  let l := Algebra.idealMap A' I
  have h : (I • ⊤ : Submodule A I).localized' A' M l = (J • ⊤ : Submodule A' J) := by
    rw [Submodule.localized'_smul, Ideal.localized'_eq_map, Submodule.localized'_top]
  let q := (I • ⊤ : Submodule A I).toLocalizedQuotient' A' M l
  let E := (Submodule.quotEquivOfEq _ _ h).restrictScalars A
  have heq : Ideal.mapCotangent I J (Algebra.ofId A A') Ideal.le_comap_map = E.toLinearMap.comp q := by
    ext x
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective x
    rfl
  change IsLocalizedModule M (Ideal.mapCotangent I J (Algebra.ofId A A') Ideal.le_comap_map)
  rw [heq]
  exact IsLocalizedModule.of_linearEquiv M q E

/-- A basis of the localized conormal module gives a basis for the localized ideal's conormal module. -/
private lemma basis_cotangent_of_localized {A A' : Type} [CommRing A] [CommRing A']
    [Algebra A A'] (I : Ideal A) (f : A) [IsLocalization.Away f A'] {n : ℕ}
    (b : Basis (Fin n) (Localization.Away (Ideal.Quotient.mk I f))
      (LocalizedModule.Away (Ideal.Quotient.mk I f) I.Cotangent)) :
    Nonempty (Basis (Fin n) (A' ⧸ I.map (algebraMap A A')) (I.map (algebraMap A A')).Cotangent) := by
  let J := I.map (algebraMap A A')
  let B := A ⧸ I
  let B' := A' ⧸ J
  let g : B := Ideal.Quotient.mk I f
  let M := Submonoid.powers g
  let quotientAlg : Algebra B B' := Ideal.Quotient.algebraQuotientOfLEComap
    (show I ≤ J.comap (algebraMap A A') from Ideal.le_comap_map)
  have towerA : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have locB : IsLocalization M B' := by
    change IsLocalization (Submonoid.powers (algebraMap A B f)) B'
    rw [← Algebra.algebraMapSubmonoid_powers]
    infer_instance
  let modB : Module B J.Cotangent := Module.restrictScalars B B' J.Cotangent
  have towerB' : IsScalarTower B B' J.Cotangent := IsScalarTower.restrictScalars B B' J.Cotangent
  have towerB : IsScalarTower A B J.Cotangent := IsScalarTower.of_algebraMap_smul fun r x ↦ by
    rw [← algebraMap_smul B', ← IsScalarTower.algebraMap_apply A B B', IsScalarTower.algebraMap_apply A A' B',
      algebraMap_smul, algebraMap_smul]
  let l : I.Cotangent →ₗ[A] J.Cotangent :=
    Ideal.mapCotangent I J (Algebra.ofId A A') Ideal.le_comap_map
  let lB : I.Cotangent →ₗ[B] J.Cotangent :=
    l.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  have locA : IsLocalizedModule (.powers f) (lB.restrictScalars A) :=
    isLocalizedModule_cotangentMap I (.powers f)
  have locM : IsLocalizedModule M lB := by
    change IsLocalizedModule (Submonoid.powers (algebraMap A B f)) lB
    rw [← Algebra.algebraMapSubmonoid_powers]
    exact IsLocalizedModule.of_restrictScalars (.powers f) lB
  let E := (Localization.algEquiv M B').symm
  let modLoc : Module B' (LocalizedModule M I.Cotangent) :=
    Module.compHom _ E.toRingHom
  have towerLoc : IsScalarTower B B' (LocalizedModule M I.Cotangent) :=
    IsScalarTower.of_algebraMap_smul fun r m ↦ by
      change E (algebraMap B B' r) • m = r • m
      rw [E.commutes, algebraMap_smul]
  let iso := (IsLocalizedModule.linearEquiv M (LocalizedModule.mkLinearMap M I.Cotangent) lB)
    |>.extendScalarsOfIsLocalization M B'
  let b' := b.mapCoeffs E.symm.toRingEquiv (fun c x ↦ by
    change E (E.symm c) • x = c • x
    rw [E.apply_symm_apply])
  exact ⟨b'.map iso⟩

/-- The conormal module of a smooth closed subvariety of relative dimension `e` in a smooth variety of relative dimension `d` is free of rank `d - e` in a neighborhood of every
point of the subvariety. -/
theorem exists_basis_cotangent {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (I : Ideal A) {d e : ℕ}
    (hA : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k A))))
    (hB : SmoothOfRelativeDimension e (Spec.map (CommRingCat.ofHom (algebraMap k (A ⧸ I))))) (p : Ideal A) (hp : p.IsPrime) (hI : I ≤ p) :
    e ≤ d ∧ ∃ f ∉ p, ∀ (A' : Type) [CommRing A'] [Algebra A A'] [IsLocalization.Away f A'],
      Nonempty (Basis (Fin (d - e)) (A' ⧸ I.map (algebraMap A A')) (I.map (algebraMap A A')).Cotangent) := by
  let smoothA : Algebra.Smooth k A := algebraSmooth hA
  let smoothB : Algebra.Smooth k (A ⧸ I) := algebraSmooth hB
  let primeP : p.IsPrime := hp
  let q : PrimeSpectrum (A ⧸ I) := ⟨p.map (Ideal.Quotient.mk I), Ideal.isPrime_map_quotientMk_of_isPrime hI⟩
  have hq : q.comap (algebraMap A (A ⧸ I)) = ⟨p, hp⟩ :=
    PrimeSpectrum.ext (Ideal.comap_map_mk hI)
  let split := cotangent_split (k := k) I
  let finiteCotangent : Module.Finite (A ⧸ I) I.Cotangent := (cotangent_finite_projective I split).1
  let projectiveCotangent : Module.Projective (A ⧸ I) I.Cotangent := (cotangent_finite_projective I split).2
  have hd : Module.rankAtStalk Ω[A⁄k] (q.comap (algebraMap A (A ⧸ I))) = d := by
    rw [hq]
    exact rankAtStalk_kaehlerDifferential hA ⟨p, hp⟩
  obtain ⟨hed, hrank⟩ := cotangent_rankAtStalk I q split hd (rankAtStalk_kaehlerDifferential hB q)
  obtain ⟨g, hg, ⟨b⟩⟩ := exists_basis_away_of_rank q hrank
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) g
  refine ⟨hed, f, fun hf ↦ hg ((Ideal.mem_quotient_iff_mem hI).2 hf), ?_⟩
  intro A' commRingA' algebraA' localizationA'
  exact basis_cotangent_of_localized I f b

end MotivicDuality.Section6
