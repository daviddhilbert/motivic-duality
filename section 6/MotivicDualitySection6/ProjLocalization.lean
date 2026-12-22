import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# The projective spectrum of a localization in degree zero

Let `φ : 𝒜 → ℬ` be a graded homomorphism which is the localization at an element `f` of degree zero. Then `Proj ℬ → Proj 𝒜` is an open immersion with image the open
subset where `f` does not vanish.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicDuality.Section6

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal HomogeneousLocalization

variable {A B σ τ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ] (φ : 𝒜 →+*ᵍ ℬ)

/-- A homogeneous element of a localization in degree zero has a numerator of the same degree. -/
private theorem exists_homogeneous_numerator (f : A) (hf : f ∈ 𝒜 0)
    (hloc : @IsLocalization.Away A _ f B _ (φ : A →+* B).toAlgebra)
    {n : ℕ} {b : B} (hb : b ∈ ℬ n) :
    ∃ (k : ℕ) (a : A), a ∈ 𝒜 n ∧ b * φ f ^ k = φ a := by
  let localizationAlgebra := (φ : A →+* B).toAlgebra
  let localizationAway : IsLocalization.Away f B := hloc
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj f b
  change b * φ f ^ k = φ a at ha
  have hpow : φ f ^ k ∈ ℬ 0 := by
    simpa using SetLike.pow_mem_graded k (φ.map_mem hf)
  have hmul : b * φ f ^ k ∈ ℬ n := by
    simpa only [add_zero] using SetLike.mul_mem_graded hb hpow
  refine ⟨k, DirectSum.decompose 𝒜 a n, Subtype.prop _, ?_⟩
  rw [φ.map_directSumDecompose, ← ha, DirectSum.decompose_of_mem_same ℬ hmul]

/-- On a homogeneous localization, inverting a degree-zero element induces an ordinary localization. -/
private theorem awayMap_isLocalization (f : A) (hf : f ∈ 𝒜 0)
    (hloc : @IsLocalization.Away A _ f B _ (φ : A →+* B).toAlgebra) {s : A} {d : ℕ} (hs : s ∈ 𝒜 d) :
    @IsLocalization.Away (Away 𝒜 s) _ (algebraMap (𝒜 0) (Away 𝒜 s) ⟨f, hf⟩)
      (Away ℬ (φ s)) _ (Away.map φ s).toAlgebra := by
  let localizationAlgebra := (φ : A →+* B).toAlgebra
  let localizationAway : IsLocalization.Away f B := hloc
  let awayAlgebra := (Away.map φ s).toAlgebra
  let t := algebraMap (𝒜 0) (Away 𝒜 s) ⟨f, hf⟩
  change IsLocalization.Away t (Away ℬ (φ s))
  have hf' : φ f ∈ ℬ 0 := φ.map_mem hf
  have htval : t.val = Localization.mk f 1 := rfl
  have htval' : (Away.map φ s t).val = Localization.mk (φ f) 1 := by
    change Localization.mk (φ f) ⟨φ 1, by rw [map_one]; exact one_mem _⟩ = _
    congr 1
    exact Subtype.ext (map_one φ)
  have ht : (Away.map φ s) t = algebraMap (ℬ 0) (Away ℬ (φ s)) ⟨φ f, hf'⟩ :=
    val_injective _ htval'
  refine IsLocalization.Away.mk t ?_ ?_ ?_
  · let u : B := IsLocalization.Away.invSelf f
    have hu : φ f * u = 1 := IsLocalization.Away.mul_invSelf f
    let u₀ := DirectSum.decompose ℬ u 0
    have hmul : φ f * (u₀ : B) = 1 := by
      rw [← DirectSum.coe_decompose_mul_of_left_mem_zero ℬ hf', hu]
      exact DirectSum.decompose_of_mem_same ℬ (SetLike.one_mem_graded ℬ)
    rw [RingHom.algebraMap_toAlgebra, ht]
    apply IsUnit.map
    exact isUnit_iff_exists_inv.mpr ⟨u₀, Subtype.ext hmul⟩
  · intro z
    obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (φ.map_mem hs) z
    obtain ⟨k, a, ha, h⟩ := exists_homogeneous_numerator 𝒜 ℬ φ f hf hloc hb
    refine ⟨k, Away.mk 𝒜 hs n a ha, ?_⟩
    apply val_injective
    simp only [RingHom.algebraMap_toAlgebra, val_mul, val_pow, htval', Away.map_mk, Away.val_mk,
      Localization.mk_pow, Localization.mk_mul, one_pow, mul_one, h]
    rfl
  · intro x y h
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hs x
    obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective 𝒜 hs y
    have he := congrArg (fun z : Away ℬ (φ s) => z.val) h
    simp only [RingHom.algebraMap_toAlgebra, Away.map_mk, Away.val_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at he
    obtain ⟨⟨_, j, rfl⟩, hj⟩ := he
    have hφ : φ (s ^ j * (s ^ m * a)) = φ (s ^ j * (s ^ n * b)) := by
      simpa only [map_mul, map_pow] using hj
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (x := f) hφ
    refine ⟨k, val_injective _ ?_⟩
    simp only [val_mul, val_pow, htval, Away.val_mk, Localization.mk_pow, Localization.mk_mul, one_pow,
      one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨⟨s ^ j, j, rfl⟩, ?_⟩
    simpa only [mul_left_comm, mul_comm, mul_assoc] using hk

/-- The image on projective spectra consists of the homogeneous primes avoiding the denominator. -/
private theorem projMap_range_of_localization (f : A) (hloc : @IsLocalization.Away A _ f B _ (φ : A →+* B).toAlgebra)
    (h : irrelevant ℬ ≤ (irrelevant 𝒜).map φ) :
    Set.range (Proj.map φ h) = (Proj.basicOpen 𝒜 f : Set (Proj 𝒜)) := by
  let localizationAlgebra := (φ : A →+* B).toAlgebra
  let localizationAway : IsLocalization.Away f B := hloc
  ext p
  change (∃ q : ProjectiveSpectrum ℬ, ProjectiveSpectrum.comapFun φ h q = p) ↔ p ∈ Proj.basicOpen 𝒜 f
  rw [Proj.mem_basicOpen]
  constructor
  · rintro ⟨q, rfl⟩
    change φ f ∉ q.asHomogeneousIdeal.toIdeal
    exact q.asHomogeneousIdeal.toIdeal.notMem_of_isUnit (IsLocalization.Away.algebraMap_isUnit f)
  · intro hp
    have primeAtPoint : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
    have hdisj : Disjoint (Submonoid.powers f : Set A) (p.asHomogeneousIdeal.toIdeal : Set A) :=
      (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hp
    have hcomap : (p.asHomogeneousIdeal.map φ).comap φ = p.asHomogeneousIdeal := by
      apply HomogeneousIdeal.ext
      exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) B p.isPrime hdisj
    let q : ProjectiveSpectrum ℬ :=
      { asHomogeneousIdeal := p.asHomogeneousIdeal.map φ
        isPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) B _ p.isPrime hdisj
        not_irrelevant_le := fun hq ↦ p.not_irrelevant_le <| (HomogeneousIdeal.irrelevant_le 𝒜).mpr <| by
          intro i hi a ha
          rw [← hcomap]
          exact hq (mem_irrelevant_of_mem ℬ hi (φ.map_mem ha)) }
    exact ⟨q, ProjectiveSpectrum.ext hcomap⟩

/-- The irrelevant ideal of a localization in degree zero is generated by the irrelevant ideal. -/
theorem irrelevant_le_map_of_localization (f : A) (hf : f ∈ 𝒜 0) (hloc : @IsLocalization.Away A _ f B _ (φ : A →+* B).toAlgebra) :
    irrelevant ℬ ≤ (irrelevant 𝒜).map φ := by
  let localizationAlgebra := (φ : A →+* B).toAlgebra
  let localizationAway : IsLocalization.Away f B := hloc
  rw [HomogeneousIdeal.irrelevant_le]
  intro n hn b hb
  obtain ⟨k, a, ha, heq⟩ := exists_homogeneous_numerator 𝒜 ℬ φ f hf hloc hb
  have hunit : IsUnit (φ f ^ k) := IsLocalization.Away.algebraMap_pow_isUnit f k
  apply (((irrelevant 𝒜).map φ).toIdeal.unit_mul_mem_iff_mem hunit).mp
  rw [mul_comm, heq]
  exact Ideal.mem_map_of_mem (φ : A →+* B) (mem_irrelevant_of_mem 𝒜 hn ha)

/-- The projective spectrum of a localization at an element `f` of degree zero is the open subset where `f` does not vanish. -/
theorem projMap_openImmersion_of_localization (f : A) (hf : f ∈ 𝒜 0) (hloc : @IsLocalization.Away A _ f B _ (φ : A →+* B).toAlgebra)
    (h : irrelevant ℬ ≤ (irrelevant 𝒜).map φ) :
    IsOpenImmersion (Proj.map φ h) ∧ Set.range (Proj.map φ h) = (Proj.basicOpen 𝒜 f : Set (Proj 𝒜)) := by
  refine ⟨?_, projMap_range_of_localization 𝒜 ℬ φ f hloc h⟩
  let 𝒰 := (Proj.affineOpenCover 𝒜).openCover
  apply IsZariskiLocalAtTarget.of_openCover 𝒰
  intro i
  let s : A := i.2
  have hs : s ∈ 𝒜 i.1 := i.2.2
  have hd : 0 < (i.1 : ℕ) := i.1.2
  let awayAlgebra := (Away.map φ s).toAlgebra
  have awayLocalization : IsLocalization.Away (algebraMap (𝒜 0) (Away 𝒜 s) ⟨f, hf⟩) (Away ℬ (φ s)) :=
    awayMap_isLocalization 𝒜 ℬ φ f hf hloc hs
  let g := Spec.map (CommRingCat.ofHom (Away.map φ s))
  have chartOpenImmersion : IsOpenImmersion g :=
    IsOpenImmersion.of_isLocalization (algebraMap (𝒜 0) (Away 𝒜 s) ⟨f, hf⟩)
  have square := (IsOpenImmersion.isPullback g (Proj.awayι ℬ (φ s) (φ.map_mem hs) hd)
    (Proj.awayι 𝒜 s hs hd) (Proj.map φ h) (Proj.awayι_comp_map φ h hd s hs) (by
      rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.map_preimage_basicOpen])).flip
  change IsOpenImmersion (pullback.snd (Proj.map φ h) (Proj.awayι 𝒜 s hs hd))
  rw [← square.isoPullback_inv_snd]
  infer_instance

end MotivicDuality.Section6
