import MotivicDualitySection2.NearbyArcs
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Independence of the truncated arc class

The overlap of two affine charts is affine by separatedness. Over the part of an arc variety
with centre in that overlap, the universal jet and its centre have the same image on spectra.
The universal jet therefore lifts to the second chart through its open immersion. Its
coefficients give the transition morphism, and specialization to complex points verifies its
compatibility with the centre and reparametrization.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open scoped AlgebraicGeometry BigOperators

attribute [local instance] Object.reduced TubePresentation.fintype

open private arcCentre_preimage_constructible arcCentre_preimage_invariant
  from MotivicDualitySection2.NearbyArcs
open private tubeVolume_constructible_image tubeVolume_constructibleCls_image
  from MotivicDualitySection2.SmoothTubeVolume

open private arcAffine_aeval_spec arcAffine_baseChange arcPoint_eval_eq arcObject_points_coords arcJetTupleEquiv
  from MotivicDualitySection2.NearbyArcs

/-- Chart polynomials with the same pullback define the same truncated arc locus. -/
theorem arcLocus_eq_of_pullback_eq {m : ℕ} {U : Object}
    (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
    (g g' : MvPolynomial (Fin m) ℂ) (n : ℕ+)
    (h : arcPullback e g = arcPullback e g') : arcLocus e g n = arcLocus e g' n := by
  have imp (a b : MvPolynomial (Fin m) ℂ) (hab : arcPullback e a = arcPullback e b) :
      arcLocus e a n ⊆ arcLocus e b n := by
    have hd : a - b ∈ embeddingIdeal e := by
      change arcPullback e (a - b) = 0
      rw [map_sub, hab, sub_self]
    intro x hx
    obtain ⟨hF, ha⟩ := (mem_arcLocus_iff e a n x).mp hx
    refine (mem_arcLocus_iff e b n x).mpr ⟨hF, fun k => ?_⟩
    have hsub := hF _ hd k
    change (MvPolynomial.aeval (fun i : Fin m =>
      ∑ l : Fin ((n : ℕ) + 1), Polynomial.monomial l.val (MvPolynomial.X (jetIndex n i l)))
      (a - b)).coeff k ∈ x.asIdeal at hsub
    rw [map_sub, Polynomial.coeff_sub] at hsub
    change (jetPolynomial n a).coeff k - (jetPolynomial n b).coeff k ∈ x.asIdeal at hsub
    convert x.asIdeal.sub_mem (ha k) hsub using 1
    ring
  exact Set.Subset.antisymm (imp g g' h) (imp g' g h.symm)

private theorem arcIndependence_hom_ext {X Y : Object}
    {f g : X.scheme ⟶ Y.scheme}
    (hf : f ≫ Y.toC = X.toC) (hg : g ≫ Y.toC = X.toC)
    (h : ∀ x : X.Points ℂ, x.hom ≫ f = x.hom ≫ g) : f = g := by
  let arcIndependenceReduced := X.reduced
  let arcIndependenceSeparated := Y.separated
  let arcIndependenceTargetFinite := Y.locally_finite_type
  let arcIndependenceSourceFinite := X.locally_finite_type
  let arcIndependenceFinite : LocallyOfFiniteType (f ≫ Y.toC) := hf ▸ X.locally_finite_type
  refine AlgebraicGeometry.ext_of_apply_eq Y.toC Set.univ
    isClosed_univ.isLocallyClosed dense_univ (fun x _ hx => ?_) (hf.trans hg.symm)
  let p : X.Points ℂ := ⟨pointOfClosedPoint X.toC x hx, by
    rw [pointOfClosedPoint_comp]
    exact (Spec.map_id _).symm⟩
  have he := congrArg (fun e : Spec (CommRingCat.of ℂ) ⟶ Y.scheme =>
    e (IsLocalRing.closedPoint ℂ)) (h p)
  simpa only [Scheme.Hom.comp_apply, p, pointOfClosedPoint_apply] using he

private theorem arcIndependence_mor_ext {Y Z : Object} {a b : Morphism Y Z}
    (h : a.hom = b.hom) : a = b := by
  cases a
  cases b
  cases h
  rfl

private def centreClass {B X : Object} (Y : Rel B) (p : Morphism Y.source X)
    (D : Set X.scheme) (hD : IsConstructible D) (hiD : X.Invariant D) : K0 B :=
  K0.constructibleCls Y (p.hom ⁻¹' D) (arcCentre_preimage_constructible p hD)
    (arcCentre_preimage_invariant p hiD)

private theorem arcIndependence_constructibleCls_congr {B : Object} (Y : Rel B)
    {D E : Set Y.source.scheme} {hD : IsConstructible D} {hE : IsConstructible E}
    {hiD : Y.source.Invariant D} {hiE : Y.source.Invariant E} (h : D = E) :
    K0.constructibleCls Y D hD hiD = K0.constructibleCls Y E hE hiE := by
  subst E
  rfl

private theorem centreClass_congr {B X : Object} (Y : Rel B) (p : Morphism Y.source X)
    {D E : Set X.scheme} {hD : IsConstructible D} {hE : IsConstructible E}
    {hiD : X.Invariant D} {hiE : X.Invariant E} (h : D = E) :
    centreClass Y p D hD hiD = centreClass Y p E hE hiE := by
  subst E
  rfl

private theorem centreClass_finset {B X : Object} (Y : Rel B) (p : Morphism Y.source X)
    {ι : Type} (s : Finset ι) (D : ι → Set X.scheme)
    (hD : ∀ i, IsConstructible (D i)) (hiD : ∀ i, X.Invariant (D i))
    (h : Set.PairwiseDisjoint (s : Set ι) D) :
    centreClass Y p (⋃ i ∈ s, D i) (IsConstructible.biUnion s.finite_toSet (fun i _ => hD i))
      (fun g x => by
        simp only [Set.mem_iUnion]
        exact exists_congr (fun i => exists_congr (fun _ => hiD i g x))) =
    ∑ i ∈ s, centreClass Y p (D i) (hD i) (hiD i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine (centreClass_congr Y p (E := ∅) (hE := IsConstructible.empty)
      (hiE := Object.Invariant.empty X) (by simp)).trans ?_
    simp only [centreClass, Set.preimage_empty, K0.constructibleCls_empty]
  | @insert i s hi ih =>
    let E : Set X.scheme := ⋃ j ∈ s, D j
    have hE : IsConstructible E := IsConstructible.biUnion s.finite_toSet fun j _ => hD j
    have hiE : X.Invariant E := fun g x => by
      simp only [E, Set.mem_iUnion]
      exact exists_congr (fun j => exists_congr (fun _ => hiD j g x))
    have hd : Disjoint (D i) E := by
      apply Set.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx'
      exact Set.disjoint_left.mp
        (h (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj))) hx hxj
    rw [Finset.sum_insert hi, ← ih (fun j hj k hk hjk =>
      h (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hjk)]
    refine (centreClass_congr Y p (E := D i ∪ E) (hE := (hD i).union hE)
      (hiE := (hiD i).union hiE) ?_).trans ?_
    · ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union, E]
      constructor
      · rintro ⟨j, rfl | hj, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨j, hj, hx⟩
      · rintro (hx | ⟨j, hj, hx⟩)
        · exact ⟨i, Or.inl rfl, hx⟩
        · exact ⟨j, Or.inr hj, hx⟩
    · simpa only [centreClass, Set.preimage_union] using
        K0.constructibleCls_union Y (p.hom ⁻¹' D i) (p.hom ⁻¹' E)
          (arcCentre_preimage_constructible p (hD i)) (arcCentre_preimage_constructible p hE)
          (arcCentre_preimage_invariant p (hiD i)) (arcCentre_preimage_invariant p hiE)
          (hd.preimage p.hom)

private theorem centreClass_refine {B X : Object} (Y : Rel B) (p : Morphism Y.source X)
    (D : Set X.scheme) (hD : IsConstructible D) (hiD : X.Invariant D)
    {ι : Type} [Fintype ι] (E : ι → Set X.scheme) (hE : ∀ i, IsConstructible (E i))
    (hiE : ∀ i, X.Invariant (E i)) (h : ∀ x, ∃! i, x ∈ E i) :
    centreClass Y p D hD hiD =
      ∑ i, centreClass Y p (D ∩ E i) (hD.inter (hE i)) (hiD.inter (hiE i)) := by
  refine (centreClass_congr Y p (E := ⋃ i ∈ (Finset.univ : Finset ι), D ∩ E i) ?_).trans
    (centreClass_finset Y p Finset.univ (fun i => D ∩ E i)
      (fun i => hD.inter (hE i)) (fun i => hiD.inter (hiE i)) ?_)
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_inter_iff]
    exact ⟨fun hx => let ⟨i, hi, _⟩ := h x; ⟨i, hx, hi⟩, fun ⟨_, hx, _⟩ => hx⟩
  · intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k, _, hk⟩ := h x
    exact hij ((hk i hx.2).trans (hk j hy.2).symm)

private theorem centreClass_immersion {B X : Object} (Y : Rel B) (p : Morphism Y.source X)
    {A : Object} (i : Morphism A Y.source) [IsImmersion i.hom]
    (D : Set X.scheme) (hD : IsConstructible D) (hiD : X.Invariant D)
    (h : p.hom ⁻¹' D ⊆ Set.range i.hom) :
    centreClass Y p D hD hiD =
      centreClass ⟨A, Y.map.comp i⟩ (p.comp i) D hD hiD := by
  apply tubeVolume_constructibleCls_image
  ext x
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := h hx
    exact ⟨y, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

private abbrev TruncatedPolynomial (R : Type) [CommRing R] (n : ℕ+) :=
  AdjoinRoot ((Polynomial.X : Polynomial R) ^ ((n : ℕ) + 1))

private def truncatedParameter (R : Type) [CommRing R] (n : ℕ+) : TruncatedPolynomial R n :=
  AdjoinRoot.root _

private def truncatedPolynomialMap {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (n : ℕ+) (f : R →ₐ[ℂ] S) : TruncatedPolynomial R n →ₐ[ℂ] TruncatedPolynomial S n :=
  AdjoinRoot.mapAlgHom f _ _ (by simp)

private theorem truncatedPolynomialMap_mk {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (n : ℕ+) (f : R →ₐ[ℂ] S) (p : Polynomial R) :
    truncatedPolynomialMap n f (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ (p.map f.toRingHom) := by
  have he :
      (truncatedPolynomialMap n f).toRingHom.comp (AdjoinRoot.mk _) =
        (AdjoinRoot.mk _).comp (Polynomial.mapRingHom f.toRingHom) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [truncatedPolynomialMap, AdjoinRoot.mk_C]
    · simp [truncatedPolynomialMap]
  exact RingHom.congr_fun he p

private def truncatedCoeffs {R : Type} [CommRing R] (n : ℕ+) (p : TruncatedPolynomial R n)
    (k : Fin ((n : ℕ) + 1)) : R :=
  (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (R := R) ((n : ℕ) + 1)) p).coeff k

private theorem truncatedCoeffs_mk {R : Type} [CommRing R] (n : ℕ+) (p : Polynomial R)
    (k : Fin ((n : ℕ) + 1)) :
    truncatedCoeffs n (AdjoinRoot.mk _ p) k = p.coeff k := by
  rw [truncatedCoeffs, AdjoinRoot.modByMonicHom_mk, Polynomial.modByMonic_eq_sub_mul_div,
    Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le_of_gt k.isLt), sub_zero]

private def truncatedExpansion {R : Type} [CommRing R] (n : ℕ+)
    (a : Fin ((n : ℕ) + 1) → R) : TruncatedPolynomial R n :=
  AdjoinRoot.mk _ (∑ k : Fin ((n : ℕ) + 1), Polynomial.monomial (k : ℕ) (a k))

private theorem truncatedExpansion_coeffs {R : Type} [CommRing R] (n : ℕ+) (p : TruncatedPolynomial R n) :
    truncatedExpansion n (truncatedCoeffs n p) = p := by
  induction p using AdjoinRoot.induction_on with
  | ih p =>
    simp_rw [truncatedExpansion, truncatedCoeffs, AdjoinRoot.modByMonicHom_mk]
    rw [Polynomial.sum_modByMonic_coeff (Polynomial.monic_X_pow (R := R) ((n : ℕ) + 1))
      (n := (n : ℕ) + 1) (Polynomial.degree_X_pow_le _)]
    simpa only [AdjoinRoot.modByMonicHom_mk] using
      (AdjoinRoot.mk_leftInverse (Polynomial.monic_X_pow (R := R) ((n : ℕ) + 1))
        (AdjoinRoot.mk _ p))

private theorem truncatedCoeffs_expansion {R : Type} [CommRing R] (n : ℕ+)
    (a : Fin ((n : ℕ) + 1) → R) : truncatedCoeffs n (truncatedExpansion n a) = a := by
  funext k
  rw [truncatedExpansion, truncatedCoeffs_mk, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_monomial, Fin.val_inj]

private theorem truncatedCoeffs_injective {R : Type} [CommRing R] (n : ℕ+) :
    Function.Injective (truncatedCoeffs (R := R) n) :=
  Function.LeftInverse.injective (truncatedExpansion_coeffs n)

private theorem truncatedCoeffs_zero {R : Type} [CommRing R] (n : ℕ+) (k : Fin ((n : ℕ) + 1)) :
    truncatedCoeffs (R := R) n 0 k = 0 := by simp [truncatedCoeffs]

private theorem truncatedCoeffs_top {R : Type} [CommRing R] (n : ℕ+) (k : Fin ((n : ℕ) + 1)) :
    truncatedCoeffs n (truncatedParameter R n ^ (n : ℕ)) k = if k.val = (n : ℕ) then 1 else 0 := by
  rw [truncatedParameter, ← AdjoinRoot.mk_X, ← map_pow, truncatedCoeffs_mk, Polynomial.coeff_X_pow]

private def truncatedTupleEquiv (R : Type) [CommRing R] (m : ℕ) (n : ℕ+) :
    (Fin (m * ((n : ℕ) + 1)) → R) ≃ (Fin m → TruncatedPolynomial R n) where
  toFun a i := truncatedExpansion n (fun k => a (jetIndex n i k))
  invFun a j := let ik := finProdFinEquiv.symm j; truncatedCoeffs n (a ik.1) ik.2
  left_inv a := by
    funext j
    change truncatedCoeffs n (truncatedExpansion n _) _ = _
    rw [truncatedCoeffs_expansion]
    exact congrArg a (finProdFinEquiv.apply_symm_apply j)
  right_inv a := by
    funext i
    change truncatedExpansion n _ = _
    have h (k : Fin ((n : ℕ) + 1)) : finProdFinEquiv.symm (jetIndex n i k) = (i, k) :=
      finProdFinEquiv.symm_apply_apply (i, k)
    simp_rw [h]
    exact truncatedExpansion_coeffs n (a i)

private theorem truncatedTuple_map {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (n : ℕ+) (f : R →ₐ[ℂ] S) {m : ℕ}
    (a : Fin (m * ((n : ℕ) + 1)) → R) (i : Fin m) :
    truncatedPolynomialMap n f (truncatedTupleEquiv R m n a i) = truncatedTupleEquiv S m n (f ∘ a) i := by
  change truncatedPolynomialMap n f (truncatedExpansion n _) = truncatedExpansion n _
  rw [truncatedExpansion, truncatedExpansion, truncatedPolynomialMap_mk, Polynomial.map_sum]
  simp [Polynomial.map_monomial]

private theorem truncatedTuple_aeval_coeff {R : Type} [CommRing R] [Algebra ℂ R] {m : ℕ} (n : ℕ+)
    (a : Fin (m * ((n : ℕ) + 1)) → R) (F : MvPolynomial (Fin m) ℂ)
    (k : Fin ((n : ℕ) + 1)) :
    truncatedCoeffs n (MvPolynomial.aeval (truncatedTupleEquiv R m n a) F) k =
      MvPolynomial.aeval a ((jetPolynomial n F).coeff k) := by
  let lift := ((AdjoinRoot.mkₐ ((Polynomial.X : Polynomial R) ^ ((n : ℕ) + 1))).restrictScalars ℂ).comp
    (Polynomial.mapAlgHom (MvPolynomial.aeval (R := ℂ) a))
  have h : MvPolynomial.aeval (truncatedTupleEquiv R m n a) =
      lift.comp (MvPolynomial.aeval (R := ℂ) (fun i => ∑ j : Fin ((n : ℕ) + 1),
        Polynomial.monomial j.val (MvPolynomial.X (jetIndex n i j)))) := by
    ext i
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
    change truncatedExpansion n _ = AdjoinRoot.mk _ (Polynomial.mapAlgHom _ _)
    rw [truncatedExpansion, map_sum]
    simp [Polynomial.mapAlgHom]
  rw [h]
  change truncatedCoeffs n (AdjoinRoot.mk _ (Polynomial.mapAlgHom _ (jetPolynomial n F))) k = _
  rw [truncatedCoeffs_mk, Polynomial.coeff_mapAlgHom_apply]

private def truncatedAtZero (R : Type) [CommRing R] [Algebra ℂ R] (n : ℕ+) :
    TruncatedPolynomial R n →ₐ[ℂ] R :=
  AdjoinRoot.liftAlgHom _ (AlgHom.id ℂ R) 0 (by simp)

private theorem truncatedAtZero_mk (R : Type) [CommRing R] [Algebra ℂ R] (n : ℕ+)
    (p : Polynomial R) : truncatedAtZero R n (AdjoinRoot.mk _ p) = p.coeff 0 := by
  rw [truncatedAtZero, AdjoinRoot.liftAlgHom_mk]
  exact Polynomial.eval₂_at_zero _

private theorem truncatedAtZero_surjective_spec (R : Type) [CommRing R] [Algebra ℂ R]
    (n : ℕ+) : Function.Surjective (Spec.map (CommRingCat.ofHom (truncatedAtZero R n).toRingHom)) := by
  let φ := (truncatedAtZero R n).toRingHom
  have hs : Function.Surjective φ := by
    intro r
    refine ⟨AdjoinRoot.mk _ (Polynomial.C r), ?_⟩
    change truncatedAtZero R n (AdjoinRoot.mk _ (Polynomial.C r)) = r
    rw [truncatedAtZero_mk, Polynomial.coeff_C_zero]
  change Function.Surjective (PrimeSpectrum.comap φ)
  rw [← Set.range_eq_univ, range_comap_of_surjective _ _ hs]
  ext p
  simp only [PrimeSpectrum.mem_zeroLocus, Set.mem_univ, iff_true]
  intro x hx
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  have q0 : q.coeff 0 = 0 := by
    rw [SetLike.mem_coe, RingHom.mem_ker] at hx
    change truncatedAtZero R n (AdjoinRoot.mk _ q) = 0 at hx
    rwa [truncatedAtZero_mk] at hx
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr q0
  let t : TruncatedPolynomial R n := AdjoinRoot.mk _ Polynomial.X
  have ht : IsNilpotent t := ⟨(n : ℕ) + 1, by
    dsimp only [t]
    rw [← map_pow, AdjoinRoot.mk_self]⟩
  obtain ⟨d, hd⟩ := ht
  have htmem : t ∈ p.asIdeal := p.isPrime.mem_of_pow_mem d (hd ▸ p.asIdeal.zero_mem)
  rw [hr, map_mul]
  exact p.asIdeal.mul_mem_right _ htmem

private theorem reduced_eq_zero_of_mem_prime {R : Type} [CommRing R] [IsReduced R] {r : R}
    (h : ∀ p : PrimeSpectrum R, r ∈ p.asIdeal) : r = 0 := by
  apply IsNilpotent.eq_zero
  change r ∈ nilradical R
  rw [← PrimeSpectrum.vanishingIdeal_univ]
  exact (PrimeSpectrum.mem_vanishingIdeal _ _).2 (fun p _ => h p)

section UniversalJet

variable {m : ℕ} {U : Object} (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
variable [IsClosedImmersion e.hom] (g : MvPolynomial (Fin m) ℂ) (n : ℕ+)
variable {R : Type} [CommRing R] [Algebra ℂ R]

private def universalJetCoords (y : (arcObject e g n).Points R) : Fin m → TruncatedPolynomial R n :=
  truncatedTupleEquiv R m n (affinePointsEquiv (jetWeights m n) R (y.map (arcInclusion e g n)))

omit [IsClosedImmersion e.hom] in
private theorem arcEquations_map_zero [IsReduced R] (y : (arcObject e g n).Points R)
    {F : MvPolynomial (Fin (m * ((n : ℕ) + 1))) ℂ} (hF : F ∈ arcEquations e g n) :
    MvPolynomial.aeval (affinePointsEquiv (jetWeights m n) R (y.map (arcInclusion e g n))) F = 0 := by
  apply reduced_eq_zero_of_mem_prime
  intro p
  let y' := y.map (arcInclusion e g n)
  have h : F ∈ (y'.hom p).asIdeal :=
    (arcInclusion_range e g n).le (Set.mem_range_self (y.hom p)) hF
  rw [← arcAffine_aeval_spec y'] at h
  exact h

private theorem universalJetCoords_mem [IsReduced R] (y : (arcObject e g n).Points R) :
    universalJetCoords e g n y ∈ embeddedPoints e (TruncatedPolynomial R n) := by
  apply (mem_embeddedPoints_iff e _).2
  intro F hF
  apply truncatedCoeffs_injective n
  funext k
  rw [truncatedCoeffs_zero, universalJetCoords, truncatedTuple_aeval_coeff]
  exact arcEquations_map_zero e g n y (Or.inl ⟨F, hF, k, rfl⟩)

private def universalJet [IsReduced R] (y : (arcObject e g n).Points R) :
    U.Points (TruncatedPolynomial R n) :=
  (embeddedPointsEquiv e (TruncatedPolynomial R n)).symm
    ⟨universalJetCoords e g n y, universalJetCoords_mem e g n y⟩

private theorem universalJet_coords [IsReduced R] (y : (arcObject e g n).Points R) :
    affinePointsEquiv 0 (TruncatedPolynomial R n) ((universalJet e g n y).map e) =
      universalJetCoords e g n y :=
  congrArg Subtype.val ((embeddedPointsEquiv e (TruncatedPolynomial R n)).apply_symm_apply _)

private theorem universalJet_polynomial [IsReduced R] (y : (arcObject e g n).Points R) :
    MvPolynomial.aeval
      (affinePointsEquiv 0 (TruncatedPolynomial R n) ((universalJet e g n y).map e)) g =
        truncatedParameter R n ^ (n : ℕ) := by
  apply truncatedCoeffs_injective n
  funext k
  rw [universalJet_coords, truncatedCoeffs_top, universalJetCoords, truncatedTuple_aeval_coeff]
  have h := arcEquations_map_zero e g n y (Or.inr ⟨k, rfl⟩)
  rw [map_sub, sub_eq_zero] at h
  rw [h]
  split <;> simp_all

private theorem universalJet_centre [IsReduced R] (y : (arcObject e g n).Points R) :
    (universalJet e g n y).baseChange (truncatedAtZero R n) = y.map (arcCentreU e g n) := by
  apply (embeddedPointsEquiv e R).injective
  apply Subtype.ext
  funext i
  change affinePointsEquiv 0 R (((universalJet e g n y).baseChange (truncatedAtZero R n)).map e) i =
    affinePointsEquiv 0 R ((y.map (arcCentreU e g n)).map e) i
  rw [← Object.Points.map_baseChange, arcAffine_baseChange, universalJet_coords]
  have h : MvPolynomial.aeval (affinePointsEquiv 0 R ((y.map (arcCentreU e g n)).map e)) =
      (MvPolynomial.aeval (affinePointsEquiv (jetWeights m n) R (y.map (arcInclusion e g n)))).comp
        (MvPolynomial.rename (R := ℂ) (fun i : Fin m => jetIndex n i 0)) := by
    apply specMapAlgHom_injective
    dsimp only
    rw [arcAffine_aeval_spec, specMapAlgHom_comp, arcAffine_aeval_spec]
    change (y.hom ≫ (arcCentreU e g n).hom) ≫ e.hom =
      (y.hom ≫ (arcInclusion e g n).hom) ≫ _
    rw [Category.assoc, Category.assoc, arcCentreU_comp]
  change truncatedAtZero R n (truncatedExpansion n _) = _
  rw [truncatedExpansion, truncatedAtZero_mk, Polynomial.finsetSum_coeff]
  simpa [Polynomial.coeff_monomial, Fin.val_inj] using (AlgHom.congr_fun h (MvPolynomial.X i)).symm

private theorem universalJet_complex (y : (arcObject e g n).Points ℂ) :
    universalJet e g n y = (arcObject_points e g n y).val := by
  apply (embeddedPointsEquiv e (arcJetRing n)).injective
  apply Subtype.ext
  change affinePointsEquiv 0 (arcJetRing n) ((universalJet e g n y).map e) =
    affinePointsEquiv 0 (arcJetRing n) ((arcObject_points e g n y).val.map e)
  rw [universalJet_coords, arcObject_points_coords]
  rfl

private theorem universalJet_baseChange [IsReduced R] {S : Type} [CommRing S] [Algebra ℂ S]
    [IsReduced S] (f : R →ₐ[ℂ] S) (y : (arcObject e g n).Points R) :
    (universalJet e g n y).baseChange (truncatedPolynomialMap n f) =
      universalJet e g n (y.baseChange f) := by
  apply (embeddedPointsEquiv e (TruncatedPolynomial S n)).injective
  apply Subtype.ext
  funext i
  change affinePointsEquiv 0 (TruncatedPolynomial S n)
      (((universalJet e g n y).baseChange (truncatedPolynomialMap n f)).map e) i =
    affinePointsEquiv 0 (TruncatedPolynomial S n) ((universalJet e g n (y.baseChange f)).map e) i
  rw [← Object.Points.map_baseChange, arcAffine_baseChange, universalJet_coords,
    universalJet_coords, universalJetCoords, universalJetCoords, truncatedTuple_map,
    ← Object.Points.map_baseChange]
  apply congrArg (fun a => truncatedTupleEquiv S m n a i)
  funext j
  exact (arcAffine_baseChange (y.map (arcInclusion e g n)) f j).symm

private theorem universalJet_range [IsReduced R] (y : (arcObject e g n).Points R) :
    Set.range (universalJet e g n y).hom = Set.range (y.map (arcCentreU e g n)).hom := by
  rw [← universalJet_centre]
  change Set.range (universalJet e g n y).hom = Set.range
    ((universalJet e g n y).hom ∘ Spec.map (CommRingCat.ofHom (truncatedAtZero R n).toRingHom))
  rw [Set.range_comp, (truncatedAtZero_surjective_spec R n).range_eq, Set.image_univ]

end UniversalJet

section ArcRecovery

variable {m : ℕ} {U : Object} (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
    [IsClosedImmersion e.hom] (g : MvPolynomial (Fin m) ℂ) (n : ℕ+)
variable {R : Type} [CommRing R] [Algebra ℂ R] [IsReduced R]

private theorem arcPoint_exists (x : U.Points (TruncatedPolynomial R n))
    (hx : MvPolynomial.aeval (affinePointsEquiv 0 (TruncatedPolynomial R n) (x.map e)) g =
      truncatedParameter R n ^ (n : ℕ)) :
    ∃ y : (arcObject e g n).Points R,
      affinePointsEquiv (jetWeights m n) R (y.map (arcInclusion e g n)) =
        (truncatedTupleEquiv R m n).symm (affinePointsEquiv 0 (TruncatedPolynomial R n) (x.map e)) := by
  let a := (truncatedTupleEquiv R m n).symm (affinePointsEquiv 0 (TruncatedPolynomial R n) (x.map e))
  let w := (affinePointsEquiv (jetWeights m n) R).symm a
  have hw : w.hom = Spec.map (CommRingCat.ofHom (MvPolynomial.aeval a).toRingHom) := rfl
  have hr : Set.range w.hom ⊆ Set.range (arcInclusion e g n).hom := by
    rw [arcInclusion_range]
    rintro _ ⟨z, rfl⟩
    rw [mem_arcLocus_iff, hw]
    change (∀ F ∈ embeddingIdeal e, ∀ k : Fin ((n : ℕ) + 1),
      MvPolynomial.aeval a ((jetPolynomial n F).coeff k) ∈ z.asIdeal) ∧
      (∀ k : Fin ((n : ℕ) + 1),
        MvPolynomial.aeval a ((jetPolynomial n g).coeff k - (if k.val = (n : ℕ) then 1 else 0))
          ∈ z.asIdeal)
    constructor
    · intro F hF k
      have hEq :=
        (mem_embeddedPoints_iff e (affinePointsEquiv 0 (TruncatedPolynomial R n) (x.map e))).mp
          ⟨x, rfl⟩ F hF
      rw [← truncatedTuple_aeval_coeff, show truncatedTupleEquiv R m n a = _ by
        exact (truncatedTupleEquiv R m n).apply_symm_apply _, hEq, truncatedCoeffs_zero]
      exact z.asIdeal.zero_mem
    · intro k
      rw [map_sub, ← truncatedTuple_aeval_coeff, show truncatedTupleEquiv R m n a = _ by
        exact (truncatedTupleEquiv R m n).apply_symm_apply _, hx, truncatedCoeffs_top]
      by_cases hk : k.val = (n : ℕ) <;> simp [hk]
  let arcIndependenceTargetReduced : IsReduced (arcObject e g n).scheme := (arcObject e g n).reduced
  obtain ⟨f, hf, _⟩ := reduced_immersion_lift (arcInclusion e g n).hom w.hom hr
  have hc : f ≫ (arcObject e g n).toC = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
    rw [← (arcInclusion e g n).overC, ← Category.assoc, hf]
    exact w.overC
  let y : (arcObject e g n).Points R := ⟨f, hc⟩
  have hy : y.map (arcInclusion e g n) = w := Object.Points.ext hf
  refine ⟨y, ?_⟩
  rw [hy]
  exact (affinePointsEquiv (jetWeights m n) R).apply_symm_apply a

private def arcPointOfJet (x : U.Points (TruncatedPolynomial R n))
    (hx : MvPolynomial.aeval (affinePointsEquiv 0 (TruncatedPolynomial R n) (x.map e)) g =
      truncatedParameter R n ^ (n : ℕ)) : (arcObject e g n).Points R :=
  (arcPoint_exists e g n x hx).choose

private theorem arcPointOfJet_coords (x : U.Points (TruncatedPolynomial R n))
    (hx : MvPolynomial.aeval (affinePointsEquiv 0 (TruncatedPolynomial R n) (x.map e)) g =
      truncatedParameter R n ^ (n : ℕ)) :
    affinePointsEquiv (jetWeights m n) R ((arcPointOfJet e g n x hx).map (arcInclusion e g n)) =
      (truncatedTupleEquiv R m n).symm (affinePointsEquiv 0 (TruncatedPolynomial R n) (x.map e)) :=
  (arcPoint_exists e g n x hx).choose_spec

private theorem arcPointOfJet_jetCoords (x : U.Points (TruncatedPolynomial R n))
    (hx : MvPolynomial.aeval (affinePointsEquiv 0 (TruncatedPolynomial R n) (x.map e)) g =
      truncatedParameter R n ^ (n : ℕ)) :
    truncatedTupleEquiv R m n
        (affinePointsEquiv (jetWeights m n) R ((arcPointOfJet e g n x hx).map (arcInclusion e g n))) =
      affinePointsEquiv 0 (TruncatedPolynomial R n) (x.map e) := by
  rw [arcPointOfJet_coords, Equiv.apply_symm_apply]

end ArcRecovery

private theorem universalJet_recover {m : ℕ} {U : Object}
    (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ))) [IsClosedImmersion e.hom]
    (g : MvPolynomial (Fin m) ℂ) (n : ℕ+) {R : Type} [CommRing R] [Algebra ℂ R] [IsReduced R]
    (x : U.Points (TruncatedPolynomial R n))
    (hx : MvPolynomial.aeval (affinePointsEquiv 0 (TruncatedPolynomial R n) (x.map e)) g =
      truncatedParameter R n ^ (n : ℕ)) :
    universalJet e g n (arcPointOfJet e g n x hx) = x := by
  apply (embeddedPointsEquiv e (TruncatedPolynomial R n)).injective
  apply Subtype.ext
  change affinePointsEquiv 0 (TruncatedPolynomial R n)
    ((universalJet e g n (arcPointOfJet e g n x hx)).map e) = _
  rw [universalJet_coords]
  exact arcPointOfJet_jetCoords e g n x hx

private def liftPointToOpen {X Y : Object} (u : Morphism Y X) [IsOpenImmersion u.hom]
    {R : Type} [CommRing R] [Algebra ℂ R] (x : X.Points R)
    (h : Set.range x.hom ⊆ Set.range u.hom) : Y.Points R where
  hom := IsOpenImmersion.lift u.hom x.hom h
  overC := by
    rw [← u.overC, ← Category.assoc, IsOpenImmersion.lift_fac, x.overC]

private theorem liftPointToOpen_map {X Y : Object} (u : Morphism Y X) [IsOpenImmersion u.hom]
    {R : Type} [CommRing R] [Algebra ℂ R] (x : X.Points R)
    (h : Set.range x.hom ⊆ Set.range u.hom) : (liftPointToOpen u x h).map u = x :=
  Object.Points.ext (IsOpenImmersion.lift_fac u.hom x.hom h)

section ChartTransition

variable {m m' : ℕ} {U U' X : Object}
variable (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
  (e' : Morphism U' (rationalAffineObject (0 : Fin m' → ℚ)))
variable [IsClosedImmersion e.hom] [IsClosedImmersion e'.hom]
variable (g : MvPolynomial (Fin m) ℂ) (g' : MvPolynomial (Fin m') ℂ) (n : ℕ+)
variable (u : Morphism U X) (u' : Morphism U' X) [IsOpenImmersion u'.hom]
variable (f : Γ(X.scheme, ⊤))
variable (hg : arcPullback e g = u.hom.appTop f) (hg' : arcPullback e' g' = u'.hom.appTop f)
variable {R : Type} [CommRing R] [Algebra ℂ R] [IsReduced R]

private def jetInOtherChart (y : (arcObject e g n).Points R)
    (hy : Set.range ((y.map (arcCentreU e g n)).map u).hom ⊆ Set.range u'.hom) :
    U'.Points (TruncatedPolynomial R n) :=
  liftPointToOpen u' ((universalJet e g n y).map u) (by
    change Set.range (u.hom ∘ (universalJet e g n y).hom) ⊆ Set.range u'.hom
    rw [Set.range_comp, universalJet_range, ← Set.range_comp]
    exact hy)

private theorem jetInOtherChart_map (y : (arcObject e g n).Points R)
    (hy : Set.range ((y.map (arcCentreU e g n)).map u).hom ⊆ Set.range u'.hom) :
    (jetInOtherChart e g n u u' y hy).map u' = (universalJet e g n y).map u :=
  liftPointToOpen_map _ _ _

omit [IsClosedImmersion e'.hom] in
include hg hg' in
private theorem jetInOtherChart_polynomial (y : (arcObject e g n).Points R)
    (hy : Set.range ((y.map (arcCentreU e g n)).map u).hom ⊆ Set.range u'.hom) :
    MvPolynomial.aeval
      (affinePointsEquiv 0 (TruncatedPolynomial R n) ((jetInOtherChart e g n u u' y hy).map e')) g' =
        truncatedParameter R n ^ (n : ℕ) := by
  rw [arcPoint_eval_eq e' g' u' f hg', jetInOtherChart_map, ← arcPoint_eval_eq e g u f hg]
  exact universalJet_polynomial e g n y

private def arcPointInOtherChart (y : (arcObject e g n).Points R)
    (hy : Set.range ((y.map (arcCentreU e g n)).map u).hom ⊆ Set.range u'.hom) :
    (arcObject e' g' n).Points R :=
  arcPointOfJet e' g' n (jetInOtherChart e g n u u' y hy)
    (jetInOtherChart_polynomial e e' g g' n u u' f hg hg' y hy)

private theorem arcPointInOtherChart_map (y : (arcObject e g n).Points R)
    (hy : Set.range ((y.map (arcCentreU e g n)).map u).hom ⊆ Set.range u'.hom) :
    (universalJet e' g' n (arcPointInOtherChart e e' g g' n u u' f hg hg' y hy)).map u' =
      (universalJet e g n y).map u := by
  rw [arcPointInOtherChart, universalJet_recover, jetInOtherChart_map]

attribute [local instance] chartAlgebra

private def affineUniversalPoint (A : Object) [IsAffine A.scheme] : A.Points Γ(A.scheme, ⊤) where
  hom := A.scheme.isoSpec.inv
  overC := by
    change A.scheme.isoSpec.inv ≫ A.toC = Spec.map (chartToC A ⊤)
    rw [chartToC_spec A (isAffineOpen_top A.scheme), IsAffineOpen.fromSpec_top]

private def affinePointAlgebraMap (A : Object) [IsAffine A.scheme]
    (x : A.Points R) : Γ(A.scheme, ⊤) →ₐ[ℂ] R :=
  specOverAlgHom (x.hom ≫ A.scheme.isoSpec.hom) (by
    change (x.hom ≫ A.scheme.isoSpec.hom) ≫ Spec.map (chartToC A ⊤) = _
    rw [chartToC_spec A (isAffineOpen_top A.scheme), IsAffineOpen.fromSpec_top, Category.assoc,
      Iso.hom_inv_id_assoc, x.overC])

omit [IsReduced R] in
private theorem affineUniversalPoint_baseChange (A : Object) [IsAffine A.scheme] (x : A.Points R) :
    (affineUniversalPoint A).baseChange (affinePointAlgebraMap A x) = x := by
  apply Object.Points.ext
  change Spec.map (CommRingCat.ofHom (affinePointAlgebraMap A x).toRingHom) ≫ A.scheme.isoSpec.inv = x.hom
  rw [affinePointAlgebraMap, specOverAlgHom_map, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private def homOfAffineUniversalPoint (A : Object) [IsAffine A.scheme] {B : Object}
    (y : B.Points Γ(A.scheme, ⊤)) : A.scheme ⟶ B.scheme :=
  A.scheme.isoSpec.hom ≫ y.hom

private theorem homOfAffineUniversalPoint_overC (A : Object) [IsAffine A.scheme] {B : Object}
    (y : B.Points Γ(A.scheme, ⊤)) : homOfAffineUniversalPoint A y ≫ B.toC = A.toC := by
  rw [homOfAffineUniversalPoint, Category.assoc, y.overC]
  change A.scheme.isoSpec.hom ≫ Spec.map (chartToC A ⊤) = _
  rw [chartToC_spec A (isAffineOpen_top A.scheme), IsAffineOpen.fromSpec_top, Iso.hom_inv_id_assoc]

omit [IsReduced R] in
private theorem homOfAffineUniversalPoint_comp (A : Object) [IsAffine A.scheme] {B : Object}
    (x : A.Points R) (y : B.Points Γ(A.scheme, ⊤)) :
    x.hom ≫ homOfAffineUniversalPoint A y = (y.baseChange (affinePointAlgebraMap A x)).hom := by
  change x.hom ≫ (A.scheme.isoSpec.hom ≫ y.hom) =
    Spec.map (CommRingCat.ofHom (affinePointAlgebraMap A x).toRingHom) ≫ y.hom
  rw [affinePointAlgebraMap, specOverAlgHom_map, Category.assoc]

omit [IsOpenImmersion u'.hom] in
private theorem affineUniversalPoint_centre_range (A : Object) [IsAffine A.scheme]
    (a : Morphism A (arcObject e g n))
    (h : Set.range ((a.hom ≫ (arcCentreU e g n).hom) ≫ u.hom) ⊆ Set.range u'.hom) :
    Set.range (((affineUniversalPoint A).map a).map (arcCentreU e g n) |>.map u).hom ⊆
      Set.range u'.hom := by
  rintro _ ⟨x, rfl⟩
  exact h (Set.mem_range_self (A.scheme.isoSpec.inv x))

private def affineArcTransition (A : Object) [IsAffine A.scheme]
    (a : Morphism A (arcObject e g n))
    (h : Set.range ((a.hom ≫ (arcCentreU e g n).hom) ≫ u.hom) ⊆ Set.range u'.hom) :
    A.scheme ⟶ (arcObject e' g' n).scheme := by
  let nearbyArcsIndependenceReduced := A.reduced
  exact homOfAffineUniversalPoint A (arcPointInOtherChart e e' g g' n u u' f hg hg' ((affineUniversalPoint A).map a)
    (affineUniversalPoint_centre_range e g n u u' A a h))

private theorem affineArcTransition_overC (A : Object) [IsAffine A.scheme]
    (a : Morphism A (arcObject e g n))
    (h : Set.range ((a.hom ≫ (arcCentreU e g n).hom) ≫ u.hom) ⊆ Set.range u'.hom) :
    affineArcTransition e e' g g' n u u' f hg hg' A a h ≫ (arcObject e' g' n).toC = A.toC :=
  homOfAffineUniversalPoint_overC A _

private def affineArcTransition_point (A : Object) [IsAffine A.scheme]
    (a : Morphism A (arcObject e g n))
    (h : Set.range ((a.hom ≫ (arcCentreU e g n).hom) ≫ u.hom) ⊆ Set.range u'.hom)
    (x : A.Points ℂ) : (arcObject e' g' n).Points ℂ where
  hom := x.hom ≫ affineArcTransition e e' g g' n u u' f hg hg' A a h
  overC := by rw [Category.assoc, affineArcTransition_overC, x.overC]

private theorem affineArcTransition_complex (A : Object) [IsAffine A.scheme]
    (a : Morphism A (arcObject e g n))
    (h : Set.range ((a.hom ≫ (arcCentreU e g n).hom) ≫ u.hom) ⊆ Set.range u'.hom)
    (x : A.Points ℂ) :
    (arcObject_points e' g' n (affineArcTransition_point e e' g g' n u u' f hg hg' A a h x)).val.map u' =
      (arcObject_points e g n (x.map a)).val.map u := by
  let nearbyArcsIndependenceReduced := A.reduced
  let y := (affineUniversalPoint A).map a
  let z := arcPointInOtherChart e e' g g' n u u' f hg hg' y (affineUniversalPoint_centre_range e g n u u' A a h)
  let v := affinePointAlgebraMap A x
  have he : affineArcTransition_point e e' g g' n u u' f hg hg' A a h x = z.baseChange v :=
    Object.Points.ext (homOfAffineUniversalPoint_comp A x _)
  have hx : y.baseChange v = x.map a := by
    dsimp only [y, v]
    rw [Object.Points.map_baseChange, affineUniversalPoint_baseChange]
  rw [he, ← universalJet_complex e' g' n, ← hx, ← universalJet_complex e g n,
    ← universalJet_baseChange, ← universalJet_baseChange,
    ← Object.Points.map_baseChange, ← Object.Points.map_baseChange,
    arcPointInOtherChart_map]

end ChartTransition

private structure ArcChartData (X : Object) (f : Γ(X.scheme, ⊤)) where
  chart : Object
  incl : Morphism chart X
  [openImmersion : IsOpenImmersion incl.hom]
  dim : ℕ
  emb : Morphism chart (rationalAffineObject (0 : Fin dim → ℚ))
  [closedImmersion : IsClosedImmersion emb.hom]
  poly : MvPolynomial (Fin dim) ℂ
  represents : arcPullback emb poly = incl.hom.appTop f

attribute [local instance] ArcChartData.openImmersion ArcChartData.closedImmersion

private def ArcChartData.ofPresentation {X : Object} {f : Γ(X.scheme, ⊤)}
    (P : TubePresentation X) (hP : ∀ i j, P.b i j = 0) (g : ArcPolynomialRepresentatives P f)
    (i : P.ι) : ArcChartData X f :=
  { chart := P.U i
    incl := P.incl i
    openImmersion := P.incl_openImmersion i
    dim := P.m i
    emb := arcChartEmbedding P hP i
    closedImmersion := arcChartEmbedding_isClosed P hP i
    poly := g.polynomial i
    represents := (arcChartEmbedding_pullback P hP i _).trans (g.represents i) }

private abbrev ArcChartData.arcs {X : Object} {f : Γ(X.scheme, ⊤)} (C : ArcChartData X f)
    (n : ℕ+) : Object :=
  arcObject C.emb C.poly n

private abbrev ArcChartData.centre {X : Object} {f : Γ(X.scheme, ⊤)} (C : ArcChartData X f)
    (n : ℕ+) : Morphism (C.arcs n) X :=
  C.incl.comp (arcCentreU C.emb C.poly n)

private abbrev ArcChartData.relative {X : Object} {f : Γ(X.scheme, ⊤)} (C : ArcChartData X f)
    (hX : TrivialAction X) (n : ℕ+) : Rel (nearbyZero hX f) :=
  ⟨C.arcs n, arcCentre C.emb C.poly n hX f C.incl C.represents⟩

private theorem ArcChartData.relative_centre {X : Object} {f : Γ(X.scheme, ⊤)}
    (C : ArcChartData X f) (hX : TrivialAction X) (n : ℕ+) :
    (C.relative hX n).map.hom ≫ (nearbyZeroInclusion hX f).hom = (C.centre n).hom :=
  arcCentre_comp C.emb C.poly n hX f C.incl C.represents

private theorem ArcChartData.affine {X : Object} {f : Γ(X.scheme, ⊤)}
    (C : ArcChartData X f) : IsAffine C.chart.scheme := by
  let arcIndependenceAffine : IsAffine (rationalAffineObject (0 : Fin C.dim → ℚ)).scheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (Fin C.dim) ℂ))))
  exact (IsClosedImmersion.isAffine_surjective_of_isAffine C.emb.hom).1

private theorem ArcChartData.arcs_affine {X : Object} {f : Γ(X.scheme, ⊤)}
    (C : ArcChartData X f) (n : ℕ+) : IsAffine (C.arcs n).scheme := by
  let arcIndependenceAffine : IsAffine (rationalAffineObject (jetWeights C.dim n)).scheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (Fin (C.dim * ((n : ℕ) + 1))) ℂ))))
  exact (IsClosedImmersion.isAffine_surjective_of_isAffine (arcInclusion C.emb C.poly n).hom).1

private def ArcChartData.overlapOpen {X : Object} {f : Γ(X.scheme, ⊤)}
    (C E : ArcChartData X f) (n : ℕ+) : (C.arcs n).scheme.Opens :=
  (C.centre n).hom ⁻¹ᵁ E.incl.hom.opensRange

private theorem ArcChartData.overlapOpen_affine {X : Object} {f : Γ(X.scheme, ⊤)}
    (C E : ArcChartData X f) (n : ℕ+) : IsAffineOpen (C.overlapOpen E n) := by
  let arcIndependenceSeparated := X.schemeSeparated
  let arcIndependenceChartAffine := C.affine
  let arcIndependenceOtherChartAffine := E.affine
  let arcIndependenceArcsAffine := C.arcs_affine n
  have h := ((isAffineOpen_opensRange C.incl.hom).inf
    (isAffineOpen_opensRange E.incl.hom)).preimage_of_isOpenImmersion C.incl.hom inf_le_left
  have hc : C.incl.hom ⁻¹ᵁ C.incl.hom.opensRange = ⊤ := by
    ext x
    exact iff_true_intro ⟨x, rfl⟩
  rw [Scheme.Hom.preimage_inf, hc, top_inf_eq] at h
  exact h.preimage (arcCentreU C.emb C.poly n).hom

private theorem ArcChartData.overlapOpen_invariant {X : Object} {f : Γ(X.scheme, ⊤)}
    (C E : ArcChartData X f) (n : ℕ+) : (C.arcs n).Invariant (C.overlapOpen E n : Set _) :=
  arcCentre_preimage_invariant (C.centre n) E.incl.range_invariant

private def ArcChartData.overlap {X : Object} {f : Γ(X.scheme, ⊤)}
    (C E : ArcChartData X f) (n : ℕ+) : Object :=
  invariantImmersedObject (C.arcs n) (C.overlapOpen E n).ι (by
    rw [Scheme.Opens.range_ι]
    exact C.overlapOpen_invariant E n)

private def ArcChartData.overlapIncl {X : Object} {f : Γ(X.scheme, ⊤)}
    (C E : ArcChartData X f) (n : ℕ+) : Morphism (C.overlap E n) (C.arcs n) :=
  invariantImmersedInclusion (C.arcs n) (C.overlapOpen E n).ι (by
    rw [Scheme.Opens.range_ι]
    exact C.overlapOpen_invariant E n)

private theorem ArcChartData.overlapIncl_range {X : Object} {f : Γ(X.scheme, ⊤)}
    (C E : ArcChartData X f) (n : ℕ+) :
    Set.range (C.overlapIncl E n).hom = (C.centre n).hom ⁻¹' Set.range E.incl.hom :=
  Scheme.Opens.range_ι _

private instance arcIndependenceOverlapOpenImmersion {X : Object} {f : Γ(X.scheme, ⊤)}
    (C E : ArcChartData X f) (n : ℕ+) : IsOpenImmersion (C.overlapIncl E n).hom :=
  inferInstanceAs (IsOpenImmersion (C.overlapOpen E n).ι)

private theorem ArcChartData.overlap_affine {X : Object} {f : Γ(X.scheme, ⊤)}
    (C E : ArcChartData X f) (n : ℕ+) : IsAffine (C.overlap E n).scheme :=
  C.overlapOpen_affine E n


private def ArcChartData.jet {X : Object} {f : Γ(X.scheme, ⊤)} (C : ArcChartData X f)
    (n : ℕ+) (x : (C.arcs n).Points ℂ) : X.Points (arcJetRing n) :=
  (arcObject_points_f C.emb C.poly n C.incl f C.represents x).val.map C.incl

private theorem ArcChartData.jet_injective {X : Object} {f : Γ(X.scheme, ⊤)}
    (C : ArcChartData X f) (n : ℕ+) : Function.Injective (C.jet n) := by
  intro x y h
  apply (arcObject_points_f C.emb C.poly n C.incl f C.represents).injective
  apply Subtype.ext
  apply Object.Points.ext
  exact (cancel_mono C.incl.hom).mp (congrArg Object.Points.hom h)

private theorem ArcChartData.jet_centre {X : Object} {f : Γ(X.scheme, ⊤)}
    (C : ArcChartData X f) (n : ℕ+) (x : (C.arcs n).Points ℂ) :
    (C.jet n x).baseChange (arcJetAtZero n) = x.map (C.centre n) := by
  unfold ArcChartData.jet ArcChartData.centre
  rw [Object.Points.map_baseChange, ← Object.Points.map_comp]
  congr 1
  exact (arcObject_points_centre C.emb C.poly n x).symm

private theorem ArcChartData.jet_action {X : Object} {f : Γ(X.scheme, ⊤)}
    (C : ArcChartData X f) (n : ℕ+) (η : CompatibleRoots ℂ) (x : (C.arcs n).Points ℂ) :
    C.jet n (pointAction η x) = (C.jet n x).baseChange (arcJetScale n (η.val n : ℂ)) := by
  unfold ArcChartData.jet
  rw [Object.Points.map_baseChange]
  exact congrArg (fun y : C.chart.Points (arcJetRing n) => y.map C.incl)
    (arcObject_points_action C.emb C.poly n η x)

private structure ArcTransition {X : Object} {f : Γ(X.scheme, ⊤)}
    (C E : ArcChartData X f) (n : ℕ+) where
  hom : (C.overlap E n).scheme ⟶ (E.arcs n).scheme
  overC : hom ≫ (E.arcs n).toC = (C.overlap E n).toC
  jet_eq : ∀ x : (C.overlap E n).Points ℂ,
    E.jet n ⟨x.hom ≫ hom, by rw [Category.assoc, overC, x.overC]⟩ =
      C.jet n (x.map (C.overlapIncl E n))

private def ArcTransition.onPoint {X : Object} {f : Γ(X.scheme, ⊤)}
    {C E : ArcChartData X f} {n : ℕ+} (F : ArcTransition C E n)
    (x : (C.overlap E n).Points ℂ) : (E.arcs n).Points ℂ :=
  ⟨x.hom ≫ F.hom, by rw [Category.assoc, F.overC, x.overC]⟩

private def ArcTransition.toMorphism {X : Object} {f : Γ(X.scheme, ⊤)}
    {C E : ArcChartData X f} {n : ℕ+} (F : ArcTransition C E n) :
    Morphism (C.overlap E n) (E.arcs n) :=
  ⟨F.hom, F.overC, fun η => by
    apply arcIndependence_hom_ext
    · rw [Category.assoc, F.overC, (C.overlap E n).overC]
    · rw [Category.assoc, (E.arcs n).overC, F.overC]
    · intro x
      have h : F.onPoint (pointAction η x) = pointAction η (F.onPoint x) := by
        apply E.jet_injective n
        rw [E.jet_action, show E.jet n (F.onPoint x) = _ from F.jet_eq x,
          show E.jet n (F.onPoint (pointAction η x)) = _ from F.jet_eq (pointAction η x),
          pointAction_map, C.jet_action]
      simpa only [ArcTransition.onPoint, pointAction, Category.assoc] using
        congrArg Object.Points.hom h⟩

private theorem ArcTransition.centre_eq {X : Object} {f : Γ(X.scheme, ⊤)}
    {C E : ArcChartData X f} {n : ℕ+} (F : ArcTransition C E n) :
    F.hom ≫ (E.centre n).hom = (C.overlapIncl E n).hom ≫ (C.centre n).hom := by
  apply arcIndependence_hom_ext
  · rw [Category.assoc, (E.centre n).overC, F.overC]
  · rw [Category.assoc, (C.centre n).overC, (C.overlapIncl E n).overC]
  · intro x
    have h := congrArg (fun p : X.Points (arcJetRing n) => p.baseChange (arcJetAtZero n))
      (F.jet_eq x)
    rw [E.jet_centre, C.jet_centre] at h
    simpa only [Object.Points.map, Category.assoc] using congrArg Object.Points.hom h

private def ArcTransition.toOverlap {X : Object} {f : Γ(X.scheme, ⊤)}
    {C E : ArcChartData X f} {n : ℕ+} (F : ArcTransition C E n) :
    Morphism (C.overlap E n) (E.overlap C n) :=
  (E.overlapIncl C n).factorThrough F.toMorphism (by
    rw [E.overlapIncl_range C n]
    rintro _ ⟨x, rfl⟩
    change (F.hom ≫ (E.centre n).hom) x ∈ Set.range C.incl.hom
    rw [F.centre_eq]
    exact Set.mem_range_self _)

private theorem ArcTransition.toOverlap_fac {X : Object} {f : Γ(X.scheme, ⊤)}
    {C E : ArcChartData X f} {n : ℕ+} (F : ArcTransition C E n) :
    F.toOverlap.hom ≫ (E.overlapIncl C n).hom = F.hom :=
  Morphism.factorThrough_fac _ _ _

private theorem ArcTransition.toOverlap_jet {X : Object} {f : Γ(X.scheme, ⊤)}
    {C E : ArcChartData X f} {n : ℕ+} (F : ArcTransition C E n)
    (x : (C.overlap E n).Points ℂ) :
    E.jet n ((x.map F.toOverlap).map (E.overlapIncl C n)) =
      C.jet n (x.map (C.overlapIncl E n)) := by
  have h : (x.map F.toOverlap).map (E.overlapIncl C n) = F.onPoint x := by
    apply Object.Points.ext
    change (x.hom ≫ F.toOverlap.hom) ≫ (E.overlapIncl C n).hom = x.hom ≫ F.hom
    rw [Category.assoc, F.toOverlap_fac]
  rw [h]
  exact F.jet_eq x

private theorem ArcTransition.inverse {X : Object} {f : Γ(X.scheme, ⊤)}
    {C E : ArcChartData X f} {n : ℕ+} (F : ArcTransition C E n) (G : ArcTransition E C n) :
    F.toOverlap.hom ≫ G.toOverlap.hom = 𝟙 (C.overlap E n).scheme := by
  apply arcIndependence_hom_ext
  · rw [Category.assoc, G.toOverlap.overC, F.toOverlap.overC]
  · rw [Category.id_comp]
  · intro x
    have h : (x.map F.toOverlap).map G.toOverlap = x := by
      apply Object.Points.ext
      apply (cancel_mono (C.overlapIncl E n).hom).mp
      change (((x.map F.toOverlap).map G.toOverlap).map (C.overlapIncl E n)).hom =
        (x.map (C.overlapIncl E n)).hom
      apply congrArg Object.Points.hom
      apply C.jet_injective n
      rw [G.toOverlap_jet, F.toOverlap_jet]
    simpa only [Object.Points.map, Category.assoc, Category.comp_id] using
      congrArg Object.Points.hom h

private def ArcTransition.iso {X : Object} {f : Γ(X.scheme, ⊤)}
    {C E : ArcChartData X f} {n : ℕ+} (F : ArcTransition C E n) (G : ArcTransition E C n) :
    Iso (C.overlap E n) (E.overlap C n) :=
  ⟨⟨F.toOverlap.hom, G.toOverlap.hom, F.inverse G, G.inverse F⟩,
    F.toOverlap.overC, F.toOverlap.equivariant⟩

private def ArcChartData.transition {X : Object} {f : Γ(X.scheme, ⊤)}
    (C E : ArcChartData X f) (n : ℕ+) : ArcTransition C E n := by
  let A := C.overlap E n
  let a := C.overlapIncl E n
  let arcIndependenceAffine : IsAffine A.scheme := C.overlap_affine E n
  have h : Set.range ((a.hom ≫ (arcCentreU C.emb C.poly n).hom) ≫ C.incl.hom) ⊆
      Set.range E.incl.hom := by
    rw [Category.assoc]
    rintro _ ⟨x, rfl⟩
    change a.hom x ∈ (C.centre n).hom ⁻¹' Set.range E.incl.hom
    rw [← C.overlapIncl_range E n]
    exact Set.mem_range_self x
  exact {
    hom := affineArcTransition C.emb E.emb C.poly E.poly n C.incl E.incl f C.represents E.represents A a h
    overC := affineArcTransition_overC C.emb E.emb C.poly E.poly n C.incl E.incl f
      C.represents E.represents A a h
    jet_eq := affineArcTransition_complex C.emb E.emb C.poly E.poly n C.incl E.incl f
      C.represents E.represents A a h }

private theorem centreClass_overlap {X : Object} {f : Γ(X.scheme, ⊤)}
    (hX : TrivialAction X) {C E : ArcChartData X f} {n : ℕ+}
    (F : ArcTransition C E n) (G : ArcTransition E C n)
    (D : Set X.scheme) (hD : IsConstructible D)
    (hC : D ⊆ Set.range C.incl.hom) (hE : D ⊆ Set.range E.incl.hom) :
    centreClass (C.relative hX n) (C.centre n) D hD (hX.invariant D) =
      centreClass (E.relative hX n) (E.centre n) D hD (hX.invariant D) := by
  let c := C.overlapIncl E n
  let e := E.overlapIncl C n
  let Y : Rel (nearbyZero hX f) := ⟨C.overlap E n, (C.relative hX n).map.comp c⟩
  let Z : Rel (nearbyZero hX f) := ⟨E.overlap C n, (E.relative hX n).map.comp e⟩
  let s := (F.iso G).toMorphism
  have hs : s.hom = F.toOverlap.hom := rfl
  let arcIndependenceIsoImmersion : IsImmersion s.hom :=
    inferInstanceAs (IsImmersion (F.iso G).iso.hom)
  have hp : ((E.centre n).comp e).comp s = (C.centre n).comp c := by
    apply arcIndependence_mor_ext
    change s.hom ≫ e.hom ≫ (E.centre n).hom = c.hom ≫ (C.centre n).hom
    rw [hs, ← Category.assoc, F.toOverlap_fac, F.centre_eq]
  have hrel : Z.map.comp s = Y.map := by
    apply arcIndependence_mor_ext
    apply (cancel_mono (nearbyZeroInclusion hX f).hom).mp
    change (s.hom ≫ e.hom ≫ (E.relative hX n).map.hom) ≫ (nearbyZeroInclusion hX f).hom =
      (c.hom ≫ (C.relative hX n).map.hom) ≫ (nearbyZeroInclusion hX f).hom
    simp only [Category.assoc, C.relative_centre, E.relative_centre]
    exact congrArg Morphism.hom hp
  have hZ := centreClass_immersion Z ((E.centre n).comp e) s D hD (hX.invariant D)
    (fun x _ => Scheme.Hom.surjective (F.iso G).iso.hom x)
  have hYZ : centreClass Z ((E.centre n).comp e) D hD (hX.invariant D) =
      centreClass Y ((C.centre n).comp c) D hD (hX.invariant D) := by
    refine hZ.trans ?_
    change centreClass ⟨C.overlap E n, Z.map.comp s⟩ _ D hD (hX.invariant D) =
      centreClass ⟨C.overlap E n, Y.map⟩ _ D hD (hX.invariant D)
    rw [hrel, hp]
  refine (centreClass_immersion (C.relative hX n) (C.centre n) c D hD (hX.invariant D)
    (by simpa only [c, C.overlapIncl_range E n] using
      Set.preimage_mono (f := (C.centre n).hom) hE)).trans ?_
  have hlast := centreClass_immersion (E.relative hX n) (E.centre n) e D hD
    (hX.invariant D) (by
      change (E.centre n).hom ⁻¹' D ⊆ Set.range (E.overlapIncl C n).hom
      rw [E.overlapIncl_range C n]
      exact Set.preimage_mono hC)
  exact hYZ.symm.trans hlast.symm

private def presentationCentres {X : Object} (P : TubePresentation X) (i : P.ι) :
    Set X.scheme :=
  (P.incl i).hom '' P.C i

private theorem presentationCentres_constructible {X : Object} (P : TubePresentation X)
    (i : P.ι) : IsConstructible (presentationCentres P i) := by
  let arcIndependencePresentationOpen : IsOpenImmersion (P.incl i).hom := P.incl_openImmersion i
  exact tubeVolume_constructible_image (P.incl i) _ (P.C_constructible i) (P.C_invariant i)

private theorem arcClass_eq_centreClass {X : Object} (hX : TrivialAction X)
    {f : Γ(X.scheme, ⊤)} (P : TubePresentation X) (hP : ∀ i j, P.b i j = 0)
    (g : ArcPolynomialRepresentatives P f) (n : ℕ+) :
    arcClass hX P hP f g n =
      ∑ i, let C := ArcChartData.ofPresentation P hP g i
        centreClass (C.relative hX n) (C.centre n) (presentationCentres P i)
          (presentationCentres_constructible P i) (hX.invariant _) := by
  unfold arcClass
  apply Finset.sum_congr rfl
  intro i _
  let C := ArcChartData.ofPresentation P hP g i
  change K0.constructibleCls (C.relative hX n)
    ((arcCentreU C.emb C.poly n).hom ⁻¹' P.C i) _ _ = _
  unfold centreClass
  let arcIndependencePresentationOpen : IsOpenImmersion (P.incl i).hom := P.incl_openImmersion i
  have h : ((arcCentreU C.emb C.poly n).hom ⁻¹' P.C i) =
      (C.centre n).hom ⁻¹' presentationCentres P i := by
    ext x
    change (arcCentreU C.emb C.poly n).hom x ∈ P.C i ↔
      ((arcCentreU C.emb C.poly n).hom ≫ (P.incl i).hom) x ∈ (P.incl i).hom '' P.C i
    rw [Scheme.Hom.comp_apply]
    exact ⟨fun hx => ⟨_, hx, rfl⟩,
      fun ⟨y, hy, hxy⟩ => ((P.incl i).hom.isOpenEmbedding.injective hxy) ▸ hy⟩
  exact arcIndependence_constructibleCls_congr _ h

/-- The truncated arc class is independent of the charts and polynomial representatives. -/
theorem arcClass_independent {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) :
    ArcClassIndependent X hX f := by
  intro P hP g Q hQ g' n
  let C (i : P.ι) := ArcChartData.ofPresentation P hP g i
  let E (j : Q.ι) := ArcChartData.ofPresentation Q hQ g' j
  let A := presentationCentres P
  let B := presentationCentres Q
  let hA := presentationCentres_constructible P
  let hB := presentationCentres_constructible Q
  let D (i : P.ι) (j : Q.ι) := A i ∩ B j
  let hD (i : P.ι) (j : Q.ι) := (hA i).inter (hB j)
  let c (i : P.ι) (j : Q.ι) :=
    centreClass ((C i).relative hX n) ((C i).centre n) (D i j) (hD i j) (hX.invariant _)
  let e (i : P.ι) (j : Q.ι) :=
    centreClass ((E j).relative hX n) ((E j).centre n) (D i j) (hD i j) (hX.invariant _)
  calc
    arcClass hX P hP f g n =
        ∑ i, centreClass ((C i).relative hX n) ((C i).centre n) (A i) (hA i) (hX.invariant _) :=
      arcClass_eq_centreClass hX P hP g n
    _ = ∑ i, ∑ j, c i j := by
      apply Finset.sum_congr rfl
      intro i _
      exact centreClass_refine ((C i).relative hX n) ((C i).centre n)
        (A i) (hA i) (hX.invariant _) B hB (fun _ => hX.invariant _) Q.partition
    _ = ∑ i, ∑ j, e i j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact centreClass_overlap hX ((C i).transition (E j) n) ((E j).transition (C i) n)
        (D i j) (hD i j)
        (fun _ hx => Set.image_subset_range _ _ hx.1)
        (fun _ hx => Set.image_subset_range _ _ hx.2)
    _ = ∑ j, ∑ i, e i j := Finset.sum_comm
    _ = ∑ j, centreClass ((E j).relative hX n) ((E j).centre n) (B j) (hB j) (hX.invariant _) := by
      apply Finset.sum_congr rfl
      intro j _
      refine (Finset.sum_congr rfl fun i _ => ?_).trans
        (centreClass_refine ((E j).relative hX n) ((E j).centre n)
          (B j) (hB j) (hX.invariant _) A hA (fun _ => hX.invariant _) P.partition).symm
      exact centreClass_congr ((E j).relative hX n) ((E j).centre n) (Set.inter_comm _ _)
    _ = arcClass hX Q hQ f g' n := (arcClass_eq_centreClass hX Q hQ g' n).symm

end MotivicDuality.Section2
