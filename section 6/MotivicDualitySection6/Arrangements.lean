import MotivicDualitySection6.AmbientBoundary

/-!
# Proposition 6.4: arrangements of smooth subvarieties

Let `X` be smooth of pure dimension `d` and let `S` be a finite union of closed subsets `A i` such that every nonempty intersection `S_I = ⋂_{i ∈ I} A i`, `I ≠ ∅`, with its reduced
structure, is smooth of pure dimension `d - r_I`, `r_I > 0`. No transversality is assumed. Then

`∂ [id_{X ∖ S}] = ∑ (-1) ^ (|I| - 1) [ℙ ^ (r_I - 1)] [S_I → S]`,

where the sum is over the nonempty `I` with `S_I ≠ ∅`, (6.7). The proof is inclusion–exclusion and the formula (6.3) for the model `id : X → X`. No hypothesis from the literature is
used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section6

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

variable {X U S : Object}

/-! ### Inclusion–exclusion -/

/-- Inclusion–exclusion for a function on closed sets that satisfies `μ (A ∪ B) + μ (A ∩ B) = μ A + μ B`. -/
theorem inclusion_exclusion {α G ι : Type*} [TopologicalSpace α] [AddCommGroup G] (μ : Set α → G)
    (hμ : ∀ A B : Set α, IsClosed A → IsClosed B → μ (A ∪ B) + μ (A ∩ B) = μ A + μ B) (h0 : μ ∅ = 0) (B : ι → Set α) (hB : ∀ i, IsClosed (B i))
    (s : Finset ι) : ∀ K : Set α, IsClosed K → ∑ I ∈ s.powerset, (-1 : ℤ) ^ I.card • μ (K ∩ ⋂ i ∈ I, B i) = μ K - μ (K ∩ ⋃ i ∈ s, B i) := by
  induction s using Finset.induction_on with
  | empty => intro K _; simp [h0]
  | insert a s ha ih =>
    intro K hK
    have hs : IsClosed (⋃ i ∈ s, B i) := isClosed_biUnion_finset fun i _ => hB i
    have h1 : ∑ I ∈ s.powerset, (-1 : ℤ) ^ (insert a I).card • μ (K ∩ ⋂ i ∈ insert a I, B i) =
        -∑ I ∈ s.powerset, (-1 : ℤ) ^ I.card • μ ((K ∩ B a) ∩ ⋂ i ∈ I, B i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun I hI => ?_
      have haI : a ∉ I := fun h => ha (Finset.mem_powerset.mp hI h)
      rw [Finset.card_insert_of_notMem haI, pow_succ, Finset.set_biInter_insert, Set.inter_assoc, mul_neg, mul_one, neg_smul]
    have h2 := hμ (K ∩ B a) (K ∩ ⋃ i ∈ s, B i) (hK.inter (hB a)) (hK.inter hs)
    rw [← Set.inter_union_distrib_left] at h2
    have h3 : K ∩ B a ∩ (K ∩ ⋃ i ∈ s, B i) = K ∩ B a ∩ ⋃ i ∈ s, B i := by
      ext x; simp only [Set.mem_inter_iff]; tauto
    rw [h3] at h2
    rw [Finset.sum_powerset_insert ha, h1, ih K hK, ih (K ∩ B a) (hK.inter (hB a)), Finset.set_biUnion_insert, eq_sub_of_add_eq h2]
    abel

/-- The class of a union of closed subsets of a variety with trivial action. -/
theorem subsetCls_biUnion {ι : Type*} (hX : TrivialAction X) (A : ι → Set X.scheme) (hA : ∀ i, IsClosed (A i)) (s : Finset ι) :
    K0.subsetCls (idRel X) (⋃ i ∈ s, A i) =
      ∑ I ∈ s.powerset with I.Nonempty, (-1 : ℤ) ^ (I.card - 1) • K0.subsetCls (idRel X) (⋂ i ∈ I, A i) := by
  have hμ : ∀ A B : Set X.scheme, IsClosed A → IsClosed B →
      K0.subsetCls (idRel X) (A ∪ B) + K0.subsetCls (idRel X) (A ∩ B) = K0.subsetCls (idRel X) A + K0.subsetCls (idRel X) B := by
    intro A B hA hB
    have h1 := K0.subsetCls_split (idRel X) (A ∪ B) B (hA.union hB).isLocallyClosed (hX.invariant _) hB (hX.invariant _)
    have h2 := K0.subsetCls_split (idRel X) A B hA.isLocallyClosed (hX.invariant _) hB (hX.invariant _)
    rw [Set.union_inter_cancel_right, Set.union_sdiff_right] at h1
    rw [h1, h2]
    abel
  have h := inclusion_exclusion (K0.subsetCls (idRel X)) hμ (K0.subsetCls_empty _) A hA s Set.univ isClosed_univ
  simp only [Set.univ_inter] at h
  have he : (s.powerset.filter fun I => ¬I.Nonempty) = {∅} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset _, h⟩⟩
  rw [← Finset.sum_filter_add_sum_filter_not s.powerset (fun I => I.Nonempty), he, Finset.sum_singleton] at h
  simp only [Finset.card_empty, pow_zero, one_smul, Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ] at h
  have h' : K0.subsetCls (idRel X) (⋃ i ∈ s, A i) =
      -∑ I ∈ s.powerset with I.Nonempty, (-1 : ℤ) ^ I.card • K0.subsetCls (idRel X) (⋂ i ∈ I, A i) := by
    rw [eq_neg_iff_add_eq_zero, ← sub_eq_zero.mpr h]
    abel
  rw [h', ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I hI => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr (Finset.mem_filter.mp hI).2)
  rw [hk, Nat.succ_sub_one, pow_succ, mul_neg, mul_one, neg_smul, neg_neg]

/-! ### Strata -/

/-- The part of a closed immersion with image in `S`, as a source over `S`. -/
noncomputable def closedSource (T : OpenClosedPair X U S) {Y : Object} (f : Morphism Y X) (h : Set.range f.hom ⊆ Set.range T.i.hom) : Rel S :=
  ⟨Y, immersionLift T.i f h⟩

theorem closedSource_proper (T : OpenClosedPair X U S) {Y : Object} (f : Morphism Y X) [IsClosedImmersion f.hom] (h : Set.range f.hom ⊆ Set.range T.i.hom) :
    IsProper (closedSource T f h).map.hom := by
  have h1 : IsClosedImmersion ((immersionLift T.i f h).hom ≫ T.i.hom) := by rw [immersionLift_fac]; infer_instance
  have : IsClosedImmersion (immersionLift T.i f h).hom := IsClosedImmersion.of_comp _ T.i.hom
  exact inferInstanceAs (IsProper (immersionLift T.i f h).hom)

theorem closedSource_isSmoothProper (T : OpenClosedPair X U S) {Y : Object} {e : ℕ} (hY : SmoothOfRelativeDimension e Y.toC) (f : Morphism Y X)
    [IsClosedImmersion f.hom] (h : Set.range f.hom ⊆ Set.range T.i.hom) : (closedSource T f h).IsSmoothProper e :=
  ⟨hY, closedSource_proper T f h⟩

/-- The restriction to `S` of the class of a closed subset contained in `S`. -/
theorem restrict_subsetCls (T : OpenClosedPair X U S) {Y : Object} (f : Morphism Y X) [IsClosedImmersion f.hom] (h : Set.range f.hom ⊆ Set.range T.i.hom) :
    K0.restrict T.i (K0.subsetCls (idRel X) (Set.range f.hom)) = K0.cls (closedSource T f h) := by
  rw [← K0.cls_eq_subsetCls (idRel X) f]
  have : IsImmersion (Morphism.id Y).hom := inferInstanceAs (IsImmersion (𝟙 Y.scheme))
  refine restrict_cls_eq T.i (immersionLift T.i f h) ((idRel X).map.comp f) (Morphism.id Y) ?_ ?_
  · change 𝟙 _ ≫ f.hom ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id, immersionLift_fac]
  · have h1 : Set.range (Morphism.id Y).hom = Set.univ := Set.range_id
    have h2 : ((idRel X).map.comp f).hom = f.hom := Category.comp_id _
    rw [h1, h2]
    exact (Set.eq_univ_of_forall fun y : Y.scheme => h ⟨y, rfl⟩).symm

/-- Two closed immersions with the same image in `S` have the same class over `S`. -/
theorem closedSource_cls_eq (T : OpenClosedPair X U S) {Y Y' : Object} (f : Morphism Y X) (f' : Morphism Y' X) [IsClosedImmersion f.hom] [IsClosedImmersion f'.hom]
    (h : Set.range f.hom ⊆ Set.range T.i.hom) (hr : Set.range f'.hom = Set.range f.hom) :
    RS.cls (closedSource T f h) = RS.cls (closedSource T f' (hr.trans_subset h)) := by
  rw [RS.cls, RS.cls, ← restrict_subsetCls, ← restrict_subsetCls, hr]

/-- The class of `X` restricts to the class of the identity of `S`. -/
theorem restrict_idRel (T : OpenClosedPair X U S) : RS.restrict T.i (RS.cls (idRel X)) = RS.cls (idRel S) := by
  rw [RS.cls, RS.restrict_ofK0]
  refine congrArg _ (restrict_cls_eq T.i (Morphism.id S) (Morphism.id X) T.i ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Set.preimage_id).symm

/-- The class of `X` restricts to the class of the identity of `U`. -/
theorem restrict_j_idRel (T : OpenClosedPair X U S) : RS.restrict T.j (RS.cls (idRel X)) = RS.cls (idRel U) := by
  rw [RS.cls, RS.restrict_ofK0]
  refine congrArg _ (restrict_cls_eq T.j (Morphism.id U) (Morphism.id X) T.j ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Set.preimage_id).symm

/-- (6.3) for the model `id : X → X`: if `[id_S]` is `∑ m_ν [Z_ν → S]` with `Z_ν` smooth of pure dimension `r_ν < d` and proper over `S`, then
`α_{X,S} = ∑ m_ν [ℙ ^ (d - r_ν - 1) × Z_ν → S]`. -/
theorem ambientBoundary_of_combination (T : OpenClosedPair X U S) {d : ℕ} (hX : SmoothOfRelativeDimension d X.toC) {ι : Type*} (s : Finset ι) (m : ι → ℤ) (r : ι → ℕ)
    (Z : ι → Rel S) (hZ : ∀ ν ∈ s, (Z ν).IsSmoothProper (r ν)) (hr : ∀ ν ∈ s, r ν < d) (hx : RS.cls (idRel S) = ∑ ν ∈ s, m ν • RS.cls (Z ν)) :
    ambientBoundary T = ∑ ν ∈ s, m ν • RS.cls ((Z ν).ext (projSpace (d - r ν - 1))) := by
  rw [ambientBoundary, ← restrict_j_idRel]
  exact boundary_of_model T (idRel_isSmoothProper hX) s m r Z hZ hr (by rw [restrict_idRel, hx])

section Arrangement

variable {ι : Type*} [Fintype ι] (T : OpenClosedPair X U S) (A : ι → Set X.scheme) (hA : ∀ i, IsClosed (A i))

omit [Fintype ι] in
include hA in
theorem isClosed_stratum (I : Finset ι) : IsClosed (⋂ i ∈ I, A i) := isClosed_biInter fun i _ => hA i

/-- The intersection `S_I`, with its reduced structure. -/
noncomputable def stratum (I : Finset ι) : Object :=
  subsetObject X (⋂ i ∈ I, A i) (isClosed_stratum A hA I).isLocallyClosed (T.trivial.invariant _)

/-- The inclusion `S_I → X`. -/
noncomputable def stratumInclusion (I : Finset ι) : Morphism (stratum T A hA I) X :=
  subsetInclusion X (⋂ i ∈ I, A i) (isClosed_stratum A hA I).isLocallyClosed (T.trivial.invariant _)

omit [Fintype ι] in
theorem range_stratumInclusion (I : Finset ι) : Set.range (stratumInclusion T A hA I).hom = ⋂ i ∈ I, A i := subsetInclusion_range _ _ _ _

instance stratumInclusion_closed (I : Finset ι) : IsClosedImmersion (stratumInclusion T A hA I).hom :=
  (OpenClosedPair.ofClosedSet T.trivial _ (isClosed_stratum A hA I)).isClosedImmersion

variable (hS : Set.range T.i.hom = ⋃ i, A i)

omit [Fintype ι] in
include hS in
theorem stratum_subset {I : Finset ι} (hI : I.Nonempty) : Set.range (stratumInclusion T A hA I).hom ⊆ Set.range T.i.hom := by
  obtain ⟨i, hi⟩ := hI
  rw [range_stratumInclusion, hS]
  exact (Set.biInter_subset_of_mem hi).trans (Set.subset_iUnion A i)

/-- The source `S_I → S` for a nonempty `I`. -/
noncomputable def stratumSource (I : {I : Finset ι // I.Nonempty}) : Rel S :=
  closedSource T (stratumInclusion T A hA I.1) (stratum_subset T A hA hS I.2)

/-- `[id_S] = ∑ (-1) ^ (|I| - 1) [S_I → S]`, over the nonempty `I` with `S_I ≠ ∅`. -/
theorem idRel_eq_sum_strata : RS.cls (idRel S) =
    ∑ I : {I : Finset ι // I.Nonempty} with (⋂ i ∈ I.1, A i).Nonempty, (-1 : ℤ) ^ (I.1.card - 1) • RS.cls (stratumSource T A hA hS I) := by
  have h := congrArg (fun x => RS.ofK0 S (K0.restrict T.i x)) (subsetCls_biUnion T.trivial A hA Finset.univ)
  simp only [Finset.mem_univ, Set.iUnion_true, ← hS, map_sum, map_zsmul, Finset.powerset_univ] at h
  have h1 : RS.ofK0 S (K0.restrict T.i (K0.subsetCls (idRel X) (Set.range T.i.hom))) = RS.cls (idRel S) := by
    rw [restrict_subsetCls T T.i subset_rfl]
    refine congrArg RS.cls (congrArg (Rel.mk S) (morphism_ext ((cancel_mono T.i.hom).mp ?_)))
    rw [immersionLift_fac]
    exact (Category.id_comp _).symm
  rw [← h1, h, Finset.sum_filter, Finset.sum_filter]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun I : Finset ι => I.Nonempty) _ (fun I => by simp)]
  refine Finset.sum_congr rfl fun I _ => ?_
  split_ifs with hI
  · rw [← range_stratumInclusion T A hA, restrict_subsetCls T _ (stratum_subset T A hA hS I.2)]
    rfl
  · rw [Set.not_nonempty_iff_eq_empty.mp hI, K0.subsetCls_empty, map_zero, map_zero]
    exact zsmul_zero _

/-- **Proposition 6.4** (6.7), with the products as sources: `∂ [id_{X ∖ S}] = ∑ (-1) ^ (|I| - 1) [ℙ ^ (r_I - 1) × S_I → S]`. -/
theorem arrangement_boundary_sources {d : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (r : Finset ι → ℕ)
    (hr : ∀ I : Finset ι, I.Nonempty → (⋂ i ∈ I, A i).Nonempty → 0 < r I ∧ r I ≤ d ∧ SmoothOfRelativeDimension (d - r I) (stratum T A hA I).toC) :
    ambientBoundary T = ∑ I : {I : Finset ι // I.Nonempty} with (⋂ i ∈ I.1, A i).Nonempty,
      (-1 : ℤ) ^ (I.1.card - 1) • RS.cls ((stratumSource T A hA hS I).ext (projSpace (r I.1 - 1))) := by
  rw [ambientBoundary_of_combination T hX _ (fun I => (-1 : ℤ) ^ (I.1.card - 1)) (fun I => d - r I.1) (stratumSource T A hA hS) ?_ ?_ (idRel_eq_sum_strata T A hA hS)]
  · refine Finset.sum_congr rfl fun I hI => ?_
    obtain ⟨h1, h2, -⟩ := hr I.1 I.2 (Finset.mem_filter.mp hI).2
    rw [Nat.sub_sub_self h2]
  · intro I hI
    exact closedSource_isSmoothProper T (hr I.1 I.2 (Finset.mem_filter.mp hI).2).2.2 _ _
  · intro I hI
    obtain ⟨h1, h2, -⟩ := hr I.1 I.2 (Finset.mem_filter.mp hI).2
    exact Nat.sub_lt (h1.trans_le h2) h1

/-- **Proposition 6.4** (6.7): `∂ [id_{X ∖ S}] = ∑ (-1) ^ (|I| - 1) [ℙ ^ (r_I - 1)] [S_I → S]`. -/
theorem arrangement_boundary {d : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (r : Finset ι → ℕ)
    (hr : ∀ I : Finset ι, I.Nonempty → (⋂ i ∈ I, A i).Nonempty → 0 < r I ∧ r I ≤ d ∧ SmoothOfRelativeDimension (d - r I) (stratum T A hA I).toC) :
    ambientBoundary T = ∑ I : {I : Finset ι // I.Nonempty} with (⋂ i ∈ I.1, A i).Nonempty,
      (-1 : ℤ) ^ (I.1.card - 1) • rClass (projSpace (r I.1 - 1)) • RS.cls (stratumSource T A hA hS I) := by
  rw [arrangement_boundary_sources T A hA hS hX r hr]
  exact Finset.sum_congr rfl fun I _ => by rw [← projClass_smul_cls, rClass_projSpace]

omit [Fintype ι] in
/-- Every source in (6.7) is smooth of pure dimension `d - 1` and proper over `S`. -/
theorem arrangement_source_isSmoothProper {d : ℕ} (I : {I : Finset ι // I.Nonempty}) {r : ℕ} (h0 : 0 < r) (hd : r ≤ d)
    (h : SmoothOfRelativeDimension (d - r) (stratum T A hA I.1).toC) : ((stratumSource T A hA hS I).ext (projSpace (r - 1))).IsSmoothProper (d - 1) := by
  have h1 := ext_projSpace_isSmoothProper (r - 1) (closedSource_isSmoothProper T h (stratumInclusion T A hA I.1) (stratum_subset T A hA hS I.2))
  rwa [show d - r + (r - 1) = d - 1 by omega] at h1

end Arrangement

end MotivicDuality.Section6
