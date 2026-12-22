import MotivicDualitySection2.RelativeClasses
import FubiniTheorems.Decomposition.ConstructibleClassScissors

/-!
# Classes over the base of constructible subsets

For an object `X` over `B`, every invariant constructible subset of the source has a class in `K0 B`. This is
the relative version of the constructible classes of the library, with the structure map retained.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

attribute [local instance] Object.reduced

namespace K0

variable {B : Object}

private theorem mor_ext {X Y : Object} {f g : Morphism X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

/-- The class over `B` of an invariant locally closed subset of the source. -/
def subsetCls (X : Rel B) (S : Set X.source.scheme) : K0 B :=
  if h : IsLocallyClosed S ∧ X.source.Invariant S then
    cls ⟨subsetObject X.source S h.1 h.2, X.map.comp (subsetInclusion X.source S h.1 h.2)⟩ else 0

theorem subsetCls_of_locallyClosed (X : Rel B) (S : Set X.source.scheme) (hS : IsLocallyClosed S)
    (hi : X.source.Invariant S) : subsetCls X S =
      cls ⟨subsetObject X.source S hS hi, X.map.comp (subsetInclusion X.source S hS hi)⟩ :=
  dite_eq_left (show IsLocallyClosed S ∧ X.source.Invariant S from ⟨hS, hi⟩)

/-- Two immersions with the same range have the same class over `B`. -/
theorem cls_eq_of_range (X : Rel B) {Y Z : Object} (f : Morphism Y X.source) (g : Morphism Z X.source)
    [IsImmersion f.hom] [IsImmersion g.hom] (h : Set.range f.hom = Set.range g.hom) :
    cls ⟨Y, X.map.comp f⟩ = cls ⟨Z, X.map.comp g⟩ := by
  refine cls_iso ⟨immersedPresentationIso f g h, ?_⟩
  change (reducedImmersionIso f.hom g.hom h).hom ≫ g.hom ≫ X.map.hom = f.hom ≫ X.map.hom
  rw [← Category.assoc, reducedImmersionIso_fac]

theorem cls_eq_subsetCls (X : Rel B) {Y : Object} (f : Morphism Y X.source) [IsImmersion f.hom] :
    cls ⟨Y, X.map.comp f⟩ = subsetCls X (Set.range f.hom) := by
  rw [subsetCls_of_locallyClosed X _ f.hom.isLocallyClosed_range f.range_invariant]
  let := subsetInclusion_immersion X.source (Set.range f.hom) f.hom.isLocallyClosed_range
    f.range_invariant
  exact cls_eq_of_range X f _ (subsetInclusion_range X.source (Set.range f.hom)
    f.hom.isLocallyClosed_range f.range_invariant).symm

theorem subsetCls_empty (X : Rel B) : subsetCls X ∅ = 0 := by
  rw [subsetCls_of_locallyClosed X ∅ isClosed_empty.isLocallyClosed (Object.Invariant.empty X.source)]
  apply cls_empty
  exact ⟨fun x => (subsetInclusion_range X.source ∅ isClosed_empty.isLocallyClosed
    (Object.Invariant.empty X.source)).subset ⟨x, rfl⟩⟩

theorem subsetCls_univ (X : Rel B) : subsetCls X Set.univ = cls X := by
  have h : IsImmersion (Morphism.id X.source).hom := inferInstanceAs (IsImmersion (𝟙 X.source.scheme))
  have h1 := cls_eq_subsetCls X (Morphism.id X.source)
  have h2 : Set.range (Morphism.id X.source).hom = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨x, by simp [Morphism.id]⟩
  rw [h2] at h1
  rw [← h1]
  exact congrArg (fun m => cls ⟨_, m⟩) (mor_ext (Category.id_comp _))

theorem subsetCls_split (X : Rel B) (S Z : Set X.source.scheme) (hS : IsLocallyClosed S)
    (hiS : X.source.Invariant S) (hZ : IsClosed Z) (hiZ : X.source.Invariant Z) :
    subsetCls X S = subsetCls X (S ∩ Z) + subsetCls X (S \ Z) := by
  have hC : IsLocallyClosed (S ∩ Z) := hS.inter hZ.isLocallyClosed
  have hU : IsLocallyClosed (S \ Z) := hS.inter hZ.isOpen_compl.isLocallyClosed
  let hiC := hiS.inter hiZ
  let hiU := hiS.sdiff hiZ
  let i := subsetMorphism X.source hC hS hiC hiS Set.inter_subset_left
  let j := subsetMorphism X.source hU hS hiU hiS Set.sdiff_subset
  let q := subsetInclusion X.source S hS hiS
  let := subsetInclusion_immersion X.source S hS hiS
  let := subsetMorphism_immersion X.source hC hS hiC hiS Set.inter_subset_left
  let := subsetMorphism_immersion X.source hU hS hiU hiS Set.sdiff_subset
  have hrC : Set.range i.hom = q.hom ⁻¹' Z := by
    rw [subsetMorphism_range]
    ext x
    exact and_iff_right ((subsetInclusion_range X.source S hS hiS).subset ⟨x, rfl⟩)
  have hrU : Set.range j.hom = q.hom ⁻¹' Zᶜ := by
    rw [subsetMorphism_range]
    ext x
    exact and_iff_right ((subsetInclusion_range X.source S hS hiS).subset ⟨x, rfl⟩)
  have hc : IsClosedImmersion i.hom := reduced_immersion_closed_of_range i.hom (by
    rw [hrC]
    exact hZ.preimage q.hom.continuous)
  have hu : IsOpenImmersion j.hom := reduced_immersion_open_of_range j.hom (by
    rw [hrU]
    exact hZ.isOpen_compl.preimage q.hom.continuous)
  rw [subsetCls_of_locallyClosed X S hS hiS]
  have hsc := cls_scissor ⟨_, X.map.comp q⟩ _ _ i j hc hu (by rw [hrC, hrU]; rfl)
  refine hsc.trans (congrArg₂ (· + ·) ?_ ?_)
  · have him : IsImmersion (q.comp i).hom := inferInstanceAs (IsImmersion (i.hom ≫ q.hom))
    have := cls_eq_subsetCls X (q.comp i)
    refine (congrArg (fun m => cls ⟨_, m⟩) (mor_ext (Category.assoc _ _ _).symm)).trans
      (this.trans (congrArg (subsetCls X) ?_))
    have hr : Set.range (i.hom ≫ q.hom) = q.hom '' Set.range i.hom := by
      ext x
      simp
    refine hr.trans ?_
    rw [hrC, Set.image_preimage_eq_inter_range,
      subsetInclusion_range, Set.inter_comm]
  · have him : IsImmersion (q.comp j).hom := inferInstanceAs (IsImmersion (j.hom ≫ q.hom))
    have := cls_eq_subsetCls X (q.comp j)
    refine (congrArg (fun m => cls ⟨_, m⟩) (mor_ext (Category.assoc _ _ _).symm)).trans
      (this.trans (congrArg (subsetCls X) ?_))
    have hr : Set.range (j.hom ≫ q.hom) = q.hom '' Set.range j.hom := by
      ext x
      simp
    refine hr.trans ?_
    rw [hrU, Set.image_preimage_eq_inter_range,
      subsetInclusion_range, Set.inter_comm]
    rfl

/-- The classes over `B` of locally closed subsets, as a scissor function. -/
def scissorFunction (X : Rel B) : LocallyClosedScissorFunction X.source.scheme (K0 B) where
  admissible := X.source.Invariant
  empty_admissible := Object.Invariant.empty X.source
  inter_admissible := Object.Invariant.inter
  sdiff_admissible := Object.Invariant.sdiff
  closure_admissible := Object.Invariant.closure
  value := subsetCls X
  empty := subsetCls_empty X
  split := subsetCls_split X

/-- A finite partition of the source by equivariant immersions decomposes the class over `B`. -/
theorem cls_finite_immersed_partition (X : Rel B) {ι : Type} [Fintype ι] (Y : ι → Object)
    (f : ∀ i, Morphism (Y i) X.source) [∀ i, IsImmersion (f i).hom]
    (hpart : ∀ x : X.source.scheme, ∃! i, x ∈ Set.range (f i).hom) :
    cls X = ∑ i, cls ⟨Y i, X.map.comp (f i)⟩ := by
  let := X.source.noetherian
  rw [← subsetCls_univ X]
  have h := finite_locallyClosed_scissor_partition (scissorFunction X) Finset.univ Set.univ
    (fun i => Set.range (f i).hom) isClosed_univ.isLocallyClosed (Object.Invariant.univ X.source)
    (fun i _ => (f i).hom.isLocallyClosed_range) (fun i _ => (f i).range_invariant)
    (fun _ _ => Set.subset_univ _)
    (by
      intro i _ j _ hne
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      obtain ⟨k, hk, huniq⟩ := hpart x
      exact hne ((huniq i hxi).trans (huniq j hxj).symm))
    (fun x _ => let ⟨i, hi, _⟩ := hpart x; ⟨i, Finset.mem_univ i, hi⟩)
  exact h.trans (Finset.sum_congr rfl fun i _ => (cls_eq_subsetCls X (f i)).symm)

/-- The class over `B` of a presented constructible subset. -/
def presentationCls (X : Rel B) {D : Set X.source.scheme} (c : ImmersedPresentation X.source D) :
    K0 B :=
  let := c.finite
  ∑ i, cls ⟨c.piece i, X.map.comp (c.inclusion i)⟩

/-- The class over `B` does not depend on the presentation. -/
theorem presentationCls_independent (X : Rel B) {D : Set X.source.scheme}
    (c d : ImmersedPresentation X.source D) : presentationCls X c = presentationCls X d := by
  let := c.finite
  let := d.finite
  let (i : c.index) := c.immersion i
  let (j : d.index) := d.immersion j
  let P := fun i j => commonImmersionObject (c.inclusion i) (d.inclusion j)
  let m := fun i j => (X.map.comp (c.inclusion i)).comp (commonImmersionLeft (c.inclusion i) (d.inclusion j))
  have hm (i j) : m i j =
      (X.map.comp (d.inclusion j)).comp (commonImmersionRight (c.inclusion i) (d.inclusion j)) := by
    apply mor_ext
    change (commonImmersionLeft (c.inclusion i) (d.inclusion j)).hom ≫ (c.inclusion i).hom ≫ X.map.hom =
      (commonImmersionRight (c.inclusion i) (d.inclusion j)).hom ≫ (d.inclusion j).hom ≫ X.map.hom
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ X.map.hom) (reducedPullback_condition _ _)
  have hc (i : c.index) : cls ⟨c.piece i, X.map.comp (c.inclusion i)⟩ = ∑ j, cls ⟨P i j, m i j⟩ := by
    let (j : d.index) : IsImmersion (commonImmersionLeft (c.inclusion i) (d.inclusion j)).hom :=
      reducedPullbackFst_immersion _ _
    apply cls_finite_immersed_partition ⟨c.piece i, X.map.comp (c.inclusion i)⟩ (P i)
      (fun j => commonImmersionLeft (c.inclusion i) (d.inclusion j))
    intro x
    have hp := (d.partition ((c.inclusion i).hom x)).mp (c.contained i (Set.mem_range_self x))
    have he (j : d.index) : x ∈ Set.range (commonImmersionLeft (c.inclusion i) (d.inclusion j)).hom ↔
        (c.inclusion i).hom x ∈ Set.range (d.inclusion j).hom := by
      change x ∈ Set.range (reducedPullbackFst (c.inclusion i).hom (d.inclusion j).hom) ↔ _
      rw [reducedPullbackFst_range]
      rfl
    obtain ⟨j, hj, huniq⟩ := hp
    exact ⟨j, (he j).mpr hj, fun k hk => huniq k ((he k).mp hk)⟩
  have hd (j : d.index) : cls ⟨d.piece j, X.map.comp (d.inclusion j)⟩ = ∑ i, cls ⟨P i j, m i j⟩ := by
    let (i : c.index) : IsImmersion (commonImmersionRight (c.inclusion i) (d.inclusion j)).hom :=
      reducedPullbackSnd_immersion _ _
    simp only [hm]
    apply cls_finite_immersed_partition ⟨d.piece j, X.map.comp (d.inclusion j)⟩ (fun i => P i j)
      (fun i => commonImmersionRight (c.inclusion i) (d.inclusion j))
    intro y
    have hp := (c.partition ((d.inclusion j).hom y)).mp (d.contained j (Set.mem_range_self y))
    have he (i : c.index) : y ∈ Set.range (commonImmersionRight (c.inclusion i) (d.inclusion j)).hom ↔
        (d.inclusion j).hom y ∈ Set.range (c.inclusion i).hom := by
      change y ∈ Set.range (reducedPullbackSnd (c.inclusion i).hom (d.inclusion j).hom) ↔ _
      rw [reducedPullbackSnd_range]
      rfl
    obtain ⟨i, hi, huniq⟩ := hp
    exact ⟨i, (he i).mpr hi, fun k hk => huniq k ((he k).mp hk)⟩
  change (∑ i, cls ⟨c.piece i, _⟩) = ∑ j, cls ⟨d.piece j, _⟩
  simp_rw [hc, hd]
  exact Finset.sum_comm

/-- The class over `B` of an invariant constructible subset of the source. -/
def constructibleCls (X : Rel B) (D : Set X.source.scheme) (hD : IsConstructible D)
    (hi : X.source.Invariant D) : K0 B :=
  presentationCls X (Classical.choice (invariant_constructible_immersed_presentation X.source D hD hi))

theorem constructibleCls_eq (X : Rel B) (D : Set X.source.scheme) (hD : IsConstructible D)
    (hi : X.source.Invariant D) (c : ImmersedPresentation X.source D) :
    constructibleCls X D hD hi = presentationCls X c :=
  presentationCls_independent X _ c

theorem constructibleCls_union (X : Rel B) (D E : Set X.source.scheme) (hD : IsConstructible D)
    (hE : IsConstructible E) (hiD : X.source.Invariant D) (hiE : X.source.Invariant E)
    (h : Disjoint D E) :
    constructibleCls X (D ∪ E) (hD.union hE) (hiD.union hiE) =
      constructibleCls X D hD hiD + constructibleCls X E hE hiE := by
  let c := Classical.choice (invariant_constructible_immersed_presentation X.source D hD hiD)
  let d := Classical.choice (invariant_constructible_immersed_presentation X.source E hE hiE)
  rw [constructibleCls_eq _ _ _ _ (appendImmersedPresentation c d h)]
  let := c.finite
  let := d.finite
  exact Fintype.sum_sum_type _

theorem constructibleCls_scissor (X : Rel B) (D E : Set X.source.scheme) (hD : IsConstructible D)
    (hE : IsConstructible E) (hiD : X.source.Invariant D) (hiE : X.source.Invariant E) :
    constructibleCls X D hD hiD =
      constructibleCls X (D ∩ E) (hD.inter hE) (hiD.inter hiE) +
        constructibleCls X (D \ E) (hD.sdiff hE) (hiD.sdiff hiE) := by
  have hh := constructibleCls_union X (D ∩ E) (D \ E) (hD.inter hE) (hD.sdiff hE) (hiD.inter hiE)
    (hiD.sdiff hiE) (Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.2))
  simpa only [Set.inter_union_sdiff] using hh

theorem constructibleCls_empty (X : Rel B) :
    constructibleCls X ∅ IsConstructible.empty (Object.Invariant.empty X.source) = 0 := by
  rw [constructibleCls_eq _ _ _ _ (emptyImmersedPresentation X.source)]
  simp [presentationCls, emptyImmersedPresentation]

theorem constructibleCls_of_immersion (X : Rel B) {Y : Object} (f : Morphism Y X.source)
    [IsImmersion f.hom] (h : IsConstructible (Set.range f.hom)) :
    constructibleCls X (Set.range f.hom) h f.range_invariant = cls ⟨Y, X.map.comp f⟩ := by
  rw [constructibleCls_eq _ _ _ _ (singletonImmersedPresentation f)]
  simp [presentationCls, singletonImmersedPresentation]

theorem push_constructibleCls {C : Object} (g : Morphism B C) (X : Rel B) (D : Set X.source.scheme)
    (hD : IsConstructible D) (hi : X.source.Invariant D) :
    push g (constructibleCls X D hD hi) = constructibleCls (X.push g) D hD hi := by
  let c := Classical.choice (invariant_constructible_immersed_presentation X.source D hD hi)
  let := c.finite
  change push g (∑ i, cls _) = ∑ i, cls _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [push_cls]
  exact congrArg (fun m => cls ⟨_, m⟩) (mor_ext (Category.assoc _ _ _))

end K0

end MotivicDuality.Section2
