import MotivicDualitySection2.BaseWeighted

/-! # Cutting residue labels over a constructible subset -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open DiamondIntegral.Section3 DiamondIntegral.Section5 EquivariantVariety Labelled
open DiamondIntegral.Section8.Hm (Rloc)

attribute [local instance] ImmersedPresentation.finite

local instance baseCutChartEmbImmersion {B : Object} (c : ResidueChart B) (j : c.pres.index) :
    IsImmersion (c.emb j).hom := c.emb_immersion j

local instance baseCutNoetherian (B : Object) : NoetherianSpace B.scheme := B.noetherian

namespace ResidueChart

variable {B : Object} (c : ResidueChart B) (C : Set B.scheme) (hC : IsConstructible C)
  (j : c.pres.index)

private def cutLocus : Set (labelSpace (c.dim j)).scheme :=
  (c.emb j).hom '' ((c.pres.inclusion j).hom ⁻¹' C)

include hC in
private theorem cutLocus_constructible : IsConstructible (c.cutLocus C j) := by
  let L := labelSpace (c.dim j)
  let baseCutLabelFiniteType : LocallyOfFiniteType L.toC := L.locally_finite_type
  let baseCutLabelLocallyNoetherian : IsLocallyNoetherian L.scheme :=
    LocallyOfFiniteType.isLocallyNoetherian L.toC
  let baseCutLabelCompact : CompactSpace L.scheme := L.compact
  exact (c.emb j).hom.isConstructible_image ((c.pres.inclusion j).hom.isConstructible_preimage hC)

private theorem cutLocus_subset : c.cutLocus C j ⊆ c.image j := by
  rintro _ ⟨y, _, rfl⟩
  exact Set.mem_range_self y

private theorem cutLocus_subset_torus : c.cutLocus C j ⊆ torusLocus (c.dim j) :=
  (c.cutLocus_subset C j).trans (c.image_subset_torusLocus j)

private theorem preimage_cutLocus : (c.emb j).hom ⁻¹' c.cutLocus C j =
    (c.pres.inclusion j).hom ⁻¹' C :=
  Set.preimage_image_eq _ (c.emb j).hom.isEmbedding.injective

/-- The residue labels of a chart piece lying over the constructible subset. -/
def cutLabels : ResidueLabels (c.dim j) :=
  resPoints (c.cutLocus C j) (c.cutLocus_constructible C hC j) (c.cutLocus_subset_torus C j)

open private residue_le_trace from MotivicDualitySection2.BaseClasses

private def cutLabelsInclusion : GammaGroundMap (c.cutLabels C hC j).toGammaGroundDefSet
    (c.labels j).toGammaGroundDefSet :=
  GammaGroundMap.inclusion (residue_le_trace _ _ fun a ha => (mem_resPoints_trace _ _ _ a).mpr
    (c.cutLocus_subset C j ((mem_resPoints_trace _ _ _ a).mp ha)))

private def cutLabelsIso (X : LabelledVFObject (c.labels j).toGammaGroundDefSet) :
    LabelledVFIso (X.partialRelabel (c.cutLabelsInclusion C hC j))
      (X.cutObject (c.cutLabels C hC j).toGammaGroundDefSet) :=
  ⟨GammaGroundBijection.ofCarrierEq rfl, fun _ => Subtype.ext rfl⟩

end ResidueChart

namespace KVF

variable {B : Object} (c : ResidueChart B) (C : Set B.scheme) (hC : IsConstructible C)

/-- Keep the labels lying over a constructible subset of the base. -/
def cutLabel : KVF B c →+ KVF B c where
  toFun x j := KLabelledVF.partialRelabel (c.cutLabelsInclusion C hC j) (x j)
  map_zero' := funext fun j => (KLabelledVF.partialRelabel (c.cutLabelsInclusion C hC j)).map_zero
  map_add' x y := funext fun j =>
    (KLabelledVF.partialRelabel (c.cutLabelsInclusion C hC j)).map_add (x j) (y j)

/-- Cutting a class cuts each of its representative's labelled pieces. -/
theorem cutLabel_cls (X : SVF B c) :
    cutLabel c C hC (cls X) = cls
      ⟨fun j => (X.piece j).cutObject (c.cutLabels C hC j).toGammaGroundDefSet⟩ :=
  funext fun j => (KLabelledVF.partialRelabel_cls _ (X.piece j)).trans
    (KLabelledVF.cls_iso (c.cutLabelsIso C hC j (X.piece j)))

open private KLabelledVF.partialRelabel_mem_boundedOfDegree from MotivicDualitySection2.BaseBounded

/-- Cutting labels preserves bounded classes of every degree. -/
theorem cutLabel_mem_boundedOfDegree {n : ℕ} {x : KVF B c} (hx : x ∈ boundedOfDegree c n) :
    cutLabel c C hC x ∈ boundedOfDegree c n := by
  intro j
  exact KLabelledVF.partialRelabel_mem_boundedOfDegree (hx j)

end KVF

local instance baseCutPresentationImmersion {B : Object} {D : Set B.scheme}
    (p : ImmersedPresentation B D) (j : p.index) : IsImmersion (p.inclusion j).hom :=
  p.immersion j

local instance baseCutPullbackSndImmersion {A B B' : Object} (f : Morphism A B)
    (g : Morphism B' B) [IsImmersion f.hom] : IsImmersion (pullbackSnd f g).hom :=
  reducedPullbackSnd_immersion f g

open private constructible_mor_ext from MotivicDualitySection2.ConstructibleBases

private def pullbackPresentation {A B : Object} (f : Morphism A B) {D : Set B.scheme}
    (p : ImmersedPresentation B D) : ImmersedPresentation A (f.hom ⁻¹' D) := by
  have hr (j : p.index) : Set.range (pullbackSnd (p.inclusion j) f).hom =
      f.hom ⁻¹' Set.range (p.inclusion j).hom :=
    reducedPullbackSnd_range (p.inclusion j).hom f.hom
  refine ⟨p.index, p.finite, fun j => pullbackObject (p.inclusion j) f,
    fun j => pullbackSnd (p.inclusion j) f, fun j => reducedPullbackSnd_immersion _ _, ?_, ?_⟩
  · intro j x hx
    rw [hr] at hx
    exact p.contained j hx
  · intro x
    simpa only [hr, Set.mem_preimage] using p.partition (f.hom x)

namespace K0

/-- Restricting after pushforward equals pushing forward the restriction to the inverse image. -/
theorem restrictTo_push_morphism {A B : Object} (f : Morphism A B)
    (D : Set B.scheme) (hD : IsConstructible D) (hiD : B.Invariant D)
    {E : Set A.scheme} (hEq : f.hom ⁻¹' D = E) (hE : IsConstructible E) (hiE : A.Invariant E)
    (x : K0 A) :
    restrictTo D hD hiD (push f x) = push f (restrictTo E hE hiE x) := by
  subst E
  let g := PiecewiseMorphism.ofMorphism f
  have hg : g.preimage D = f.hom ⁻¹' D := by
    ext y
    simp only [g, PiecewiseMorphism.preimage, Set.mem_ofPred_eq,
      PiecewiseMorphism.pointMap_ofMorphism, Set.mem_preimage, Set.mem_univ, exists_const]
  have h := DFunLike.congr_fun (g.restrictTo_push hD hiD) x
  simp only [AddMonoidHom.comp_apply, g, PiecewiseMorphism.push_ofMorphism] at h
  change restrictTo D hD hiD (push f x) = push f (restrictTo (g.preimage D) _ _ x) at h
  have hRes {S T : Set A.scheme} (hS : IsConstructible S) (hiS : A.Invariant S)
      (hT : IsConstructible T) (hiT : A.Invariant T) (hST : S = T) :
      restrictTo S hS hiS = restrictTo T hT hiT := by
    subst T
    rfl
  rwa [hRes _ _ hE hiE hg] at h

/-- Restriction along an immersion takes an ambient cut to the cut on its inverse image. -/
theorem restrict_restrictTo {A B : Object} (f : Morphism A B) [IsImmersion f.hom]
    (D : Set B.scheme) (hD : IsConstructible D) (hiD : B.Invariant D)
    {E : Set A.scheme} (hEq : f.hom ⁻¹' D = E) (hE : IsConstructible E) (hiE : A.Invariant E)
    (x : K0 B) :
    restrict f (restrictTo D hD hiD x) = restrictTo E hE hiE (restrict f x) := by
  subst E
  let p := Classical.choice (invariant_constructible_immersed_presentation B D hD hiD)
  let q := pullbackPresentation f p
  rw [restrictTo_eq_sum D hD hiD p, restrictTo_eq_sum _ hE hiE q]
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, map_sum]
  change (∑ j : p.index, restrict f (push (p.inclusion j) (restrict (p.inclusion j) x))) =
    ∑ j : p.index, push (pullbackSnd (p.inclusion j) f)
      (restrict (pullbackSnd (p.inclusion j) f) (restrict f x))
  refine Finset.sum_congr rfl fun j _ => ?_
  let i := p.inclusion j
  let a := pullbackFst i f
  let b := pullbackSnd i f
  change restrict f (push i (restrict i x)) = push b (restrict b (restrict f x))
  have he : i.comp a = f.comp b := constructible_mor_ext (pullback_comm i f)
  rw [← pullback_eq_restrict f, ← pullback_eq_restrict i, ← pullback_eq_restrict b,
    pullback_push]
  change push b (pullback a (pullback i x)) = _
  rw [← AddMonoidHom.comp_apply (pullback a) (pullback i), ← pullback_comp, he,
    pullback_comp, AddMonoidHom.comp_apply]

end K0

namespace RS

/-- Localized restriction after pushforward uses the inverse image in the source. -/
theorem restrictTo_push_morphism {A B : Object} (f : Morphism A B)
    (D : Set B.scheme) (hD : IsConstructible D) (hiD : B.Invariant D)
    {E : Set A.scheme} (hEq : f.hom ⁻¹' D = E) (hE : IsConstructible E) (hiE : A.Invariant E)
    (x : RS A) : restrictTo D hD hiD (push f x) = push f (restrictTo E hE hiE x) := by
  have h : (restrictTo D hD hiD).comp (push f) =
      (push f).comp (restrictTo E hE hiE) := by
    apply RS.hom_ext
    intro X
    simp only [LinearMap.comp_apply, RS.cls, RS.restrictTo_ofK0, RS.push_ofK0]
    rw [K0.restrictTo_push_morphism f D hD hiD hEq hE hiE]
  exact DFunLike.congr_fun h x

/-- Localized restriction along an immersion uses the inverse image of an ambient cut. -/
theorem restrict_restrictTo {A B : Object} (f : Morphism A B) [IsImmersion f.hom]
    (D : Set B.scheme) (hD : IsConstructible D) (hiD : B.Invariant D)
    {E : Set A.scheme} (hEq : f.hom ⁻¹' D = E) (hE : IsConstructible E) (hiE : A.Invariant E)
    (x : RS B) : restrict f (restrictTo D hD hiD x) = restrictTo E hE hiE (restrict f x) := by
  have h : (restrict f).comp (restrictTo D hD hiD) =
      (restrictTo E hE hiE).comp (restrict f) := by
    apply RS.hom_ext
    intro X
    simp only [LinearMap.comp_apply, RS.cls, RS.restrictTo_ofK0, RS.restrict_ofK0]
    rw [K0.restrict_restrictTo f D hD hiD hEq hE hiE]
  exact DFunLike.congr_fun h x

end RS

private theorem preimage_invariant {A B : Object} (f : Morphism A B) {D : Set B.scheme}
    (hD : B.Invariant D) : A.Invariant (f.hom ⁻¹' D) := by
  intro g x
  change f.hom (schemePointAction A.action g x) ∈ D ↔ f.hom x ∈ D
  have h := congrArg (fun m : A.scheme ⟶ B.scheme => m x) (f.equivariant g)
  change f.hom (schemePointAction A.action g x) = schemePointAction B.action g (f.hom x) at h
  rw [h]
  exact hD g (f.hom x)

section Volume

variable {B : Object} (c : ResidueChart B) (C : Set B.scheme) (hC : IsConstructible C)
  (hB : TrivialAction B)

private theorem cutPieceLocalized (j : c.pres.index) :
    ((RS.push (c.pres.inclusion j)).comp (RS.restrict (c.emb j))).comp
      (RS.restrictTo (c.cutLocus C j) (c.cutLocus_constructible C hC j)
        ((labelSpace_trivial _).invariant _)) =
    (RS.restrictTo C hC (hB.invariant C)).comp
      ((RS.push (c.pres.inclusion j)).comp (RS.restrict (c.emb j))) := by
  ext x
  simp only [LinearMap.comp_apply]
  let i := c.pres.inclusion j
  have hPre := i.hom.isConstructible_preimage hC
  have hiPre := preimage_invariant i (hB.invariant C)
  rw [RS.restrict_restrictTo (c.emb j) _ _ _ (c.preimage_cutLocus C j) hPre hiPre,
    RS.restrictTo_push_morphism i C hC (hB.invariant C) rfl hPre hiPre]

/-- Bounded volume takes cutting labels to restriction on the base. -/
theorem volB_cutLabel (x : KVF B c) :
    volB c (KVF.cutLabel c C hC x) = K0.restrictTo C hC (hB.invariant C) (volB c x) := by
  have h : (volB c).comp (KVF.cutLabel c C hC) =
      (K0.restrictTo C hC (hB.invariant C)).comp (volB c) := by
    apply KVF.hom_ext
    intro X
    simp only [AddMonoidHom.comp_apply, KVF.cutLabel_cls, volB_cls, map_sum,
      ResidueChart.cutLabels, labelledVolB_cutObject]
    refine Finset.sum_congr rfl fun j _ => ?_
    let i := c.pres.inclusion j
    have hPre := i.hom.isConstructible_preimage hC
    have hiPre := preimage_invariant i (hB.invariant C)
    rw [K0.restrict_restrictTo (c.emb j) _ _ _ (c.preimage_cutLocus C j) hPre hiPre,
      K0.restrictTo_push_morphism i C hC (hB.invariant C) rfl hPre hiPre]
  exact DFunLike.congr_fun h x

/-- Geometric volume takes cutting labels to localized restriction on the base. -/
theorem volG_cutLabel (x : KVF B c) :
    volG c (KVF.cutLabel c C hC x) = RS.restrictTo C hC (hB.invariant C) (volG c x) := by
  have h : (volG c).comp (KVF.cutLabel c C hC) =
      (RS.restrictTo C hC (hB.invariant C)).toAddMonoidHom.comp (volG c) := by
    apply KVF.hom_ext
    intro X
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, KVF.cutLabel_cls,
      volG_cls, map_sum, ResidueChart.cutLabels, labelledVolG_cutObject]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact DFunLike.congr_fun (cutPieceLocalized c C hC hB j) (labelledVolG (X.piece j))
  exact DFunLike.congr_fun h x

/-- Weighted volume takes cutting labels to restriction on the localized tensor factor. -/
theorem volW_cutLabel {R : Type*} [CommRing R] [Algebra Rloc R] [Module.Free Rloc R]
    (W : GammaWeight R) (x : KVF B c) :
    volW W c (KVF.cutLabel c C hC x) =
      LinearMap.lTensor R (RS.restrictTo C hC (hB.invariant C)) (volW W c x) := by
  let q := RS.restrictTo C hC (hB.invariant C)
  have h : (volW W c).comp (KVF.cutLabel c C hC) =
      (LinearMap.lTensor R q).toAddMonoidHom.comp (volW W c) := by
    apply KVF.hom_ext
    intro X
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, KVF.cutLabel_cls,
      volW_cls, map_sum, ResidueChart.cutLabels, labelledVolW_cutObject]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply,
      cutPieceLocalized c C hC hB j]
  exact DFunLike.congr_fun h x

end Volume

open private baseVolRestrictToRangeB from MotivicDualitySection2.BaseVolumes

/-- Cutting to an immersion's image agrees with restricting and pushing bounded volume back. -/
theorem volB_cutLabel_range {B A : Object} (i : Morphism A B) [IsImmersion i.hom]
    (c : ResidueChart B) (hB : TrivialAction B) (hA : TrivialAction A) (x : KVF B c) :
    K0.push i (volB (c.restrict i hA) (KVF.restrictLabel i c hA x)) =
      volB c (KVF.cutLabel c (Set.range i.hom)
        (locallyClosed_constructible_of_noetherian i.hom.isLocallyClosed_range) x) := by
  rw [volB_cutLabel c _ _ hB, baseVolRestrictToRangeB]
  exact congrArg (K0.push i) (DFunLike.congr_fun (volB_restrictLabel i c hA) x)

end MotivicDuality.Section2
