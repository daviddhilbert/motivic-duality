import MotivicDualitySection2.BaseClasses
import MotivicDualitySection2.LabelledVolumeLaws

/-! # Bounded and geometric volumes over a residue chart -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm EquivariantVariety Labelled

open scoped BigOperators

attribute [local instance] ImmersedPresentation.finite

local instance baseVolumesChartEmbImmersion {S : Object} (c : ResidueChart S) (j : c.pres.index) :
    IsImmersion (c.emb j).hom := c.emb_immersion j

variable {S : Object} {e : ℕ} {Λ : ResidueLabels e}

/-- Bounded labelled volume descends to the labelled VF Grothendieck group. -/
def labelledVolBLift (Λ : ResidueLabels e) : KLabelledVF Λ.toGammaGroundDefSet →+ K0 (labelSpace e) :=
  KLabelledVF.lift labelledVolB (fun h => labelledVolB_iso h) labelledVolB_scissors (labelledVolB_empty Λ)

/-- Geometric labelled volume descends to the labelled VF Grothendieck group. -/
def labelledVolGLift (Λ : ResidueLabels e) : KLabelledVF Λ.toGammaGroundDefSet →+ RS (labelSpace e) :=
  KLabelledVF.lift labelledVolG (fun h => labelledVolG_iso h) labelledVolG_scissors (labelledVolG_empty Λ)

/-- Bounded labelled volume on a generator is the volume of its representative. -/
@[simp] theorem labelledVolBLift_cls (A : LabelledVFObject Λ.toGammaGroundDefSet) :
    labelledVolBLift Λ (KLabelledVF.cls A) = labelledVolB A :=
  KLabelledVF.lift_cls _ _ _ _ A

/-- Geometric labelled volume on a generator is the volume of its representative. -/
@[simp] theorem labelledVolGLift_cls (A : LabelledVFObject Λ.toGammaGroundDefSet) :
    labelledVolGLift Λ (KLabelledVF.cls A) = labelledVolG A :=
  KLabelledVF.lift_cls _ _ _ _ A

/-- The bounded volume is the sum of the restricted labelled volumes pushed to the base. -/
def volB (c : ResidueChart S) : KVF S c →+ K0 S where
  toFun x := ∑ j, K0.push (c.pres.inclusion j) (K0.restrict (c.emb j) (labelledVolBLift (c.labels j) (x j)))
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

/-- The geometric volume is the sum of the localized labelled volumes pushed to the base. -/
def volG (c : ResidueChart S) : KVF S c →+ RS S where
  toFun x := ∑ j, RS.push (c.pres.inclusion j) (RS.restrict (c.emb j) (labelledVolGLift (c.labels j) (x j)))
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

/-- The bounded volume of a representative is obtained by summing its piecewise volumes. -/
theorem volB_cls (c : ResidueChart S) (X : SVF S c) :
    volB c (KVF.cls X) = ∑ j, K0.push (c.pres.inclusion j) (K0.restrict (c.emb j) (labelledVolB (X.piece j))) := by
  simp [volB, KVF.cls]

/-- The geometric volume of a representative is obtained by summing its piecewise volumes. -/
theorem volG_cls (c : ResidueChart S) (X : SVF S c) :
    volG c (KVF.cls X) = ∑ j, RS.push (c.pres.inclusion j) (RS.restrict (c.emb j) (labelledVolG (X.piece j))) := by
  simp [volG, KVF.cls]

open private vfAbsolute_hom_ext from MotivicDualitySection2.BaseClasses

private theorem volume_smul {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {c : ResidueChart S} (φ : KVF S c →+ M) (a : KVFStar S_base →+ R)
    (h : ∀ (A : VFStarObject S_base) (X : SVF S c),
      φ (KVF.cls (SVF.scale c A X)) = a (vfClass A) • φ (KVF.cls X))
    (r : KVFStar S_base) (x : KVF S c) : φ (KVF.smul c r x) = a r • φ x := by
  have h' (A : VFStarObject S_base) :
      φ.comp (KVF.smul c (vfClass A)) = (smulAddHom R M (a (vfClass A))).comp φ := by
    apply KVF.hom_ext
    intro X
    simpa only [AddMonoidHom.comp_apply, KVF.smul_cls, smulAddHom_apply] using h A X
  have h'' : φ.comp ((KVF.smul c).flip x) = ((smulAddHom R M).flip (φ x)).comp a := by
    apply vfAbsolute_hom_ext
    intro A
    exact DFunLike.congr_fun (h' A) x
  exact DFunLike.congr_fun h'' r

/-- Multiplying by an absolute VF class scales the bounded volume by its absolute volume. -/
theorem volB_smul (c : ResidueChart S) (r : KVFStar S_base) (x : KVF S c) :
    volB c (KVF.smul c r x) = vol_b r • volB c x := by
  apply volume_smul (volB c) vol_b.toAddMonoidHom _ r x
  intro A X
  rw [volB_cls, volB_cls, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change K0.pushL (c.pres.inclusion j) (K0.restrictL (c.emb j) (labelledVolB ((X.piece j).scale A))) =
    vol_b (vfClass A) • K0.pushL (c.pres.inclusion j) (K0.restrictL (c.emb j) (labelledVolB (X.piece j)))
  rw [labelledVolB_scale, map_smul, map_smul]

/-- Multiplying by an absolute VF class scales the geometric volume by its absolute volume. -/
theorem volG_smul (c : ResidueChart S) (r : KVFStar S_base) (x : KVF S c) :
    volG c (KVF.smul c r x) = vol_g r • volG c x := by
  apply volume_smul (volG c) vol_g.toAddMonoidHom _ r x
  intro A X
  rw [volG_cls, volG_cls, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change RS.push (c.pres.inclusion j) (RS.restrict (c.emb j) (labelledVolG ((X.piece j).scale A))) =
    vol_g (vfClass A) • RS.push (c.pres.inclusion j) (RS.restrict (c.emb j) (labelledVolG (X.piece j)))
  rw [labelledVolG_scale, map_smul, map_smul]

private theorem baseVolRestrictCompB {X Y Z : Object} (e : Morphism Y Z) (i : Morphism X Y)
    [IsImmersion e.hom] [IsImmersion i.hom] [IsImmersion (e.comp i).hom] (x : K0 Z) :
    K0.restrict (e.comp i) x = K0.restrict i (K0.restrict e x) := by
  have h := DFunLike.congr_fun (K0.pullback_comp e i) x
  simpa only [K0.pullback_eq_restrict, AddMonoidHom.comp_apply] using h

private theorem baseVolRestrictCompG {X Y Z : Object} (e : Morphism Y Z) (i : Morphism X Y)
    [IsImmersion e.hom] [IsImmersion i.hom] [IsImmersion (e.comp i).hom] (x : RS Z) :
    RS.restrict (e.comp i) x = RS.restrict i (RS.restrict e x) := by
  have h : RS.restrict (e.comp i) = (RS.restrict i).comp (RS.restrict e) := by
    apply RS.hom_ext
    intro A
    simp only [LinearMap.comp_apply, RS.cls, RS.restrict_ofK0, baseVolRestrictCompB]
  exact DFunLike.congr_fun h x

private def baseVolRangePresentation {X Y : Object} (i : Morphism X Y) [IsImmersion i.hom] :
    ImmersedPresentation Y (Set.range i.hom) where
  index := PUnit
  finite := inferInstance
  piece := fun _ => X
  inclusion := fun _ => i
  immersion := fun _ => inferInstance
  contained := fun _ => Set.Subset.rfl
  partition := fun _ => ⟨fun hx => ⟨PUnit.unit, hx, fun _ _ => Subsingleton.elim _ _⟩,
    fun ⟨_, hx, _⟩ => hx⟩

private theorem baseVolRestrictToRangeB {X Y : Object} (i : Morphism X Y) [IsImmersion i.hom]
    (h : IsConstructible (Set.range i.hom)) (x : K0 Y) :
    K0.restrictTo (Set.range i.hom) h i.range_invariant x = K0.push i (K0.restrict i x) := by
  let p := baseVolRangePresentation i
  rw [K0.restrictTo_eq_sum _ _ _ p, AddMonoidHom.finsetSum_apply]
  change (∑ _k : PUnit, (K0.push i) ((K0.restrict i) x)) = _
  simp

private theorem baseVolRestrictToRangeG {X Y : Object} (i : Morphism X Y) [IsImmersion i.hom]
    (h : IsConstructible (Set.range i.hom)) (x : RS Y) :
    RS.restrictTo (Set.range i.hom) h i.range_invariant x = RS.push i (RS.restrict i x) := by
  have he : RS.restrictTo (Set.range i.hom) h i.range_invariant =
      (RS.push i).comp (RS.restrict i) := by
    apply RS.hom_ext
    intro A
    simp only [LinearMap.comp_apply, RS.cls, RS.restrictTo_ofK0, RS.restrict_ofK0,
      RS.push_ofK0, baseVolRestrictToRangeB]
  exact DFunLike.congr_fun he x

private def baseVolCutAllIso {e : ℕ} {L : Labels e} (A : LabelledVFObject L) :
    LabelledVFIso (A.cutObject L) A := by
  refine ⟨GammaGroundBijection.ofCarrierEq ?_, fun _ => rfl⟩
  apply Set.Subset.antisymm (A.h.preimage_subset L)
  exact fun x hx => ⟨⟨x, hx⟩, rfl, (A.h ⟨x, hx⟩).property⟩

private theorem baseVolPushRestrictB {S : Object} (c : ResidueChart S) (j : c.pres.index)
    (A : LabelledVFObject (c.labels j).toGammaGroundDefSet) :
    K0.push (c.emb j) (K0.restrict (c.emb j) (labelledVolB A)) = labelledVolB A := by
  rw [← baseVolRestrictToRangeB (c.emb j) (c.image_constructible j)]
  exact (labelledVolB_cutObject A (c.image j) (c.image_constructible j)
    (c.image_subset_torusLocus j)).symm.trans (labelledVolB_iso (baseVolCutAllIso A))

private theorem baseVolPushRestrictG {S : Object} (c : ResidueChart S) (j : c.pres.index)
    (A : LabelledVFObject (c.labels j).toGammaGroundDefSet) :
    RS.push (c.emb j) (RS.restrict (c.emb j) (labelledVolG A)) = labelledVolG A := by
  rw [← baseVolRestrictToRangeG (c.emb j) (c.image_constructible j)]
  exact (labelledVolG_cutObject A (c.image j) (c.image_constructible j)
    (c.image_subset_torusLocus j)).symm.trans (labelledVolG_iso (baseVolCutAllIso A))

private theorem baseVolPushExtProdG {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y')
    (x : RS X) (y : RS Y) :
    RS.push (prodMap f g) (RS.extProd X Y x y) =
      RS.extProd X' Y' (RS.push f x) (RS.push g y) := by
  obtain ⟨n, a, ha⟩ := RS.exists_pow_smul x
  obtain ⟨m, b, hb⟩ := RS.exists_pow_smul y
  apply RS.Lunit_pow_smul_injective n
  apply RS.Lunit_pow_smul_injective m
  have h := congrArg (RS.ofK0 (prodObj X' Y')) (K0.push_extProd f g a b)
  rw [← RS.push_ofK0, ← RS.extProd_ofK0, ← RS.extProd_ofK0, ← RS.push_ofK0, ← RS.push_ofK0,
    ← ha, ← hb] at h
  simpa only [map_smul, LinearMap.smul_apply, smul_comm ((Lunit : Rloc) ^ n) ((Lunit : Rloc) ^ m)] using h

open private labelTrace labelTrace_append residue_le_trace residue_maps_eq_trace
  from MotivicDualitySection2.BaseClasses

private theorem baseVolPushRestrictTo {B B' : Object} {C : Set B.scheme}
    (g : PiecewiseMorphism B B' C) (hC : IsConstructible C) (hiC : B.Invariant C) (x : K0 B) :
    g.push (K0.restrictTo C hC hiC x) = g.push x := by
  let (p : g.index) := g.immersion p
  rw [K0.restrictTo_eq_sum C hC hiC g.toImmersedPresentation]
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, map_sum,
    g.push_push_inclusion, g.push_apply (x := x)]

private theorem baseVolPushLocalizedRestrictTo {B B' : Object} {C : Set B.scheme}
    (g : PiecewiseMorphism B B' C) (hC : IsConstructible C) (hiC : B.Invariant C) (x : RS B) :
    g.pushLocalized (RS.restrictTo C hC hiC x) = g.pushLocalized x := by
  have h : g.pushLocalized.comp (RS.restrictTo C hC hiC) = g.pushLocalized := by
    apply RS.hom_ext
    intro X
    simp only [LinearMap.comp_apply, RS.cls, RS.restrictTo_ofK0,
      PiecewiseMorphism.pushLocalized_ofK0, baseVolPushRestrictTo]
  exact DFunLike.congr_fun h x

section PartialRelabel

variable {e e' : ℕ} {C E : Set (labelSpace e).scheme} {D : Set (labelSpace e').scheme}
variable (hC : IsConstructible C) (hCT : C ⊆ torusLocus e)
  (hE : IsConstructible E) (hET : E ⊆ torusLocus e)
  (hD : IsConstructible D) (hDT : D ⊆ torusLocus e') (hCE : C ⊆ E)
  (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C) (hg : ∀ x : C, g.pointMap x ∈ D)
  (A : LabelledVFObject (resPoints E hE hET).toGammaGroundDefSet)

private def baseVolLabelInclusion : PiecewiseMorphism (labelSpace e) (labelSpace e) C where
  toImmersedPresentation := g.toImmersedPresentation
  map := g.inclusion

private theorem baseVolLabelInclusion_pointMap (x : C) :
    (baseVolLabelInclusion g).pointMap x = x.val := by
  obtain ⟨p, ⟨y, hy⟩, _⟩ := (g.partition x.val).mp x.property
  have h : x = ⟨(g.inclusion p).hom y, g.contained p (Set.mem_range_self y)⟩ :=
    Subtype.ext hy.symm
  rw [h]
  exact (baseVolLabelInclusion g).pointMap_inclusion p y

private theorem baseVolLabelInclusion_mem (hCE : C ⊆ E) (x : C) :
    (baseVolLabelInclusion g).pointMap x ∈ E :=
  baseVolLabelInclusion_pointMap g x ▸ hCE x.property

private theorem baseVolLabelInclusion_resMap (x : (resPoints C hC hCT).toGammaGroundDefSet) :
    (resMap hC hCT hE hET (baseVolLabelInclusion g) (baseVolLabelInclusion_mem g hCE) x).val =
      x.val := by
  let h : (resPoints C hC hCT).carrier ⊆ (resPoints E hE hET).carrier :=
    residue_le_trace _ _ fun a ha => (mem_resPoints_trace _ _ _ a).mpr
      (hCE ((mem_resPoints_trace _ _ _ a).mp ha))
  have he := residue_maps_eq_trace
    (resMap hC hCT hE hET (baseVolLabelInclusion g) (baseVolLabelInclusion_mem g hCE))
    (GammaGroundMap.inclusion h) ?_ x
  · exact congrArg Subtype.val he
  · intro a ha
    apply Subtype.ext
    change (resMap hC hCT hE hET _ _ ⟨labelTrace a, ha⟩).val = labelTrace a
    rw [resMap_graph_iff, labelTrace_append]
    apply (mem_resPoints_trace _ _ _ (Fin.append a a)).mpr
    apply (residueGraphLocus_iff _ a a).mpr
    exact ⟨(mem_resPoints_trace _ _ _ a).mp ha, baseVolLabelInclusion_pointMap g _⟩

private def baseVolCorestrictCut : LabelledVFObject (resPoints C hC hCT).toGammaGroundDefSet :=
  let Y := A.cutObject (resPoints C hC hCT).toGammaGroundDefSet
  let h := Y.h.corestrict (fun x => by
    obtain ⟨a, ha, h⟩ := x.property
    have he : (⟨x.val, A.h.preimage_subset _ x.property⟩ : A.A.domain) = a :=
      Subtype.ext ha.symm
    change (A.h ⟨x.val, A.h.preimage_subset _ x.property⟩).val ∈ (resPoints C hC hCT).carrier
    rwa [he])
  ⟨Y.A, h⟩

private def baseVolCutInclusionIso :
    LabelledVFIso
      ((baseVolCorestrictCut hC hCT hE hET A).relabel
        (resMap hC hCT hE hET (baseVolLabelInclusion g) (baseVolLabelInclusion_mem g hCE)))
      (A.cutObject (resPoints C hC hCT).toGammaGroundDefSet) := by
  refine ⟨GammaGroundBijection.ofCarrierEq rfl, fun x => ?_⟩
  apply Subtype.ext
  exact (baseVolLabelInclusion_resMap hC hCT hE hET hCE g
    ((baseVolCorestrictCut hC hCT hE hET A).h x)).symm

private theorem baseVolInclusion_eq_restrictTo :
    (baseVolLabelInclusion g).push = K0.restrictTo C hC ((labelSpace_trivial e).invariant C) := by
  rw [K0.restrictTo_eq_sum C hC _ g.toImmersedPresentation]
  rfl

private theorem baseVolInclusionLocalized_eq_restrictTo :
    (baseVolLabelInclusion g).pushLocalized = RS.restrictTo C hC ((labelSpace_trivial e).invariant C) := by
  apply RS.hom_ext
  intro X
  simp only [RS.cls, PiecewiseMorphism.pushLocalized_ofK0, RS.restrictTo_ofK0,
    baseVolInclusion_eq_restrictTo hC g]

include hCE

private theorem labelledVolB_partialRelabel_resMap :
    labelledVolB (A.partialRelabel (resMap hC hCT hD hDT g hg)) = g.push (labelledVolB A) := by
  let Z := baseVolCorestrictCut hC hCT hE hET A
  change labelledVolB (Z.relabel (resMap hC hCT hD hDT g hg)) = _
  rw [labelledVolB_relabel_resMap]
  have hCut := labelledVolB_iso (baseVolCutInclusionIso hC hCT hE hET hCE g A)
  rw [labelledVolB_relabel_resMap, baseVolInclusion_eq_restrictTo hC g,
    labelledVolB_cutObject] at hCut
  rw [← baseVolPushRestrictTo g hC ((labelSpace_trivial e).invariant C) (labelledVolB Z),
    hCut, baseVolPushRestrictTo]

private theorem labelledVolG_partialRelabel_resMap :
    labelledVolG (A.partialRelabel (resMap hC hCT hD hDT g hg)) =
      g.pushLocalized (labelledVolG A) := by
  let Z := baseVolCorestrictCut hC hCT hE hET A
  change labelledVolG (Z.relabel (resMap hC hCT hD hDT g hg)) = _
  rw [labelledVolG_relabel_resMap]
  have hCut := labelledVolG_iso (baseVolCutInclusionIso hC hCT hE hET hCE g A)
  rw [labelledVolG_relabel_resMap, baseVolInclusionLocalized_eq_restrictTo hC g,
    labelledVolG_cutObject] at hCut
  rw [← baseVolPushLocalizedRestrictTo g hC ((labelSpace_trivial e).invariant C) (labelledVolG Z),
    hCut, baseVolPushLocalizedRestrictTo]

end PartialRelabel

private theorem pushLocalized_ofMorphism {T : Object} (f : Morphism S T) :
    (PiecewiseMorphism.ofMorphism f).pushLocalized = RS.push f := by
  apply RS.hom_ext
  intro X
  simp only [RS.cls, PiecewiseMorphism.pushLocalized_ofK0, PiecewiseMorphism.push_ofMorphism,
    RS.push_ofK0]

section Relabel

local instance baseVolumesPresentationImmersion {B : Object} {C : Set B.scheme}
    (p : ImmersedPresentation B C) (i : p.index) : IsImmersion (p.inclusion i).hom := p.immersion i

variable {T : Object} (g : PiecewiseMorphism S T Set.univ) (c : ResidueChart S)
  (d : ResidueChart T) (j : c.pres.index) (k : d.pres.index)

private theorem baseVolRelabelPieceB (x : K0 (labelSpace (c.dim j))) :
    K0.restrict (d.emb k) ((ResidueChart.relabelMap g c d j k).push x) =
      K0.restrict (d.pres.inclusion k) (g.push (K0.push (c.pres.inclusion j) (K0.restrict (c.emb j) x))) := by
  let m := ResidueChart.relabelMap g c d j k
  rw [m.push_apply, g.push_apply]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  let a := pullbackFst (c.pres.inclusion j) (g.inclusion p)
  let b := pullbackSnd (c.pres.inclusion j) (g.inclusion p)
  let t := (g.map p).comp b
  let u := pullbackFst t (d.pres.inclusion k)
  let q := pullbackSnd t (d.pres.inclusion k)
  change K0.restrict (d.emb k) (K0.push ((d.emb k).comp q) (K0.restrict (m.inclusion p) x)) =
    K0.restrict (d.pres.inclusion k) (K0.push (g.map p)
      (K0.restrict (g.inclusion p) (K0.push (c.pres.inclusion j) (K0.restrict (c.emb j) x))))
  rw [K0.push_comp q, K0.restrict_push_self, ← K0.pullback_eq_restrict (g.inclusion p),
    K0.pullback_push, ← K0.push_comp]
  change K0.push q (K0.restrict (m.inclusion p) x) =
    K0.restrict (d.pres.inclusion k) (K0.push t
      (K0.pullback a (K0.restrict (c.emb j) x)))
  rw [← K0.pullback_eq_restrict (d.pres.inclusion k), K0.pullback_push,
    ← K0.pullback_eq_restrict (m.inclusion p), ← K0.pullback_eq_restrict (c.emb j)]
  change K0.push q (K0.pullback ((c.emb j).comp (a.comp u)) x) =
    K0.push q (K0.pullback u (K0.pullback a (K0.pullback (c.emb j) x)))
  simp only [K0.pullback_comp, AddMonoidHom.comp_apply]

private theorem baseVolRelabelPieceG (x : RS (labelSpace (c.dim j))) :
    RS.restrict (d.emb k) ((ResidueChart.relabelMap g c d j k).pushLocalized x) =
      RS.restrict (d.pres.inclusion k)
        (g.pushLocalized (RS.push (c.pres.inclusion j) (RS.restrict (c.emb j) x))) := by
  have h : (RS.restrict (d.emb k)).comp (ResidueChart.relabelMap g c d j k).pushLocalized =
      (RS.restrict (d.pres.inclusion k)).comp
        (g.pushLocalized.comp ((RS.push (c.pres.inclusion j)).comp (RS.restrict (c.emb j)))) := by
    apply RS.hom_ext
    intro X
    simp only [LinearMap.comp_apply, RS.cls, PiecewiseMorphism.pushLocalized_ofK0, RS.push_ofK0,
      RS.restrict_ofK0, baseVolRelabelPieceB]
  exact DFunLike.congr_fun h x

private theorem baseVolPushPartitionB (z : K0 T) :
    (∑ k, K0.push (d.pres.inclusion k) (K0.restrict (d.pres.inclusion k) z)) = z := by
  have h := DFunLike.congr_fun (K0.restrictTo_eq_sum Set.univ IsConstructible.univ
    (Object.Invariant.univ T) d.pres) z
  simpa only [K0.restrictTo_univ, AddMonoidHom.id_apply, AddMonoidHom.finsetSum_apply,
    AddMonoidHom.comp_apply] using h.symm

private theorem baseVolPushPartitionG (z : RS T) :
    (∑ k, RS.push (d.pres.inclusion k) (RS.restrict (d.pres.inclusion k) z)) = z := by
  have h : (∑ k, (RS.push (d.pres.inclusion k)).comp (RS.restrict (d.pres.inclusion k))) =
      LinearMap.id := by
    apply RS.hom_ext
    intro X
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply, RS.cls,
      RS.restrict_ofK0, RS.push_ofK0, ← map_sum, baseVolPushPartitionB]
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] using DFunLike.congr_fun h z

/-- The bounded volume commutes with relabelling along a piecewise morphism. -/
theorem volB_relabelPiecewise :
    (volB d).comp (KVF.relabelPiecewise g c d) = g.push.comp (volB c) := by
  apply KVF.hom_ext
  intro X
  simp only [AddMonoidHom.comp_apply, volB_cls]
  change (∑ k, K0.push (d.pres.inclusion k) (K0.restrict (d.emb k)
    (labelledVolBLift (d.labels k) (KVF.relabelPiecewise g c d (KVF.cls X) k)))) = _
  have h (j : c.pres.index) (k : d.pres.index) :
      labelledVolB ((X.piece j).partialRelabel (ResidueChart.relabelLabels g c d j k)) =
        (ResidueChart.relabelMap g c d j k).push (labelledVolB (X.piece j)) :=
    labelledVolB_partialRelabel_resMap _ _ _ _ _ _ (ResidueChart.relabelLocus_subset g c d j k)
      _ _ (X.piece j)
  simp only [KVF.relabelPiecewise_cls, map_sum, labelledVolBLift_cls, h, baseVolRelabelPieceB]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => baseVolPushPartitionB d _

/-- The geometric volume commutes with relabelling along a piecewise morphism. -/
theorem volG_relabelPiecewise :
    (volG d).comp (KVF.relabelPiecewise g c d) = g.pushLocalized.toAddMonoidHom.comp (volG c) := by
  apply KVF.hom_ext
  intro X
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, volG_cls]
  change (∑ k, RS.push (d.pres.inclusion k) (RS.restrict (d.emb k)
    (labelledVolGLift (d.labels k) (KVF.relabelPiecewise g c d (KVF.cls X) k)))) = _
  have h (j : c.pres.index) (k : d.pres.index) :
      labelledVolG ((X.piece j).partialRelabel (ResidueChart.relabelLabels g c d j k)) =
        (ResidueChart.relabelMap g c d j k).pushLocalized (labelledVolG (X.piece j)) :=
    labelledVolG_partialRelabel_resMap _ _ _ _ _ _ (ResidueChart.relabelLocus_subset g c d j k)
      _ _ (X.piece j)
  simp only [KVF.relabelPiecewise_cls, map_sum, labelledVolGLift_cls, h, baseVolRelabelPieceG]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => baseVolPushPartitionG d _

end Relabel

section RelabelMorphism

variable {T : Object}

/-- Bounded volume commutes with relabelling along a morphism. -/
theorem volB_relabel (f : Morphism S T) (c : ResidueChart S) (d : ResidueChart T) :
    (volB d).comp (KVF.relabel f c d) = (K0.push f).comp (volB c) := by
  simpa only [KVF.relabelPiecewise_ofMorphism, PiecewiseMorphism.push_ofMorphism] using
    volB_relabelPiecewise (PiecewiseMorphism.ofMorphism f) c d

/-- Geometric volume commutes with relabelling along a morphism. -/
theorem volG_relabel (f : Morphism S T) (c : ResidueChart S) (d : ResidueChart T) :
    (volG d).comp (KVF.relabel f c d) = (RS.push f).toAddMonoidHom.comp (volG c) := by
  simpa only [KVF.relabelPiecewise_ofMorphism, pushLocalized_ofMorphism] using
    volG_relabelPiecewise (PiecewiseMorphism.ofMorphism f) c d

/-- The bounded volume is invariant under change of residue chart. -/
theorem volB_chartEquiv (c d : ResidueChart S) (x : KVF S c) :
    volB d (KVF.chartEquiv c d x) = volB c x := by
  have h := DFunLike.congr_fun (volB_relabel (Morphism.id S) c d) x
  change volB d (KVF.chartEquiv c d x) = K0.push (Morphism.id S) (volB c x) at h
  rwa [K0.push_id] at h

/-- The geometric volume is invariant under change of residue chart. -/
theorem volG_chartEquiv (c d : ResidueChart S) (x : KVF S c) :
    volG d (KVF.chartEquiv c d x) = volG c x := by
  have h := DFunLike.congr_fun (volG_relabel (Morphism.id S) c d) x
  change volG d (KVF.chartEquiv c d x) = RS.push (Morphism.id S) (volG c x) at h
  rwa [RS.push_id] at h

end RelabelMorphism

section RestrictLabel

open private restrictLabelLeft restrictLabelPiecewise restrictLabelPiecewise_mem
  from MotivicDualitySection2.BaseClasses
open private constructible_mor_ext from MotivicDualitySection2.ConstructibleBases

variable {C : Object} (i : Morphism C S) [IsImmersion i.hom]
  (c : ResidueChart S) (hC : TrivialAction C)

local instance baseVolumesRestrictPresImmersion {B : Object} {E : Set B.scheme}
    (p : ImmersedPresentation B E) (k : p.index) : IsImmersion (p.inclusion k).hom :=
  p.immersion k

local instance baseVolumesRestrictParentImmersion (k : (c.restrict i hC).pres.index) :
    IsImmersion (c.restrictToParent i hC k).hom :=
  c.restrictToParent_immersion i hC k

private theorem baseVolRestrictionDisjoint (k : (c.restrict i hC).pres.index)
    {j : c.pres.index} (hj : j ≠ c.restrictParent i hC k) :
    Disjoint (Set.range (i.comp ((c.restrict i hC).pres.inclusion k)).hom)
      (Set.range (c.pres.inclusion j).hom) := by
  apply Set.disjoint_left.mpr
  intro x hx h'
  obtain ⟨_, _, hu⟩ := (c.pres.partition x).mp (Set.mem_univ x)
  exact hj ((hu j h').trans ((hu _ (c.restrict_piece_sub i hC k hx))).symm)

private theorem baseVolRestrictSumB (k : (c.restrict i hC).pres.index)
    (v : ∀ j, K0 (c.pres.piece j)) :
    K0.restrict ((c.restrict i hC).pres.inclusion k)
      (K0.restrict i (∑ j, K0.push (c.pres.inclusion j) (v j))) =
    K0.restrict (c.restrictToParent i hC k) (v (c.restrictParent i hC k)) := by
  let a := (c.restrict i hC).pres.inclusion k
  let j := c.restrictParent i hC k
  let b := c.pres.inclusion j
  let r := c.restrictToParent i hC k
  let : IsImmersion a.hom := (c.restrict i hC).pres.immersion k
  let : IsImmersion r.hom := c.restrictToParent_immersion i hC k
  let : IsImmersion (i.comp a).hom := Morphism.comp_immersion _ _
  let : IsImmersion (b.comp r).hom := Morphism.comp_immersion _ _
  have he : i.comp a = b.comp r := constructible_mor_ext (c.restrictToParent_fac i hC k).symm
  rw [← baseVolRestrictCompB i a, map_sum, Finset.sum_eq_single j]
  · change K0.restrict (i.comp a) (K0.push b (v j)) = _
    calc
      K0.restrict (i.comp a) (K0.push b (v j)) =
        K0.restrict (b.comp r) (K0.push b (v j)) := by congr 2
      _ = _ := by rw [baseVolRestrictCompB b r, K0.restrict_push_self]
  · intro l _ hl
    exact K0.restrict_push_disjoint _ _ (baseVolRestrictionDisjoint i c hC k hl) _
  · simp

private theorem baseVolRestrictSumG (k : (c.restrict i hC).pres.index)
    (v : ∀ j, RS (c.pres.piece j)) :
    RS.restrict ((c.restrict i hC).pres.inclusion k)
      (RS.restrict i (∑ j, RS.push (c.pres.inclusion j) (v j))) =
    RS.restrict (c.restrictToParent i hC k) (v (c.restrictParent i hC k)) := by
  let a := (c.restrict i hC).pres.inclusion k
  let j := c.restrictParent i hC k
  let b := c.pres.inclusion j
  let r := c.restrictToParent i hC k
  let : IsImmersion a.hom := (c.restrict i hC).pres.immersion k
  let : IsImmersion r.hom := c.restrictToParent_immersion i hC k
  let : IsImmersion (i.comp a).hom := Morphism.comp_immersion _ _
  let : IsImmersion (b.comp r).hom := Morphism.comp_immersion _ _
  have he : i.comp a = b.comp r := constructible_mor_ext (c.restrictToParent_fac i hC k).symm
  rw [← baseVolRestrictCompG i a, map_sum, Finset.sum_eq_single j]
  · change RS.restrict (i.comp a) (RS.push b (v j)) = _
    calc
      RS.restrict (i.comp a) (RS.push b (v j)) =
        RS.restrict (b.comp r) (RS.push b (v j)) := by congr 2
      _ = _ := by rw [baseVolRestrictCompG b r, RS.restrict_push_self]
  · intro l _ hl
    exact RS.restrict_push_disjoint _ _ (baseVolRestrictionDisjoint i c hC k hl) _
  · simp

/-- Restricting labels to an immersed subvariety restricts the bounded volume to that subvariety. -/
theorem volB_restrictLabel :
    (volB (c.restrict i hC)).comp (KVF.restrictLabel i c hC) = (K0.restrict i).comp (volB c) := by
  apply KVF.hom_ext
  intro X
  simp only [AddMonoidHom.comp_apply, KVF.restrictLabel_cls, volB_cls]
  rw [← baseVolPushPartitionB (c.restrict i hC)
    (K0.restrict i (∑ j, K0.push (c.pres.inclusion j) (K0.restrict (c.emb j) (labelledVolB (X.piece j)))))]
  refine Finset.sum_congr rfl fun k _ => congrArg (K0.push ((c.restrict i hC).pres.inclusion k)) ?_
  rw [baseVolRestrictSumB]
  let j := c.restrictParent i hC k
  let r := c.restrictToParent i hC k
  let a := restrictLabelLeft c i hC k
  let : IsImmersion r.hom := c.restrictToParent_immersion i hC k
  let : IsImmersion a.hom := Morphism.comp_immersion (c.emb j) r
  let g := restrictLabelPiecewise c i hC k
  have hl := labelledVolB_partialRelabel_resMap
    (c.restrictLabelLocus_constructible i hC k)
    ((c.restrictLabelLocus_subset i hC k).trans (c.image_subset_torusLocus j))
    (c.image_constructible j) (c.image_subset_torusLocus j)
    ((c.restrict i hC).image_constructible k) ((c.restrict i hC).image_subset_torusLocus k)
    (c.restrictLabelLocus_subset i hC k) g (restrictLabelPiecewise_mem c i hC k) (X.piece j)
  change labelledVolB ((X.piece j).partialRelabel (c.restrictLabelMap i hC k)) = _ at hl
  change K0.restrict ((c.restrict i hC).emb k)
    (labelledVolB ((X.piece j).partialRelabel (c.restrictLabelMap i hC k))) =
    K0.restrict r (K0.restrict (c.emb j) (labelledVolB (X.piece j)))
  rw [hl, g.push_apply]
  change K0.restrict ((c.restrict i hC).emb k) (∑ _l : PUnit,
    K0.push ((c.restrict i hC).emb k) (K0.restrict a (labelledVolB (X.piece j)))) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_nsmul, K0.restrict_push_self]
  exact baseVolRestrictCompB (c.emb j) r _

/-- Restricting labels to an immersed subvariety restricts the geometric volume to that subvariety. -/
theorem volG_restrictLabel :
    (volG (c.restrict i hC)).comp (KVF.restrictLabel i c hC) =
      (RS.restrict i).toAddMonoidHom.comp (volG c) := by
  apply KVF.hom_ext
  intro X
  simp only [AddMonoidHom.comp_apply, KVF.restrictLabel_cls, volG_cls, LinearMap.toAddMonoidHom_coe]
  rw [← baseVolPushPartitionG (c.restrict i hC)
    (RS.restrict i (∑ j, RS.push (c.pres.inclusion j) (RS.restrict (c.emb j) (labelledVolG (X.piece j)))))]
  refine Finset.sum_congr rfl fun k _ => congrArg (RS.push ((c.restrict i hC).pres.inclusion k)) ?_
  rw [baseVolRestrictSumG]
  let j := c.restrictParent i hC k
  let r := c.restrictToParent i hC k
  let a := restrictLabelLeft c i hC k
  let : IsImmersion r.hom := c.restrictToParent_immersion i hC k
  let : IsImmersion a.hom := Morphism.comp_immersion (c.emb j) r
  let g := restrictLabelPiecewise c i hC k
  have hl := labelledVolG_partialRelabel_resMap
    (c.restrictLabelLocus_constructible i hC k)
    ((c.restrictLabelLocus_subset i hC k).trans (c.image_subset_torusLocus j))
    (c.image_constructible j) (c.image_subset_torusLocus j)
    ((c.restrict i hC).image_constructible k) ((c.restrict i hC).image_subset_torusLocus k)
    (c.restrictLabelLocus_subset i hC k) g (restrictLabelPiecewise_mem c i hC k) (X.piece j)
  change labelledVolG ((X.piece j).partialRelabel (c.restrictLabelMap i hC k)) = _ at hl
  change RS.restrict ((c.restrict i hC).emb k)
    (labelledVolG ((X.piece j).partialRelabel (c.restrictLabelMap i hC k))) =
    RS.restrict r (RS.restrict (c.emb j) (labelledVolG (X.piece j)))
  rw [hl]
  simp only [PiecewiseMorphism.pushLocalized, LinearMap.sum_apply, LinearMap.comp_apply]
  change RS.restrict ((c.restrict i hC).emb k) (∑ _l : PUnit,
    RS.push ((c.restrict i hC).emb k) (RS.restrict a (labelledVolG (X.piece j)))) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_nsmul, RS.restrict_push_self]
  exact baseVolRestrictCompG (c.emb j) r _

end RestrictLabel

private theorem baseVolProductExt {T : Object} {c : ResidueChart S} {d : ResidueChart T}
    {M : Type*} [AddCommGroup M] {f g : KVF S c →+ KVF T d →+ M}
    (h : ∀ (X : SVF S c) (Y : SVF T d), f (KVF.cls X) (KVF.cls Y) = g (KVF.cls X) (KVF.cls Y)) :
    f = g :=
  KVF.hom_ext fun X => KVF.hom_ext (h X)

private theorem baseVolProductCastB {a b : ℕ} {L : ResidueLabels a} {L' : ResidueLabels b}
    {L'' : ResidueLabels (a + b)} (h : residueLabelProduct L L' = L'')
    (A : LabelledVFObject L.toGammaGroundDefSet) (B : LabelledVFObject L'.toGammaGroundDefSet) :
    labelledVolB (Eq.ndrec (motive := LabelledVFObject) (A.product B)
      (congrArg ResidueLabels.toGammaGroundDefSet h)) =
      K0.push (labelSpaceProductMap a b) (K0.extProd _ _ (labelledVolB A) (labelledVolB B)) := by
  subst L''
  exact labelledVolB_product A B

private theorem baseVolProductCastG {a b : ℕ} {L : ResidueLabels a} {L' : ResidueLabels b}
    {L'' : ResidueLabels (a + b)} (h : residueLabelProduct L L' = L'')
    (A : LabelledVFObject L.toGammaGroundDefSet) (B : LabelledVFObject L'.toGammaGroundDefSet) :
    labelledVolG (Eq.ndrec (motive := LabelledVFObject) (A.product B)
      (congrArg ResidueLabels.toGammaGroundDefSet h)) =
      RS.push (labelSpaceProductMap a b) (RS.extProd _ _ (labelledVolG A) (labelledVolG B)) := by
  subst L''
  exact labelledVolG_product A B

set_option maxHeartbeats 800000 in
/-- The bounded volume of an external product is the external product of the bounded volumes. -/
theorem volB_prod {T : Object} (c : ResidueChart S) (d : ResidueChart T)
    (x : KVF S c) (y : KVF T d) :
    volB (c.prod d) (KVF.prod c d x y) = K0.extProd S T (volB c x) (volB d y) := by
  have h : (KVF.prod c d).compr₂ (volB (c.prod d)) =
      ((K0.extProd S T).compl₂ (volB d)).comp (volB c) := by
    apply baseVolProductExt
    intro X Y
    simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.comp_apply, AddMonoidHom.compl₂_apply,
      KVF.prod_cls, volB_cls]
    change (∑ p : c.pres.index × d.pres.index, K0.push ((c.prod d).pres.inclusion p)
      (K0.restrict ((c.prod d).emb p) (labelledVolB ((SVF.prod c d X Y).piece p)))) = _
    rw [Fintype.sum_prod_type]
    rw [map_sum (K0.extProd S T), AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    let u := K0.restrict (c.emb j) (labelledVolB (X.piece j))
    let v := K0.restrict (d.emb k) (labelledVolB (Y.piece k))
    have hx : K0.push (c.emb j) u = labelledVolB (X.piece j) :=
      baseVolPushRestrictB c j (X.piece j)
    have hy : K0.push (d.emb k) v = labelledVolB (Y.piece k) :=
      baseVolPushRestrictB d k (Y.piece k)
    have hp := baseVolProductCastB (c.prod_labels d (j, k)).symm (X.piece j) (Y.piece k)
    change K0.push (prodMap (c.pres.inclusion j) (d.pres.inclusion k))
      (K0.restrict ((c.prod d).emb (j, k)) (labelledVolB ((SVF.prod c d X Y).piece (j, k)))) =
      K0.extProd _ _ (K0.push (c.pres.inclusion j) u) (K0.push (d.pres.inclusion k) v)
    rw [← K0.push_extProd, show labelledVolB ((SVF.prod c d X Y).piece (j, k)) = _ from hp,
      ← hx, ← hy, ← K0.push_extProd, ← K0.push_comp]
    change (K0.push (prodMap (c.pres.inclusion j) (d.pres.inclusion k)))
      (K0.restrict ((c.prod d).emb (j, k)) (K0.push ((c.prod d).emb (j, k)) (K0.extProd _ _ u v))) = _
    rw [K0.restrict_push_self]
  exact AddMonoidHom.ext_iff₂.mp h x y

set_option maxHeartbeats 800000 in
/-- The geometric volume of an external product is the external product of the geometric volumes. -/
theorem volG_prod {T : Object} (c : ResidueChart S) (d : ResidueChart T)
    (x : KVF S c) (y : KVF T d) :
    volG (c.prod d) (KVF.prod c d x y) = RS.extProd S T (volG c x) (volG d y) := by
  let ext : RS S →+ RS T →+ RS (prodObj S T) :=
    LinearMap.toAddMonoidHom'.comp (RS.extProd S T).toAddMonoidHom
  have h : (KVF.prod c d).compr₂ (volG (c.prod d)) =
      (ext.compl₂ (volG d)).comp (volG c) := by
    apply baseVolProductExt
    intro X Y
    simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.comp_apply, AddMonoidHom.compl₂_apply,
      KVF.prod_cls, volG_cls]
    change (∑ p : c.pres.index × d.pres.index, RS.push ((c.prod d).pres.inclusion p)
      (RS.restrict ((c.prod d).emb p) (labelledVolG ((SVF.prod c d X Y).piece p)))) =
      RS.extProd S T _ _
    rw [Fintype.sum_prod_type]
    rw [map_sum (RS.extProd S T), LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    let u := RS.restrict (c.emb j) (labelledVolG (X.piece j))
    let v := RS.restrict (d.emb k) (labelledVolG (Y.piece k))
    have hx : RS.push (c.emb j) u = labelledVolG (X.piece j) :=
      baseVolPushRestrictG c j (X.piece j)
    have hy : RS.push (d.emb k) v = labelledVolG (Y.piece k) :=
      baseVolPushRestrictG d k (Y.piece k)
    have hp := baseVolProductCastG (c.prod_labels d (j, k)).symm (X.piece j) (Y.piece k)
    change RS.push (prodMap (c.pres.inclusion j) (d.pres.inclusion k))
      (RS.restrict ((c.prod d).emb (j, k)) (labelledVolG ((SVF.prod c d X Y).piece (j, k)))) =
      RS.extProd _ _ (RS.push (c.pres.inclusion j) u) (RS.push (d.pres.inclusion k) v)
    rw [← baseVolPushExtProdG, show labelledVolG ((SVF.prod c d X Y).piece (j, k)) = _ from hp,
      ← hx, ← hy, ← baseVolPushExtProdG, ← RS.push_comp]
    change (RS.push (prodMap (c.pres.inclusion j) (d.pres.inclusion k)))
      (RS.restrict ((c.prod d).emb (j, k)) (RS.push ((c.prod d).emb (j, k)) (RS.extProd _ _ u v))) = _
    rw [RS.restrict_push_self]
  exact AddMonoidHom.ext_iff₂.mp h x y

private theorem volG_cls_eq_smul (c : ResidueChart S) (X : SVF S c) (a : Rloc)
    (h : ∀ j, labelledVolG (X.piece j) = a • RS.ofK0 (labelSpace (c.dim j)) (labelledVolB (X.piece j))) :
    volG c (KVF.cls X) = a • RS.ofK0 S (volB c (KVF.cls X)) := by
  simp only [volG_cls, volB_cls, h, map_sum, Finset.smul_sum, map_smul,
    RS.restrict_ofK0, RS.push_ofK0]

/-- Doubly bounded totally finite representatives of a common degree give an inverse Lefschetz factor. -/
theorem volG_of_doublyBounded (c : ResidueChart S) (X : SVF S c) (n : ℕ)
    (h : ∀ j, ∃ Y : LabelledRVObject (c.labels j).toGammaGroundDefSet n,
      IsTotallyFinite Y ∧ Y.doublyBounded ∧ integral (X.piece j) = labelledClass Y) :
    volG c (KVF.cls X) = (↑(Lunit⁻¹ ^ n) : Rloc) • RS.ofK0 S (volB c (KVF.cls X)) := by
  apply volG_cls_eq_smul
  intro j
  obtain ⟨Y, hY, hB, hIntegral⟩ := h j
  exact labelledVolG_of_doublyBounded (X.piece j) Y hY hB hIntegral

/-- Proper invariant total graphs of a common VF arity give an inverse Lefschetz factor. -/
theorem volG_of_properInvariant (c : ResidueChart S) (X : SVF S c) (n : ℕ)
    (h : ∀ j, DiamondIntegral.Section6.ProperInvariant (ambient.G.real : Set 𝕌) (X.piece j).totalGraph.carrier)
    (hn : ∀ j, (X.piece j).A.vfArity = n) :
    volG c (KVF.cls X) = (↑(Lunit⁻¹ ^ n) : Rloc) • RS.ofK0 S (volB c (KVF.cls X)) := by
  apply volG_cls_eq_smul
  intro j
  simpa only [hn j] using labelledVolG_of_properInvariant (X.piece j) (h j)

namespace RS

private def ptLocalized : RS pt →ₗ[Rloc] Rloc :=
  (LocalizedModule.lift (Submonoid.powers modifiedAffineLineClass)
    ((Algebra.linearMap ModifiedRing Rloc).comp K0.ptEquiv.toLinearMap) (by
      intro s
      rw [Module.End.isUnit_iff]
      change Function.Bijective (fun x : Rloc => (s : ModifiedRing) • x)
      simp only [← _root_.algebraMap_smul Rloc (s : ModifiedRing)]
      exact (IsLocalization.map_units Rloc s).smul_bijective)).extendScalarsOfIsLocalization
        (Submonoid.powers modifiedAffineLineClass) Rloc

private theorem ptLocalized_ofK0 (x : K0 pt) :
    ptLocalized (ofK0 pt x) = algebraMap ModifiedRing Rloc (K0.ptEquiv x) := by
  rw [ptLocalized, LinearMap.extendScalarsOfIsLocalization_apply']
  change LocalizedModule.lift _ _ _ (LocalizedModule.mk x 1) = _
  rw [LocalizedModule.lift_mk_one]
  rfl

/-- The localized group over a point is the localized coefficient ring. -/
def ptEquiv : RS pt ≃ₗ[Rloc] Rloc := by
  let invMap := LinearMap.toSpanSingleton Rloc (RS pt) (cls (Rel.toPt pt))
  refine LinearEquiv.ofLinearMap ptLocalized invMap ?_ ?_
  · apply LinearMap.ext
    intro r
    change ptLocalized (r • cls (Rel.toPt pt)) = r
    rw [map_smul, cls, ptLocalized_ofK0]
    change r * algebraMap ModifiedRing Rloc (K0.ptRing (K0.cls (Rel.toPt pt))) = r
    rw [K0.ptRing_pt, map_one, mul_one]
  · apply hom_ext
    intro X
    change ptLocalized (ofK0 pt (K0.cls X)) • ofK0 pt (K0.cls (Rel.toPt pt)) = ofK0 pt (K0.cls X)
    rw [ptLocalized_ofK0, algebraMap_smul, ← map_smul]
    exact congrArg (ofK0 pt) (K0.ptRing_smul_pt (K0.cls X))

/-- The point equivalence on unlocalized classes is the coefficient map followed by localization. -/
@[simp] theorem ptEquiv_ofK0 (x : K0 pt) :
    ptEquiv (ofK0 pt x) = algebraMap ModifiedRing Rloc (K0.ptEquiv x) :=
  ptLocalized_ofK0 x

/-- The class of the point maps to one under the localized point equivalence. -/
@[simp] theorem ptEquiv_pt : ptEquiv (cls (Rel.toPt pt)) = 1 := by
  rw [cls, ptEquiv_ofK0]
  change algebraMap ModifiedRing Rloc (K0.ptRing (K0.cls (Rel.toPt pt))) = 1
  rw [K0.ptRing_pt, map_one]

end RS

section Point

open Algebra.GrothendieckAddGroup
open DiamondIntegral.Section4.Section3RVClassCuts

local instance baseVolumesPointCarrierStructure : LRV.Structure Carrier := canonicalInterpret
local instance baseVolumesPointCarrierModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

open private ptLabelToC_isIso from MotivicDualitySection2.ResidueCharts
open private vfPack from MotivicDualitySection2.BaseClasses

private abbrev baseVolumesPointIndex : ResidueChart.point.pres.index := PUnit.unit

private abbrev baseVolumesPointLabels : ResidueLabels 0 :=
  ResidueChart.point.labels baseVolumesPointIndex

local instance baseVolumesPointIndexUnique : Unique ResidueChart.point.pres.index :=
  inferInstanceAs (Unique PUnit)

private theorem pointLabelAll (a : Fin 0 → RV0U) : a ∈ baseVolumesPointLabels.carrier := by
  have := ptLabelToC_isIso
  let p := complexTupleSpectrumPoint (Fin.elim0 : Fin 0 → ℂ)
  have he : IsIso (ResidueChart.point.emb baseVolumesPointIndex).hom := by
    change IsIso (pt.toC ≫ inv (labelSpace 0).toC)
    infer_instance
  have h : p ∈ ResidueChart.point.image baseVolumesPointIndex :=
    ⟨inv (ResidueChart.point.emb baseVolumesPointIndex).hom p, by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
      rfl⟩
  have ht := (mem_resPoints_trace _ (ResidueChart.point.image_constructible baseVolumesPointIndex)
    (ResidueChart.point.image_subset_torusLocus baseVolumesPointIndex) (Fin.elim0 : Fin 0 → ℂ)).mpr h
  have ha : elementaryRVMap ambient.e ∘ rvTag ∘ residueLift ∘ (Fin.elim0 : Fin 0 → ℂ) = a :=
    Subsingleton.elim _ _
  exact ha ▸ ht

private def pointRV : LabelledRVObject baseVolumesPointLabels.toGammaGroundDefSet 0 where
  arity := 0
  domain := (GammaGroundRVObject.unit ambient.hc S_base).domain
  p := (GammaGroundRVObject.unit ambient.hc S_base).volume
  label := GammaGroundMap.ofGlobal _ _ (Map.id _) (fun a => pointLabelAll a.val)
  nonzero _ i := Fin.elim0 i
  fibre_finite _ _ := Set.toFinite _

private theorem pointRV_finite : IsTotallyFinite pointRV :=
  fun _ => Set.Subsingleton.finite (fun a _ b _ => by
    apply Subtype.ext
    exact Subsingleton.elim (α := Fin 0 → RV0U) a.val b.val)

private def pointUnit : SVF pt ResidueChart.point :=
  ⟨fun _ => pointRV.liftObject pointRV_finite⟩

private theorem pointRestrict_eq_push (x : K0 (labelSpace 0)) :
    K0.restrict (ResidueChart.point.emb baseVolumesPointIndex) x =
      K0.push (Rel.toPt (labelSpace 0)).map x := by
  have := ptLabelToC_isIso
  let f : Morphism pt (labelSpace 0) := ResidueChart.point.emb baseVolumesPointIndex
  let g : Morphism (labelSpace 0) pt := (Rel.toPt (labelSpace 0)).map
  have h : f.comp g = Morphism.id (labelSpace 0) := by
    have hh : (f.comp g).hom = (Morphism.id (labelSpace 0)).hom := by
      change (labelSpace 0).toC ≫ pt.toC ≫ inv (labelSpace 0).toC = 𝟙 _
      have hpt : pt.toC = 𝟙 (Spec (CommRingCat.of ℂ)) := pt_toC
      rw [hpt, Category.id_comp, IsIso.hom_inv_id]
    revert hh
    generalize (f.comp g) = k
    generalize Morphism.id (labelSpace 0) = l
    cases k
    cases l
    intro hh
    congr
  have hx : K0.push f (K0.push g x) = x := by
    rw [← K0.push_comp g f, h, K0.push_id]
  change K0.restrict f x = K0.push g x
  rw [← K0.restrict_push_self f (K0.push g x), hx]

private theorem pointEvalB_eq_one : evalB pointRV pointRV_finite = 1 := by
  apply sub_eq_zero.mp
  apply RelRES.germ_detects_zero
  intro r
  let a : Fin 0 → RV0U := r.val
  let U := GammaGroundRVObject.unit ambient.hc (Br a)
  have hrow : ordinaryClass (row r pointRV) = ordinaryClass U := by
    apply ordinary_iso
    apply GammaGroundBijection.ofCarrierEq
    ext t
    change (∃ u : pointRV.domain, u.val = t ∧ pointRV.label u = r) ↔ True
    refine ⟨fun _ => trivial, fun _ => ⟨⟨t, trivial⟩, rfl, ?_⟩⟩
    apply Subtype.ext
    exact Subsingleton.elim (α := Fin 0 → RV0U) _ _
  rw [map_sub, germ_evalB, hrow]
  change Theta r (absoluteEulerAtRow r .bounded (Labelled.rvClass
    U)) - RelRES.germ r 1 = 0
  let f : GammaGroundRVPositiveSemiring ambient.hc (Br a) →+* KRVStar (Br a) := ofRingHom
  have hunit : Labelled.rvClass U = 1 := by
    change f (gammaGroundRVSemiringClass U) = 1
    exact (congrArg (fun x => f x) gammaGroundRVSemiringClass_unit).trans f.map_one
  rw [hunit, map_one, map_one, map_one, sub_self]

private theorem pointVolB_unit : volB ResidueChart.point (KVF.cls pointUnit) = K0.cls (Rel.toPt pt) := by
  apply K0.ptEquiv.injective
  simp only [K0.ptEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [K0.ptRing_pt, volB_cls, Fintype.sum_unique]
  change K0.ptRing (K0.push (Morphism.id pt)
    (K0.restrict (ResidueChart.point.emb baseVolumesPointIndex)
      (labelledVolB (pointRV.liftObject pointRV_finite)))) = 1
  rw [K0.push_id, pointRestrict_eq_push, labelledVolB, integral_liftObject,
    evalBMod_labelledClass_of_totallyFinite _ pointRV_finite, pointEvalB_eq_one, ← RelRES.class_one]
  refine (RelRES.realize_push_point_classOf (LabelledRESSet.unit baseVolumesPointLabels)).trans ?_
  let U := LabelledRESSet.unit baseVolumesPointLabels
  let V := GammaGroundRESObject.unit ambient.hc S_base
  have hcarrier : U.forgetLabelObject.obj.domain.carrier = V.obj.domain.carrier := by
    change baseVolumesPointLabels.carrier = Set.univ
    exact Set.eq_univ_of_forall pointLabelAll
  change resToVariety (RESDimensionFreeReduction.quotient S_base
    (nativeUngradedClass ambient.hc U.forgetLabelObject)) = 1
  have h := nativeUngradedClass_bijection ambient.hc U.forgetLabelObject V
    (GammaGroundBijection.ofCarrierEq hcarrier)
  rw [h]
  change resToVariety (RESDimensionFreeReduction.quotient S_base
    (nativeUngradedClass ambient.hc (GammaGroundRESObject.unit ambient.hc S_base))) = 1
  rw [nativeUngradedClass_unit, map_one, map_one]

private theorem pointVolG_unit : volG ResidueChart.point (KVF.cls pointUnit) = RS.cls (Rel.toPt pt) := by
  rw [volG_of_doublyBounded ResidueChart.point pointUnit 0, pointVolB_unit]
  · simp [RS.cls]
  · intro j
    refine ⟨pointRV, pointRV_finite, ⟨⟨1, fun _ _ i => Fin.elim0 i⟩, ⟨1, fun _ _ i => Fin.elim0 i⟩⟩,
      integral_liftObject pointRV pointRV_finite⟩


private def pointForgetPiece :
    KLabelledVF baseVolumesPointLabels.toGammaGroundDefSet →+ KVFStar S_base :=
  KLabelledVF.lift (fun X => vfClass X.A)
    (fun h => congrArg of (nativePositiveVFClass_bijection h.bij))
    (fun X D hD => by
      have h := gammaGroundVFSemiringClass_scissor
        (A := X.A.restrict D hD) (B := X.A.restrict (X.A.domain.sdiff D) (fun _ hx => hx.1))
        (D := X.A) (E := GammaGroundFiniteVFObject.empty ambient.hc S_base)
        ⟨X.A, D, hD, rfl, rfl, rfl, rfl⟩
      rw [gammaGroundVFSemiringClass_empty, add_zero] at h
      let f : GammaGroundVFPositiveSemiring ambient.hc S_base →+* KVFStar S_base := ofRingHom
      change f (gammaGroundVFSemiringClass X.A) = f _ + f _
      exact (congrArg (fun a => f a) h.symm).trans (f.map_add _ _))
    (by
      let f : GammaGroundVFPositiveSemiring ambient.hc S_base →+* KVFStar S_base := ofRingHom
      change f (gammaGroundVFSemiringClass (GammaGroundFiniteVFObject.empty ambient.hc S_base)) = 0
      exact (congrArg (fun a => f a) gammaGroundVFSemiringClass_empty).trans f.map_zero)

private def pointForget : KVF pt ResidueChart.point →+ KVFStar S_base :=
  pointForgetPiece.comp (Pi.evalAddMonoidHom _ baseVolumesPointIndex)

private theorem pointForget_cls (X : SVF pt ResidueChart.point) :
    pointForget (KVF.cls X) = vfClass (X.piece baseVolumesPointIndex).A := by
  change pointForgetPiece (KLabelledVF.cls (X.piece baseVolumesPointIndex)) = _
  rw [pointForgetPiece, KLabelledVF.lift_cls]

private def pointAttach : KVFStar S_base →+ KVF pt ResidueChart.point :=
  (KVF.smul ResidueChart.point).flip (KVF.cls pointUnit)

private def pointUnitTuple : (pointUnit.piece baseVolumesPointIndex).A.domain :=
  ⟨((Fin.elim0 : Fin 0 → VFU), (Fin.elim0 : Fin 0 → RV0U)),
    ⟨trivial, Subsingleton.elim (α := Fin 0 → RV0U) _ _⟩⟩

private def pointUnitProductProjection (A : VFStarObject S_base) :
    GammaGroundBijection ((pointUnit.piece baseVolumesPointIndex).scale A).A.domain A.domain := by
  let D := (pointUnit.piece baseVolumesPointIndex).A.domain
  let p : GammaGroundBijection (A.domain.prod D) A.domain :=
    ⟨GammaGroundMap.prodFst _ _,
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ h => by
          apply Subtype.ext
          refine Prod.ext (congrArg Subtype.val h) ?_
          exact Subsingleton.elim (α := (Fin 0 → VFU) × (Fin 0 → RV0U)) _ _,
        fun a => ⟨⟨(a.val, pointUnitTuple.val), a.property, pointUnitTuple.property⟩, rfl⟩⟩⟩
  exact p.comp (vfPack A.domain D).symm

private theorem pointForget_attach : pointForget.comp pointAttach = AddMonoidHom.id _ := by
  apply vfAbsolute_hom_ext
  intro A
  change pointForget (KVF.smul ResidueChart.point (vfClass A) (KVF.cls pointUnit)) = vfClass A
  rw [KVF.smul_cls, pointForget_cls]
  exact congrArg of (nativePositiveVFClass_bijection (pointUnitProductProjection A))

private theorem pointAttach_forget : pointAttach.comp pointForget = AddMonoidHom.id _ := by
  apply KVF.hom_ext
  intro X
  change KVF.smul ResidueChart.point (pointForget (KVF.cls X)) (KVF.cls pointUnit) = KVF.cls X
  rw [pointForget_cls, KVF.smul_cls]
  apply funext
  intro j
  have h : j = baseVolumesPointIndex := Subsingleton.elim _ _
  subst j
  apply KLabelledVF.cls_iso
  exact ⟨pointUnitProductProjection (X.piece baseVolumesPointIndex).A,
    fun _ => Subtype.ext (Subsingleton.elim (α := Fin 0 → RV0U) _ _)⟩

/-- Forgetting the unique residue label identifies classes over the point with absolute VF classes. -/
def KVF.ptEquiv : KVF pt ResidueChart.point ≃+ KVFStar S_base where
  toFun := pointForget
  invFun := pointAttach
  left_inv := DFunLike.congr_fun pointAttach_forget
  right_inv := DFunLike.congr_fun pointForget_attach
  map_add' := pointForget.map_add

/-- Over the point, the absolute class of a representative is its piece with the label forgotten. -/
theorem KVF.ptEquiv_cls (X : SVF pt ResidueChart.point) :
    KVF.ptEquiv (KVF.cls X) = vfClass (X.piece PUnit.unit).A :=
  pointForget_cls X

/-- The bounded volume over the point agrees with the absolute bounded volume. -/
theorem volB_point (x : KVF pt ResidueChart.point) :
    K0.ptEquiv (volB ResidueChart.point x) = vol_b (KVF.ptEquiv x) := by
  have hx : pointAttach (pointForget x) = x := DFunLike.congr_fun pointAttach_forget x
  conv_lhs => rw [← hx]
  simp only [K0.ptEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  change K0.ptRing (volB ResidueChart.point
    (KVF.smul ResidueChart.point (pointForget x) (KVF.cls pointUnit))) = vol_b (pointForget x)
  rw [volB_smul, pointVolB_unit, K0.ptRing_smul, K0.ptRing_pt, mul_one]

private theorem volG_point_cls (x : KVF pt ResidueChart.point) :
    volG ResidueChart.point x = vol_g (KVF.ptEquiv x) • RS.cls (Rel.toPt pt) := by
  have hx : pointAttach (pointForget x) = x := DFunLike.congr_fun pointAttach_forget x
  conv_lhs => rw [← hx]
  change volG ResidueChart.point
    (KVF.smul ResidueChart.point (pointForget x) (KVF.cls pointUnit)) = _
  rw [volG_smul, pointVolG_unit]
  rfl

/-- The geometric volume over the point agrees with the absolute geometric volume. -/
theorem volG_point (x : KVF pt ResidueChart.point) :
    RS.ptEquiv (volG ResidueChart.point x) = vol_g (KVF.ptEquiv x) := by
  rw [volG_point_cls, map_smul, RS.ptEquiv_pt, smul_eq_mul, mul_one]

end Point

end MotivicDuality.Section2
