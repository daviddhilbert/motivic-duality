import MotivicDualitySection2.WeightedVolume
import MotivicDualitySection2.BaseBounded

/-! # Weighted motivic volume over a residue chart -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.Closed (ambient)
open EquivariantVariety Labelled
open scoped TensorProduct

attribute [local instance] ImmersedPresentation.finite

local instance baseWeightedChartEmbImmersion {S : Object} (c : ResidueChart S) (j : c.pres.index) :
    IsImmersion (c.emb j).hom := c.emb_immersion j

local instance baseWeightedPresentationImmersion {B : Object} {P : Set B.scheme}
    (p : ImmersedPresentation B P) (j : p.index) : IsImmersion (p.inclusion j).hom :=
  p.immersion j

/-- The normalization `u · (1 - W((0, ∞))) = 1` already makes the image `u` of the degree-one point a unit, so the field
`u_unit` of a weight follows from `sigma`. -/
theorem GammaWeight.isUnit_of_sigma {C : Type*} [CommRing C] [Algebra Rloc C] (W : GammaWeight C) : IsUnit W.u :=
  IsUnit.of_mul_eq_one (1 - W.w 1 gammaGroundGammaPositiveTail) (by
    have h := W.sigma
    simp only [GammaWeight.w]
    linear_combination h)

variable {C : Type*} [CommRing C] [Algebra Rloc C] [Module.Free Rloc C]
variable {S : Object} {e : ℕ} {Λ : ResidueLabels e}

private abbrev baseWeightedMap (C : Type*) [CommRing C] [Algebra Rloc C]
    {S T : Object} (f : RS S →ₗ[Rloc] RS T) :
    C ⊗[Rloc] RS S →ₗ[C] C ⊗[Rloc] RS T :=
  TensorProduct.AlgebraTensorModule.lTensor C C f

/-- Weighted labelled volume descends to the labelled VF Grothendieck group. -/
def labelledVolWLift (W : GammaWeight C) (Λ : ResidueLabels e) :
    KLabelledVF Λ.toGammaGroundDefSet →+ C ⊗[Rloc] RS (labelSpace e) :=
  KLabelledVF.lift (labelledVolW W) (fun h => labelledVolW_iso W h)
    (labelledVolW_scissors W) (labelledVolW_empty W Λ)

/-- The weighted volume of a generator is the volume of its representative. -/
@[simp] theorem labelledVolWLift_cls (W : GammaWeight C) (A : LabelledVFObject Λ.toGammaGroundDefSet) :
    labelledVolWLift W Λ (KLabelledVF.cls A) = labelledVolW W A :=
  KLabelledVF.lift_cls _ _ _ _ A

/-- Weighted volume is the sum of the restricted labelled volumes pushed to the base. -/
def volW (W : GammaWeight C) (c : ResidueChart S) : KVF S c →+ C ⊗[Rloc] RS S where
  toFun x := ∑ j, baseWeightedMap C ((RS.push (c.pres.inclusion j)).comp (RS.restrict (c.emb j)))
    (labelledVolWLift W (c.labels j) (x j))
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

/-- Weighted volume on a representative is the sum of its piecewise volumes. -/
theorem volW_cls (W : GammaWeight C) (c : ResidueChart S) (X : SVF S c) :
    volW W c (KVF.cls X) = ∑ j,
      LinearMap.lTensor C ((RS.push (c.pres.inclusion j)).comp (RS.restrict (c.emb j)))
        (labelledVolW W (X.piece j)) := by
  simp [volW, KVF.cls]

open private volume_smul from MotivicDualitySection2.BaseVolumes

/-- Multiplying by an absolute VF class scales the weighted volume by its absolute value. -/
theorem volW_smul (W : GammaWeight C) (c : ResidueChart S) (r : KVFStar S_base) (x : KVF S c) :
    volW W c (KVF.smul c r x) = absoluteVolW W r • volW W c x := by
  apply volume_smul (volW W c) (absoluteVolW W).toAddMonoidHom _ r x
  intro A X
  rw [volW_cls, volW_cls, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let f := baseWeightedMap C ((RS.push (c.pres.inclusion j)).comp (RS.restrict (c.emb j)))
  change f (labelledVolW W ((X.piece j).scale A)) = absoluteVolW W (vfClass A) • f (labelledVolW W (X.piece j))
  rw [labelledVolW_scale, map_smul]

omit [Module.Free Rloc C] in
private theorem baseWeightedMap_comp {X Y Z : Object}
    (g : RS Y →ₗ[Rloc] RS Z) (f : RS X →ₗ[Rloc] RS Y) (x : C ⊗[Rloc] RS X) :
    baseWeightedMap C (g.comp f) x = baseWeightedMap C g (baseWeightedMap C f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a z => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

open private baseVolPushLocalizedRestrictTo baseVolCorestrictCut baseVolLabelInclusion
  baseVolLabelInclusion_mem baseVolCutInclusionIso baseVolInclusionLocalized_eq_restrictTo
  baseVolRelabelPieceG baseVolPushPartitionG pushLocalized_ofMorphism
  from MotivicDualitySection2.BaseVolumes

section PartialRelabel

variable {e e' : ℕ} {E P : Set (labelSpace e).scheme} {D : Set (labelSpace e').scheme}
variable (hP : IsConstructible P) (hPT : P ⊆ torusLocus e)
  (hE : IsConstructible E) (hET : E ⊆ torusLocus e)
  (hD : IsConstructible D) (hDT : D ⊆ torusLocus e') (hPE : P ⊆ E)
  (g : PiecewiseMorphism (labelSpace e) (labelSpace e') P) (hg : ∀ x : P, g.pointMap x ∈ D)
  (A : LabelledVFObject (resPoints E hE hET).toGammaGroundDefSet)

omit [Module.Free Rloc C] in
private theorem baseWeighted_push_restrictTo (x : C ⊗[Rloc] RS (labelSpace e)) :
    baseWeightedMap C g.pushLocalized
      (baseWeightedMap C (RS.restrictTo P hP ((labelSpace_trivial e).invariant P)) x) =
      baseWeightedMap C g.pushLocalized x := by
  have h : g.pushLocalized.comp (RS.restrictTo P hP ((labelSpace_trivial e).invariant P)) =
      g.pushLocalized := LinearMap.ext fun y =>
    baseVolPushLocalizedRestrictTo g hP ((labelSpace_trivial e).invariant P) y
  rw [← baseWeightedMap_comp, h]

include hPE in
private theorem labelledVolW_partialRelabel_resMap (W : GammaWeight C) :
    labelledVolW W (A.partialRelabel (resMap hP hPT hD hDT g hg)) =
      baseWeightedMap C g.pushLocalized (labelledVolW W A) := by
  let Z := baseVolCorestrictCut hP hPT hE hET A
  change labelledVolW W (Z.relabel (resMap hP hPT hD hDT g hg)) = _
  rw [labelledVolW_relabel_resMap]
  have hCut := labelledVolW_iso W (baseVolCutInclusionIso hP hPT hE hET hPE g A)
  rw [labelledVolW_relabel_resMap, baseVolInclusionLocalized_eq_restrictTo hP g,
    labelledVolW_cutObject] at hCut
  let f := baseWeightedMap C (RS.restrictTo P hP ((labelSpace_trivial e).invariant P))
  change f (labelledVolW W Z) = f (labelledVolW W A) at hCut
  change baseWeightedMap C g.pushLocalized (labelledVolW W Z) =
    baseWeightedMap C g.pushLocalized (labelledVolW W A)
  rw [← baseWeighted_push_restrictTo hP g (labelledVolW W Z), hCut, baseWeighted_push_restrictTo]

end PartialRelabel

section Relabel

variable {T : Object} (g : PiecewiseMorphism S T Set.univ) (c : ResidueChart S) (d : ResidueChart T)

omit [Module.Free Rloc C] in
private theorem baseWeighted_relabel_piece (j : c.pres.index) (k : d.pres.index)
    (x : C ⊗[Rloc] RS (labelSpace (c.dim j))) :
    baseWeightedMap C (RS.restrict (d.emb k))
      (baseWeightedMap C (ResidueChart.relabelMap g c d j k).pushLocalized x) =
      baseWeightedMap C (RS.restrict (d.pres.inclusion k))
        (baseWeightedMap C g.pushLocalized
          (baseWeightedMap C ((RS.push (c.pres.inclusion j)).comp (RS.restrict (c.emb j))) x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a z =>
    simp only [TensorProduct.AlgebraTensorModule.lTensor_tmul, LinearMap.comp_apply]
    rw [baseVolRelabelPieceG]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Module.Free Rloc C] in
private theorem baseWeighted_push_partition (d : ResidueChart T) (x : C ⊗[Rloc] RS T) :
    (∑ k, baseWeightedMap C ((RS.push (d.pres.inclusion k)).comp (RS.restrict (d.pres.inclusion k))) x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a z =>
    simp only [TensorProduct.AlgebraTensorModule.lTensor_tmul, LinearMap.comp_apply]
    rw [← TensorProduct.tmul_sum, baseVolPushPartitionG]
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]

/-- Weighted volume commutes with relabelling along a piecewise morphism. -/
theorem volW_relabelPiecewise (W : GammaWeight C) :
    (volW W d).comp (KVF.relabelPiecewise g c d) =
      (LinearMap.lTensor C g.pushLocalized).toAddMonoidHom.comp (volW W c) := by
  apply KVF.hom_ext
  intro X
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, volW_cls]
  change (∑ k, baseWeightedMap C ((RS.push (d.pres.inclusion k)).comp (RS.restrict (d.emb k)))
    (labelledVolWLift W (d.labels k) (KVF.relabelPiecewise g c d (KVF.cls X) k))) =
    baseWeightedMap C g.pushLocalized (∑ j,
      baseWeightedMap C ((RS.push (c.pres.inclusion j)).comp (RS.restrict (c.emb j)))
        (labelledVolW W (X.piece j)))
  have h (j : c.pres.index) (k : d.pres.index) :
      labelledVolW W ((X.piece j).partialRelabel (ResidueChart.relabelLabels g c d j k)) =
        baseWeightedMap C (ResidueChart.relabelMap g c d j k).pushLocalized (labelledVolW W (X.piece j)) :=
    labelledVolW_partialRelabel_resMap _ _ _ _ _ _ (ResidueChart.relabelLocus_subset g c d j k)
      _ _ (X.piece j) W
  simp only [KVF.relabelPiecewise_cls, map_sum, labelledVolWLift_cls, h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [baseWeightedMap_comp, baseWeighted_relabel_piece]
  simpa only [baseWeightedMap_comp] using
    baseWeighted_push_partition d
      (baseWeightedMap C g.pushLocalized
        (baseWeightedMap C (RS.push (c.pres.inclusion j))
          (baseWeightedMap C (RS.restrict (c.emb j)) (labelledVolW W (X.piece j)))))

/-- Weighted volume commutes with relabelling along a morphism. -/
theorem volW_relabel (W : GammaWeight C) (f : Morphism S T) (c : ResidueChart S) (d : ResidueChart T) :
    (volW W d).comp (KVF.relabel f c d) =
      (LinearMap.lTensor C (RS.push f)).toAddMonoidHom.comp (volW W c) := by
  simpa only [KVF.relabelPiecewise_ofMorphism, pushLocalized_ofMorphism] using
    volW_relabelPiecewise (PiecewiseMorphism.ofMorphism f) c d W

end Relabel

section RestrictLabel

open private restrictLabelLeft restrictLabelPiecewise restrictLabelPiecewise_mem
  from MotivicDualitySection2.BaseClasses
open private baseVolRestrictCompG baseVolRestrictionDisjoint
  from MotivicDualitySection2.BaseVolumes
open private constructible_mor_ext from MotivicDualitySection2.ConstructibleBases

variable {T : Object} (i : Morphism T S) [IsImmersion i.hom]
  (c : ResidueChart S) (hT : TrivialAction T)

local instance baseWeightedRestrictionImmersion (k : (c.restrict i hT).pres.index) :
    IsImmersion (c.restrictToParent i hT k).hom :=
  c.restrictToParent_immersion i hT k

omit [Module.Free Rloc C] in
private theorem baseWeighted_restrict_sum (k : (c.restrict i hT).pres.index)
    (v : ∀ j, C ⊗[Rloc] RS (c.pres.piece j)) :
    baseWeightedMap C (RS.restrict ((c.restrict i hT).pres.inclusion k))
      (baseWeightedMap C (RS.restrict i)
        (∑ j, baseWeightedMap C (RS.push (c.pres.inclusion j)) (v j))) =
      baseWeightedMap C (RS.restrict (c.restrictToParent i hT k)) (v (c.restrictParent i hT k)) := by
  let a := (c.restrict i hT).pres.inclusion k
  let j := c.restrictParent i hT k
  let b := c.pres.inclusion j
  let r := c.restrictToParent i hT k
  let : IsImmersion (i.comp a).hom := Morphism.comp_immersion _ _
  let : IsImmersion (b.comp r).hom := Morphism.comp_immersion _ _
  have he : i.comp a = b.comp r := constructible_mor_ext (c.restrictToParent_fac i hT k).symm
  have hcomp : (RS.restrict a).comp (RS.restrict i) = RS.restrict (i.comp a) :=
    LinearMap.ext (fun z => (baseVolRestrictCompG i a z).symm)
  rw [← baseWeightedMap_comp, hcomp, map_sum, Finset.sum_eq_single j]
  · rw [← baseWeightedMap_comp]
    have h : (RS.restrict (i.comp a)).comp (RS.push b) = RS.restrict r := by
      ext z
      change RS.restrict (i.comp a) (RS.push b z) = _
      calc
        RS.restrict (i.comp a) (RS.push b z) = RS.restrict (b.comp r) (RS.push b z) := by congr 2
        _ = _ := by rw [baseVolRestrictCompG b r, RS.restrict_push_self]
    rw [h]
  · intro l _ hl
    rw [← baseWeightedMap_comp]
    have h : (RS.restrict (i.comp a)).comp (RS.push (c.pres.inclusion l)) = 0 := by
      ext z
      exact RS.restrict_push_disjoint _ _ (baseVolRestrictionDisjoint i c hT k hl) z
    rw [h]
    simp [baseWeightedMap]
  · simp

private theorem baseWeighted_restrict_piece (W : GammaWeight C)
    (X : SVF S c) (k : (c.restrict i hT).pres.index) :
    baseWeightedMap C (RS.restrict ((c.restrict i hT).emb k))
      (labelledVolW W ((X.piece (c.restrictParent i hT k)).partialRelabel (c.restrictLabelMap i hT k))) =
    baseWeightedMap C (RS.restrict (c.restrictToParent i hT k))
      (baseWeightedMap C (RS.restrict (c.emb (c.restrictParent i hT k)))
        (labelledVolW W (X.piece (c.restrictParent i hT k)))) := by
  let j := c.restrictParent i hT k
  let r := c.restrictToParent i hT k
  let a := restrictLabelLeft c i hT k
  let : IsImmersion a.hom := Morphism.comp_immersion (c.emb j) r
  let g := restrictLabelPiecewise c i hT k
  have hl := labelledVolW_partialRelabel_resMap
    (c.restrictLabelLocus_constructible i hT k)
    ((c.restrictLabelLocus_subset i hT k).trans (c.image_subset_torusLocus j))
    (c.image_constructible j) (c.image_subset_torusLocus j)
    ((c.restrict i hT).image_constructible k) ((c.restrict i hT).image_subset_torusLocus k)
    (c.restrictLabelLocus_subset i hT k) g (restrictLabelPiecewise_mem c i hT k) (X.piece j) W
  change labelledVolW W ((X.piece j).partialRelabel (c.restrictLabelMap i hT k)) =
    baseWeightedMap C g.pushLocalized (labelledVolW W (X.piece j)) at hl
  have h : (RS.restrict ((c.restrict i hT).emb k)).comp g.pushLocalized =
      (RS.restrict r).comp (RS.restrict (c.emb j)) := by
    apply LinearMap.ext
    intro v
    simp only [g, PiecewiseMorphism.pushLocalized, LinearMap.sum_apply, LinearMap.comp_apply]
    change RS.restrict ((c.restrict i hT).emb k) (∑ _l : PUnit,
      RS.push ((c.restrict i hT).emb k) (RS.restrict a v)) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_nsmul, RS.restrict_push_self]
    exact baseVolRestrictCompG (c.emb j) r v
  rw [hl, ← baseWeightedMap_comp, h, baseWeightedMap_comp]

/-- Restricting labels to an immersed subvariety restricts the weighted volume. -/
theorem volW_restrictLabel (W : GammaWeight C) :
    (volW W (c.restrict i hT)).comp (KVF.restrictLabel i c hT) =
      (LinearMap.lTensor C (RS.restrict i)).toAddMonoidHom.comp (volW W c) := by
  apply KVF.hom_ext
  intro X
  simp only [AddMonoidHom.comp_apply, KVF.restrictLabel_cls, volW_cls, LinearMap.toAddMonoidHom_coe]
  let v (j : c.pres.index) :=
    baseWeightedMap C (RS.restrict (c.emb j)) (labelledVolW W (X.piece j))
  let z := baseWeightedMap C (RS.restrict i) (∑ j, baseWeightedMap C (RS.push (c.pres.inclusion j)) (v j))
  have hz : baseWeightedMap C (RS.restrict i) (∑ j,
      baseWeightedMap C ((RS.push (c.pres.inclusion j)).comp (RS.restrict (c.emb j)))
        (labelledVolW W (X.piece j))) = z := by
    simp only [z, v, baseWeightedMap_comp]
  change (∑ k, baseWeightedMap C
    ((RS.push ((c.restrict i hT).pres.inclusion k)).comp (RS.restrict ((c.restrict i hT).emb k)))
    (labelledVolW W ((X.piece (c.restrictParent i hT k)).partialRelabel (c.restrictLabelMap i hT k)))) =
    _
  refine Eq.trans ?_ hz.symm
  refine Eq.trans ?_ (baseWeighted_push_partition (c.restrict i hT) z)
  apply Finset.sum_congr rfl
  intro k _
  let b := RS.push ((c.restrict i hT).pres.inclusion k)
  let f := RS.restrict ((c.restrict i hT).emb k)
  let g := RS.restrict ((c.restrict i hT).pres.inclusion k)
  refine (baseWeightedMap_comp b f _).trans ?_
  refine Eq.trans ?_ (baseWeightedMap_comp b g z).symm
  apply congrArg (baseWeightedMap C b)
  exact (baseWeighted_restrict_piece i c hT W X k).trans
    (baseWeighted_restrict_sum (C := C) i c hT k v).symm

end RestrictLabel

section Product

open private baseVolProductExt baseVolPushExtProdG baseVolRestrictToRangeG baseVolCutAllIso
  from MotivicDualitySection2.BaseVolumes

omit [Module.Free Rloc C] in
private theorem baseWeighted_push_extProd {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y')
    (x : C ⊗[Rloc] RS X) (y : C ⊗[Rloc] RS Y) :
    baseWeightedMap C (RS.push (prodMap f g)) (RS.weightedExtProd X Y x y) =
      RS.weightedExtProd X' Y' (baseWeightedMap C (RS.push f) x) (baseWeightedMap C (RS.push g) y) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | tmul b y =>
      simp only [RS.weightedExtProd_tmul, TensorProduct.AlgebraTensorModule.lTensor_tmul, baseVolPushExtProdG]
    | add y z hy hz => simp only [map_add, hy, hz]
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]

private theorem baseWeighted_push_restrict (W : GammaWeight C) (c : ResidueChart S) (j : c.pres.index)
    (A : LabelledVFObject (c.labels j).toGammaGroundDefSet) :
    baseWeightedMap C (RS.push (c.emb j)) (baseWeightedMap C (RS.restrict (c.emb j)) (labelledVolW W A)) =
      labelledVolW W A := by
  have h : (RS.push (c.emb j)).comp (RS.restrict (c.emb j)) =
      RS.restrictTo (c.image j) (c.image_constructible j) (c.emb j).range_invariant :=
    LinearMap.ext (fun z => (baseVolRestrictToRangeG (c.emb j) (c.image_constructible j) z).symm)
  rw [← baseWeightedMap_comp, h]
  change LinearMap.lTensor C (RS.restrictTo (c.image j) (c.image_constructible j)
    ((labelSpace_trivial (c.dim j)).invariant (c.image j))) (labelledVolW W A) = _
  exact (labelledVolW_cutObject W A (c.image j) (c.image_constructible j)
    (c.image_subset_torusLocus j)).symm.trans (labelledVolW_iso W (baseVolCutAllIso A))

private theorem baseWeighted_product_cast {a b : ℕ} {L : ResidueLabels a} {L' : ResidueLabels b}
    {L'' : ResidueLabels (a + b)} (W : GammaWeight C) (h : residueLabelProduct L L' = L'')
    (A : LabelledVFObject L.toGammaGroundDefSet) (B : LabelledVFObject L'.toGammaGroundDefSet) :
    labelledVolW W (Eq.ndrec (motive := LabelledVFObject) (A.product B)
      (congrArg ResidueLabels.toGammaGroundDefSet h)) =
      baseWeightedMap C (RS.push (labelSpaceProductMap a b))
        (RS.weightedExtProd _ _ (labelledVolW W A) (labelledVolW W B)) := by
  subst L''
  exact labelledVolW_product W A B

/-- Weighted volume takes an external product to the external product with multiplied coefficients. -/
theorem volW_prod {T : Object} (W : GammaWeight C) (c : ResidueChart S) (d : ResidueChart T)
    (x : KVF S c) (y : KVF T d) :
    volW W (c.prod d) (KVF.prod c d x y) = RS.weightedExtProd S T (volW W c x) (volW W d y) := by
  let ext : (C ⊗[Rloc] RS S) →+ (C ⊗[Rloc] RS T) →+ C ⊗[Rloc] RS (prodObj S T) :=
    LinearMap.toAddMonoidHom'.comp (RS.weightedExtProd S T).toAddMonoidHom
  have h : (KVF.prod c d).compr₂ (volW W (c.prod d)) =
      (ext.compl₂ (volW W d)).comp (volW W c) := by
    apply baseVolProductExt
    intro X Y
    simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.comp_apply, AddMonoidHom.compl₂_apply,
      KVF.prod_cls, volW_cls]
    change (∑ p : c.pres.index × d.pres.index,
      baseWeightedMap C ((RS.push ((c.prod d).pres.inclusion p)).comp (RS.restrict ((c.prod d).emb p)))
        (labelledVolW W ((SVF.prod c d X Y).piece p))) =
        RS.weightedExtProd S T (∑ j,
          baseWeightedMap C ((RS.push (c.pres.inclusion j)).comp (RS.restrict (c.emb j)))
            (labelledVolW W (X.piece j))) (∑ k,
          baseWeightedMap C ((RS.push (d.pres.inclusion k)).comp (RS.restrict (d.emb k)))
            (labelledVolW W (Y.piece k)))
    simp only [baseWeightedMap_comp]
    rw [Fintype.sum_prod_type, map_sum (RS.weightedExtProd S T), LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    let u := baseWeightedMap C (RS.restrict (c.emb j)) (labelledVolW W (X.piece j))
    let v := baseWeightedMap C (RS.restrict (d.emb k)) (labelledVolW W (Y.piece k))
    have hx : baseWeightedMap C (RS.push (c.emb j)) u = labelledVolW W (X.piece j) :=
      baseWeighted_push_restrict W c j (X.piece j)
    have hy : baseWeightedMap C (RS.push (d.emb k)) v = labelledVolW W (Y.piece k) :=
      baseWeighted_push_restrict W d k (Y.piece k)
    have hp := baseWeighted_product_cast W (c.prod_labels d (j, k)).symm (X.piece j) (Y.piece k)
    change baseWeightedMap C (RS.push (prodMap (c.pres.inclusion j) (d.pres.inclusion k)))
      (baseWeightedMap C (RS.restrict ((c.prod d).emb (j, k)))
        (labelledVolW W ((SVF.prod c d X Y).piece (j, k)))) =
      RS.weightedExtProd _ _ (baseWeightedMap C (RS.push (c.pres.inclusion j)) u)
        (baseWeightedMap C (RS.push (d.pres.inclusion k)) v)
    rw [← baseWeighted_push_extProd, show labelledVolW W ((SVF.prod c d X Y).piece (j, k)) = _ from hp,
      ← hx, ← hy, ← baseWeighted_push_extProd]
    let p := labelSpaceProductMap (c.dim j) (d.dim k)
    let q := prodMap (c.emb j) (d.emb k)
    have hpush : (RS.push p).comp (RS.push q) = RS.push (p.comp q) :=
      LinearMap.ext fun z => (RS.push_comp q p z).symm
    rw [← baseWeightedMap_comp (RS.push p) (RS.push q), hpush]
    change baseWeightedMap C (RS.push (prodMap (c.pres.inclusion j) (d.pres.inclusion k)))
      (baseWeightedMap C (RS.restrict ((c.prod d).emb (j, k)))
        (baseWeightedMap C (RS.push ((c.prod d).emb (j, k))) (RS.weightedExtProd _ _ u v))) = _
    rw [← baseWeightedMap_comp (RS.restrict ((c.prod d).emb (j, k))) (RS.push ((c.prod d).emb (j, k)))]
    have hid : (RS.restrict ((c.prod d).emb (j, k))).comp (RS.push ((c.prod d).emb (j, k))) =
        LinearMap.id := LinearMap.ext fun z => RS.restrict_push_self _ z
    rw [hid]
    exact congrArg (baseWeightedMap C (RS.push (prodMap (c.pres.inclusion j) (d.pres.inclusion k))))
      (LinearMap.lTensor_id_apply C _ _)
  exact AddMonoidHom.ext_iff₂.mp h x y

end Product

section Naturality

variable {C' : Type*} [CommRing C'] [Algebra Rloc C'] [Module.Free Rloc C']
variable (φ : C →ₐ[Rloc] C') (W : GammaWeight C) (W' : GammaWeight C')

omit [Module.Free Rloc C] [Module.Free Rloc C'] in
private theorem baseWeightedMap_natural {S T : Object} (f : RS S →ₗ[Rloc] RS T)
    (x : C ⊗[Rloc] RS S) :
    baseWeightedMap C' f (φ.toLinearMap.rTensor (RS S) x) =
      φ.toLinearMap.rTensor (RS T) (baseWeightedMap C f x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

variable (hw : ∀ n I, W'.w n I = φ (W.w n I)) (hu : W'.u = φ W.u)

include hw hu in
private theorem labelledVolWLift_map (x : KLabelledVF Λ.toGammaGroundDefSet) :
    labelledVolWLift W' Λ x =
      φ.toLinearMap.rTensor (RS (labelSpace e)) (labelledVolWLift W Λ x) := by
  have h : labelledVolWLift W' Λ =
      (φ.toLinearMap.rTensor (RS (labelSpace e))).toAddMonoidHom.comp (labelledVolWLift W Λ) := by
    apply KLabelledVF.hom_ext
    intro A
    change labelledVolWLift W' Λ (KLabelledVF.cls A) =
      φ.toLinearMap.rTensor (RS (labelSpace e)) (labelledVolWLift W Λ (KLabelledVF.cls A))
    rw [labelledVolWLift_cls, labelledVolWLift_cls]
    exact labelledVolW_map W φ W' hw hu A
  exact DFunLike.congr_fun h x

include hw hu in
/-- A homomorphism on weight coefficients commutes with weighted volume over a chart. -/
theorem volW_map (c : ResidueChart S) (x : KVF S c) :
    volW W' c x = φ.toLinearMap.rTensor (RS S) (volW W c x) := by
  unfold volW
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [labelledVolWLift_map φ W W' hw hu, baseWeightedMap_natural]

end Naturality

section Bounded

variable (W : GammaWeight C) (hW : W.AgreesOnBounded)

include hW in
private theorem labelledVolWLift_of_boundedOfDegree {n : ℕ}
    {x : KLabelledVF Λ.toGammaGroundDefSet}
    (hx : x ∈ KLabelledVF.boundedOfDegree Λ.toGammaGroundDefSet n) :
    labelledVolWLift W Λ x =
      W.u ^ n • ((1 : C) ⊗ₜ[Rloc] RS.ofK0 (labelSpace e) (labelledVolBLift Λ x)) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨A, U, hU, hB, ⟨hIso⟩, rfl⟩ := hx
    rw [KLabelledVF.cls_iso hIso, labelledVolWLift_cls, labelledVolBLift_cls]
    exact labelledVolW_of_doublyBounded W hW _ U hU hB (integral_liftObject U hU)
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, TensorProduct.tmul_add, smul_add, hx, hy]
  | neg x _ hx => simp only [map_neg, TensorProduct.tmul_neg, smul_neg, hx]

include hW in
/-- Weighted volume on a bounded class is its bounded volume scaled by the degree factor. -/
theorem volW_of_boundedOfDegree {c : ResidueChart S} {n : ℕ} {x : KVF S c}
    (hx : x ∈ KVF.boundedOfDegree c n) :
    volW W c x = W.u ^ n • ((1 : C) ⊗ₜ[Rloc] RS.ofK0 S (volB c x)) := by
  change
    (∑ j, baseWeightedMap C ((RS.push (c.pres.inclusion j)).comp (RS.restrict (c.emb j)))
      (labelledVolWLift W (c.labels j) (x j))) =
    _ • ((1 : C) ⊗ₜ[Rloc] RS.ofK0 S (∑ j,
      K0.push (c.pres.inclusion j) (K0.restrict (c.emb j) (labelledVolBLift (c.labels j) (x j)))))
  rw [map_sum, TensorProduct.tmul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [labelledVolWLift_of_boundedOfDegree W hW (hx j), map_smul,
    TensorProduct.AlgebraTensorModule.lTensor_tmul, LinearMap.comp_apply,
    RS.restrict_ofK0, RS.push_ofK0]

end Bounded

section Euler

/-- The bounded Euler weight recovers bounded volume followed by localization. -/
theorem volW_bounded (c : ResidueChart S) (x : KVF S c) :
    volW GammaWeight.bounded c x = (1 : Rloc) ⊗ₜ[Rloc] RS.ofK0 S (volB c x) := by
  have h : volW GammaWeight.bounded c =
      (TensorProduct.mk Rloc Rloc (RS S) 1).toAddMonoidHom.comp
        ((RS.ofK0 S).toAddMonoidHom.comp (volB c)) := by
    apply KVF.hom_ext
    intro X
    change volW GammaWeight.bounded c (KVF.cls X) =
      (1 : Rloc) ⊗ₜ[Rloc] RS.ofK0 S (volB c (KVF.cls X))
    rw [volW_cls, volB_cls, map_sum, TensorProduct.tmul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [labelledVolW_bounded, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      RS.restrict_ofK0, RS.push_ofK0]
  exact DFunLike.congr_fun h x

/-- The geometric Euler weight recovers geometric volume. -/
theorem volW_geometric (c : ResidueChart S) (x : KVF S c) :
    volW GammaWeight.geometric c x = (1 : Rloc) ⊗ₜ[Rloc] volG c x := by
  have h : volW GammaWeight.geometric c =
      (TensorProduct.mk Rloc Rloc (RS S) 1).toAddMonoidHom.comp (volG c) := by
    apply KVF.hom_ext
    intro X
    change volW GammaWeight.geometric c (KVF.cls X) = (1 : Rloc) ⊗ₜ[Rloc] volG c (KVF.cls X)
    rw [volW_cls, volG_cls, TensorProduct.tmul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [labelledVolW_geometric, LinearMap.lTensor_tmul]
    rfl
  exact DFunLike.congr_fun h x

end Euler

section Point

open private baseVolumesPointIndex baseVolumesPointLabels pointRV pointRV_finite pointUnit
  pointVolB_unit pointAttach pointForget pointAttach_forget from MotivicDualitySection2.BaseVolumes

local instance baseWeightedPointIndexUnique : Unique ResidueChart.point.pres.index :=
  inferInstanceAs (Unique PUnit)

private theorem pointVolW_unit (W : GammaWeight C) :
    volW W ResidueChart.point (KVF.cls pointUnit) = (1 : C) ⊗ₜ[Rloc] RS.cls (Rel.toPt pt) := by
  have he : labelledVolW W (pointRV.liftObject pointRV_finite) =
      (1 : C) ⊗ₜ[Rloc] RS.ofK0 (labelSpace 0) (labelledVolB (pointRV.liftObject pointRV_finite)) := by
    rw [labelledVolW, labelledVolB, integral_liftObject, evalWMod_labelledClass_of_totallyFinite _ _ pointRV_finite,
      evalBMod_labelledClass_of_totallyFinite _ pointRV_finite, evalW_degreeZero]
    rw [LinearMap.lTensor_tmul]
    congr 1
    exact RelRES.realizeLocalized_algebraMap _
  change volW W ResidueChart.point (KVF.cls pointUnit) =
    (1 : C) ⊗ₜ[Rloc] RS.ofK0 pt (K0.cls (Rel.toPt pt))
  rw [← pointVolB_unit, volW_cls, volB_cls, map_sum, TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j = baseVolumesPointIndex := Subsingleton.elim j _
  subst j
  let f : Morphism pt (labelSpace 0) := ResidueChart.point.emb baseVolumesPointIndex
  let : IsImmersion f.hom := ResidueChart.point.emb_immersion baseVolumesPointIndex
  let g : Morphism pt pt := ResidueChart.point.pres.inclusion baseVolumesPointIndex
  change (LinearMap.lTensor C ((RS.push g).comp (RS.restrict f)))
    (labelledVolW W (pointRV.liftObject pointRV_finite)) =
    (1 : C) ⊗ₜ[Rloc] RS.ofK0 pt (K0.push g (K0.restrict f (labelledVolB (pointRV.liftObject pointRV_finite))))
  rw [he, LinearMap.lTensor_tmul, LinearMap.comp_apply, RS.restrict_ofK0, RS.push_ofK0]

/-- Weighted volume over the point agrees with absolute weighted volume under the tensor unit. -/
theorem volW_point (W : GammaWeight C) (x : KVF pt ResidueChart.point) :
    TensorProduct.rid Rloc C
      (LinearMap.lTensor C RS.ptEquiv.toLinearMap (volW W ResidueChart.point x)) =
      absoluteVolW W (KVF.ptEquiv x) := by
  have hx : pointAttach (pointForget x) = x := DFunLike.congr_fun pointAttach_forget x
  conv_lhs => rw [← hx]
  change TensorProduct.rid Rloc C
    (LinearMap.lTensor C RS.ptEquiv.toLinearMap
      (volW W ResidueChart.point
        (KVF.smul ResidueChart.point (pointForget x) (KVF.cls pointUnit)))) =
    absoluteVolW W (pointForget x)
  rw [volW_smul, pointVolW_unit, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    LinearMap.lTensor_tmul]
  change TensorProduct.rid Rloc C
    (absoluteVolW W (pointForget x) ⊗ₜ[Rloc] RS.ptEquiv (RS.cls (Rel.toPt pt))) = _
  rw [RS.ptEquiv_pt, TensorProduct.rid_tmul, one_smul]

end Point

end MotivicDuality.Section2
