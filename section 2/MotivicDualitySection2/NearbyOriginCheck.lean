import MotivicDualitySection2.NearbyComparison
import MotivicDualitySection2.BaseCut
import «section 8».MilnorFiber
import «section 8».ClosedStatements

/-! # The nearby class at the affine origin -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open scoped AlgebraicGeometry BigOperators
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section3 DiamondIntegral.Section5 EquivariantVariety
open DiamondIntegral.Section7.Remark728 (forgetVF)
open DiamondIntegral.Section8.Closed (ambient ValueGroup compatible base_nontrivial_value)
open DiamondIntegral.Section8.Hm (Rloc Lunit)
open DiamondIntegral.Section8.Milnor (milnorClass milnorObject milnorSet fN)
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 (rawMixedSpace)
open Labelled

attribute [local instance] ImmersedPresentation.finite Object.reduced

local instance nearbyOriginNoetherian (S : Object) : NoetherianSpace S.scheme := S.noetherian

open private morphism_ext from MotivicDualitySection2.RelativeClasses
open private pointForgetPiece from MotivicDualitySection2.BaseVolumes
open private residue_le_trace from MotivicDualitySection2.BaseClasses
open private ResidueChart.cutLocus ResidueChart.preimage_cutLocus
  from MotivicDualitySection2.BaseCut
open private independenceLabelTuple independenceCentreLift independenceLabelPoint_reduce
  independenceLabelAtPoint from MotivicDualitySection2.NearbyTubeIndependence
open private labelSpaceAffineCover labelSpaceAffineCover_coords labelSpace_closedImage_eq_of_residueCoords
  from MotivicDualitySection2.ResidueCharts
open private nearbyFunctionValue_eq_global from MotivicDualitySection2.NearbyTube
open private aeval_ambientIntegralInclusion from MotivicDualitySection2.VarietyPoints

private theorem nearbyOrigin_pointVolume {S : Object} (i : Morphism pt S) [IsImmersion i.hom]
    (hS : TrivialAction S) (c : ResidueChart S) (x : KVF S c) :
    RS.ptEquiv (RS.restrict i (RS.ofK0 S (volB c x))) =
      algebraMap ModifiedRing Rloc (vol_b (KVF.ptEquiv
        (KVF.relabel (Rel.toPt S).map c ResidueChart.point
          (KVF.cutLabel c (Set.range i.hom)
            (locallyClosed_constructible_of_noetherian i.hom.isLocallyClosed_range) x)))) := by
  let q : Morphism S pt := (Rel.toPt S).map
  let hC := locallyClosed_constructible_of_noetherian i.hom.isLocallyClosed_range
  have hq : q.comp i = Morphism.id pt := by
    apply morphism_ext
    change i.hom ≫ S.toC = 𝟙 pt.scheme
    exact i.overC.trans pt_toC
  have hRestrict := DFunLike.congr_fun (volB_restrictLabel i c pt_trivial) x
  have hRelabel := DFunLike.congr_fun (volB_relabel q c ResidueChart.point)
    (KVF.cutLabel c (Set.range i.hom) hC x)
  simp only [AddMonoidHom.comp_apply] at hRestrict hRelabel
  rw [RS.restrict_ofK0, RS.ptEquiv_ofK0, ← volB_point, hRelabel,
    ← volB_cutLabel_range i c hS pt_trivial, ← K0.push_comp, hq, K0.push_id, hRestrict]

private theorem nearbyOrigin_pointTransferCarrier {S : Object} (c : ResidueChart S)
    (j : c.pres.index) :
    (c.relabelDomain (PiecewiseMorphism.ofMorphism (Rel.toPt S).map)
      ResidueChart.point j PUnit.unit).carrier = (c.labels j).carrier := by
  let g := PiecewiseMorphism.ofMorphism (Rel.toPt S).map
  let d := ResidueChart.point
  let k : d.pres.index := PUnit.unit
  have hl : c.relabelLocus g d j k = c.image j := by
    refine Set.Subset.antisymm (c.relabelLocus_subset g d j k) ?_
    rintro _ ⟨y, rfl⟩
    let p := g.pointMap ⟨(c.pres.inclusion j).hom y, Set.mem_univ _⟩
    have hp : (d.pres.inclusion k).hom p = p := rfl
    exact ((c.relabelMap_graph g d j k _ ((d.emb k).hom p)).mpr
      ⟨y, p, rfl, rfl, hp.symm⟩).choose
  apply Set.Subset.antisymm <;> apply residue_le_trace
  · intro a ha
    apply (mem_resPoints_trace _ _ _ a).mpr
    rw [← hl]
    exact (mem_resPoints_trace _ _ _ a).mp ha
  · intro a ha
    apply (mem_resPoints_trace _ _ _ a).mpr
    rw [hl]
    exact (mem_resPoints_trace _ _ _ a).mp ha

private theorem nearbyOrigin_forgetTransfer {S : Object} (c : ResidueChart S) (X : SVF S c) :
    KVF.ptEquiv (KVF.relabel (Rel.toPt S).map c ResidueChart.point (KVF.cls X)) =
      ∑ j, vfClass (X.piece j).A := by
  let g := PiecewiseMorphism.ofMorphism (Rel.toPt S).map
  let d := ResidueChart.point
  let k : d.pres.index := PUnit.unit
  change pointForgetPiece (KVF.relabel (Rel.toPt S).map c d (KVF.cls X) k) = _
  rw [KVF.relabel_cls, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pointForgetPiece, KLabelledVF.lift_cls]
  apply congrArg Algebra.GrothendieckAddGroup.of
  apply nativePositiveVFClass_bijection
  apply GammaGroundBijection.ofCarrierEq
  rw [LabelledVFObject.partialRelabel_carrier]
  change ((X.piece j).h.preimage (c.relabelDomain g d j k).toGammaGroundDefSet).carrier = _
  ext z
  constructor
  · rintro ⟨a, rfl, _⟩
    exact a.property
  · intro hz
    refine ⟨⟨z, hz⟩, rfl, ?_⟩
    rw [nearbyOrigin_pointTransferCarrier c j]
    exact ((X.piece j).h ⟨z, hz⟩).property

section Cut

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))
  (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f))
  (hc : c.cover = nearbyZeroCoordinates hX f a)
  (C : Set (nearbyZero hX f).scheme) (hC : IsConstructible C)

private theorem nearbyOrigin_cutLabel_mem (j : c.pres.index) (x : X.Points 𝒪U)
    (hx : a.InChart (nearbyTubeChart hX f a c hc j) x)
    (hz : (a.integralPointsEquiv _ ⟨x, hx⟩).val ∈
      ((nearbyTube hX f a c hc).piece j).A.domain.carrier)
    (hcentre : x.closedImage ∈ nearbyTubeCentres hX f c j) :
    (((nearbyTube hX f a c hc).piece j).h ⟨_, hz⟩).val ∈ (c.cutLabels C hC j).carrier ↔
      x.closedImage ∈ (nearbyZeroInclusion hX f).hom '' C := by
  let u := labelSpacePoint (independenceLabelTuple hX f a c hc j x hx)
  have hu (l : Fin (c.dim j)) : IsUnit (labelSpaceCoords u l) := by
    simpa only [u, labelSpaceCoords_point] using
      nearbyTube_label_isUnit hX f a c hc j x hx hcentre l
  obtain ⟨y, hy⟩ := independenceCentreLift hX f c j x hcentre
  have he : u.closedImage = (c.emb j).hom y.closedImage := by
    rw [← reduceLocalPoint_closedImage u]
    exact congrArg Object.Points.closedImage (independenceLabelPoint_reduce hX f a c hc j x hx y hy)
  have hy' : (nearbyZeroInclusion hX f).hom ((c.pres.inclusion j).hom y.closedImage) =
      x.closedImage := by
    rw [← reduceLocalPoint_closedImage x]
    exact congrArg Object.Points.closedImage hy
  have hlabel : (((nearbyTube hX f a c hc).piece j).h ⟨_, hz⟩).val =
      fun l => rv 𝕌 ((labelSpaceCoords u l : 𝒪U) : VFU) := by
    simpa only [u, labelSpaceCoords_point] using independenceLabelAtPoint hX f a c hc j x hx hz
  rw [hlabel]
  change _ ∈ (resPoints (ResidueChart.cutLocus c C j) _ _).carrier ↔ _
  rw [mem_resPoints_iff_closedImage _ _ _ u hu, he, ← hy']
  change y.closedImage ∈ (c.emb j).hom ⁻¹' ResidueChart.cutLocus c C j ↔ _
  rw [ResidueChart.preimage_cutLocus c C j]
  change (c.pres.inclusion j).hom y.closedImage ∈ C ↔ _
  constructor
  · intro h
    exact ⟨_, h, rfl⟩
  · rintro ⟨s, hs, he⟩
    have hs' := (nearbyZeroInclusion hX f).hom.isClosedEmbedding.injective he
    exact hs' ▸ hs

private def nearbyOrigin_cutTube : SVF (nearbyZero hX f) c :=
  ⟨fun j => ((nearbyTube hX f a c hc).piece j).cutObject
    (c.cutLabels C hC j).toGammaGroundDefSet⟩

private theorem nearbyOrigin_cutTube_mem_iff (j : c.pres.index)
    (z : (rawMixedSpace (M := 𝕌) (a.n (nearbyTubeChart hX f a c hc j)) 0).Carrier) :
    z ∈ ((nearbyOrigin_cutTube hX f a c hc C hC).piece j).A.domain.carrier ↔
      ∃ (x : X.Points 𝒪U) (hx : a.InChart (nearbyTubeChart hX f a c hc j) x),
        x.closedImage ∈ nearbyTubeCentres hX f c j ∧
        x.closedImage ∈ (nearbyZeroInclusion hX f).hom '' C ∧
        rv 𝕌 (nearbyFunctionValue f a _ x hx : VFU) = rv 𝕌 twistUniformizer ∧
        (a.integralPointsEquiv _ ⟨x, hx⟩).val = z := by
  let Y := (nearbyTube hX f a c hc).piece j
  change (∃ p : Y.A.domain, p.val = z ∧ (Y.h p).val ∈ (c.cutLabels C hC j).carrier) ↔ _
  constructor
  · rintro ⟨p, rfl, hp⟩
    obtain ⟨x, hx, hcentre, hf, he⟩ := (nearbyTube_mem_iff hX f a c hc j p.val).mp p.property
    have hz : (a.integralPointsEquiv _ ⟨x, hx⟩).val ∈ Y.A.domain.carrier := he.symm ▸ p.property
    have hp' : (⟨_, hz⟩ : Y.A.domain) = p := Subtype.ext he
    exact ⟨x, hx, hcentre,
      (nearbyOrigin_cutLabel_mem hX f a c hc C hC j x hx hz hcentre).mp (hp'.symm ▸ hp), hf, he⟩
  · rintro ⟨x, hx, hcentre, hxC, hf, rfl⟩
    have hz := (nearbyTube_mem_iff hX f a c hc j _).mpr ⟨x, hx, hcentre, hf, rfl⟩
    exact ⟨⟨_, hz⟩, rfl, (nearbyOrigin_cutLabel_mem hX f a c hc C hC j x hx hz hcentre).mpr hxC⟩

end Cut

section AffineOrigin

variable {d : ℕ}

/-- The global section on affine space associated to a polynomial. -/
abbrev originCheckFunction (f : MvPolynomial (Fin d) ℂ) : Γ((labelSpace d).scheme, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin d) ℂ))).inv f

private abbrev nearbyOrigin_affinePoint (d : ℕ) : (labelSpace d).Points ℂ :=
  labelSpacePoint (0 : Fin d → ℂ)

private theorem nearbyOrigin_vanishes (f : MvPolynomial (Fin d) ℂ)
    (hf : MvPolynomial.aeval (0 : Fin d → ℂ) f = 0) :
    (nearbyOrigin_affinePoint d).closedImage ∉
      (labelSpace d).scheme.basicOpen (originCheckFunction f) := by
  rw [show (labelSpace d).scheme.basicOpen (originCheckFunction f) = PrimeSpectrum.basicOpen f from
      basicOpen_eq_of_affine (R := CommRingCat.of (MvPolynomial (Fin d) ℂ)) f,
    labelSpace_closedImage_mem_basicOpen_iff, labelSpaceCoords_point, hf]
  exact not_isUnit_zero

private theorem nearbyOrigin_range (f : MvPolynomial (Fin d) ℂ)
    (hf : MvPolynomial.aeval (0 : Fin d → ℂ) f = 0) :
    Set.range (nearbyOrigin_affinePoint d).hom ⊆
      Set.range (nearbyZeroInclusion (labelSpace_trivial d) (originCheckFunction f)).hom := by
  rw [nearbyZeroInclusion_range]
  rintro _ ⟨x, rfl⟩
  have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
  subst x
  exact nearbyOrigin_vanishes f hf

private def nearbyOrigin_hom (f : MvPolynomial (Fin d) ℂ)
    (hf : MvPolynomial.aeval (0 : Fin d → ℂ) f = 0) :
    pt.scheme ⟶ (nearbyZero (labelSpace_trivial d) (originCheckFunction f)).scheme :=
  reducedImmersionLift (nearbyZeroInclusion (labelSpace_trivial d) (originCheckFunction f)).hom
    (nearbyOrigin_affinePoint d).hom (nearbyOrigin_range f hf)

private theorem nearbyOrigin_hom_fac (f : MvPolynomial (Fin d) ℂ)
    (hf : MvPolynomial.aeval (0 : Fin d → ℂ) f = 0) :
    nearbyOrigin_hom f hf ≫
      (nearbyZeroInclusion (labelSpace_trivial d) (originCheckFunction f)).hom =
      (nearbyOrigin_affinePoint d).hom :=
  reducedImmersionLift_fac _ _ _

/-- The origin as a point of the reduced zero locus. -/
def originCheckOrigin (f : MvPolynomial (Fin d) ℂ)
    (hf : MvPolynomial.aeval (0 : Fin d → ℂ) f = 0) :
    Morphism pt (nearbyZero (labelSpace_trivial d) (originCheckFunction f)) where
  hom := nearbyOrigin_hom f hf
  overC := by
    rw [← (nearbyZeroInclusion (labelSpace_trivial d) (originCheckFunction f)).overC,
      ← Category.assoc, nearbyOrigin_hom_fac, (nearbyOrigin_affinePoint d).overC, pt_toC]
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = 𝟙 _
    exact Spec.map_id _
  equivariant η := by
    rw [pt_trivial η, nearbyZero_trivial (labelSpace_trivial d) (originCheckFunction f) η]
    simp

/-- The origin is closed in the reduced zero locus. -/
instance nearbyOriginClosedImmersion (f : MvPolynomial (Fin d) ℂ)
    (hf : MvPolynomial.aeval (0 : Fin d → ℂ) f = 0) :
    IsClosedImmersion (originCheckOrigin f hf).hom := by
  let i := (nearbyZeroInclusion (labelSpace_trivial d) (originCheckFunction f)).hom
  let nearbyOriginClosedComposite : IsClosedImmersion ((originCheckOrigin f hf).hom ≫ i) := by
    change IsClosedImmersion (nearbyOrigin_hom f hf ≫
      (nearbyZeroInclusion (labelSpace_trivial d) (originCheckFunction f)).hom)
    rw [nearbyOrigin_hom_fac, labelSpacePoint_hom]
    apply IsClosedImmersion.spec_of_surjective
    intro b
    exact ⟨MvPolynomial.C b, by simp⟩
  exact IsClosedImmersion.of_comp_isClosedImmersion _ i

local instance nearbyOriginAffineSmooth (d : ℕ) : SmoothOfRelativeDimension d (labelSpace d).toC := by
  change SmoothOfRelativeDimension d
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin d) ℂ))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  change RingHom.IsStandardSmoothOfRelativeDimension d (algebraMap ℂ (MvPolynomial (Fin d) ℂ))
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  infer_instance

private theorem nearbyOrigin_image (f : MvPolynomial (Fin d) ℂ)
    (hf : MvPolynomial.aeval (0 : Fin d → ℂ) f = 0) :
    (nearbyZeroInclusion (labelSpace_trivial d) (originCheckFunction f)).hom ''
        Set.range (originCheckOrigin f hf).hom = {(nearbyOrigin_affinePoint d).closedImage} := by
  have h : (nearbyZeroInclusion (labelSpace_trivial d) (originCheckFunction f)).hom
      ((originCheckOrigin f hf).hom (IsLocalRing.closedPoint ℂ)) =
      (nearbyOrigin_affinePoint d).closedImage :=
    congrArg (fun g : pt.scheme ⟶ (labelSpace d).scheme => g (IsLocalRing.closedPoint ℂ))
      (nearbyOrigin_hom_fac f hf)
  ext z
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    have hw : w = IsLocalRing.closedPoint ℂ := by
      change _ = (_ : PrimeSpectrum ℂ)
      exact Subsingleton.elim _ _
    rw [hw, h]
    exact Set.mem_singleton _
  · rintro rfl
    exact ⟨_, ⟨IsLocalRing.closedPoint ℂ, rfl⟩, h⟩

private theorem nearbyOrigin_closedImage_iff (x : (labelSpace d).Points 𝒪U) :
    x.closedImage = (nearbyOrigin_affinePoint d).closedImage ↔
    ∀ i, 1 < Values.vfValueHom ((labelSpaceCoords x i : 𝒪U) : VFU) := by
  constructor
  · intro hx i
    apply (mem_maximalIdeal_𝒪U_iff _).mp
    by_contra hm
    have hu : IsUnit (labelSpaceCoords x i) := IsLocalRing.notMem_maximalIdeal.mp hm
    have hopen := (labelSpace_closedImage_mem_basicOpen_iff x (MvPolynomial.X i)).mpr
      (by simpa only [MvPolynomial.aeval_X] using hu)
    rw [hx, labelSpace_closedImage_mem_basicOpen_iff, labelSpaceCoords_point,
      MvPolynomial.aeval_X] at hopen
    exact not_isUnit_zero hopen
  · intro hx
    let y := labelSpacePoint (0 : Fin d → 𝒪U)
    have hy : y.closedImage = (nearbyOrigin_affinePoint d).closedImage := by
      let φ := Algebra.ofId ℂ 𝒪U
      let p := nearbyOrigin_affinePoint d
      have hy' : y = p.baseChange φ := by
        rw [← labelSpacePoint_coords (p.baseChange φ), labelSpaceCoords_baseChange, labelSpaceCoords_point]
        apply congrArg labelSpacePoint
        funext i
        exact (map_zero φ).symm
      rw [hy']
      change p.hom (Spec.map (CommRingCat.ofHom φ.toRingHom) (IsLocalRing.closedPoint 𝒪U)) =
        p.hom (IsLocalRing.closedPoint ℂ)
      exact congrArg p.hom (Subsingleton.elim _ _)
    rw [← hy]
    apply labelSpace_closedImage_eq_of_residueCoords
    intro i
    rw [show labelSpaceCoords y i = 0 from congrFun (labelSpaceCoords_point _) i, map_zero]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr ((mem_maximalIdeal_𝒪U_iff _).mpr (hx i))

private theorem nearbyOrigin_functionValue (f : MvPolynomial (Fin d) ℂ)
    (i : Fin (labelSpaceAffineCover d).m) (x : (labelSpace d).Points 𝒪U)
    (hx : (labelSpaceAffineCover d).InChart i x) :
    (nearbyFunctionValue (originCheckFunction f) (labelSpaceAffineCover d) i x hx : VFU) =
      MvPolynomial.eval (fun k => ((labelSpaceCoords x k : 𝒪U) : VFU)) (fN ambient f) := by
  have he : nearbyFunctionValue (originCheckFunction f) (labelSpaceAffineCover d) i x hx =
      MvPolynomial.aeval (labelSpaceCoords x) f := by
    rw [nearbyFunctionValue_eq_global, ← labelSpacePoint_coords x]
    rw [labelSpacePoint_hom, labelSpaceCoords_point]
    let F := CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) (labelSpaceCoords x)).toRingHom
    have hF : (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin d) ℂ))).inv ≫
        (Spec.map F).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of 𝒪U)).hom = F := by
      rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    exact congrArg (fun g : CommRingCat.of (MvPolynomial (Fin d) ℂ) ⟶ CommRingCat.of 𝒪U => g f) hF
  rw [he]
  change ambientIntegralInclusion (MvPolynomial.aeval (labelSpaceCoords x) f) = _
  rw [← aeval_ambientIntegralInclusion, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  rfl

private theorem nearbyOrigin_integralCoords
    (i : Fin (labelSpaceAffineCover d).m) (x : (labelSpace d).Points 𝒪U)
    (hx : (labelSpaceAffineCover d).InChart i x) :
    ((labelSpaceAffineCover d).integralPointsEquiv i ⟨x, hx⟩).val.1 =
      fun k => ((labelSpaceCoords x k : 𝒪U) : VFU) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [AffineCoordinates.integralPointsEquiv_coords, labelSpaceAffineCover_coords]

private theorem nearbyOrigin_cutCarrier (f : MvPolynomial (Fin d) ℂ)
    (hf : MvPolynomial.aeval (0 : Fin d → ℂ) f = 0)
    (c : ResidueChart (nearbyZero (labelSpace_trivial d) (originCheckFunction f)))
    (hc : c.cover = nearbyZeroCoordinates (labelSpace_trivial d) (originCheckFunction f)
      (labelSpaceAffineCover d))
    (j : c.pres.index)
    (hj : (nearbyOrigin_affinePoint d).closedImage ∈
      nearbyTubeCentres (labelSpace_trivial d) (originCheckFunction f) c j) :
    let C := Set.range (originCheckOrigin f hf).hom
    let hC := locallyClosed_constructible_of_noetherian (originCheckOrigin f hf).hom.isLocallyClosed_range
    ((nearbyOrigin_cutTube (labelSpace_trivial d) (originCheckFunction f) (labelSpaceAffineCover d)
      c hc C hC).piece j).A.domain.carrier = milnorSet ambient f := by
  let a := labelSpaceAffineCover d
  let h := labelSpace_trivial d
  let F := originCheckFunction f
  let i := nearbyTubeChart h F a c hc j
  let C := Set.range (originCheckOrigin f hf).hom
  let hC := locallyClosed_constructible_of_noetherian (originCheckOrigin f hf).hom.isLocallyClosed_range
  change ((nearbyOrigin_cutTube h F a c hc C hC).piece j).A.domain.carrier = _
  ext z
  rw [nearbyOrigin_cutTube_mem_iff, nearbyOrigin_image f hf]
  constructor
  · rintro ⟨x, hx, _, hzero, hrv, hz⟩
    have hzv := (congrArg Prod.fst hz).symm.trans (nearbyOrigin_integralCoords i x hx)
    have hclose := (nearbyOrigin_closedImage_iff x).mp (Set.mem_singleton_iff.mp hzero)
    change (∀ k, 1 < Values.vfValueHom (z.1 k)) ∧
      rv 𝕌 (MvPolynomial.eval z.1 (fN ambient f)) = rv 𝕌 twistUniformizer
    rw [hzv]
    exact ⟨hclose, nearbyOrigin_functionValue f i x hx ▸ hrv⟩
  · intro hz
    let t (k : Fin d) : 𝒪U := ⟨z.1 k, (mem_𝒪U_iff _).mpr (hz.1 k).le⟩
    let x : (labelSpace d).Points 𝒪U := labelSpacePoint t
    have hx : a.InChart i x := fun _ _ => trivial
    have hcoords : labelSpaceCoords x = t := labelSpaceCoords_point t
    have hzero : x.closedImage = (nearbyOrigin_affinePoint d).closedImage :=
      (nearbyOrigin_closedImage_iff x).mpr (fun k => by rw [hcoords]; exact hz.1 k)
    have hxz : (a.integralPointsEquiv i ⟨x, hx⟩).val = z := by
      apply Prod.ext
      · rw [nearbyOrigin_integralCoords i x hx, hcoords]
      · exact Subsingleton.elim _ _
    have hxf : rv 𝕌 (nearbyFunctionValue F a i x hx : VFU) = rv 𝕌 twistUniformizer := by
      rw [nearbyOrigin_functionValue f i x hx, hcoords]
      exact hz.2
    exact ⟨x, hx, hzero.symm ▸ hj, Set.mem_singleton_iff.mpr hzero, hxf, hxz⟩

/-- The bounded nearby tube restricted to the origin gives the localized Milnor class. -/
theorem originCheck_volume (f : MvPolynomial (Fin d) ℂ)
    (hf : MvPolynomial.aeval (0 : Fin d → ℂ) f = 0)
    (a : AffineCoordinates (labelSpace d))
    (c : ResidueChart (nearbyZero (labelSpace_trivial d) (originCheckFunction f)))
    (hc : c.cover = nearbyZeroCoordinates (labelSpace_trivial d) (originCheckFunction f) a) :
    RS.ptEquiv (RS.restrict (originCheckOrigin f hf) (RS.ofK0 _
      (volB c (KVF.cls (nearbyTube (labelSpace_trivial d) (originCheckFunction f) a c hc))))) =
      algebraMap ModifiedRing Rloc (milnorClass ambient ValueGroup compatible base_nontrivial_value f) := by
  let F := originCheckFunction f
  let h := labelSpace_trivial d
  let i := originCheckOrigin f hf
  let a₀ := labelSpaceAffineCover d
  obtain ⟨c₀, hc₀⟩ := exists_nearbyResidueChart h F a₀
  let C := Set.range i.hom
  let hC := locallyClosed_constructible_of_noetherian i.hom.isLocallyClosed_range
  let Y := nearbyOrigin_cutTube h F a₀ c₀ hc₀ C hC
  have hCut : KVF.cutLabel c₀ C hC (KVF.cls (nearbyTube h F a₀ c₀ hc₀)) = KVF.cls Y :=
    KVF.cutLabel_cls c₀ C hC (nearbyTube h F a₀ c₀ hc₀)
  rw [nearbyTube_volB_indep h F a a₀ c c₀ hc hc₀,
    nearbyOrigin_pointVolume i (nearbyZero_trivial h F), hCut, nearbyOrigin_forgetTransfer,
    DiamondIntegral.Section8.Closed.remark_8_14 f]
  change algebraMap ModifiedRing Rloc (vol_b (∑ j, vfClass (Y.piece j).A)) =
    algebraMap ModifiedRing Rloc (vol_b (vfClass (forgetVF ambient.hc ambient.G (milnorObject ambient f))))
  apply congrArg (fun x => algebraMap ModifiedRing Rloc (vol_b x))
  obtain ⟨j, hj, huniq⟩ := nearbyZero_existsUnique_piece h F c₀ _
    (nearbyOrigin_vanishes f hf)
  rw [Finset.sum_eq_single j]
  · apply congrArg Algebra.GrothendieckAddGroup.of
    apply nativePositiveVFClass_bijection
    apply GammaGroundBijection.ofCarrierEq
    exact nearbyOrigin_cutCarrier f hf c₀ hc₀ j hj
  · intro k _ hkj
    apply nativeVFClass_of_empty (G := ambient.G)
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨x, _, hCentre, hCut, _, _⟩ :=
      (nearbyOrigin_cutTube_mem_iff h F a₀ c₀ hc₀ C hC k z).mp hz
    rw [nearbyOrigin_image f hf, Set.mem_singleton_iff] at hCut
    exact hkj (huniq k (hCut ▸ hCentre))
  · simp

/-- The nearby class restricted to the origin equals the localized Milnor class. -/
theorem originCheck (f : MvPolynomial (Fin d) ℂ)
    (hf : MvPolynomial.aeval (0 : Fin d → ℂ) f = 0)
    (P : TubePresentation (labelSpace d)) (hP : ∀ α i, P.b α i = 0)
    (g : ArcPolynomialRepresentatives P (originCheckFunction f))
    (hLimit : ∃ v, HasLimitM Lunit (zetaCoeff (labelSpace_trivial d) P hP (originCheckFunction f) g d) v) :
    RS.ptEquiv (RS.restrict (originCheckOrigin f hf)
      (psi (labelSpace_trivial d) P hP (originCheckFunction f) g d hLimit)) =
      algebraMap ModifiedRing Rloc (milnorClass ambient ValueGroup compatible base_nontrivial_value f) := by
  let a := labelSpaceAffineCover d
  obtain ⟨c, hc⟩ := exists_nearbyResidueChart (labelSpace_trivial d) (originCheckFunction f) a
  rw [prop23_psi (labelSpace_trivial d) P hP (originCheckFunction f) g d a c hc hLimit]
  exact originCheck_volume f hf a c hc

end AffineOrigin

end MotivicDuality.Section2
