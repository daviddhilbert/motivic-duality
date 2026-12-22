import MotivicDualitySection2.NearbyTube
import MotivicDualitySection2.BaseVolumes

/-! # Independence of nearby tubes from the chosen charts -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open FirstOrder FirstOrder.Language Opposite
open scoped AlgebraicGeometry BigOperators
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section3 DiamondIntegral.Section5 EquivariantVariety
open DiamondIntegral.Section6
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm Labelled
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4

attribute [local instance] chartAlgebra ImmersedPresentation.finite

open private nearbyFunctionValue_eq_global nearbyFunctionValue_closedImage
  nearbyTubeCentres_constructible nearbyTubeCentres_subset
  from MotivicDualitySection2.NearbyTube
open private aeval_ambientIntegralInclusion from MotivicDualitySection2.VarietyPoints

private def nearbyTubeGlobalCondition {X : Object} (f : Γ(X.scheme, ⊤))
    (x : X.Points 𝒪U) : Prop :=
  rv 𝕌 (((x.hom.appTop ≫ (Scheme.ΓSpecIso (.of 𝒪U)).hom) f : 𝒪U) : VFU) =
    rv 𝕌 twistUniformizer

section Tube

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))
variable (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f))
variable (hc : c.cover = nearbyZeroCoordinates hX f a)

private theorem nearbyTube_inChart_of_centre (j : c.pres.index) (x : X.Points 𝒪U)
    (hx : x.closedImage ∈ nearbyTubeCentres hX f c j) :
    a.InChart (nearbyTubeChart hX f a c hc j) x :=
  (a.inChart_iff_closedImage _ x).mpr (nearbyTubeCentres_subset hX f a c hc j hx)

private theorem nearbyTube_mem_iff_global (j : c.pres.index)
    (z : (rawMixedSpace (M := 𝕌) (a.n (nearbyTubeChart hX f a c hc j)) 0).Carrier) :
    z ∈ ((nearbyTube hX f a c hc).piece j).A.domain.carrier ↔
      ∃ (x : X.Points 𝒪U) (hx : a.InChart (nearbyTubeChart hX f a c hc j) x),
        x.closedImage ∈ nearbyTubeCentres hX f c j ∧ nearbyTubeGlobalCondition f x ∧
        (a.integralPointsEquiv _ ⟨x, hx⟩).val = z := by
  simpa only [nearbyTubeGlobalCondition, nearbyFunctionValue_eq_global] using
    nearbyTube_mem_iff hX f a c hc j z

end Tube

section CoordinateTransition

private abbrev NearbyTransitionDomain (n : ℕ) :=
  GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)

private theorem nearbyTransition_coords {X : Object} (a : AffineCoordinates X)
    (i : Fin a.m) (z : a.integralPoints i) :
    let x := (a.integralPointsEquiv i).symm z
    z.val.1 = a.coords i (x.val.baseChange ambientIntegralInclusion)
      (a.inChart_baseChange i x.val x.property ambientIntegralInclusion) := by
  let x := (a.integralPointsEquiv i).symm z
  let x' : {p : X.Points VFU // a.InChart i p} := ⟨x.val.baseChange ambientIntegralInclusion,
    a.inChart_baseChange i x.val x.property ambientIntegralInclusion⟩
  have he : (a.integralPointsEquiv i x).val = z.val :=
    congrArg Subtype.val ((a.integralPointsEquiv i).apply_symm_apply z)
  exact (congrArg (fun w : (rawMixedSpace (M := 𝕌) (a.n i) 0).Carrier => w.1)
    (he.symm.trans (a.integralPointsEquiv_baseChange i x))).trans (a.vfPointsEquiv_coords i x')

private theorem nearbyTransition_matches {X : Object} (a : AffineCoordinates X)
    (i : Fin a.m) (z : a.integralPoints i) (t : X.Points VFU) (ht : a.InChart i t)
    (hz : z.val.1 = a.coords i t ht) :
    ((a.integralPointsEquiv i).symm z).val.baseChange ambientIntegralInclusion = t := by
  let x := (a.integralPointsEquiv i).symm z
  let x' : {p : X.Points VFU // a.InChart i p} :=
    ⟨x.val.baseChange ambientIntegralInclusion,
      a.inChart_baseChange i x.val x.property ambientIntegralInclusion⟩
  let t' : {p : X.Points VFU // a.InChart i p} := ⟨t, ht⟩
  have hcoords : a.coords i x'.val x'.property = a.coords i t'.val t'.property :=
    (nearbyTransition_coords a i z).symm.trans hz
  have hpts : x' = t' := a.coords_injective i hcoords
  exact congrArg (fun p : {p : X.Points VFU // a.InChart i p} => p.val) hpts

private theorem nearbyTransition_coordCongr {X : Object} (b : AffineCoordinates X)
    (k : Fin b.m) (x y : X.Points 𝒪U) (hx : b.InChart k x) (hy : b.InChart k y)
    (he : x = y) :
    b.coords k (x.baseChange ambientIntegralInclusion)
      (b.inChart_baseChange k x hx ambientIntegralInclusion) =
    b.coords k (y.baseChange ambientIntegralInclusion)
      (b.inChart_baseChange k y hy ambientIntegralInclusion) := by
  subst y
  rfl

set_option maxHeartbeats 1400000 in
private def nearbyTubeTransition {X : Object} (a b : AffineCoordinates X) (i : Fin a.m)
    (k : Fin b.m) (A : NearbyTransitionDomain (a.n i)) (B : NearbyTransitionDomain (b.n k))
    (hA : A.carrier ⊆ (a.integralPoints i).carrier)
    (hB : B.carrier ⊆ (b.integralPoints k).carrier)
    (e : A ≃ B) (h : ∀ u : A, ((a.integralPointsEquiv i).symm ⟨u.val, hA u.property⟩).val =
      ((b.integralPointsEquiv k).symm ⟨(e u).val, hB (e u).property⟩).val) :
    GammaGroundBijection A B where
  bijective := e.bijective
  map.toFun := e
  map.graph_definable := by
    let G := a.vfTransitionGraph b i k
    let pack := mixedAppendMap S_base.real (a.n i) 0 (b.n k) 0
    apply ((A.prod B).definable.inter (G.definable.preimage pack)).congr
    intro z
    change ((z.1 ∈ A.carrier ∧ z.2 ∈ B.carrier) ∧
      (Fin.append z.1.1 z.2.1, Fin.append z.1.2 z.2.2) ∈ G.carrier) ↔ _
    rw [show G = a.vfTransitionGraph b i k from rfl, AffineCoordinates.mem_vfTransitionGraph_iff]
    constructor
    · rintro ⟨⟨hu, hv⟩, t, ht, ht', hl, hr⟩
      let u : A := ⟨z.1, hu⟩
      let x := (a.integralPointsEquiv i).symm ⟨z.1, hA hu⟩
      let y := (b.integralPointsEquiv k).symm ⟨z.2, hB hv⟩
      let q := (b.integralPointsEquiv k).symm ⟨(e u).val, hB (e u).property⟩
      have hleft : x.val.baseChange ambientIntegralInclusion = t := by
        apply nearbyTransition_matches a i ⟨z.1, hA hu⟩ t ht
        simpa only [Function.comp_def, Fin.append_left] using hl
      have hright : y.val.baseChange ambientIntegralInclusion = t := by
        apply nearbyTransition_matches b k ⟨z.2, hB hv⟩ t ht'
        simpa only [Function.comp_def, Fin.append_right] using hr
      have hxy : x.val = y.val := by
        apply Object.Points.baseChange_injective (X := X) (O := 𝒪U) (K := VFU)
        exact hleft.trans hright.symm
      have hqy : q = y := Subtype.ext ((h u).symm.trans hxy)
      refine ⟨u, rfl, ?_⟩
      exact congrArg Subtype.val ((b.integralPointsEquiv k).symm.injective hqy)
    · rintro ⟨u, hu, hv⟩
      change (e u).val = z.2 at hv
      rw [← hu, ← hv]
      let x := (a.integralPointsEquiv i).symm ⟨u.val, hA u.property⟩
      let y := (b.integralPointsEquiv k).symm ⟨(e u).val, hB (e u).property⟩
      have hy : b.InChart k x.val := (h u).symm ▸ y.property
      refine ⟨⟨u.property, (e u).property⟩, x.val.baseChange ambientIntegralInclusion,
        a.inChart_baseChange i x.val x.property ambientIntegralInclusion,
        b.inChart_baseChange k x.val hy ambientIntegralInclusion, ?_, ?_⟩
      · simpa only [Function.comp_def, Fin.append_left] using
          nearbyTransition_coords a i ⟨u.val, hA u.property⟩
      · simp only [Function.comp_def, Fin.append_right]
        have he := nearbyTransition_coords b k ⟨(e u).val, hB (e u).property⟩
        exact he.trans (nearbyTransition_coordCongr b k y.val x.val y.property hy (h u).symm)

private abbrev nearbyTransitionParameters {X : Object} (a : AffineCoordinates X) (i : Fin a.m)
    (A : NearbyTransitionDomain (a.n i)) (P : X.Points 𝒪U → Prop) :=
  ∀ z, z ∈ A.carrier ↔ ∃ (x : X.Points 𝒪U) (hx : a.InChart i x),
    P x ∧ (a.integralPointsEquiv i ⟨x, hx⟩).val = z

private def nearbyTransitionChartEquiv {X : Object} (a : AffineCoordinates X) (i : Fin a.m)
    (A : NearbyTransitionDomain (a.n i)) (P : X.Points 𝒪U → Prop)
    (hA : nearbyTransitionParameters a i A P) (hPa : ∀ x, P x → a.InChart i x) :
    {x : X.Points 𝒪U // P x} ≃ A := by
  let F (x : {x : X.Points 𝒪U // P x}) : A :=
    ⟨(a.integralPointsEquiv i ⟨x.val, hPa x.val x.property⟩).val,
      (hA _).mpr ⟨x.val, hPa x.val x.property, x.property, rfl⟩⟩
  apply Equiv.ofBijective F
  constructor
  · intro x y he
    apply Subtype.ext
    have he' : a.integralPointsEquiv i ⟨x.val, hPa x.val x.property⟩ =
        a.integralPointsEquiv i ⟨y.val, hPa y.val y.property⟩ :=
      Subtype.ext (congrArg (fun z : A => z.val) he)
    exact congrArg (fun p : {p : X.Points 𝒪U // a.InChart i p} => p.val)
      ((a.integralPointsEquiv i).injective he')
  · intro z
    obtain ⟨x, hx, hp, h⟩ := (hA _).mp z.property
    exact ⟨⟨x, hp⟩, Subtype.ext h⟩

private theorem nearbyTransition_subset {X : Object} (a : AffineCoordinates X) (i : Fin a.m)
    (A : NearbyTransitionDomain (a.n i)) (P : X.Points 𝒪U → Prop)
    (hA : nearbyTransitionParameters a i A P) : A.carrier ⊆ (a.integralPoints i).carrier := by
  intro z hz
  obtain ⟨x, hx, _, rfl⟩ := (hA z).mp hz
  exact (a.integralPointsEquiv i ⟨x, hx⟩).property

private theorem nearbyTransitionChartEquiv_inverse {X : Object} (a : AffineCoordinates X)
    (i : Fin a.m) (A : NearbyTransitionDomain (a.n i)) (P : X.Points 𝒪U → Prop)
    (hA : nearbyTransitionParameters a i A P) (hPa : ∀ x, P x → a.InChart i x) (z : A) :
    ((a.integralPointsEquiv i).symm ⟨z.val, nearbyTransition_subset a i A P hA z.property⟩).val =
      ((nearbyTransitionChartEquiv a i A P hA hPa).symm z).val := by
  let E := nearbyTransitionChartEquiv a i A P hA hPa
  let x := E.symm z
  have h := congrArg Subtype.val (E.apply_symm_apply z)
  change (a.integralPointsEquiv i ⟨x.val, hPa x.val x.property⟩).val = z.val at h
  have he : a.integralPointsEquiv i ⟨x.val, hPa x.val x.property⟩ =
      ⟨z.val, nearbyTransition_subset a i A P hA z.property⟩ := Subtype.ext h
  have hx := congrArg (fun p : {p : X.Points 𝒪U // a.InChart i p} => p.val)
    (congrArg (a.integralPointsEquiv i).symm he.symm)
  exact hx.trans (congrArg (fun p : {p : X.Points 𝒪U // a.InChart i p} => p.val)
    ((a.integralPointsEquiv i).symm_apply_apply ⟨x.val, hPa x.val x.property⟩))

private def nearbyTubeTransitionOfPredicate {X : Object} (a b : AffineCoordinates X) (i : Fin a.m)
    (k : Fin b.m) (A : NearbyTransitionDomain (a.n i)) (B : NearbyTransitionDomain (b.n k))
    (P : X.Points 𝒪U → Prop)
    (hA : nearbyTransitionParameters a i A P) (hB : nearbyTransitionParameters b k B P)
    (hPa : ∀ x, P x → a.InChart i x) (hPb : ∀ x, P x → b.InChart k x) :
    GammaGroundBijection A B := by
  let EA := nearbyTransitionChartEquiv a i A P hA hPa
  let EB := nearbyTransitionChartEquiv b k B P hB hPb
  let E := EA.symm.trans EB
  refine nearbyTubeTransition a b i k A B (nearbyTransition_subset a i A P hA)
    (nearbyTransition_subset b k B P hB) E (fun z => ?_)
  rw [nearbyTransitionChartEquiv_inverse a i A P hA hPa,
    nearbyTransitionChartEquiv_inverse b k B P hB hPb]
  change (EA.symm z).val = (EB.symm (EB (EA.symm z))).val
  rw [Equiv.symm_apply_apply]

private theorem nearbyTubeTransitionOfPredicate_map {X : Object} (a b : AffineCoordinates X)
    (i : Fin a.m) (k : Fin b.m) (A : NearbyTransitionDomain (a.n i)) (B : NearbyTransitionDomain (b.n k))
    (P : X.Points 𝒪U → Prop)
    (hA : nearbyTransitionParameters a i A P) (hB : nearbyTransitionParameters b k B P)
    (hPa : ∀ x, P x → a.InChart i x) (hPb : ∀ x, P x → b.InChart k x)
    (x : X.Points 𝒪U) (hx : P x) (u : A)
    (hu : (a.integralPointsEquiv i ⟨x, hPa x hx⟩).val = u.val) :
    ((nearbyTubeTransitionOfPredicate a b i k A B P hA hB hPa hPb).map u).val =
      (b.integralPointsEquiv k ⟨x, hPb x hx⟩).val := by
  let EA := nearbyTransitionChartEquiv a i A P hA hPa
  let EB := nearbyTransitionChartEquiv b k B P hB hPb
  have he : EA ⟨x, hx⟩ = u := Subtype.ext hu
  change (EB (EA.symm u)).val = _
  rw [← he, Equiv.symm_apply_apply]
  rfl

end CoordinateTransition

section TargetPartition

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))
variable (a' : AffineCoordinates X) (c c' : ResidueChart (nearbyZero hX f))
variable (hc' : c'.cover = nearbyZeroCoordinates hX f a')

private abbrev nearbyTargetPart (j : c.pres.index) (k : c'.pres.index) :=
  ((nearbyTube hX f a' c' hc').piece k).A.domain.inter
    (a'.integralReductionPoints (nearbyTubeChart hX f a' c' hc' k) (nearbyTubeCentres hX f c j)
      (nearbyTubeCentres_constructible hX f c j))

private theorem nearbyTargetPart_mem_iff (j : c.pres.index) (k : c'.pres.index)
    (x : X.Points 𝒪U) (hx : a'.InChart (nearbyTubeChart hX f a' c' hc' k) x)
    (hz : (a'.integralPointsEquiv _ ⟨x, hx⟩).val ∈
      ((nearbyTube hX f a' c' hc').piece k).A.domain.carrier) :
    (a'.integralPointsEquiv _ ⟨x, hx⟩).val ∈ (nearbyTargetPart hX f a' c c' hc' j k).carrier ↔
      x.closedImage ∈ nearbyTubeCentres hX f c j :=
  ⟨fun h => (a'.integralPointsEquiv_mem_integralReductionPoints _ _
    (nearbyTubeCentres_constructible hX f c j) ⟨x, hx⟩).mp h.2,
    fun h => ⟨hz, (a'.integralPointsEquiv_mem_integralReductionPoints _ _
      (nearbyTubeCentres_constructible hX f c j) ⟨x, hx⟩).mpr h⟩⟩

private theorem nearbyTargetPart_partition (k : c'.pres.index) :
    KLabelledVF.cls ((nearbyTube hX f a' c' hc').piece k) =
      ∑ j, KLabelledVF.cls (((nearbyTube hX f a' c' hc').piece k).restrict
        (nearbyTargetPart hX f a' c c' hc' j k) (fun _ hz => hz.1)) := by
  let Y := (nearbyTube hX f a' c' hc').piece k
  let D (j : c.pres.index) := nearbyTargetPart hX f a' c c' hc' j k
  have hs (j : c.pres.index) : (D j).carrier ⊆ Y.A.domain.carrier := fun _ hz => hz.1
  refine KLabelledVF.cls_partition Y D hs ?_ ?_
  · intro j l hjl
    apply Set.disjoint_left.mpr
    intro z hz hw
    have hz0 : z ∈ Y.A.domain.carrier := hz.1
    obtain ⟨x, hx, _, hf, rfl⟩ := (nearbyTube_mem_iff hX f a' c' hc' k z).mp hz0
    have hJ := (nearbyTargetPart_mem_iff hX f a' c c' hc' j k x hx hz0).mp hz
    have hL := (nearbyTargetPart_mem_iff hX f a' c c' hc' l k x hx hz0).mp hw
    obtain ⟨b, _, hb⟩ := nearbyZero_existsUnique_piece hX f c x.closedImage
      (nearbyFunctionValue_closedImage f a' _ hx hf)
    exact hjl ((hb j hJ).trans (hb l hL).symm)
  · refine Set.Subset.antisymm (Set.iUnion_subset hs) ?_
    intro z hz
    obtain ⟨x, hx, _, hf, rfl⟩ := (nearbyTube_mem_iff hX f a' c' hc' k z).mp hz
    obtain ⟨j, hj, _⟩ := nearbyZero_existsUnique_piece hX f c x.closedImage
      (nearbyFunctionValue_closedImage f a' _ hx hf)
    exact Set.mem_iUnion.mpr ⟨j, (nearbyTargetPart_mem_iff hX f a' c c' hc' j k x hx hz).mpr hj⟩

end TargetPartition

section RelabelLabels

set_option maxHeartbeats 1000000

attribute [local instance] Object.reduced

open private nearbyChartPull nearbyInducedCoordinates_fromSpec
  nearbyInducedCoordinates_polynomialMap from MotivicDualitySection2.NearbyTube

private theorem independencePointLift {X Y : Object} {K : Type} [Field K] [Algebra ℂ K]
    (i : Morphism X Y) [IsImmersion i.hom] (y : Y.Points K)
    (hy : y.closedImage ∈ Set.range i.hom) : ∃ x : X.Points K, x.map i = y := by
  have hr : Set.range y.hom ⊆ Set.range i.hom := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact hy
  obtain ⟨g, hg, _⟩ := reduced_immersion_lift i.hom y.hom hr
  have hC : g ≫ X.toC = Spec.map (CommRingCat.ofHom (algebraMap ℂ K)) := by
    rw [← i.overC, ← Category.assoc, hg]
    exact y.overC
  exact ⟨⟨g, hC⟩, Object.Points.ext hg⟩

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))
variable (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f))
variable (hc : c.cover = nearbyZeroCoordinates hX f a)

private abbrev independenceLabelTuple {R : Type} [CommRing R] [Algebra ℂ R]
    (j : c.pres.index) (x : X.Points R) (hx : a.InChart (nearbyTubeChart hX f a c hc j) x) :
    Fin (c.dim j) → R :=
  fun l => MvPolynomial.aeval (a.coords _ x hx) (nearbyTubePolynomials hX f a c hc j l)

private theorem independenceLabelPoint {R : Type} [CommRing R] [Algebra ℂ R]
    (j : c.pres.index) (x : X.Points R) (hx : a.InChart (nearbyTubeChart hX f a c hc j) x)
    (y : (c.pres.piece j).Points R)
    (hy : (y.map (c.pres.inclusion j)).map (nearbyZeroInclusion hX f) = x) :
    labelSpacePoint (independenceLabelTuple hX f a c hc j x hx) = y.map (c.emb j) := by
  cases c with
  | mk cover pres chart sub_chart dim fn unit emb emb_immersion emb_coords =>
    cases hc
    let i := chart j
    let b := nearbyZeroCoordinates hX f a
    let e := residueChartLift b i (pres.inclusion j).hom (sub_chart j)
    let F := Spec.map (CommRingCat.ofHom (a.eval i x hx).toRingHom)
    let pull := nearbyChartPull (nearbyZeroInclusion hX f) (a.U i)
    have hF : F = y.hom ≫ e ≫ Spec.map (CommRingCat.ofHom pull.toRingHom) := by
      apply (cancel_mono (a.affine i).fromSpec).mp
      rw [show F ≫ (a.affine i).fromSpec = x.hom from a.eval_spec i x hx, Category.assoc]
      change x.hom = y.hom ≫ e ≫
        (Spec.map ((nearbyZeroInclusion hX f).hom.app (a.U i)) ≫ (a.affine i).fromSpec)
      rw [nearbyInducedCoordinates_fromSpec, ← Category.assoc e, residueChartLift_fac]
      exact congrArg Object.Points.hom hy.symm
    let L := MvPolynomial.aeval (R := ℂ) (fun l => a.polynomialMap i (fn j l))
    let L' := MvPolynomial.aeval (R := ℂ) (fun l => b.polynomialMap i (fn j l))
    have hL : pull.comp L = L' := by
      apply MvPolynomial.algHom_ext
      intro l
      change pull (L (MvPolynomial.X l)) = L' (MvPolynomial.X l)
      rw [show L (MvPolynomial.X l) = a.polynomialMap i (fn j l) from MvPolynomial.aeval_X _ _,
        show L' (MvPolynomial.X l) = b.polynomialMap i (fn j l) from MvPolynomial.aeval_X _ _]
      exact (AlgHom.congr_fun (nearbyInducedCoordinates_polynomialMap (nearbyZeroInclusion hX f) a i)
        (fn j l)).symm
    have hEval : MvPolynomial.aeval (R := ℂ)
        (fun l => MvPolynomial.aeval (a.coords i x hx) (fn j l)) = (a.eval i x hx).comp L := by
      ext l
      simp only [L, AlgHom.comp_apply, MvPolynomial.aeval_X, a.aeval_coords]
    apply Object.Points.ext
    change (labelSpacePoint (fun l => MvPolynomial.aeval (a.coords i x hx) (fn j l))).hom =
      y.hom ≫ (emb j).hom
    rw [labelSpacePoint_hom, hEval, specMapAlgHom_comp, show Spec.map (CommRingCat.ofHom
      (a.eval i x hx).toRingHom) = F from rfl, hF, Category.assoc, Category.assoc,
      show Spec.map (CommRingCat.ofHom pull.toRingHom) ≫
        Spec.map (CommRingCat.ofHom L.toRingHom) = _ from (specMapAlgHom_comp pull L).symm, hL]
    exact congrArg (y.hom ≫ ·) (emb_coords j)

private theorem independenceLabelPoint_reduce
    (j : c.pres.index) (x : X.Points 𝒪U)
    (hx : a.InChart (nearbyTubeChart hX f a c hc j) x)
    (y : (c.pres.piece j).Points (IsLocalRing.ResidueField 𝒪U))
    (hy : (y.map (c.pres.inclusion j)).map (nearbyZeroInclusion hX f) = reduceLocalPoint x) :
    reduceLocalPoint (labelSpacePoint (independenceLabelTuple hX f a c hc j x hx)) =
      y.map (c.emb j) := by
  let i := nearbyTubeChart hX f a c hc j
  let q := IsScalarTower.toAlgHom ℂ 𝒪U (IsLocalRing.ResidueField 𝒪U)
  let hx' := a.inChart_baseChange i x hx q
  rw [← independenceLabelPoint hX f a c hc j (reduceLocalPoint x) hx' y hy]
  rw [← labelSpacePoint_coords
    (reduceLocalPoint (labelSpacePoint (independenceLabelTuple hX f a c hc j x hx)))]
  apply congrArg labelSpacePoint
  change labelSpaceCoords ((labelSpacePoint (independenceLabelTuple hX f a c hc j x hx)).baseChange q) =
    independenceLabelTuple hX f a c hc j (x.baseChange q) hx'
  rw [labelSpaceCoords_baseChange, labelSpaceCoords_point]
  funext l
  unfold independenceLabelTuple
  rw [a.coords_baseChange]
  exact MvPolynomial.comp_aeval_apply _ _ _

private theorem independenceCentreLift (j : c.pres.index) (x : X.Points 𝒪U)
    (hcentre : x.closedImage ∈ nearbyTubeCentres hX f c j) :
    ∃ y : (c.pres.piece j).Points (IsLocalRing.ResidueField 𝒪U),
      (y.map (c.pres.inclusion j)).map (nearbyZeroInclusion hX f) = reduceLocalPoint x := by
  let i := (nearbyZeroInclusion hX f).comp (c.pres.inclusion j)
  let nearbyIndependencePieceImmersion := c.pres.immersion j
  let nearbyIndependenceCentreImmersion : IsImmersion i.hom := Morphism.comp_immersion _ _
  obtain ⟨y, hy⟩ := independencePointLift i (reduceLocalPoint x)
    (by rw [reduceLocalPoint_closedImage]; exact hcentre)
  exact ⟨y, hy⟩

private theorem independenceLabelAtPoint (j : c.pres.index) (x : X.Points 𝒪U)
    (hx : a.InChart (nearbyTubeChart hX f a c hc j) x)
    (hz : (a.integralPointsEquiv _ ⟨x, hx⟩).val ∈ ((nearbyTube hX f a c hc).piece j).A.domain.carrier) :
    (((nearbyTube hX f a c hc).piece j).h ⟨_, hz⟩).val =
      fun l => rv 𝕌 ((independenceLabelTuple hX f a c hc j x hx l : 𝒪U) : VFU) := by
  rw [nearbyTube_label_atPoint hX f a c hc j x hx hz]
  funext l
  rw [aeval_ambientIntegralInclusion]
  rfl

private theorem independenceRelabelDomain (d : ResidueChart (nearbyZero hX f))
    (j : c.pres.index) (k : d.pres.index) (x : X.Points 𝒪U)
    (hx : a.InChart (nearbyTubeChart hX f a c hc j) x)
    (hz : (a.integralPointsEquiv _ ⟨x, hx⟩).val ∈ ((nearbyTube hX f a c hc).piece j).A.domain.carrier)
    (hcentre : x.closedImage ∈ nearbyTubeCentres hX f c j) :
    (((nearbyTube hX f a c hc).piece j).h ⟨_, hz⟩).val ∈
      (ResidueChart.relabelDomain (.ofMorphism (.id (nearbyZero hX f))) c d j k).carrier ↔
      x.closedImage ∈ nearbyTubeCentres hX f d k := by
  let g := PiecewiseMorphism.ofMorphism (Morphism.id (nearbyZero hX f))
  let u := labelSpacePoint (independenceLabelTuple hX f a c hc j x hx)
  have hu (l : Fin (c.dim j)) : IsUnit (labelSpaceCoords u l) := by
    simpa only [u, labelSpaceCoords_point] using
      nearbyTube_label_isUnit hX f a c hc j x hx hcentre l
  obtain ⟨y, hy⟩ := independenceCentreLift hX f c j x hcentre
  have he : u.closedImage = (c.emb j).hom y.closedImage := by
    rw [← reduceLocalPoint_closedImage u]
    exact congrArg Object.Points.closedImage (independenceLabelPoint_reduce hX f a c hc j x hx y hy)
  have hy' : ((nearbyZeroInclusion hX f).hom) ((c.pres.inclusion j).hom y.closedImage) =
      x.closedImage := by
    rw [← reduceLocalPoint_closedImage x]
    exact congrArg Object.Points.closedImage hy
  have hlabel : (((nearbyTube hX f a c hc).piece j).h ⟨_, hz⟩).val =
      fun l => rv 𝕌 ((labelSpaceCoords u l : 𝒪U) : VFU) := by
    simpa only [u, labelSpaceCoords_point] using independenceLabelAtPoint hX f a c hc j x hx hz
  rw [hlabel]
  change _ ∈ (resPoints (ResidueChart.relabelLocus g c d j k) _ _).carrier ↔ _
  rw [mem_resPoints_iff_closedImage _ _ _ u hu, he]
  constructor
  · intro h
    obtain ⟨v, w, hv, _, hw⟩ := (ResidueChart.relabelMap_graph g c d j k _
      ((ResidueChart.relabelMap g c d j k).pointMap ⟨_, h⟩)).mp ⟨h, rfl⟩
    let nearbyIndependenceLabelImmersion := c.emb_immersion j
    have hv' : v = y.closedImage := (c.emb j).hom.isEmbedding.injective hv
    have ht : (c.pres.inclusion j).hom v = (d.pres.inclusion k).hom w := by
      simpa [g, PiecewiseMorphism.pointMap_ofMorphism, Morphism.id] using hw
    exact ⟨w, (congrArg (nearbyZeroInclusion hX f).hom (ht.symm.trans
      (congrArg (c.pres.inclusion j).hom hv'))).trans hy'⟩
  · rintro ⟨w, hw⟩
    let i := (nearbyZeroInclusion hX f).hom
    have ht : (c.pres.inclusion j).hom y.closedImage = (d.pres.inclusion k).hom w :=
      i.isEmbedding.injective (hy'.trans hw.symm)
    obtain ⟨h, _⟩ := (ResidueChart.relabelMap_graph g c d j k _
      ((d.emb k).hom w)).mpr ⟨y.closedImage, w, rfl, rfl, by
        simpa [g, PiecewiseMorphism.pointMap_ofMorphism, Morphism.id] using ht⟩
    exact h

open private ResidueChart.relabelToTarget ResidueChart.relabelToSource ResidueChart.relabelToPiece
  from MotivicDualitySection2.BaseClasses

private theorem independenceAppendProjection {e e' : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (u : Fin e → R) (v : Fin e' → R) :
    let q : Fin e → ℚ := fun _ => 0
    let r : Fin e' → ℚ := fun _ => 0
    (labelSpacePoint (Fin.append u v)).hom ≫ (rationalAffineLeft q r).hom =
      (labelSpacePoint u).hom ∧
    (labelSpacePoint (Fin.append u v)).hom ≫ (rationalAffineRight q r).hom =
      (labelSpacePoint v).hom := by
  dsimp only
  constructor
  · rw [labelSpacePoint_hom]
    change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (Fin.append u v)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Fin.castAdd e')).toRingHom) = _
    rw [← specMapAlgHom_comp, labelSpacePoint_hom]
    apply congrArg (fun h : MvPolynomial _ ℂ →ₐ[ℂ] R => Spec.map (CommRingCat.ofHom h.toRingHom))
    ext l
    simp
  · rw [labelSpacePoint_hom]
    change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (Fin.append u v)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Fin.natAdd e)).toRingHom) = _
    rw [← specMapAlgHom_comp, labelSpacePoint_hom]
    apply congrArg (fun h : MvPolynomial _ ℂ →ₐ[ℂ] R => Spec.map (CommRingCat.ofHom h.toRingHom))
    ext l
    simp

private theorem independenceLabelBaseChange {e : ℕ} {R R' : Type} [CommRing R] [Algebra ℂ R]
    [CommRing R'] [Algebra ℂ R'] (b : Fin e → R) (q : R →ₐ[ℂ] R') :
    (labelSpacePoint b).baseChange q = labelSpacePoint (q ∘ b) := by
  rw [← labelSpacePoint_coords ((labelSpacePoint b).baseChange q), labelSpaceCoords_baseChange,
    labelSpaceCoords_point]

private theorem independenceRelabelGraph (a' : AffineCoordinates X)
    (d : ResidueChart (nearbyZero hX f)) (hd : d.cover = nearbyZeroCoordinates hX f a')
    (j : c.pres.index) (k : d.pres.index) (x : X.Points 𝒪U)
    (hx : a.InChart (nearbyTubeChart hX f a c hc j) x)
    (hx' : a'.InChart (nearbyTubeChart hX f a' d hd k) x)
    (hC : x.closedImage ∈ nearbyTubeCentres hX f c j)
    (hD : x.closedImage ∈ nearbyTubeCentres hX f d k) :
    (labelSpacePoint (Fin.append (independenceLabelTuple hX f a c hc j x hx)
      (independenceLabelTuple hX f a' d hd k x hx'))).closedImage ∈
      residueGraphLocus (ResidueChart.relabelMap (.ofMorphism (.id (nearbyZero hX f))) c d j k) := by
  let S := nearbyZero hX f
  let g := PiecewiseMorphism.ofMorphism (Morphism.id S)
  let m := ResidueChart.relabelMap g c d j k
  let K := IsLocalRing.ResidueField 𝒪U
  let q := IsScalarTower.toAlgHom ℂ 𝒪U K
  let b := independenceLabelTuple hX f a c hc j x hx
  let b' := independenceLabelTuple hX f a' d hd k x hx'
  obtain ⟨y, hy⟩ := independenceCentreLift hX f c j x hC
  obtain ⟨w, hw⟩ := independenceCentreLift hX f d k x hD
  have he : y.map (c.pres.inclusion j) = w.map (d.pres.inclusion k) := by
    apply Object.Points.ext
    exact (cancel_mono (nearbyZeroInclusion hX f).hom).mp (congrArg Object.Points.hom (hy.trans hw.symm))
  have hyw : (c.pres.inclusion j).hom y.closedImage = (d.pres.inclusion k).hom w.closedImage :=
    congrArg Object.Points.closedImage he
  obtain ⟨hmem, _⟩ := (ResidueChart.relabelMap_graph g c d j k _
    ((d.emb k).hom w.closedImage)).mpr ⟨y.closedImage, w.closedImage, rfl, rfl, by
      simpa [g, PiecewiseMorphism.pointMap_ofMorphism, Morphism.id] using hyw⟩
  obtain ⟨p, t, ht⟩ := Set.mem_iUnion.mp hmem
  let nearbyIndependenceRelabelImmersion := m.immersion p
  obtain ⟨v, hv⟩ := independencePointLift (m.inclusion p) (y.map (c.emb j)) ⟨t, ht⟩
  let uL := ResidueChart.relabelToSource g c d j k p
  let uR := ResidueChart.relabelToPiece g c d j k p
  have hvL : v.map uL = y := by
    let nearbyIndependenceSourceLabelImmersion := c.emb_immersion j
    apply Object.Points.ext
    exact (cancel_mono (c.emb j).hom).mp (congrArg Object.Points.hom hv)
  have hcomm : uL.hom ≫ (c.pres.inclusion j).hom = uR.hom ≫ (d.pres.inclusion k).hom := by
    let ℓ := pullbackFst (ResidueChart.relabelToTarget g c j p) (d.pres.inclusion k)
    change (ℓ.hom ≫ (pullbackFst (c.pres.inclusion j) (g.inclusion p)).hom) ≫
      (c.pres.inclusion j).hom = _
    rw [Category.assoc, pullback_comm (c.pres.inclusion j) (g.inclusion p), ← Category.assoc]
    exact pullback_comm (ResidueChart.relabelToTarget g c j p) (d.pres.inclusion k)
  have hvR : v.map uR = w := by
    let nearbyIndependenceTargetPieceImmersion := d.pres.immersion k
    apply Object.Points.ext
    apply (cancel_mono (d.pres.inclusion k).hom).mp
    change (v.hom ≫ uR.hom) ≫ (d.pres.inclusion k).hom = _
    rw [Category.assoc, ← hcomm, ← Category.assoc]
    exact congrArg (fun t => t ≫ (c.pres.inclusion j).hom) (congrArg Object.Points.hom hvL) |>.trans
      (congrArg Object.Points.hom he)
  have hvR' : v.map (m.map p) = w.map (d.emb k) := by
    exact congrArg (fun t => t.map (d.emb k)) hvR
  have hqL : labelSpacePoint (q ∘ b) = y.map (c.emb j) :=
    (independenceLabelBaseChange b q).symm.trans
      (independenceLabelPoint_reduce hX f a c hc j x hx y hy)
  have hqR : labelSpacePoint (q ∘ b') = w.map (d.emb k) :=
    (independenceLabelBaseChange b' q).symm.trans
      (independenceLabelPoint_reduce hX f a' d hd k x hx' w hw)
  let l : Fin (c.dim j) → ℚ := fun _ => 0
  let r : Fin (d.dim k) → ℚ := fun _ => 0
  let F := rationalAffinePair l r (m.inclusion p) (m.map p)
  have hp : (labelSpacePoint (Fin.append (q ∘ b) (q ∘ b'))).hom = (v.map F).hom := by
    apply rationalAffine_product_hom_ext l r
    · rw [(independenceAppendProjection (q ∘ b) (q ∘ b')).1, hqL]
      change _ = (v.hom ≫ rationalAffinePairMap l r (m.inclusion p) (m.map p)) ≫
        (rationalAffineLeft l r).hom
      rw [Category.assoc, rationalAffinePairMap_fst]
      exact congrArg Object.Points.hom hv.symm
    · rw [(independenceAppendProjection (q ∘ b) (q ∘ b')).2, hqR]
      change _ = (v.hom ≫ rationalAffinePairMap l r (m.inclusion p) (m.map p)) ≫
        (rationalAffineRight l r).hom
      rw [Category.assoc, rationalAffinePairMap_snd]
      exact congrArg Object.Points.hom hvR'.symm
  have happ : q ∘ Fin.append b b' = Fin.append (q ∘ b) (q ∘ b') := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro l <;> simp
  have hred : reduceLocalPoint (labelSpacePoint (Fin.append b b')) =
      labelSpacePoint (Fin.append (q ∘ b) (q ∘ b')) := by
    change (labelSpacePoint (Fin.append b b')).baseChange q = _
    rw [independenceLabelBaseChange, happ]
  refine Set.mem_iUnion.mpr ⟨p, v.closedImage, ?_⟩
  change (v.map F).closedImage = (labelSpacePoint (Fin.append b b')).closedImage
  rw [← reduceLocalPoint_closedImage (labelSpacePoint (Fin.append b b')), hred]
  exact congrArg (fun h => h (IsLocalRing.closedPoint K)) hp.symm

private theorem independenceRelabelLabel (a' : AffineCoordinates X)
    (d : ResidueChart (nearbyZero hX f)) (hd : d.cover = nearbyZeroCoordinates hX f a')
    (j : c.pres.index) (k : d.pres.index) (x : X.Points 𝒪U)
    (hx : a.InChart (nearbyTubeChart hX f a c hc j) x)
    (hx' : a'.InChart (nearbyTubeChart hX f a' d hd k) x)
    (hz : (a.integralPointsEquiv _ ⟨x, hx⟩).val ∈ ((nearbyTube hX f a c hc).piece j).A.domain.carrier)
    (hz' : (a'.integralPointsEquiv _ ⟨x, hx'⟩).val ∈ ((nearbyTube hX f a' d hd).piece k).A.domain.carrier)
    (hC : x.closedImage ∈ nearbyTubeCentres hX f c j)
    (hD : x.closedImage ∈ nearbyTubeCentres hX f d k)
    (ha : (((nearbyTube hX f a c hc).piece j).h ⟨_, hz⟩).val ∈
      (ResidueChart.relabelDomain (.ofMorphism (.id (nearbyZero hX f))) c d j k).carrier) :
    (ResidueChart.relabelLabels (.ofMorphism (.id (nearbyZero hX f))) c d j k ⟨_, ha⟩).val =
      (((nearbyTube hX f a' d hd).piece k).h ⟨_, hz'⟩).val := by
  let g := PiecewiseMorphism.ofMorphism (Morphism.id (nearbyZero hX f))
  let m := ResidueChart.relabelMap g c d j k
  let b := independenceLabelTuple hX f a c hc j x hx
  let b' := independenceLabelTuple hX f a' d hd k x hx'
  let z := labelSpacePoint (Fin.append b b')
  change (resMap _ _ _ _ m _ ⟨_, ha⟩).val = _
  rw [resMap_graph_iff]
  change Fin.append (((nearbyTube hX f a c hc).piece j).h ⟨_, hz⟩).val
    (((nearbyTube hX f a' d hd).piece k).h ⟨_, hz'⟩).val ∈ (resPoints (residueGraphLocus m) _ _).carrier
  rw [independenceLabelAtPoint hX f a c hc j x hx hz,
    independenceLabelAtPoint hX f a' d hd k x hx' hz']
  have hab : Fin.append (fun l => rv 𝕌 ((b l : 𝒪U) : VFU))
      (fun l => rv 𝕌 ((b' l : 𝒪U) : VFU)) =
      fun l => rv 𝕌 ((labelSpaceCoords z l : 𝒪U) : VFU) := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro l <;> simp [z]
  rw [hab]
  apply (mem_resPoints_iff_closedImage _ _ _ z ?_).mpr
  · exact independenceRelabelGraph hX f a c hc a' d hd j k x hx hx' hC hD
  · intro i
    rw [show labelSpaceCoords z = Fin.append b b' from labelSpaceCoords_point _]
    refine Fin.addCases ?_ ?_ i
    · intro l
      rw [Fin.append_left]
      exact nearbyTube_label_isUnit hX f a c hc j x hx hC l
    · intro l
      rw [Fin.append_right]
      exact nearbyTube_label_isUnit hX f a' d hd k x hx' hD l

end RelabelLabels

section Compare

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))
variable (a a' : AffineCoordinates X) (c c' : ResidueChart (nearbyZero hX f))
variable (hc : c.cover = nearbyZeroCoordinates hX f a)
variable (hc' : c'.cover = nearbyZeroCoordinates hX f a')

private abbrev nearbyTubeIdentity :=
  PiecewiseMorphism.ofMorphism (Morphism.id (nearbyZero hX f))

private abbrev nearbyTubeRelabelDomain (j : c.pres.index) (k : c'.pres.index) :=
  (ResidueChart.relabelDomain (nearbyTubeIdentity hX f) c c' j k).toGammaGroundDefSet

private abbrev nearbyTubeRelabelMap (j : c.pres.index) (k : c'.pres.index) :=
  ResidueChart.relabelLabels (nearbyTubeIdentity hX f) c c' j k

private abbrev nearbySourcePart (j : c.pres.index) (k : c'.pres.index) :=
  ((nearbyTube hX f a c hc).piece j).partialRelabel (nearbyTubeRelabelMap hX f c c' j k)

private def nearbyTubeCommonCondition (j : c.pres.index) (k : c'.pres.index) (x : X.Points 𝒪U) :
    Prop :=
  x.closedImage ∈ nearbyTubeCentres hX f c j ∧ x.closedImage ∈ nearbyTubeCentres hX f c' k ∧
    nearbyTubeGlobalCondition f x

private theorem nearbySourcePart_mem_iff_common (j : c.pres.index) (k : c'.pres.index)
    (z : (rawMixedSpace (M := 𝕌) (a.n (nearbyTubeChart hX f a c hc j)) 0).Carrier) :
    z ∈ (nearbySourcePart hX f a c c' hc j k).A.domain.carrier ↔
      ∃ (x : X.Points 𝒪U) (hx : a.InChart (nearbyTubeChart hX f a c hc j) x),
        nearbyTubeCommonCondition hX f c c' j k x ∧
          (a.integralPointsEquiv _ ⟨x, hx⟩).val = z := by
  let Y := (nearbyTube hX f a c hc).piece j
  change (∃ y : Y.A.domain, y.val = z ∧
    (Y.h y).val ∈ (nearbyTubeRelabelDomain hX f c c' j k).carrier) ↔ _
  constructor
  · rintro ⟨y, rfl, hy⟩
    obtain ⟨x, hx, hj, hf, he⟩ :=
      (nearbyTube_mem_iff_global hX f a c hc j y.val).mp y.property
    have hz : (a.integralPointsEquiv _ ⟨x, hx⟩).val ∈ Y.A.domain.carrier := he.symm ▸ y.property
    have hy' : (⟨_, hz⟩ : Y.A.domain) = y := Subtype.ext he
    have hk := (independenceRelabelDomain hX f a c hc c' j k x hx hz hj).mp
      (hy'.symm ▸ hy)
    exact ⟨x, hx, ⟨hj, hk, hf⟩, he⟩
  · rintro ⟨x, hx, ⟨hj, hk, hf⟩, rfl⟩
    have hz := (nearbyTube_mem_iff_global hX f a c hc j _).mpr ⟨x, hx, hj, hf, rfl⟩
    exact ⟨⟨_, hz⟩, rfl, (independenceRelabelDomain hX f a c hc c' j k x hx hz hj).mpr hk⟩

private theorem nearbyTargetPart_mem_iff_common (j : c.pres.index) (k : c'.pres.index)
    (z : (rawMixedSpace (M := 𝕌) (a'.n (nearbyTubeChart hX f a' c' hc' k)) 0).Carrier) :
    z ∈ (nearbyTargetPart hX f a' c c' hc' j k).carrier ↔
      ∃ (x : X.Points 𝒪U) (hx : a'.InChart (nearbyTubeChart hX f a' c' hc' k) x),
        nearbyTubeCommonCondition hX f c c' j k x ∧
          (a'.integralPointsEquiv _ ⟨x, hx⟩).val = z := by
  constructor
  · intro hz
    have hz' : z ∈ ((nearbyTube hX f a' c' hc').piece k).A.domain.carrier := hz.1
    obtain ⟨x, hx, hk, hf, rfl⟩ := (nearbyTube_mem_iff_global hX f a' c' hc' k z).mp hz'
    have hj := (nearbyTargetPart_mem_iff hX f a' c c' hc' j k x hx hz').mp hz
    exact ⟨x, hx, ⟨hj, hk, hf⟩, rfl⟩
  · rintro ⟨x, hx, ⟨hj, hk, hf⟩, rfl⟩
    have hz := (nearbyTube_mem_iff_global hX f a' c' hc' k _).mpr ⟨x, hx, hk, hf, rfl⟩
    exact (nearbyTargetPart_mem_iff hX f a' c c' hc' j k x hx hz).mpr hj

private def nearbyTubePieceIso (j : c.pres.index) (k : c'.pres.index) :
    LabelledVFIso (nearbySourcePart hX f a c c' hc j k)
      (((nearbyTube hX f a' c' hc').piece k).restrict
        (nearbyTargetPart hX f a' c c' hc' j k) (fun _ hz => hz.1)) := by
  let i := nearbyTubeChart hX f a c hc j
  let i' := nearbyTubeChart hX f a' c' hc' k
  let U := (nearbyTube hX f a c hc).piece j
  let V := (nearbyTube hX f a' c' hc').piece k
  let A := (nearbySourcePart hX f a c c' hc j k).A.domain
  let B := nearbyTargetPart hX f a' c c' hc' j k
  let P := nearbyTubeCommonCondition hX f c c' j k
  let hA := nearbySourcePart_mem_iff_common hX f a c c' hc j k
  let hB := nearbyTargetPart_mem_iff_common hX f a' c c' hc' j k
  let hin (x : X.Points 𝒪U) (h : P x) := nearbyTube_inChart_of_centre hX f a c hc j x h.1
  let hin' (x : X.Points 𝒪U) (h : P x) := nearbyTube_inChart_of_centre hX f a' c' hc' k x h.2.1
  let bij := nearbyTubeTransitionOfPredicate a a' i i' A B P hA hB hin hin'
  refine ⟨bij, ?_⟩
  intro u
  obtain ⟨x, hx, hp, hu⟩ := (hA u.val).mp u.property
  let hx' := hin' x hp
  have hv := nearbyTubeTransitionOfPredicate_map a a' i i' A B P hA hB hin hin' x hp u hu
  have hz : (a.integralPointsEquiv i ⟨x, hx⟩).val ∈ U.A.domain.carrier :=
    (nearbyTube_mem_iff_global hX f a c hc j _).mpr ⟨x, hx, hp.1, hp.2.2, rfl⟩
  have hz' : (a'.integralPointsEquiv i' ⟨x, hx'⟩).val ∈ V.A.domain.carrier :=
    (nearbyTube_mem_iff_global hX f a' c' hc' k _).mpr ⟨x, hx', hp.2.1, hp.2.2, rfl⟩
  have hl := (independenceRelabelDomain hX f a c hc c' j k x hx hz hp.1).mpr hp.2.1
  have he : (⟨(bij.map u).val, (bij.map u).property.1⟩ : V.A.domain) = ⟨_, hz'⟩ :=
    Subtype.ext hv
  apply Subtype.ext
  change (V.h ⟨(bij.map u).val, (bij.map u).property.1⟩).val =
    ((nearbySourcePart hX f a c c' hc j k).h u).val
  rw [he, LabelledVFObject.partialRelabel_label U (nearbyTubeRelabelMap hX f c c' j k)
    u ⟨_, hz⟩ hu ⟨_, hl⟩ rfl]
  exact (independenceRelabelLabel hX f a c hc a' c' hc' j k x hx hx' hz hz' hp.1 hp.2.1 hl).symm

/-- The labelled nearby tube class is independent of the adapted coordinates and residue chart. -/
theorem nearbyTube_chartEquiv :
    KVF.chartEquiv c c' (KVF.cls (nearbyTube hX f a c hc)) =
      KVF.cls (nearbyTube hX f a' c' hc') := by
  funext k
  change KVF.relabel (Morphism.id _) c c' (KVF.cls (nearbyTube hX f a c hc)) k =
    KLabelledVF.cls ((nearbyTube hX f a' c' hc').piece k)
  rw [KVF.relabel_cls, nearbyTargetPart_partition hX f a' c c' hc' k]
  exact Finset.sum_congr rfl fun j _ =>
    KLabelledVF.cls_iso (nearbyTubePieceIso hX f a a' c c' hc hc' j k)

/-- The bounded volume of the nearby tube is independent of the adapted coordinates and residue chart. -/
theorem nearbyTube_volB_indep :
    volB c (KVF.cls (nearbyTube hX f a c hc)) = volB c' (KVF.cls (nearbyTube hX f a' c' hc')) := by
  rw [← nearbyTube_chartEquiv hX f a a' c c' hc hc', volB_chartEquiv]

/-- The geometric volume of the nearby tube is independent of the adapted coordinates and residue chart. -/
theorem nearbyTube_volG_indep :
    volG c (KVF.cls (nearbyTube hX f a c hc)) = volG c' (KVF.cls (nearbyTube hX f a' c' hc')) := by
  rw [← nearbyTube_chartEquiv hX f a a' c c' hc hc', volG_chartEquiv]

end Compare

end MotivicDuality.Section2
