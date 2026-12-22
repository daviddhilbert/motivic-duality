import MotivicDualitySection2.SmoothTubeBounded

/-! # Labelled nearby tubes -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open FirstOrder FirstOrder.Language Opposite
open scoped AlgebraicGeometry
open DiamondIntegral.Section2 (rv vfValue)
open DiamondIntegral.Section3 DiamondIntegral.Section5 EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal (ambientComplexFieldHom)
open DiamondIntegral.Section6
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm Labelled
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4

attribute [local instance] chartAlgebra

section ZeroLocus

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))

private theorem nearbyZeroClosed : IsClosed (↑(X.scheme.basicOpen f) : Set X.scheme)ᶜ :=
  (X.scheme.basicOpen f).isOpen.isClosed_compl

/-- The reduced zero locus of a global regular function. -/
def nearbyZero : Object :=
  subsetObject X (↑(X.scheme.basicOpen f) : Set X.scheme)ᶜ
    (nearbyZeroClosed f).isLocallyClosed (hX.invariant _)

/-- The inclusion of the reduced zero locus in the ambient variety. -/
def nearbyZeroInclusion : Morphism (nearbyZero hX f) X :=
  subsetInclusion X (↑(X.scheme.basicOpen f) : Set X.scheme)ᶜ
    (nearbyZeroClosed f).isLocallyClosed (hX.invariant _)

/-- The range of the inclusion consists of the zeros of the regular function. -/
theorem nearbyZeroInclusion_range :
    Set.range (nearbyZeroInclusion hX f).hom = (↑(X.scheme.basicOpen f) : Set X.scheme)ᶜ :=
  subsetInclusion_range _ _ _ _

/-- The reduced zero locus is closed in the ambient variety. -/
instance nearbyZeroInclusion_isClosedImmersion :
    IsClosedImmersion (nearbyZeroInclusion hX f).hom := by
  have h : IsImmersion (nearbyZeroInclusion hX f).hom := subsetInclusion_immersion _ _ _ _
  exact IsClosedImmersion.of_isPreimmersion _ ((nearbyZeroInclusion_range hX f).symm ▸
    nearbyZeroClosed f)

/-- The reduced zero locus inherits the trivial action of the ambient variety. -/
theorem nearbyZero_trivial : TrivialAction (nearbyZero hX f) := by
  intro g
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  apply (cancel_mono (nearbyZeroInclusion hX f).hom).mp
  rw [(nearbyZeroInclusion hX f).equivariant g, hX g]
  simp

/-- Each point of the ambient zero locus lies in exactly one residue piece. -/
theorem nearbyZero_existsUnique_piece (c : ResidueChart (nearbyZero hX f))
    (x : X.scheme) (hx : x ∉ X.scheme.basicOpen f) :
    ∃! j : c.pres.index, x ∈ Set.range ((c.pres.inclusion j).hom ≫ (nearbyZeroInclusion hX f).hom) := by
  obtain ⟨y, rfl⟩ := (nearbyZeroInclusion_range hX f).symm.subset hx
  let i := (nearbyZeroInclusion hX f).hom
  obtain ⟨j, ⟨z, hz⟩, huniq⟩ := (c.pres.partition y).mp (Set.mem_univ y)
  refine ⟨j, ⟨z, ?_⟩, ?_⟩
  · rw [Scheme.Hom.comp_apply, hz]
  · rintro k ⟨w, hw⟩
    apply huniq k
    refine ⟨w, i.isClosedEmbedding.injective ?_⟩
    rw [Scheme.Hom.comp_apply] at hw
    exact hw

end ZeroLocus

section InducedCoordinates

variable {X S : Object} (i : Morphism S X)

private def nearbyChartPull (U : X.scheme.Opens) :
    Γ(X.scheme, U) →ₐ[ℂ] Γ(S.scheme, i.hom ⁻¹ᵁ U) where
  toRingHom := (i.hom.app U).hom
  commutes' r := by
    have h :
        X.toC.appLE ⊤ U (by simp) ≫ i.hom.app U =
          S.toC.appLE ⊤ (i.hom ⁻¹ᵁ U) (by simp) := by
      rw [← i.hom.appLE_eq_app, Scheme.Hom.appLE_comp_appLE, i.overC]
    exact DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom
        (show chartToC X U ≫ i.hom.app U = chartToC S (i.hom ⁻¹ᵁ U) by
          simp only [chartToC, Category.assoc, h])) r

private abbrev nearbyInducedCoordinates [IsClosedImmersion i.hom] (a : AffineCoordinates X) :
    AffineCoordinates S where
  m := a.m
  U j := i.hom ⁻¹ᵁ a.U j
  affine j := (a.affine j).preimage i.hom
  cover s := a.cover (i.hom s)
  n := a.n
  coord j k := nearbyChartPull i (a.U j) (a.coord j k)
  generates j := by
    have h : MvPolynomial.aeval (R := ℂ) (fun k =>
        nearbyChartPull i (a.U j) (a.coord j k)) =
        (nearbyChartPull i (a.U j)).comp (a.polynomialMap j) := by
      ext k
      simp [AffineCoordinates.polynomialMap]
    rw [h]
    exact (i.hom.app_surjective (a.U j) (a.affine j)).comp (a.generates j)

private theorem nearbyInducedCoordinates_polynomialMap [IsClosedImmersion i.hom]
    (a : AffineCoordinates X) (j : Fin a.m) :
    (nearbyInducedCoordinates i a).polynomialMap j =
      (nearbyChartPull i (a.U j)).comp (a.polynomialMap j) := by
  ext l
  simp [nearbyInducedCoordinates, AffineCoordinates.polynomialMap]

private theorem nearbyInducedCoordinates_fromSpec [IsClosedImmersion i.hom]
    (a : AffineCoordinates X) (j : Fin a.m) :
    Spec.map (i.hom.app (a.U j)) ≫ (a.affine j).fromSpec =
      ((nearbyInducedCoordinates i a).affine j).fromSpec ≫ i.hom := by
  rw [← i.hom.appLE_eq_app]
  exact IsAffineOpen.SpecMap_appLE_fromSpec i.hom (a.affine j)
    ((nearbyInducedCoordinates i a).affine j) le_rfl

private theorem nearbyInducedCoordinates_inChart [IsClosedImmersion i.hom]
    (a : AffineCoordinates X) (j : Fin a.m) {R : Type} [CommRing R] [Algebra ℂ R]
    (x : S.Points R) :
    (nearbyInducedCoordinates i a).InChart j x ↔ a.InChart j (x.map i) := by
  simp only [AffineCoordinates.InChart, Set.range_subset_iff,
    Object.Points.map, Scheme.Hom.comp_apply]
  rfl

private theorem nearbyInducedCoordinates_eval [IsClosedImmersion i.hom]
    (a : AffineCoordinates X) (j : Fin a.m) {R : Type} [CommRing R] [Algebra ℂ R] (x : S.Points R)
    (hx : (nearbyInducedCoordinates i a).InChart j x) :
    ((nearbyInducedCoordinates i a).eval j x hx).comp (nearbyChartPull i (a.U j)) =
      a.eval j (x.map i) ((nearbyInducedCoordinates_inChart i a j x).mp hx) := by
  apply specMapAlgHom_injective
  apply (cancel_mono (a.affine j).fromSpec).mp
  change Spec.map (CommRingCat.ofHom
    (((nearbyInducedCoordinates i a).eval j x hx).comp (nearbyChartPull i (a.U j))).toRingHom) ≫
      (a.affine j).fromSpec = Spec.map (CommRingCat.ofHom
        (a.eval j (x.map i) ((nearbyInducedCoordinates_inChart i a j x).mp hx)).toRingHom) ≫
          (a.affine j).fromSpec
  rw [specMapAlgHom_comp, Category.assoc]
  change (Spec.map (CommRingCat.ofHom (((nearbyInducedCoordinates i a).eval j x hx).toRingHom)) ≫
    Spec.map (i.hom.app (a.U j)) ≫ (a.affine j).fromSpec) = _
  rw [nearbyInducedCoordinates_fromSpec i a j, ← Category.assoc,
    AffineCoordinates.eval_spec, AffineCoordinates.eval_spec]
  rfl

end InducedCoordinates

section ZeroCoordinates

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)

/-- Pull back the affine cover and its coordinate generators to the reduced zero locus. -/
abbrev nearbyZeroCoordinates : AffineCoordinates (nearbyZero hX f) :=
  nearbyInducedCoordinates (nearbyZeroInclusion hX f) a

/-- An ambient affine chart and its restriction contain the same points of the zero locus. -/
theorem nearbyZeroCoordinates_inChart (j : Fin a.m) {R : Type} [CommRing R] [Algebra ℂ R]
    (x : (nearbyZero hX f).Points R) :
    (nearbyZeroCoordinates hX f a).InChart j x ↔ a.InChart j (x.map (nearbyZeroInclusion hX f)) :=
  nearbyInducedCoordinates_inChart _ a j x

/-- The restricted coordinate values are the ambient coordinate values on the zero locus. -/
theorem nearbyZeroCoordinates_coords (j : Fin a.m) {R : Type} [CommRing R] [Algebra ℂ R]
    (x : (nearbyZero hX f).Points R) (hx : (nearbyZeroCoordinates hX f a).InChart j x) :
    (nearbyZeroCoordinates hX f a).coords j x hx =
      a.coords j (x.map (nearbyZeroInclusion hX f))
        ((nearbyZeroCoordinates_inChart hX f a j x).mp hx) := by
  funext k
  exact AlgHom.congr_fun (nearbyInducedCoordinates_eval _ a j x hx) (a.coord j k)

/-- The reduced zero locus has a residue chart subordinate to the ambient coordinates. -/
theorem exists_nearbyResidueChart :
    ∃ c : ResidueChart (nearbyZero hX f), c.cover = nearbyZeroCoordinates hX f a :=
  exists_residueChart _ (nearbyZero_trivial hX f) _

end ZeroCoordinates

section FunctionValue

open DiamondIntegral.Section8.Milnor (piV pi_named tN_mem value_add_gt)
open DiamondIntegral.Section8.PuiseuxValues (one_lt_uniformizerValue)
open private ambientPolynomialCode_definable ambientPolynomialCode_eq
  aeval_ambientIntegralInclusion from MotivicDualitySection2.VarietyPoints

private def nearbyFunctionRestriction {X : Object} (f : Γ(X.scheme, ⊤))
    (a : AffineCoordinates X) (i : Fin a.m) : Γ(X.scheme, a.U i) :=
  X.scheme.presheaf.map (homOfLE (le_top : a.U i ≤ ⊤)).op f

/-- Evaluate a global regular function at an integral point using an affine chart. -/
def nearbyFunctionValue {X : Object} (f : Γ(X.scheme, ⊤))
    (a : AffineCoordinates X) (i : Fin a.m) (x : X.Points 𝒪U)
    (hx : a.InChart i x) : 𝒪U :=
  a.eval i x hx (nearbyFunctionRestriction f a i)

private theorem nearbyFunctionValue_eq_global {X : Object} (f : Γ(X.scheme, ⊤))
    (a : AffineCoordinates X) (i : Fin a.m) (x : X.Points 𝒪U)
    (hx : a.InChart i x) :
    nearbyFunctionValue f a i x hx =
      (x.hom.appTop ≫ (Scheme.ΓSpecIso (.of 𝒪U)).hom) f := by
  unfold nearbyFunctionValue nearbyFunctionRestriction
  have he := RingHom.congr_fun (a.eval_toRingHom i x hx)
    (X.scheme.presheaf.map (homOfLE (le_top : a.U i ≤ ⊤)).op f)
  change a.eval i x hx (X.scheme.presheaf.map (homOfLE (le_top : a.U i ≤ ⊤)).op f) =
    (x.hom.appLE (a.U i) ⊤ (a.inChart_top i x hx) ≫
    (Scheme.ΓSpecIso (.of 𝒪U)).hom)
      (X.scheme.presheaf.map (homOfLE (le_top : a.U i ≤ ⊤)).op f) at he
  rw [he, ← CommRingCat.comp_apply, ← Category.assoc, Scheme.Hom.map_appLE]
  rfl

private abbrev nearbyTubeRadius : GammaU := piV ambient

private theorem nearbyTubeRadius_gt_one :
    (1 : Values.GammaTop (M := 𝕌)) < nearbyTubeRadius.val :=
  one_lt_uniformizerValue ambient

private theorem nearbyTubeRadius_named :
    (ambient.G.real : Set 𝕌).Definable LRV
      {z : Fin 1 → 𝕌 | z 0 ∈ Values.gammaPullback {nearbyTubeRadius}} :=
  pi_named ambient _ Set.Subset.rfl

private theorem nearbyFunctionValue_closedImage {X : Object} (f : Γ(X.scheme, ⊤))
    (a : AffineCoordinates X) (i : Fin a.m) {x : X.Points 𝒪U} (hx : a.InChart i x)
    (hrv : rv 𝕌 (nearbyFunctionValue f a i x hx : VFU) = rv 𝕌 twistUniformizer) :
    x.closedImage ∉ X.scheme.basicOpen f := by
  let g := nearbyFunctionRestriction f a i
  have hv : Values.vfValueHom ((a.eval i x hx g : 𝒪U) : VFU) = nearbyTubeRadius.val :=
    congrArg Values.vrv hrv
  have hm : a.eval i x hx g ∈ IsLocalRing.maximalIdeal 𝒪U := by
    apply (mem_maximalIdeal_𝒪U_iff _).mpr
    rw [hv]
    exact nearbyTubeRadius_gt_one
  intro h
  have hg : X.scheme.basicOpen g = a.U i ⊓ X.scheme.basicOpen f :=
    X.scheme.basicOpen_res f (homOfLE (le_top : a.U i ≤ ⊤)).op
  have hop : x.closedImage ∈ X.scheme.basicOpen g := by
    rw [hg]
    exact ⟨hx (Set.mem_range_self _), h⟩
  obtain ⟨p, hp⟩ := a.polynomialMap_surjective i g
  rw [← hp] at hop
  apply (IsLocalRing.notMem_maximalIdeal.mpr ?_) hm
  rw [← hp, ← AlgHom.comp_apply, ← a.aeval_coords]
  exact (a.closedImage_mem_basicOpen_iff i x hx p).mp hop

private theorem nearbyPolynomialRV_definable {n : ℕ} (H : MvPolynomial (Fin n) ℂ) :
    (rawMixedSpace (M := 𝕌) n 0).Definable S_base.real
      {u | rv 𝕌 (MvPolynomial.aeval u.1 H : VFU) = rv 𝕌 twistUniformizer} := by
  have ht : S_base.real.DefinableFun LRV (fun _ : Fin n ⊕ Fin 0 → 𝕌 => twistUniformizer.val) :=
    LRV.definableFun_const _ (tN_mem ambient)
  have h := (rv_scalarCode_definable (ambientPolynomialCode_definable H)).ofPred_eq
    (rv_scalarCode_definable ht)
  convert mixedValues_preimage_definable _ h using 1
  ext u
  simp only [Set.mem_ofPred_eq, ambientPolynomialCode_eq]
  exact Subtype.ext_iff

private def nearbyFunctionPolynomial {X : Object} (f : Γ(X.scheme, ⊤))
    (a : AffineCoordinates X) (i : Fin a.m) : MvPolynomial (Fin (a.n i)) ℂ :=
  (a.polynomialMap_surjective i (nearbyFunctionRestriction f a i)).choose

private def nearbyFunctionLocus {X : Object} (f : Γ(X.scheme, ⊤))
    (a : AffineCoordinates X) (i : Fin a.m) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (a.n i) 0) :=
  ⟨_, GammaGroundDefinable.of_real (nearbyPolynomialRV_definable (nearbyFunctionPolynomial f a i))⟩

private theorem nearbyFunctionLocus_mem_iff {X : Object} (f : Γ(X.scheme, ⊤))
    (a : AffineCoordinates X) (i : Fin a.m) (x : {x : X.Points 𝒪U // a.InChart i x}) :
    (a.integralPointsEquiv i x).val ∈ (nearbyFunctionLocus f a i).carrier ↔
      rv 𝕌 (nearbyFunctionValue f a i x.val x.property : VFU) = rv 𝕌 twistUniformizer := by
  let p := nearbyFunctionPolynomial f a i
  have hp : a.polynomialMap i p = nearbyFunctionRestriction f a i :=
    (a.polynomialMap_surjective i (nearbyFunctionRestriction f a i)).choose_spec
  change rv 𝕌 (MvPolynomial.aeval (a.integralPointsEquiv i x).val.1 p : VFU) =
    rv 𝕌 twistUniformizer ↔ _
  rw [a.integralPointsEquiv_coords, aeval_ambientIntegralInclusion, a.aeval_coords,
    AlgHom.comp_apply, hp]
  rfl

private theorem nearbyFunctionValue_rv_perturb {X : Object} (f : Γ(X.scheme, ⊤))
    (a : AffineCoordinates X) (i : Fin a.m) {d : ℕ} (β : Fin d ↪ Fin (a.n i))
    {x y : X.Points 𝒪U} (hx : a.InChart i x) (hy : a.InChart i y)
    (hlocus : y.closedImage ∈ a.etaleLocus i β)
    (hred : reduceLocalPoint y = reduceLocalPoint x)
    (hclose : ∀ j, nearbyTubeRadius.val <
      vfValue (((a.coords i y hy (β j) : 𝒪U) : VFU) -
        ((a.coords i x hx (β j) : 𝒪U) : VFU)))
    (hrv : rv 𝕌 (nearbyFunctionValue f a i x hx : VFU) = rv 𝕌 twistUniformizer) :
    rv 𝕌 (nearbyFunctionValue f a i y hy : VFU) = rv 𝕌 twistUniformizer := by
  have hv := a.eval_sub_mem_ambientCongruenceIdeal i β nearbyTubeRadius
    nearbyTubeRadius_gt_one.le hy hx hlocus hred
    (fun j => (mem_ambientCongruenceIdeal _ _).2 (hclose j)) (nearbyFunctionRestriction f a i)
  simp only [mem_ambientCongruenceIdeal] at hv
  apply (rv_eq_iff_value_close twistUniformizer_ne_zero).mpr
  have ht := (rv_eq_iff_value_close twistUniformizer_ne_zero).mp hrv
  let u : VFU := nearbyFunctionValue f a i y hy
  let v : VFU := nearbyFunctionValue f a i x hx
  change vfValue twistUniformizer < vfValue (u - twistUniformizer)
  rw [show u - twistUniformizer = (u - v) + (v - twistUniformizer) by abel]
  exact value_add_gt ambient hv ht

set_option maxHeartbeats 700000 in
private theorem nearbyPolynomial_rv_eq_of_reduce {X : Object}
    (a : AffineCoordinates X) (i : Fin a.m) (p : MvPolynomial (Fin (a.n i)) ℂ)
    {x y : X.Points 𝒪U} (hx : a.InChart i x) (hy : a.InChart i y)
    (hr : reduceLocalPoint x = reduceLocalPoint y)
    (hu : IsUnit (MvPolynomial.aeval (a.coords i y hy) p)) :
    rv 𝕌 (MvPolynomial.aeval (fun k => ((a.coords i x hx k : 𝒪U) : VFU)) p) =
      rv 𝕌 (MvPolynomial.aeval (fun k => ((a.coords i y hy k : 𝒪U) : VFU)) p) := by
  let u := MvPolynomial.aeval (a.coords i x hx) p
  let v := MvPolynomial.aeval (a.coords i y hy) p
  let q := IsScalarTower.toAlgHom ℂ 𝒪U (IsLocalRing.ResidueField 𝒪U)
  have hx' : a.InChart i (reduceLocalPoint x) := a.inChart_baseChange i x hx q
  have hy' : a.InChart i (reduceLocalPoint y) := a.inChart_baseChange i y hy q
  have he (s t : X.Points (IsLocalRing.ResidueField 𝒪U))
      (hs : a.InChart i s) (ht : a.InChart i t) (hst : s = t) :
      a.coords i s hs = a.coords i t ht := by
    subst t
    rfl
  rw [aeval_ambientIntegralInclusion, aeval_ambientIntegralInclusion]
  change rv 𝕌 (u : VFU) = rv 𝕌 (v : VFU)
  have hv : (v : VFU) ≠ 0 := fun h => hu.ne_zero (Subtype.ext h)
  apply (rv_eq_iff_value_close hv).mpr
  change Values.vfValueHom (v : VFU) < Values.vfValueHom ((u - v : 𝒪U) : VFU)
  rw [(isUnit_𝒪U_iff v).mp hu, ← mem_maximalIdeal_𝒪U_iff, ← IsLocalRing.residue_eq_zero_iff]
  change q (u - v) = 0
  rw [map_sub, sub_eq_zero]
  change q (MvPolynomial.aeval (a.coords i x hx) p) = q (MvPolynomial.aeval (a.coords i y hy) p)
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  change MvPolynomial.aeval (fun j => q (a.coords i x hx j)) p =
    MvPolynomial.aeval (fun j => q (a.coords i y hy j)) p
  rw [← a.coords_baseChange i x hx q, ← a.coords_baseChange i y hy q]
  exact congrArg (fun t => MvPolynomial.aeval t p)
    (he (reduceLocalPoint x) (reduceLocalPoint y) hx' hy' hr)

end FunctionValue

section Tube

open private leadingTermMap labelSpaceCoords_isUnit_of_mem_torusLocus
  from MotivicDualitySection2.ResidueCharts

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))
variable (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f))
variable (hc : c.cover = nearbyZeroCoordinates hX f a)

/-- The ambient chart containing the image of a residue piece. -/
def nearbyTubeChart (j : c.pres.index) : Fin a.m := by
  cases c with
  | mk cover pres chart sub_chart dim fn unit emb emb_immersion emb_coords =>
    cases hc
    exact chart j

/-- The label polynomials on the corresponding ambient chart. -/
def nearbyTubePolynomials (j : c.pres.index) :
    Fin (c.dim j) → MvPolynomial (Fin (a.n (nearbyTubeChart hX f a c hc j))) ℂ := by
  cases c with
  | mk cover pres chart sub_chart dim fn unit emb emb_immersion emb_coords =>
    cases hc
    exact fn j

/-- The image of a residue piece in the smooth variety. -/
def nearbyTubeCentres (j : c.pres.index) : Set X.scheme :=
  Set.range ((c.pres.inclusion j).hom ≫ (nearbyZeroInclusion hX f).hom)

private theorem nearbyTubeCentres_constructible (j : c.pres.index) :
    IsConstructible (nearbyTubeCentres hX f c j) := by
  let := X.noetherian
  let := c.pres.immersion j
  let := nearbyZeroInclusion_isClosedImmersion hX f
  exact locallyClosed_constructible_of_noetherian
    ((c.pres.inclusion j).hom ≫ (nearbyZeroInclusion hX f).hom).isLocallyClosed_range

private theorem nearbyTubeCentres_subset (j : c.pres.index) :
    nearbyTubeCentres hX f c j ⊆ a.U (nearbyTubeChart hX f a c hc j) := by
  cases c with
  | mk cover pres chart sub_chart dim fn unit emb emb_immersion emb_coords =>
    cases hc
    rintro _ ⟨y, rfl⟩
    exact sub_chart j (Set.mem_range_self y)

private abbrev nearbyTubeDomain (j : c.pres.index) :=
  (a.integralReductionPoints (nearbyTubeChart hX f a c hc j) (nearbyTubeCentres hX f c j)
    (nearbyTubeCentres_constructible hX f c j)).inter
      (nearbyFunctionLocus f a (nearbyTubeChart hX f a c hc j))

private def nearbyTubeRawLabel (j : c.pres.index) :
    GammaGroundMap (nearbyTubeDomain hX f a c hc j)
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) (c.dim j))) :=
  let P := nearbyTubePolynomials hX f a c hc j
  let p := nativeVFPolynomialMap (nearbyTubeDomain hX f a c hc j)
    (fun l => MvPolynomial.map (ambientComplexFieldHom ambient.e) (P l))
    (fun l k => DiamondIntegral.Section8.Milnor.fN_coeff_mem ambient (P l) k)
  (leadingTermMap _).comp p

private theorem nearbyTubeRawLabel_apply (j : c.pres.index)
    (z : nearbyTubeDomain hX f a c hc j) :
    (nearbyTubeRawLabel hX f a c hc j z).val =
      fun l => rv 𝕌 (MvPolynomial.aeval z.val.1 (nearbyTubePolynomials hX f a c hc j l)) := by
  funext l
  change rv 𝕌 (MvPolynomial.eval z.val.1
    (MvPolynomial.map (ambientComplexFieldHom ambient.e) (nearbyTubePolynomials hX f a c hc j l))) = _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  rfl

private theorem nearbyTubeLabelPoint_closedImage (j : c.pres.index) (x : X.Points 𝒪U)
    (hx : a.InChart (nearbyTubeChart hX f a c hc j) x)
    (hcentre : x.closedImage ∈ nearbyTubeCentres hX f c j) :
    (labelSpacePoint (fun l => MvPolynomial.aeval
      (a.coords (nearbyTubeChart hX f a c hc j) x hx) (nearbyTubePolynomials hX f a c hc j l))).closedImage ∈
        c.image j := by
  cases c with
  | mk cover pres chart sub_chart dim fn unit emb emb_immersion emb_coords =>
    cases hc
    obtain ⟨y, hy⟩ := hcentre
    let i := chart j
    let b := nearbyZeroCoordinates hX f a
    let e := residueChartLift b i (pres.inclusion j).hom (sub_chart j)
    let F := Spec.map (CommRingCat.ofHom (a.eval i x hx).toRingHom)
    let pull := nearbyChartPull (nearbyZeroInclusion hX f) (a.U i)
    let p : Spec (CommRingCat.of 𝒪U) := IsLocalRing.closedPoint 𝒪U
    have hpt : F p = (Spec.map (CommRingCat.ofHom pull.toRingHom)) (e y) := by
      apply (a.affine i).fromSpec.isOpenEmbedding.injective
      change (F ≫ (a.affine i).fromSpec) p = (Spec.map ((nearbyZeroInclusion hX f).hom.app (a.U i)) ≫
        (a.affine i).fromSpec) (e y)
      have he : e ≫ (b.affine i).fromSpec = (pres.inclusion j).hom := residueChartLift_fac _ _ _ _
      rw [show F ≫ (a.affine i).fromSpec = x.hom from a.eval_spec i x hx,
        nearbyInducedCoordinates_fromSpec]
      exact (congrArg (fun g : (pres.piece j).scheme ⟶ X.scheme => g y)
        (congrArg (fun g => g ≫ (nearbyZeroInclusion hX f).hom) he)).trans hy |>.symm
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
    refine ⟨y, ?_⟩
    change (emb j).hom y = (labelSpacePoint (fun l =>
      MvPolynomial.aeval (a.coords i x hx) (fn j l))).closedImage
    rw [Object.Points.closedImage, labelSpacePoint_hom, hEval, specMapAlgHom_comp,
      Scheme.Hom.comp_apply, show Spec.map (CommRingCat.ofHom (a.eval i x hx).toRingHom) p = _ from hpt,
      ← Scheme.Hom.comp_apply, ← specMapAlgHom_comp, hL]
    exact congrArg (fun g : (pres.piece j).scheme ⟶ (labelSpace (dim j)).scheme => g y)
      (emb_coords j).symm

/-- Each label polynomial evaluates to a unit on an integral point centred on the piece. -/
theorem nearbyTube_label_isUnit (j : c.pres.index) (x : X.Points 𝒪U)
    (hx : a.InChart (nearbyTubeChart hX f a c hc j) x)
    (hcentre : x.closedImage ∈ nearbyTubeCentres hX f c j) (l : Fin (c.dim j)) :
    IsUnit (MvPolynomial.aeval (a.coords (nearbyTubeChart hX f a c hc j) x hx)
      (nearbyTubePolynomials hX f a c hc j l)) := by
  simpa only [labelSpaceCoords_point] using labelSpaceCoords_isUnit_of_mem_torusLocus _
    (c.image_subset_torusLocus j (nearbyTubeLabelPoint_closedImage hX f a c hc j x hx hcentre)) l

private theorem nearbyTubeRawLabel_mem (j : c.pres.index)
    (z : nearbyTubeDomain hX f a c hc j) :
    (nearbyTubeRawLabel hX f a c hc j z).val ∈ (c.labels j).carrier := by
  let i := nearbyTubeChart hX f a c hc j
  let x := (a.integralPointsEquiv i).symm ⟨z.val, z.property.1.1⟩
  have hxz : (a.integralPointsEquiv i x).val = z.val :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hcentre : x.val.closedImage ∈ nearbyTubeCentres hX f c j := z.property.1.2
  let P := nearbyTubePolynomials hX f a c hc j
  let w := labelSpacePoint (fun l => MvPolynomial.aeval (a.coords i x.val x.property) (P l))
  have hu (l : Fin (c.dim j)) : IsUnit (labelSpaceCoords w l) := by
    simpa only [w, labelSpaceCoords_point] using
      nearbyTube_label_isUnit hX f a c hc j x.val x.property hcentre l
  have hl := (mem_resPoints_iff_closedImage (c.image j) (c.image_constructible j)
    (c.image_subset_torusLocus j) w hu).mpr
      (nearbyTubeLabelPoint_closedImage hX f a c hc j x.val x.property hcentre)
  rw [nearbyTubeRawLabel_apply]
  have hcoords : z.val.1 = fun k => ((a.coords i x.val x.property k : 𝒪U) : VFU) := by
    rw [← hxz, a.integralPointsEquiv_coords]
  have hEval : MvPolynomial.aeval z.val.1 = ambientIntegralInclusion.comp
      (MvPolynomial.aeval (a.coords i x.val x.property)) := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hcoords]
    rfl
  rw [hEval]
  change (fun l => rv 𝕌 ((MvPolynomial.aeval (a.coords i x.val x.property) (P l) : 𝒪U) : VFU)) ∈
    (c.labels j).carrier
  simpa only [w, labelSpaceCoords_point, ResidueChart.labels] using hl

/-- The integral points with the uniformizer's leading term, labelled by their residue. -/
def nearbyTube : SVF (nearbyZero hX f) c where
  piece j :=
    ⟨⟨a.n (nearbyTubeChart hX f a c hc j), 0, nearbyTubeDomain hX f a c hc j,
        fun _ => Set.Subsingleton.finite (fun _ _ _ _ => Subsingleton.elim _ _)⟩,
      (nearbyTubeRawLabel hX f a c hc j).corestrict (nearbyTubeRawLabel_mem hX f a c hc j)⟩

/-- A tuple is in a nearby piece exactly when it represents an integral point in that piece with the prescribed leading term. -/
theorem nearbyTube_mem_iff (j : c.pres.index)
    (z : (rawMixedSpace (M := 𝕌) (a.n (nearbyTubeChart hX f a c hc j)) 0).Carrier) :
    z ∈ ((nearbyTube hX f a c hc).piece j).A.domain.carrier ↔
      ∃ (x : X.Points 𝒪U) (hx : a.InChart (nearbyTubeChart hX f a c hc j) x),
        x.closedImage ∈ nearbyTubeCentres hX f c j ∧
        rv 𝕌 (nearbyFunctionValue f a _ x hx : VFU) = rv 𝕌 twistUniformizer ∧
        (a.integralPointsEquiv _ ⟨x, hx⟩).val = z := by
  let i := nearbyTubeChart hX f a c hc j
  change z ∈ (a.integralReductionPoints i _ _).carrier ∧ z ∈ (nearbyFunctionLocus f a i).carrier ↔ _
  constructor
  · rintro ⟨⟨hz, hcentre⟩, hf⟩
    let x := (a.integralPointsEquiv i).symm ⟨z, hz⟩
    have h : (a.integralPointsEquiv i x).val = z :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    refine ⟨x.val, x.property, hcentre, ?_, h⟩
    exact (nearbyFunctionLocus_mem_iff f a i x).mp (h.symm ▸ hf)
  · rintro ⟨x, hx, hcentre, hf, rfl⟩
    exact ⟨(a.integralPointsEquiv_mem_integralReductionPoints i _ _ ⟨x, hx⟩).mpr hcentre,
      (nearbyFunctionLocus_mem_iff f a i ⟨x, hx⟩).mpr hf⟩

/-- The label of a tuple is the leading terms of its evaluated label polynomials. -/
theorem nearbyTube_label (j : c.pres.index) (z : ((nearbyTube hX f a c hc).piece j).A.domain) :
    (((nearbyTube hX f a c hc).piece j).h z).val =
      fun l => rv 𝕌 (MvPolynomial.aeval z.val.1 (nearbyTubePolynomials hX f a c hc j l)) :=
  nearbyTubeRawLabel_apply hX f a c hc j z

/-- On an integral representative, the label is evaluated in the ambient chart. -/
theorem nearbyTube_label_atPoint (j : c.pres.index) (x : X.Points 𝒪U)
    (hx : a.InChart (nearbyTubeChart hX f a c hc j) x)
    (hz : (a.integralPointsEquiv _ ⟨x, hx⟩).val ∈
      ((nearbyTube hX f a c hc).piece j).A.domain.carrier) :
    (((nearbyTube hX f a c hc).piece j).h ⟨_, hz⟩).val = fun l => rv 𝕌
      (MvPolynomial.aeval (fun k => ((a.coords _ x hx k : 𝒪U) : VFU))
        (nearbyTubePolynomials hX f a c hc j l)) := by
  rw [nearbyTube_label, a.integralPointsEquiv_coords]
  rfl

end Tube

section BoundedStratum

open private leadingTermMap from MotivicDualitySection2.ResidueCharts
open private mem_tubeBounded_totalGraph from MotivicDualitySection2.SmoothTubeBounded
open private cls_mem_boundedOfDegree_of_lift from MotivicDualitySection2.BaseBounded

private def nearbyPurePiece {m e : ℕ} {Λ : Labels e}
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) m 0))
    (h : GammaGroundMap D Λ) : LabelledVFObject Λ where
  A := ⟨m, 0, D, fun _ => Set.Subsingleton.finite (fun _ _ _ _ => Subsingleton.elim _ _)⟩
  h := h

variable {X : Object} {d e : ℕ} {Λ : ResidueLabels e}
variable (a : AffineCoordinates X) (i : Fin a.m) (β : Fin d ↪ Fin (a.n i))
variable (Z : Finset (Fin (a.n i)))
variable (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (a.n i) 0))
variable (hD : D.carrier ⊆ (a.integralPoints i).carrier)

private abbrev nearbyStratumPoint (z : D) : {x : X.Points 𝒪U // a.InChart i x} :=
  (a.integralPointsEquiv i).symm ⟨z.val, hD z.property⟩

private theorem nearbyStratumPoint_coords (z : D) (k : Fin (a.n i)) :
    ((a.coords i (nearbyStratumPoint a i D hD z).val
      (nearbyStratumPoint a i D hD z).property k : 𝒪U) : VFU) = z.val.1 k := by
  rw [← congrFun (a.integralPointsEquiv_coords i (nearbyStratumPoint a i D hD z)) k]
  exact congrFun (congrArg (fun q : a.integralPoints i => q.val.1)
    ((a.integralPointsEquiv i).apply_symm_apply ⟨z.val, hD z.property⟩)) k

private abbrev nearbyCentreArity := Fintype.card {k : Fin (a.n i) // k ∉ Z}

private def nearbyCentreIndices : Fin (nearbyCentreArity a i Z) ≃
    {k : Fin (a.n i) // k ∉ Z} := Fintype.equivFin _ |>.symm

private def nearbyStratumProjection : GammaGroundMap D
    (GammaGroundDefSet.univ ambient.hc S_base
      (rawMixedSpace (M := 𝕌) d (nearbyCentreArity a i Z))) := by
  let vf := (GammaGroundMap.ofGlobal _ (GammaGroundDefSet.univ ambient.hc S_base
      (rawVFSpace (M := 𝕌) d))
      (universalProductFst (rawVFSpace (M := 𝕌) d) (rawRVSpace 0) S_base.real)
      (fun _ => Set.mem_univ _)).comp (nativeMixedCoordinateMap D β Fin.elim0)
  let lead := (leadingTermMap _).comp (nativeMixedCoordinateMap D
    (fun k => (nearbyCentreIndices a i Z k).val) Fin.elim0)
  exact (vf.pair lead).corestrict (fun _ => Set.mem_univ _)

private theorem nearbyStratumProjection_value (z : D) :
    (nearbyStratumProjection a i β Z D z).val =
      (z.val.1 ∘ β, fun k => rv 𝕌 (z.val.1 (nearbyCentreIndices a i Z k).val)) := rfl

variable (hE : ∀ z : D, (nearbyStratumPoint a i D hD z).val.closedImage ∈ a.etaleLocus i β)
variable (hZ : ∀ z : D,
  (nearbyStratumPoint a i D hD z).val.closedImage ∈ smoothTubeZeroPattern a i Z)

include hZ in
private theorem nearbyCentre_eq_iff (x y : D) :
    (nearbyStratumProjection a i β Z D x).val.2 =
      (nearbyStratumProjection a i β Z D y).val.2 ↔
    reduceLocalPoint (nearbyStratumPoint a i D hD x).val =
      reduceLocalPoint (nearbyStratumPoint a i D hD y).val := by
  rw [nearbyStratumProjection_value, nearbyStratumProjection_value]
  rw [← smoothTube_scaledCentre_eq_iff_reduce a i (fun _ => 1) (fun _ => one_ne_zero) Z
    _ _ (nearbyStratumPoint a i D hD x).property (nearbyStratumPoint a i D hD y).property
    (hZ x) (hZ y)]
  simp only [one_mul, nearbyStratumPoint_coords]
  constructor
  · intro h k hk
    have he := congrFun h ((nearbyCentreIndices a i Z).symm ⟨k, hk⟩)
    simpa only [Equiv.apply_symm_apply] using he
  · intro h
    funext k
    exact h _ (nearbyCentreIndices a i Z k).property

include hE hZ in
private theorem nearbyStratumProjection_injective :
    Function.Injective (nearbyStratumProjection a i β Z D) := by
  intro x y hxy
  have hfun := congrArg Subtype.val hxy
  have hr := (nearbyCentre_eq_iff a i β Z D hD hZ x y).mp (congrArg Prod.snd hfun)
  have hc := congrArg Prod.fst hfun
  rw [nearbyStratumProjection_value, nearbyStratumProjection_value] at hc
  have hpt := a.eq_of_integralCoords_eq_of_reduction_eq i β
    (nearbyStratumPoint a i D hD x).property (nearbyStratumPoint a i D hD y).property
    (hE x) hr (fun k => Subtype.ext (by
      simpa only [nearbyStratumPoint_coords, Function.comp_apply] using congrFun hc k))
  apply Subtype.ext
  exact congrArg (fun q : a.integralPoints i => q.val)
    ((a.integralPointsEquiv i).symm.injective (Subtype.ext hpt))

include hE hZ in
private theorem nearbyStratumProjection_finite (v : Fin d → VFU) :
    {t | (v, t) ∈ (nearbyStratumProjection a i β Z D).image.carrier}.Finite := by
  classical
  let F := nearbyStratumProjection a i β Z D
  let T := {t | (v, t) ∈ F.image.carrier}
  change T.Finite
  by_cases hT : T.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hT
    let lift (t : T) : D := (show ∃ z : D, (F z).val = (v, t.val) from t.property).choose
    have hlift (t : T) : (F (lift t)).val = (v, t.val) :=
      (show ∃ z : D, (F z).val = (v, t.val) from t.property).choose_spec
    let x₀ := nearbyStratumPoint a i D hD (lift ⟨t₀, ht₀⟩)
    let red (t : T) := reduceLocalPoint (nearbyStratumPoint a i D hD (lift t)).val
    let u (k : Fin d) := IsLocalRing.residue 𝒪U (a.coords i x₀.val x₀.property (β k))
    let R := {x : X.Points (IsLocalRing.ResidueField 𝒪U) |
      x.closedImage ∈ a.etaleLocus i β ∧ ∃ hx : a.InChart i x, a.selectedCoords i β x hx = u}
    have hR : R.Finite := a.finite_etaleLocus_fibre i β u
    let F' (t : T) : R := ⟨red t, by
      let x := nearbyStratumPoint a i D hD (lift t)
      have hx : a.InChart i (red t) := a.inChart_baseChange i x.val x.property _
      refine ⟨(reduceLocalPoint_closedImage x.val).symm ▸ hE (lift t), hx, funext ?_⟩
      intro k
      change a.coords i (reduceLocalPoint x.val) hx (β k) = u k
      rw [smoothTube_coords_reduce a i x.val x.property hx]
      apply congrArg (IsLocalRing.residue 𝒪U)
      apply Subtype.ext
      rw [nearbyStratumPoint_coords a i D hD (lift t),
        nearbyStratumPoint_coords a i D hD (lift ⟨t₀, ht₀⟩)]
      exact congrFun ((congrArg Prod.fst (hlift t)).trans
        (congrArg Prod.fst (hlift ⟨t₀, ht₀⟩)).symm) k⟩
    let : Fintype R := hR.fintype
    let : Finite T := Finite.of_injective F' (fun t t' h => Subtype.ext (by
      have he := (nearbyCentre_eq_iff a i β Z D hD hZ (lift t) (lift t')).mpr
        (congrArg Subtype.val h)
      exact (congrArg Prod.snd (hlift t)).symm.trans (he.trans (congrArg Prod.snd (hlift t')))))
    exact Set.toFinite T
  · exact Set.finite_empty.subset (fun t ht => (hT ⟨t, ht⟩).elim)

include hZ in
private theorem nearbyStratumProjection_unit (z : D) (k : Fin (nearbyCentreArity a i Z)) :
    Values.vrv ((nearbyStratumProjection a i β Z D z).val.2 k) = 1 := by
  rw [nearbyStratumProjection_value]
  let x := nearbyStratumPoint a i D hD z
  let l := nearbyCentreIndices a i Z k
  change Values.vrv (rv 𝕌 (z.val.1 l.val)) = 1
  rw [← nearbyStratumPoint_coords a i D hD z l.val]
  change Values.vfValueHom ((a.coords i x.val x.property l.val : 𝒪U) : VFU) = 1
  apply (isUnit_𝒪U_iff _).mp
  apply IsLocalRing.notMem_maximalIdeal.mp
  rw [← IsLocalRing.residue_eq_zero_iff]
  exact fun hz => l.property ((smoothTube_integral_zeroPattern_iff a i x.val x.property Z).mp
    (hZ z) l.val |>.mpr hz)

variable (h : GammaGroundMap D Λ.toGammaGroundDefSet)
variable (hlift : ∀ (z : D) (v : Fin d → VFU),
    Congruent (fun _ => nearbyTubeRadius) (z.val.1 ∘ β) v →
    ∃ w : D, w.val.1 ∘ β = v ∧
      reduceLocalPoint (nearbyStratumPoint a i D hD w).val =
        reduceLocalPoint (nearbyStratumPoint a i D hD z).val ∧ h w = h z)

include hE hZ hlift in
private theorem nearbyStratum_bounded :
    KLabelledVF.cls (nearbyPurePiece D h) ∈ KLabelledVF.boundedOfDegree Λ.toGammaGroundDefSet d := by
  let F := nearbyStratumProjection a i β Z D
  let k := nearbyCentreArity a i Z
  let b : GammaGroundBijection D F.image := ⟨F.toImage,
    F.toImage_bijective (nearbyStratumProjection_injective a i β Z D hD hE hZ)⟩
  let Y : LabelledVFObject Λ.toGammaGroundDefSet :=
    ⟨⟨d, k, F.image, nearbyStratumProjection_finite a i β Z D hD hE hZ⟩, h.comp b.symm.map⟩
  have hlabel (z : D) (hz : (F z).val ∈ F.image.carrier) :
      Y.h ⟨(F z).val, hz⟩ = h z := by
    change (h.comp b.symm.map) (b.map z) = h z
    rw [GammaGroundMap.comp_apply, b.symm_apply_apply]
  have hproper : ProperInvariant (ambient.G.real : Set 𝕌) Y.totalGraph.carrier := by
    refine ⟨Y.totalGraph.definable, ?_, ?_, ?_⟩
    · refine ⟨1, ?_⟩
      rintro ⟨x, t⟩ hxt j
      obtain ⟨hz, _⟩ := (mem_tubeBounded_totalGraph Y x t).mp hxt
      obtain ⟨z, hz⟩ := hz
      have he := congrFun (congrArg Prod.fst hz) j
      change z.val.1 (β j) = x j at he
      change (1 : Values.GammaTop (M := 𝕌)) ≤ vfValue (x j)
      rw [← he, ← nearbyStratumPoint_coords a i D hD z (β j)]
      exact (mem_𝒪U_iff _).mp (a.coords i (nearbyStratumPoint a i D hD z).val
        (nearbyStratumPoint a i D hD z).property (β j)).property
    · refine ⟨1, ?_⟩
      rintro ⟨x, t⟩ hxt j
      obtain ⟨hz, htag⟩ := (mem_tubeBounded_totalGraph Y x t).mp hxt
      have hv : Values.vrv (t j) = 1 := by
        refine Fin.addCases (m := k) (n := e) (fun l => ?_) (fun l => ?_) j
        · obtain ⟨z, hval⟩ := hz
          exact (congrArg Values.vrv (congrFun (congrArg Prod.snd hval) l)).symm.trans
            (nearbyStratumProjection_unit a i β Z D hD hZ z l)
        · exact (congrArg Values.vrv (congrFun htag l)).symm.trans
            (Λ.value_one _ (Y.h ⟨_, hz⟩).property l)
      rw [hv, inv_one]
      exact ⟨le_rfl, le_rfl⟩
    · intro t
      refine ⟨fun _ => nearbyTubeRadius, fun _ => nearbyTubeRadius_named.mono Set.subset_union_left, ?_⟩
      have step (x y : Fin d → VFU) (hxy : Congruent (fun _ => nearbyTubeRadius) x y)
          (hx : (x, t) ∈ Y.totalGraph.carrier) : (y, t) ∈ Y.totalGraph.carrier := by
        obtain ⟨hxdom, hxt⟩ := (mem_tubeBounded_totalGraph Y x t).mp hx
        have hxsrc := hxdom
        obtain ⟨z, hz⟩ := hxsrc
        have hcoord : z.val.1 ∘ β = x := congrArg Prod.fst hz
        obtain ⟨w, hw, hred, hww⟩ := hlift z y (hcoord.symm ▸ hxy)
        have hrv := (nearbyCentre_eq_iff a i β Z D hD hZ w z).mpr hred
        have hwy : (F w).val = (y, t ∘ Fin.castAdd e) := by
          have hzt : (F z).val.2 = t ∘ Fin.castAdd e := congrArg Prod.snd hz
          exact Prod.ext hw (hrv.trans hzt)
        have hydom : (y, t ∘ Fin.castAdd e) ∈ Y.A.domain.carrier := ⟨w, hwy⟩
        refine (mem_tubeBounded_totalGraph Y y t).mpr ⟨hydom, ?_⟩
        have hyl : Y.h ⟨(y, t ∘ Fin.castAdd e), hydom⟩ = h w := by
          exact (congrArg Y.h (Subtype.ext hwy.symm)).trans (hlabel w (Set.mem_range_self w))
        have hxl : Y.h ⟨(x, t ∘ Fin.castAdd e), hxdom⟩ = h z := by
          exact (congrArg Y.h (Subtype.ext hz.symm)).trans (hlabel z (Set.mem_range_self z))
        rw [hyl, hww, ← hxl, hxt]
      intro x y hxy
      exact ⟨step x y hxy, step y x hxy.symm⟩
  rw [KLabelledVF.cls_iso (show LabelledVFIso (nearbyPurePiece D h) Y from
    ⟨b, fun z => hlabel z (Set.mem_range_self z)⟩)]
  obtain ⟨U, hU, hB, _, ⟨g, hg⟩, _⟩ := integral_eq_doublyBounded Y hproper
  exact cls_mem_boundedOfDegree_of_lift (hU := hU) hB ⟨g, hg⟩

private theorem nearbyLift_congruent {x : X.Points 𝒪U} (hx : a.InChart i x)
    (hE : x.closedImage ∈ a.etaleLocus i β)
    (v : Fin d → VFU)
    (hv : Congruent (fun _ => nearbyTubeRadius)
      (fun j => ((a.coords i x hx (β j) : 𝒪U) : VFU)) v) :
    ∃ y : X.Points 𝒪U, ∃ hy : a.InChart i y,
      (∀ j, ((a.coords i y hy (β j) : 𝒪U) : VFU) = v j) ∧ reduceLocalPoint y = reduceLocalPoint x ∧
        (∀ j, nearbyTubeRadius.val < vfValue
          (((a.coords i y hy (β j) : 𝒪U) : VFU) - ((a.coords i x hx (β j) : 𝒪U) : VFU))) := by
  let γ := nearbyTubeRadius
  have hγ : (1 : Values.GammaTop) ≤ γ.val := nearbyTubeRadius_gt_one.le
  let v' (j : Fin d) : 𝒪U := ⟨v j, by
    apply (mem_𝒪U_iff _).mpr
    let u : VFU := (a.coords i x hx (β j) : 𝒪U)
    have hclose : γ.val < Values.vfValueHom (u - v j) := hv j
    have hmin := SpecialTransformations.Section9.vfValue_min_le_sub u (u - v j)
    rw [sub_sub_cancel] at hmin
    exact (le_min ((mem_𝒪U_iff _).mp (a.coords i x hx (β j)).property)
      (hγ.trans hclose.le)).trans hmin⟩
  have hdiff (j : Fin d) : v' j - a.coords i x hx (β j) ∈ ambientCongruenceIdeal γ := hv.symm j
  have hred := reduceLocalPoint_closedImage x
  have hcentre : (reduceLocalPoint x).closedImage ∈ a.etaleLocus i β := hred.symm ▸ hE
  obtain ⟨y, ⟨hy, hycoord, hyred⟩, _⟩ := a.existsUnique_integralCoords_reduce i β v'
    (reduceLocalPoint x) hcentre (fun j => by
      rw [smoothTube_coords_reduce a i x hx]
      exact (Ideal.Quotient.eq.mpr (ambientCongruenceIdeal_le_maximalIdeal γ hγ (hdiff j))).symm)
  exact ⟨y, hy, fun j => congrArg Subtype.val (hycoord j), hyred,
    fun j => (hycoord j).symm ▸ hdiff j⟩

end BoundedStratum

section BoundedTube

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))
variable (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f))
variable (hc : c.cover = nearbyZeroCoordinates hX f a)

/-- Every integral point satisfying the nearby condition belongs to a unique residue piece. -/
theorem nearbyTube_existsUnique_piece {x : X.Points 𝒪U} {i : Fin a.m} (hx : a.InChart i x)
    (hf : rv 𝕌 (nearbyFunctionValue f a i x hx : VFU) = rv 𝕌 twistUniformizer) :
    ∃! j : c.pres.index, ∃ hxj : a.InChart (nearbyTubeChart hX f a c hc j) x,
      (a.integralPointsEquiv _ ⟨x, hxj⟩).val ∈ ((nearbyTube hX f a c hc).piece j).A.domain.carrier := by
  obtain ⟨j, hj, huniq⟩ := nearbyZero_existsUnique_piece hX f c x.closedImage
    (nearbyFunctionValue_closedImage f a i hx hf)
  let k := nearbyTubeChart hX f a c hc j
  have hxj : a.InChart k x := (a.inChart_iff_closedImage k x).mpr
    (nearbyTubeCentres_subset hX f a c hc j hj)
  have hfj : nearbyFunctionValue f a k x hxj = nearbyFunctionValue f a i x hx := by
    rw [nearbyFunctionValue_eq_global, nearbyFunctionValue_eq_global]
  refine ⟨j, ⟨hxj, (nearbyTube_mem_iff hX f a c hc j _).mpr ⟨x, hxj, hj, hfj.symm ▸ hf, rfl⟩⟩, ?_⟩
  rintro l ⟨hxl, hl⟩
  obtain ⟨y, hy, hyC, _, he⟩ := (nearbyTube_mem_iff hX f a c hc l _).mp hl
  have hp := (a.integralPointsEquiv (nearbyTubeChart hX f a c hc l)).injective (Subtype.ext he)
  have hyx : y = x := congrArg Subtype.val hp
  apply huniq l
  change x.closedImage ∈ nearbyTubeCentres hX f c l
  rwa [← hyx]

/-- The nearby tube is bounded in the relative dimension of the smooth variety. -/
theorem nearbyTube_bounded {d : ℕ} [SmoothOfRelativeDimension d X.toC] :
    KVF.cls (nearbyTube hX f a c hc) ∈ KVF.boundedOfDegree c d := by
  intro j
  let i := nearbyTubeChart hX f a c hc j
  let C := nearbyTubeCentres hX f c j
  let A := (nearbyTube hX f a c hc).piece j
  let I := (Fin d ↪ Fin (a.n i)) × Finset (Fin (a.n i))
  obtain ⟨S, hS, _, hSC, hpart⟩ := smoothTube_exists_strata (n := d) a i C
    (nearbyTubeCentres_constructible hX f c j) (hX.invariant _)
    (nearbyTubeCentres_subset hX f a c hc j) (fun _ => hX.invariant _) (fun _ => hX.invariant _)
  let D (k : I) := A.A.domain.inter (a.integralReductionPoints i (S k) (hS k))
  have hsub (k : I) : (D k).carrier ⊆ A.A.domain.carrier := fun _ hz => hz.1
  have hdis : Pairwise fun k l : I => Disjoint (D k).carrier (D l).carrier := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    intro z hz hw
    have hk := hz.2.2
    have hl := hw.2.2
    obtain ⟨b, _, hb⟩ := (hpart _).mp (hSC k hk).1.1
    exact hkl ((hb k hk).trans (hb l hl).symm)
  have hcover : (⋃ k : I, (D k).carrier) = A.A.domain.carrier := by
    ext z
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
      exact hsub k hk
    · intro hz
      obtain ⟨x, hx, hC, _, rfl⟩ := (nearbyTube_mem_iff hX f a c hc j z).mp hz
      obtain ⟨k, hk, _⟩ := (hpart _).mp hC
      exact Set.mem_iUnion.mpr ⟨k, hz,
        (a.integralPointsEquiv_mem_integralReductionPoints i (S k) (hS k) ⟨x, hx⟩).mpr hk⟩
  change KLabelledVF.cls A ∈ KLabelledVF.boundedOfDegree (c.labels j).toGammaGroundDefSet d
  rw [KLabelledVF.cls_partition A D hsub hdis hcover]
  apply AddSubgroup.sum_mem
  intro k _
  let hD : (D k).carrier ⊆ (a.integralPoints i).carrier := fun _ hz => hz.2.1
  let h := (A.restrict (D k) (hsub k)).h
  have hxS (z : D k) : (nearbyStratumPoint a i (D k) hD z).val.closedImage ∈ S k := z.property.2.2
  have hE (z : D k) := (hSC k (hxS z)).1.2
  have hZ (z : D k) := (hSC k (hxS z)).2
  change KLabelledVF.cls (nearbyPurePiece (D k) h) ∈ _
  apply nearbyStratum_bounded a i k.1 k.2 (D k) hD hE hZ h
  intro z v hzv
  let x := nearbyStratumPoint a i (D k) hD z
  have hxTuple : (a.integralPointsEquiv i x).val = z.val :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hxC : x.val.closedImage ∈ C := (hSC k (hxS z)).1.1
  have hfx : rv 𝕌 (nearbyFunctionValue f a i x.val x.property : VFU) = rv 𝕌 twistUniformizer :=
    (nearbyFunctionLocus_mem_iff f a i x).mp (hxTuple.symm ▸ z.property.1.2)
  obtain ⟨y, hy, hyv, hred, hclose⟩ := nearbyLift_congruent a i k.1 x.property (hE z)
    v (fun l => by
      change nearbyTubeRadius.val < vfValue (((a.coords i x.val x.property (k.1 l) : 𝒪U) : VFU) - v l)
      rw [nearbyStratumPoint_coords a i (D k) hD z (k.1 l)]
      exact hzv l)
  have hclosed : y.closedImage = x.val.closedImage := by
    rw [← reduceLocalPoint_closedImage y, hred, reduceLocalPoint_closedImage]
  have hyS : y.closedImage ∈ S k := hclosed.symm ▸ hxS z
  have hyC : y.closedImage ∈ C := hclosed.symm ▸ hxC
  have hfy := nearbyFunctionValue_rv_perturb f a i k.1 x.property hy (hSC k hyS).1.2 hred hclose hfx
  let q := (a.integralPointsEquiv i ⟨y, hy⟩).val
  have hq : q ∈ A.A.domain.carrier := (nearbyTube_mem_iff hX f a c hc j q).mpr
    ⟨y, hy, hyC, hfy, rfl⟩
  let w : D k := ⟨q, hq,
    (a.integralPointsEquiv_mem_integralReductionPoints i (S k) (hS k) ⟨y, hy⟩).mpr hyS⟩
  have hw : nearbyStratumPoint a i (D k) hD w = ⟨y, hy⟩ :=
    (a.integralPointsEquiv i).symm_apply_apply _
  refine ⟨w, ?_, ?_, ?_⟩
  · funext l
    change q.1 (k.1 l) = v l
    rw [a.integralPointsEquiv_coords]
    exact hyv l
  · rw [hw]
    exact hred
  · apply Subtype.ext
    change (A.h ⟨q, hq⟩).val = (A.h ⟨z.val, z.property.1⟩).val
    rw [nearbyTube_label, nearbyTube_label]
    funext l
    rw [← hxTuple]
    rw [a.integralPointsEquiv_coords, a.integralPointsEquiv_coords]
    exact nearbyPolynomial_rv_eq_of_reduce a i (nearbyTubePolynomials hX f a c hc j l) hy x.property hred
      (nearbyTube_label_isUnit hX f a c hc j x.val x.property hxC l)

/-- The geometric volume of a nearby tube is its bounded volume scaled by the inverse Lefschetz power. -/
theorem nearbyTube_volG {d : ℕ} [SmoothOfRelativeDimension d X.toC] :
    volG c (KVF.cls (nearbyTube hX f a c hc)) =
      (↑(Lunit⁻¹ ^ d) : Rloc) • RS.ofK0 (nearbyZero hX f) (volB c (KVF.cls (nearbyTube hX f a c hc))) :=
  volG_of_boundedOfDegree (nearbyTube_bounded hX f a c hc)

end BoundedTube

end MotivicDuality.Section2
