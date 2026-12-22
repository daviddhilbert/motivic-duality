import MotivicDualitySection2.VarietyPoints
import MotivicDualitySection2.ResiduePoints

/-! # Residue charts and labels of integral points -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace FirstOrder FirstOrder.Language
open scoped AlgebraicGeometry
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section6 (vfLeadingTermMap)
open DiamondIntegral.Section5.PuiseuxOriginal (ambientComplexFieldHom)
open DiamondIntegral.Section8.Closed (ambient)
open EquivariantVariety Labelled

attribute [local instance] chartAlgebra

section LabelSpace

variable {e : ℕ} {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']

/-- The point of label space with the given coordinates. -/
def labelSpacePoint (a : Fin e → R) : (labelSpace e).Points R where
  hom := Spec.map (CommRingCat.ofHom (MvPolynomial.aeval a).toRingHom)
  overC := by
    change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval a).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin e) ℂ))) = _
    rw [← Spec.map_comp]
    congr 1
    ext c
    exact (MvPolynomial.aeval a : MvPolynomial (Fin e) ℂ →ₐ[ℂ] R).commutes c

/-- The scheme map of a point of label space is induced by polynomial evaluation. -/
theorem labelSpacePoint_hom (a : Fin e → R) :
    (labelSpacePoint a).hom = Spec.map (CommRingCat.ofHom (MvPolynomial.aeval a).toRingHom) :=
  rfl

/-- The affine coordinates of an algebra-valued point of label space. -/
def labelSpaceCoords (x : (labelSpace e).Points R) : Fin e → R :=
  fun i => specOverAlgHom x.hom x.overC (MvPolynomial.X i)

private theorem labelSpaceCoords_spec (x : (labelSpace e).Points R) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (labelSpaceCoords x)).toRingHom) = x.hom := by
  rw [show MvPolynomial.aeval (labelSpaceCoords x) = specOverAlgHom x.hom x.overC by
    ext i
    exact MvPolynomial.aeval_X _ _]
  exact specOverAlgHom_map _ _

/-- Evaluating the coordinates of a point defined by a tuple recovers that tuple. -/
@[simp] theorem labelSpaceCoords_point (a : Fin e → R) :
    labelSpaceCoords (labelSpacePoint a) = a := by
  have h : MvPolynomial.aeval (labelSpaceCoords (labelSpacePoint a)) = MvPolynomial.aeval a :=
    specMapAlgHom_injective (labelSpaceCoords_spec _)
  funext i
  simpa only [MvPolynomial.aeval_X] using DFunLike.congr_fun h (MvPolynomial.X i)

/-- A point of label space is determined by its affine coordinates. -/
@[simp] theorem labelSpacePoint_coords (x : (labelSpace e).Points R) :
    labelSpacePoint (labelSpaceCoords x) = x :=
  Object.Points.ext (labelSpaceCoords_spec x)

/-- Changing rings applies the algebra map to the label coordinates. -/
theorem labelSpaceCoords_baseChange (x : (labelSpace e).Points R) (φ : R →ₐ[ℂ] R') :
    labelSpaceCoords (x.baseChange φ) = φ ∘ labelSpaceCoords x := by
  have h : (x.baseChange φ) = labelSpacePoint (φ ∘ labelSpaceCoords x) := by
    apply Object.Points.ext
    have hEval : MvPolynomial.aeval (φ ∘ labelSpaceCoords x) =
        φ.comp (MvPolynomial.aeval (labelSpaceCoords x)) := by
      ext i
      simp
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x.hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (φ ∘ labelSpaceCoords x)).toRingHom)
    rw [hEval, specMapAlgHom_comp, labelSpaceCoords_spec]
  rw [h, labelSpaceCoords_point]

/-- A principal open contains the closed image exactly when its polynomial evaluates to a unit. -/
theorem labelSpace_closedImage_mem_basicOpen_iff [IsLocalRing R] (x : (labelSpace e).Points R)
    (p : MvPolynomial (Fin e) ℂ) :
    x.closedImage ∈ PrimeSpectrum.basicOpen p ↔
      IsUnit (MvPolynomial.aeval (labelSpaceCoords x) p) := by
  change x.hom (IsLocalRing.closedPoint R) ∈ PrimeSpectrum.basicOpen p ↔ _
  rw [← labelSpaceCoords_spec x]
  change PrimeSpectrum.comap _ (IsLocalRing.closedPoint R) ∈ PrimeSpectrum.basicOpen p ↔ _
  rw [PrimeSpectrum.mem_basicOpen]
  exact IsLocalRing.notMem_maximalIdeal

end LabelSpace

private theorem labelSpaceCoords_isUnit_of_mem_torusLocus {e : ℕ} {R : Type}
    [CommRing R] [Algebra ℂ R] [IsLocalRing R] (x : (labelSpace e).Points R)
    (hx : x.closedImage ∈ torusLocus e) (i : Fin e) : IsUnit (labelSpaceCoords x i) := by
  simpa only [MvPolynomial.aeval_X] using
    (labelSpace_closedImage_mem_basicOpen_iff x (MvPolynomial.X i)).mp (Set.mem_iInter.mp hx i)

private def leadingTermMap {n : ℕ}
    (A : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)) :
    GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) n)) :=
  GammaGroundMap.ofGlobal A _
    (vfLeadingTermMap (DefSet.univ (rawMixedSpace (M := 𝕌) n 0) S_base.real))
    (fun _ => Set.mem_univ _)

section ResidueMembership

open DiamondIntegral.Section2 DiamondIntegral.Section6
open DiamondIntegral.Section5.PuiseuxOriginal

local instance labelSpace_isAffine (e : ℕ) : IsAffine (labelSpace e).scheme :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (Fin e) ℂ))))

private theorem labelSpace_isoSpec_inv (e : ℕ) :
    (labelSpace e).scheme.isoSpec.inv =
      Spec.map (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin e) ℂ))).inv :=
  Scheme.isoSpec_Spec_inv _

private abbrev labelSpaceAffineCover (e : ℕ) : AffineCoordinates (labelSpace e) where
  m := 1
  U := fun _ => ⊤
  affine := fun _ => isAffineOpen_top _
  cover := fun _ => ⟨0, trivial⟩
  n := fun _ => e
  coord := fun _ i => (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin e) ℂ))).inv
    (MvPolynomial.X i)
  generates := by
    intro i
    let φ : CommRingCat.of (MvPolynomial (Fin e) ℂ) ⟶ Γ((labelSpace e).scheme, ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin e) ℂ))).inv
    have hφ : φ.hom.comp (algebraMap ℂ (MvPolynomial (Fin e) ℂ)) =
        algebraMap ℂ Γ((labelSpace e).scheme, ⊤) := by
      apply congrArg CommRingCat.Hom.hom
      change CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin e) ℂ)) ≫ φ =
        chartToC (labelSpace e) ⊤
      apply Spec.map_injective
      rw [chartToC_spec (labelSpace e) (isAffineOpen_top _), Spec.map_comp,
        IsAffineOpen.fromSpec_top, labelSpace_isoSpec_inv]
      rfl
    let f : MvPolynomial (Fin e) ℂ →ₐ[ℂ] Γ((labelSpace e).scheme, ⊤) :=
      ⟨φ.hom, fun c => DFunLike.congr_fun hφ c⟩
    have h : MvPolynomial.aeval (R := ℂ) (fun j => φ (MvPolynomial.X j)) = f := by
      ext j
      simp [f]
    change Function.Surjective (MvPolynomial.aeval (R := ℂ) (fun j => φ (MvPolynomial.X j)))
    rw [h]
    exact (ConcreteCategory.bijective_of_isIso φ).surjective

private theorem labelSpaceAffineCover_coords {e : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (x : (labelSpace e).Points R) :
    (labelSpaceAffineCover e).coords 0 x (fun _ _ => trivial) = labelSpaceCoords x := by
  let c := labelSpaceAffineCover e
  let h : c.InChart 0 x := fun _ _ => trivial
  have hSpec := c.eval_spec 0 x h
  change Spec.map (CommRingCat.ofHom (c.eval 0 x h).toRingHom) ≫
      (isAffineOpen_top (labelSpace e).scheme).fromSpec = x.hom at hSpec
  rw [IsAffineOpen.fromSpec_top, labelSpace_isoSpec_inv, ← Spec.map_comp] at hSpec
  have hEval : ((c.eval 0 x h).toRingHom).comp
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin e) ℂ))).inv.hom =
      (MvPolynomial.aeval (labelSpaceCoords x)).toRingHom := by
    have he := Spec.map_injective (hSpec.trans (labelSpaceCoords_spec x).symm)
    exact congrArg CommRingCat.Hom.hom he
  funext i
  exact (DFunLike.congr_fun hEval (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ _)

private theorem labelSpace_closedImage_eq_of_residueCoords {e : ℕ}
    (x y : (labelSpace e).Points 𝒪U)
    (h : ∀ i, IsLocalRing.residue 𝒪U (labelSpaceCoords x i) =
      IsLocalRing.residue 𝒪U (labelSpaceCoords y i)) : x.closedImage = y.closedImage := by
  let k := IsLocalRing.ResidueField 𝒪U
  let q : 𝒪U →ₐ[ℂ] k := IsScalarTower.toAlgHom ℂ 𝒪U k
  have hmap : q.comp (MvPolynomial.aeval (labelSpaceCoords x)) =
      q.comp (MvPolynomial.aeval (labelSpaceCoords y)) := by
    ext i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact h i
  change x.hom (IsLocalRing.closedPoint 𝒪U) = y.hom (IsLocalRing.closedPoint 𝒪U)
  have hx := labelSpaceCoords_spec x
  have hy := labelSpaceCoords_spec y
  rw [← hx, ← hy]
  apply PrimeSpectrum.ext
  ext p
  change MvPolynomial.aeval (labelSpaceCoords x) p ∈ IsLocalRing.maximalIdeal 𝒪U ↔
    MvPolynomial.aeval (labelSpaceCoords y) p ∈ IsLocalRing.maximalIdeal 𝒪U
  rw [← IsLocalRing.residue_eq_zero_iff, ← IsLocalRing.residue_eq_zero_iff]
  change q (MvPolynomial.aeval (labelSpaceCoords x) p) = 0 ↔
    q (MvPolynomial.aeval (labelSpaceCoords y) p) = 0
  exact (congrArg (· = 0) (DFunLike.congr_fun hmap p)).to_iff

private theorem labelSpace_closedImage_eq_of_rvCoords {e : ℕ}
    (x y : (labelSpace e).Points 𝒪U) (hx : ∀ i, IsUnit (labelSpaceCoords x i))
    (h : (fun i => rv 𝕌 ((labelSpaceCoords x i : 𝒪U) : VFU)) =
      fun i => rv 𝕌 ((labelSpaceCoords y i : 𝒪U) : VFU)) :
    x.closedImage = y.closedImage := by
  apply labelSpace_closedImage_eq_of_residueCoords
  intro i
  have hu := (isUnit_𝒪U_iff _).mp (hx i)
  have hn : ((labelSpaceCoords x i : 𝒪U) : VFU) ≠ 0 := by
    exact fun hzero => (hx i).ne_zero (Subtype.ext hzero)
  have hv := (rv_eq_iff_value_close hn).mp (congrFun h.symm i)
  change Values.vfValueHom ((labelSpaceCoords x i : 𝒪U) : VFU) <
    Values.vfValueHom (((labelSpaceCoords y i : 𝒪U) : VFU) - ((labelSpaceCoords x i : 𝒪U) : VFU)) at hv
  rw [hu] at hv
  have hm := (mem_maximalIdeal_𝒪U_iff (labelSpaceCoords y i - labelSpaceCoords x i)).mpr hv
  have hz := (IsLocalRing.residue_eq_zero_iff _).mpr hm
  rw [map_sub, sub_eq_zero] at hz
  exact hz.symm

private theorem labelSpace_closedImage_const {e : ℕ} (a : Fin e → ℂ) :
    (labelSpacePoint (fun i => algebraMap ℂ 𝒪U (a i))).closedImage =
      complexTupleSpectrumPoint a := by
  let x := labelSpacePoint a
  let f : ℂ →ₐ[ℂ] 𝒪U := Algebra.ofId ℂ 𝒪U
  have h : labelSpacePoint (fun i => algebraMap ℂ 𝒪U (a i)) = x.baseChange f := by
    rw [← labelSpacePoint_coords (x.baseChange f), labelSpaceCoords_baseChange, labelSpaceCoords_point]
    rfl
  rw [h]
  change x.hom (Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint 𝒪U)) = _
  rw [Subsingleton.elim (Spec.map (CommRingCat.ofHom f.toRingHom) (IsLocalRing.closedPoint 𝒪U))
    (IsLocalRing.closedPoint ℂ)]
  dsimp only [x]
  rw [labelSpacePoint_hom]
  apply PrimeSpectrum.ext
  ext p
  change MvPolynomial.aeval a p ∈ IsLocalRing.maximalIdeal ℂ ↔
    p ∈ RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id ℂ) a)
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, RingHom.mem_ker]
  rfl

local instance : LRV.Structure Carrier := canonicalInterpret
local instance : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

private theorem rv_ambientComplex (a : ℂ) :
    rv 𝕌 (algebraMap ℂ VFU a) = elementaryRVMap ambient.e (rvTag (residueLift a)) := by
  rw [← normal_constant a]
  change CanonicalRV.encodedRv (elementaryVFFieldHom ambient.e
    (taggedFieldEquiv.symm (puiseuxConstant a))) = _
  rw [← elementaryVFFieldHom_rv]
  congr 1
  apply Subtype.ext
  exact DiamondIntegral.Section8.Truncation.iRv_inl _

private def labelSpaceReductionMap {e : ℕ} (C : Set (labelSpace e).scheme)
    (hC : IsConstructible C) : GammaGroundMap
      ((labelSpaceAffineCover e).integralReductionPoints 0 C hC)
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) e)) :=
  leadingTermMap _

private theorem mem_labelSpaceReductionMap_image {e : ℕ} (C : Set (labelSpace e).scheme)
    (hC : IsConstructible C) (r : Fin e → CanonicalRV.RVSort 𝕌) :
    r ∈ (labelSpaceReductionMap C hC).image.carrier ↔
      ∃ x : (labelSpace e).Points 𝒪U, x.closedImage ∈ C ∧
        (fun i => rv 𝕌 ((labelSpaceCoords x i : 𝒪U) : VFU)) = r := by
  let c := labelSpaceAffineCover e
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨ha, hx⟩ := a.property
    let x := (c.integralPointsEquiv 0).symm ⟨a.val, ha⟩
    refine ⟨x.val, hx, ?_⟩
    have hcoords := c.integralPointsEquiv_coords 0 x
    rw [Equiv.apply_symm_apply] at hcoords
    change _ = fun i => rv 𝕌 (a.val.1 i)
    rw [hcoords, labelSpaceAffineCover_coords]
  · rintro ⟨x, hx, rfl⟩
    let y : {x : (labelSpace e).Points 𝒪U // c.InChart 0 x} := ⟨x, fun _ _ => trivial⟩
    let a := c.integralPointsEquiv 0 y
    have ha := (c.integralPointsEquiv_mem_integralReductionPoints 0 C hC y).mpr hx
    refine ⟨⟨a.val, ha⟩, ?_⟩
    change (fun i => rv 𝕌 (a.val.1 i)) = _
    rw [c.integralPointsEquiv_coords, labelSpaceAffineCover_coords]

private def labelSpaceReductionLabels {e : ℕ} (C : Set (labelSpace e).scheme)
    (hC : IsConstructible C) (hT : C ⊆ torusLocus e) : ResidueLabels e where
  toGammaGroundDefSet := (labelSpaceReductionMap C hC).image
  value_one := by
    intro r hr i
    obtain ⟨x, hx, rfl⟩ := (mem_labelSpaceReductionMap_image C hC r).mp hr
    change Values.vfValueHom ((labelSpaceCoords x i : 𝒪U) : VFU) = 1
    exact (isUnit_𝒪U_iff _).mp (labelSpaceCoords_isUnit_of_mem_torusLocus x (hT hx) i)

private theorem labelSpaceReductionLabels_eq {e : ℕ} (C : Set (labelSpace e).scheme)
    (hC : IsConstructible C) (hT : C ⊆ torusLocus e) :
    (labelSpaceReductionLabels C hC hT).carrier = (resPoints C hC hT).carrier := by
  apply resPoints_carrier_eq_of_trace C hC hT
  intro a
  let x := labelSpacePoint (fun i => algebraMap ℂ 𝒪U (a i))
  have hx : x.closedImage = complexTupleSpectrumPoint a := labelSpace_closedImage_const a
  have hr : (fun i => rv 𝕌 ((labelSpaceCoords x i : 𝒪U) : VFU)) =
      elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ a) := by
    dsimp only [x]
    rw [labelSpaceCoords_point]
    funext i
    exact rv_ambientComplex (a i)
  rw [← hx, ← hr]
  change _ ∈ (labelSpaceReductionMap C hC).image.carrier ↔ _
  rw [mem_labelSpaceReductionMap_image]
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, he⟩
  have hyunit := labelSpaceCoords_isUnit_of_mem_torusLocus y (hT hy)
  exact (labelSpace_closedImage_eq_of_rvCoords y x hyunit he) ▸ hy

/-- A tuple of unit coordinates gives residue labels precisely when the closed image lies in the locus. -/
theorem mem_resPoints_iff_closedImage {e : ℕ} (C : Set (labelSpace e).scheme)
    (hC : IsConstructible C) (hT : C ⊆ torusLocus e)
    (x : (labelSpace e).Points 𝒪U) (hx : ∀ i, IsUnit (labelSpaceCoords x i)) :
    (fun i => rv 𝕌 ((labelSpaceCoords x i : 𝒪U) : VFU)) ∈ (resPoints C hC hT).carrier ↔
      x.closedImage ∈ C := by
  rw [← labelSpaceReductionLabels_eq C hC hT]
  change _ ∈ (labelSpaceReductionMap C hC).image.carrier ↔ _
  rw [mem_labelSpaceReductionMap_image]
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, he⟩
  exact (labelSpace_closedImage_eq_of_rvCoords x y hx he.symm).symm ▸ hy

end ResidueMembership

/-- Factor a scheme morphism through the spectrum of an affine chart containing its image. -/
def residueChartLift {S : Object} (a : AffineCoordinates S) (i : Fin a.m) {T : Scheme}
    (f : T ⟶ S.scheme) (hf : Set.range f ⊆ a.U i) : T ⟶ Spec Γ(S.scheme, a.U i) :=
  IsOpenImmersion.lift (a.affine i).fromSpec f (by
    rw [IsAffineOpen.range_fromSpec]
    exact hf)

/-- Composing with the affine chart inclusion recovers the original morphism. -/
theorem residueChartLift_fac {S : Object} (a : AffineCoordinates S) (i : Fin a.m)
    {T : Scheme} (f : T ⟶ S.scheme) (hf : Set.range f ⊆ a.U i) :
    residueChartLift a i f hf ≫ (a.affine i).fromSpec = f :=
  IsOpenImmersion.lift_fac _ _ _

/-- An immersed partition of a variety with regular label coordinates on its affine charts. -/
structure ResidueChart (S : Object) where
  cover : AffineCoordinates S
  pres : ImmersedPresentation S Set.univ
  chart : pres.index → Fin cover.m
  sub_chart : ∀ j, Set.range (pres.inclusion j).hom ⊆ cover.U (chart j)
  dim : pres.index → ℕ
  /-- The label coordinates as polynomials in the generators of the affine chart. -/
  fn : ∀ j, Fin (dim j) → MvPolynomial (Fin (cover.n (chart j))) ℂ
  unit : ∀ j l, Set.range (pres.inclusion j).hom ⊆
    S.scheme.basicOpen (cover.polynomialMap (chart j) (fn j l))
  emb : ∀ j, Morphism (pres.piece j) (labelSpace (dim j))
  emb_immersion : ∀ j, IsImmersion (emb j).hom
  /-- The label immersion is given by the chosen polynomials restricted to the piece. -/
  emb_coords : ∀ j, residueChartLift cover (chart j) (pres.inclusion j).hom (sub_chart j) ≫
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval (R := ℂ) (fun l => cover.polynomialMap (chart j) (fn j l))).toRingHom) =
    (emb j).hom

namespace ResidueChart

variable {S : Object} (c : ResidueChart S)

/-- The image of a piece in its affine label space. -/
def image (j : c.pres.index) : Set (labelSpace (c.dim j)).scheme :=
  Set.range (c.emb j).hom

/-- Each label image is constructible. -/
theorem image_constructible (j : c.pres.index) : IsConstructible (c.image j) := by
  let := (labelSpace (c.dim j)).noetherian
  let := c.emb_immersion j
  exact locallyClosed_constructible_of_noetherian (c.emb j).hom.isLocallyClosed_range

private def pieceLift (j : c.pres.index) :
    (c.pres.piece j).scheme ⟶ Spec Γ(S.scheme, c.cover.U (c.chart j)) :=
  residueChartLift c.cover (c.chart j) (c.pres.inclusion j).hom (c.sub_chart j)

private def labelHom (j : c.pres.index) :
    Spec Γ(S.scheme, c.cover.U (c.chart j)) ⟶ (labelSpace (c.dim j)).scheme :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ)
    (fun l => c.cover.polynomialMap (c.chart j) (c.fn j l))).toRingHom)

private theorem pieceLift_fac_apply (j : c.pres.index) (y : (c.pres.piece j).scheme) :
    (c.cover.affine (c.chart j)).fromSpec (c.pieceLift j y) = (c.pres.inclusion j).hom y := by
  rw [← Scheme.Hom.comp_apply, pieceLift, residueChartLift_fac]

/-- Every point of a label image has nonzero coordinates. -/
theorem image_subset_torusLocus (j : c.pres.index) : c.image j ⊆ torusLocus (c.dim j) := by
  rintro _ ⟨y, rfl⟩
  refine Set.mem_iInter.mpr fun l => ?_
  have h : (c.pieceLift j y) ∈
      PrimeSpectrum.basicOpen (c.cover.polynomialMap (c.chart j) (c.fn j l)) := by
    rw [← (c.cover.affine (c.chart j)).fromSpec_preimage_basicOpen]
    change (c.cover.affine (c.chart j)).fromSpec (c.pieceLift j y) ∈
      S.scheme.basicOpen (c.cover.polynomialMap (c.chart j) (c.fn j l))
    rw [c.pieceLift_fac_apply]
    exact c.unit j l (Set.mem_range_self y)
  rw [← c.emb_coords j]
  change c.labelHom j (c.pieceLift j y) ∈ PrimeSpectrum.basicOpen (MvPolynomial.X l)
  change c.pieceLift j y ∈ c.labelHom j ⁻¹ᵁ PrimeSpectrum.basicOpen (MvPolynomial.X l)
  rw [labelHom, SpecMap_preimage_basicOpen]
  change c.pieceLift j y ∈ PrimeSpectrum.basicOpen
    (MvPolynomial.aeval (R := ℂ) (fun k => c.cover.polynomialMap (c.chart j) (c.fn j k))
      (MvPolynomial.X l))
  rwa [MvPolynomial.aeval_X]

/-- The definable residue labels of a chart piece. -/
def labels (j : c.pres.index) : ResidueLabels (c.dim j) :=
  resPoints (c.image j) (c.image_constructible j) (c.image_subset_torusLocus j)

private theorem piece_constructible (j : c.pres.index) :
    IsConstructible (Set.range (c.pres.inclusion j).hom) := by
  let := S.noetherian
  let := c.pres.immersion j
  exact locallyClosed_constructible_of_noetherian (c.pres.inclusion j).hom.isLocallyClosed_range

/-- The integral tuples of a chart whose closed images lie in the given piece. -/
def integralLocus (j : c.pres.index) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (c.cover.n (c.chart j)) 0) :=
  c.cover.integralReductionPoints (c.chart j) (Set.range (c.pres.inclusion j).hom)
    (c.piece_constructible j)

/-- Membership in the integral locus is equivalent to the closed image lying in the piece. -/
theorem mem_integralLocus_iff (j : c.pres.index) (x : S.Points 𝒪U)
    (hx : c.cover.InChart (c.chart j) x) :
    (c.cover.integralPointsEquiv (c.chart j) ⟨x, hx⟩).val ∈ (c.integralLocus j).carrier ↔
      x.closedImage ∈ Set.range (c.pres.inclusion j).hom :=
  c.cover.integralPointsEquiv_mem_integralReductionPoints (c.chart j) _ _ ⟨x, hx⟩

/-- Every integral point belongs to a unique residue chart piece. -/
theorem existsUnique_integralLocus (x : S.Points 𝒪U) :
    ∃! j, ∃ hx : c.cover.InChart (c.chart j) x,
      (c.cover.integralPointsEquiv (c.chart j) ⟨x, hx⟩).val ∈ (c.integralLocus j).carrier := by
  obtain ⟨j, hj, huniq⟩ := (c.pres.partition x.closedImage).mp (Set.mem_univ _)
  have hx : c.cover.InChart (c.chart j) x :=
    (c.cover.inChart_iff_closedImage (c.chart j) x).mpr (c.sub_chart j hj)
  exact ⟨j, ⟨hx, (c.mem_integralLocus_iff j x hx).mpr hj⟩,
    fun k ⟨hk, h⟩ => huniq k ((c.mem_integralLocus_iff k x hk).mp h)⟩

private theorem labelSpacePoint_chart_hom {R : Type} [CommRing R] [Algebra ℂ R]
    (j : c.pres.index) (x : S.Points R) (hx : c.cover.InChart (c.chart j) x) :
    (labelSpacePoint (fun l =>
      MvPolynomial.aeval (c.cover.coords (c.chart j) x hx) (c.fn j l))).hom =
      Spec.map (CommRingCat.ofHom (c.cover.eval (c.chart j) x hx).toRingHom) ≫ c.labelHom j := by
  rw [labelSpacePoint_hom, labelHom, ← specMapAlgHom_comp]
  have he : MvPolynomial.aeval (R := ℂ) (fun l =>
      MvPolynomial.aeval (c.cover.coords (c.chart j) x hx) (c.fn j l)) =
      (c.cover.eval (c.chart j) x hx).comp (MvPolynomial.aeval (R := ℂ)
        (fun l => c.cover.polynomialMap (c.chart j) (c.fn j l))) := by
    ext l
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
    rw [c.cover.aeval_coords, AlgHom.comp_apply]
  rw [he]

private theorem labelSpacePoint_closedImage_mem {R : Type} [CommRing R] [Algebra ℂ R]
    [IsLocalRing R] (j : c.pres.index) (x : S.Points R) (hx : c.cover.InChart (c.chart j) x)
    (h : x.closedImage ∈ Set.range (c.pres.inclusion j).hom) :
    (labelSpacePoint (fun l =>
      MvPolynomial.aeval (c.cover.coords (c.chart j) x hx) (c.fn j l))).closedImage ∈
      c.image j := by
  obtain ⟨y, hy⟩ := h
  let f := Spec.map (CommRingCat.ofHom (c.cover.eval (c.chart j) x hx).toRingHom)
  let p : Spec (CommRingCat.of R) := IsLocalRing.closedPoint R
  have hclosed : f p = c.pieceLift j y := by
    apply (c.cover.affine (c.chart j)).fromSpec.isOpenEmbedding.injective
    rw [c.pieceLift_fac_apply, hy]
    change (Spec.map (CommRingCat.ofHom (c.cover.eval (c.chart j) x hx).toRingHom) ≫
      (c.cover.affine (c.chart j)).fromSpec) p = _
    rw [c.cover.eval_spec]
    rfl
  refine ⟨y, ?_⟩
  rw [Object.Points.closedImage, c.labelSpacePoint_chart_hom]
  change (c.emb j).hom y = c.labelHom j (f p)
  rw [hclosed]
  exact congrArg (fun g : (c.pres.piece j).scheme ⟶ (labelSpace (c.dim j)).scheme => g y)
    (c.emb_coords j).symm

private def rawLabelOf (j : c.pres.index) :
    GammaGroundMap (c.integralLocus j)
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) (c.dim j))) :=
  let P := fun l => MvPolynomial.map (ambientComplexFieldHom ambient.e) (c.fn j l)
  let p := nativeVFPolynomialMap (c.integralLocus j) P
    (fun l k => DiamondIntegral.Section8.Milnor.fN_coeff_mem ambient (c.fn j l) k)
  (leadingTermMap _).comp p

private theorem rawLabelOf_apply (j : c.pres.index) (a : c.integralLocus j) :
    (c.rawLabelOf j a).val =
      fun l => DiamondIntegral.Section2.rv 𝕌 (MvPolynomial.aeval a.val.1 (c.fn j l)) := by
  funext l
  change DiamondIntegral.Section2.rv 𝕌 (MvPolynomial.eval a.val.1
    (MvPolynomial.map (ambientComplexFieldHom ambient.e) (c.fn j l))) = _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  rfl

private theorem rawLabelOf_mem (j : c.pres.index) (a : c.integralLocus j) :
    (c.rawLabelOf j a).val ∈ (c.labels j).carrier := by
  obtain ⟨ha, hc⟩ := a.property
  let x := (c.cover.integralPointsEquiv (c.chart j)).symm ⟨a.val, ha⟩
  let b := fun l => MvPolynomial.aeval (c.cover.coords (c.chart j) x.val x.property) (c.fn j l)
  have himage : (labelSpacePoint b).closedImage ∈ c.image j :=
    c.labelSpacePoint_closedImage_mem j x.val x.property hc
  have htorus := c.image_subset_torusLocus j
  have hunit := labelSpaceCoords_isUnit_of_mem_torusLocus (labelSpacePoint b) (htorus himage)
  have hmem := (mem_resPoints_iff_closedImage (c.image j) (c.image_constructible j) htorus
    (labelSpacePoint b) hunit).mpr himage
  change (fun l => DiamondIntegral.Section2.rv 𝕌
    ((labelSpaceCoords (labelSpacePoint b) l : 𝒪U) : VFU)) ∈ (c.labels j).carrier at hmem
  rw [labelSpaceCoords_point] at hmem
  have hcoords : a.val.1 =
      fun k => ((c.cover.coords (c.chart j) x.val x.property k : 𝒪U) : VFU) := by
    rw [← c.cover.integralPointsEquiv_coords (c.chart j) x, Equiv.apply_symm_apply]
  have hEval : MvPolynomial.aeval a.val.1 =
      ambientIntegralInclusion.comp (MvPolynomial.aeval (c.cover.coords (c.chart j) x.val x.property)) := by
    ext k
    simp [hcoords]
  rw [c.rawLabelOf_apply, hEval]
  exact hmem

/-- The definable residue label map for integral tuples reducing to a piece. -/
def labelOf (j : c.pres.index) :
    GammaGroundMap (c.integralLocus j) (c.labels j).toGammaGroundDefSet :=
  (c.rawLabelOf j).corestrict (c.rawLabelOf_mem j)

/-- The label coordinates are the RV values of the evaluated polynomials. -/
theorem labelOf_apply (j : c.pres.index) (a : c.integralLocus j) :
    (c.labelOf j a).val =
      fun l => DiamondIntegral.Section2.rv 𝕌 (MvPolynomial.aeval a.val.1 (c.fn j l)) :=
  c.rawLabelOf_apply j a

end ResidueChart

section ResidueChartConstruction

attribute [local instance] Object.reduced

private abbrev ResidueStratumIndex {S : Object} (a : AffineCoordinates S) :=
  (i : Fin a.m) × Finset (Fin (a.n i))

private def residueStratum {S : Object} (a : AffineCoordinates S)
    (j : ResidueStratumIndex a) : Set S.scheme :=
  {x | x ∈ a.U j.1 ∧ (∀ k : Fin a.m, k < j.1 → x ∉ a.U k) ∧
    ∀ l : Fin (a.n j.1), l ∈ j.2 ↔ x ∈ S.scheme.basicOpen (a.coord j.1 l)}

private theorem residueStratum_isLocallyClosed {S : Object} (a : AffineCoordinates S)
    (j : ResidueStratumIndex a) : IsLocallyClosed (residueStratum a j) := by
  let V (l : Fin (a.n j.1)) : Set S.scheme := S.scheme.basicOpen (a.coord j.1 l)
  let O := (a.U j.1 : Set S.scheme) ∩ ⋂ l : j.2, V l.1
  let Z := (⋃ k : {k : Fin a.m // k < j.1}, (a.U k.1 : Set S.scheme))ᶜ ∩
    ⋂ l : {l : Fin (a.n j.1) // l ∉ j.2}, (V l.1)ᶜ
  refine ⟨O, Z, (a.U j.1).isOpen.inter (isOpen_iInter_of_finite fun l => ?_),
    (isOpen_iUnion fun k : {k : Fin a.m // k < j.1} => (a.U k.1).isOpen).isClosed_compl.inter
      (isClosed_iInter fun l => ?_), ?_⟩
  · exact (S.scheme.basicOpen (a.coord j.1 l.1)).isOpen
  · exact (S.scheme.basicOpen (a.coord j.1 l.1)).isOpen.isClosed_compl
  ext x
  simp only [residueStratum, O, Z, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_compl_iff, Set.mem_iUnion, not_exists, Subtype.forall]
  exact ⟨fun ⟨hU, hprior, hV⟩ => ⟨⟨hU, fun l hl => (hV l).mp hl⟩,
    hprior, fun l hl h => hl ((hV l).mpr h)⟩,
    fun ⟨⟨hU, hplus⟩, hprior, hzero⟩ => ⟨hU, hprior, fun l =>
      ⟨hplus l, fun h => by by_contra hl; exact hzero l hl h⟩⟩⟩

private theorem residueStratum_partition {S : Object} (a : AffineCoordinates S) (x : S.scheme) :
    ∃! j, x ∈ residueStratum a j := by
  let charts := Finset.univ.filter fun i : Fin a.m => x ∈ a.U i
  obtain ⟨i, hi⟩ := a.cover x
  have hcharts : charts.Nonempty := ⟨i, by simpa [charts] using hi⟩
  let k := charts.min' hcharts
  let active := Finset.univ.filter fun l : Fin (a.n k) => x ∈ S.scheme.basicOpen (a.coord k l)
  have hk : x ∈ a.U k := by
    simpa [k, charts] using charts.min'_mem hcharts
  have hprior (l : Fin a.m) (hl : l < k) : x ∉ a.U l := by
    intro hx
    exact (not_le_of_gt hl) (charts.min'_le l (by simpa [charts] using hx))
  refine ⟨⟨k, active⟩, ⟨hk, hprior, fun l => by simp [active]⟩, ?_⟩
  rintro ⟨l, t⟩ ⟨ht, htprior, htactive⟩
  rcases lt_trichotomy l k with h | h | h
  · exact (hprior l h ht).elim
  · subst l
    congr
    ext z
    exact (htactive z).trans (by simp [active])
  · exact (htprior k h hk).elim

private def residueSelected {n : ℕ} (s : Finset (Fin n)) (l : Fin s.card) : Fin n :=
  (s.equivFin.symm l).1

private def residueZeroOmitted {n : ℕ} (s : Finset (Fin n)) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin s.card) ℂ :=
  MvPolynomial.aeval fun l => if h : l ∈ s then MvPolynomial.X (s.equivFin ⟨l, h⟩) else 0

private theorem residueZeroOmitted_comp_rename {n : ℕ} (s : Finset (Fin n)) :
    (residueZeroOmitted s).comp (MvPolynomial.rename (residueSelected s)) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  intro l
  simp [residueZeroOmitted, residueSelected, (s.equivFin.symm l).2]

private theorem residueZeroOmitted_surjective {n : ℕ} (s : Finset (Fin n)) :
    Function.Surjective (residueZeroOmitted s) := by
  intro p
  refine ⟨MvPolynomial.rename (residueSelected s) p, ?_⟩
  exact DFunLike.congr_fun (residueZeroOmitted_comp_rename s) p

private theorem mem_range_residueZeroOmitted {n : ℕ} (s : Finset (Fin n))
    (p : PrimeSpectrum (MvPolynomial (Fin n) ℂ))
    (hp : ∀ l ∉ s, MvPolynomial.X l ∈ p.asIdeal) :
    p ∈ Set.range (Spec.map (CommRingCat.ofHom (residueZeroOmitted s).toRingHom)) := by
  change p ∈ Set.range (PrimeSpectrum.comap (residueZeroOmitted s).toRingHom)
  rw [range_comap_of_surjective _ _ (residueZeroOmitted_surjective s)]
  change RingHom.ker (residueZeroOmitted s).toRingHom ≤ p.asIdeal
  let eval := MvPolynomial.aeval (R := ℂ) fun l =>
    Ideal.Quotient.mkₐ ℂ p.asIdeal (MvPolynomial.X (residueSelected s l))
  have he : eval.comp (residueZeroOmitted s) = Ideal.Quotient.mkₐ ℂ p.asIdeal := by
    apply MvPolynomial.algHom_ext
    intro l
    by_cases hl : l ∈ s
    · simp [eval, residueZeroOmitted, hl, residueSelected]
    · simpa [eval, residueZeroOmitted, hl] using
        ((Ideal.Quotient.eq_zero_iff_mem).mpr (hp l hl)).symm
  intro f hf
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ ℂ p.asIdeal f = 0
  rw [← he, AlgHom.comp_apply, show residueZeroOmitted s f = 0 from hf, map_zero]

private theorem residueChartLift_isImmersion {S T : Object} (a : AffineCoordinates S) (i : Fin a.m)
    (f : T.scheme ⟶ S.scheme) [IsImmersion f] (hf : Set.range f ⊆ a.U i) :
    IsImmersion (residueChartLift a i f hf) := by
  have h : residueChartLift a i f hf ≫ (a.affine i).fromSpec = f :=
    IsOpenImmersion.lift_fac _ _ _
  let : IsImmersion (residueChartLift a i f hf ≫ (a.affine i).fromSpec) := h.symm ▸ inferInstance
  exact IsImmersion.of_comp _ (a.affine i).fromSpec

set_option maxHeartbeats 800000 in
private theorem residueProjection_isImmersion {S T : Object} (a : AffineCoordinates S) (i : Fin a.m)
    (s : Finset (Fin (a.n i))) (f : Morphism T S) [IsImmersion f.hom]
    (hf : Set.range f.hom ⊆ a.U i)
    (hz : ∀ y : T.scheme, ∀ l ∉ s, f.hom y ∉ S.scheme.basicOpen (a.coord i l)) :
    IsImmersion (residueChartLift a i f.hom hf ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ)
        (fun l => a.polynomialMap i (MvPolynomial.X (residueSelected s l)))).toRingHom)) := by
  let g := residueChartLift a i f.hom hf
  let full := Spec.map (CommRingCat.ofHom (a.polynomialMap i).toRingHom)
  let proj := Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (residueSelected s)).toRingHom)
  let ins := Spec.map (CommRingCat.ofHom (residueZeroOmitted s).toRingHom)
  let : IsImmersion g := residueChartLift_isImmersion a i f.hom hf
  let : IsClosedImmersion full := IsClosedImmersion.spec_of_surjective _ (a.polynomialMap_surjective i)
  let : IsClosedImmersion ins := IsClosedImmersion.spec_of_surjective _ (residueZeroOmitted_surjective s)
  have hzero : Set.range (g ≫ full) ⊆ Set.range ins := by
    rintro _ ⟨y, rfl⟩
    apply mem_range_residueZeroOmitted s
    intro l hl
    have hn := hz y l hl
    have hg : g ≫ (a.affine i).fromSpec = f.hom := IsOpenImmersion.lift_fac _ _ _
    rw [← hg] at hn
    change (a.affine i).fromSpec (g y) ∉ S.scheme.basicOpen (a.coord i l) at hn
    change g y ∉ (a.affine i).fromSpec ⁻¹ᵁ S.scheme.basicOpen (a.coord i l) at hn
    rw [(a.affine i).fromSpec_preimage_basicOpen] at hn
    rw [PrimeSpectrum.mem_basicOpen, not_not] at hn
    change MvPolynomial.X l ∈ ((full (g y)) : PrimeSpectrum (MvPolynomial (Fin (a.n i)) ℂ)).asIdeal
    change a.polynomialMap i (MvPolynomial.X l) ∈ (g y).asIdeal
    simpa only [AffineCoordinates.polynomialMap, MvPolynomial.aeval_X] using hn
  let t := reducedImmersionLift ins (g ≫ full) hzero
  have ht : t ≫ ins = g ≫ full := reducedImmersionLift_fac _ _ _
  let : IsImmersion (t ≫ ins) := ht.symm ▸ inferInstance
  let : IsImmersion t := IsImmersion.of_comp _ ins
  have hproj : ins ≫ proj = 𝟙 _ := by
    dsimp [ins, proj]
    rw [← Spec.map_comp]
    have h := residueZeroOmitted_comp_rename s
    exact (congrArg (fun φ : MvPolynomial (Fin s.card) ℂ →ₐ[ℂ] _ =>
      Spec.map (CommRingCat.ofHom φ.toRingHom)) h).trans (Spec.map_id _)
  have hpoly : MvPolynomial.aeval (R := ℂ)
      (fun l => a.polynomialMap i (MvPolynomial.X (residueSelected s l))) =
      (a.polynomialMap i).comp (MvPolynomial.rename (residueSelected s)) := by
    apply MvPolynomial.algHom_ext
    intro l
    simp
  rw [hpoly]
  change IsImmersion (g ≫ Spec.map (CommRingCat.ofHom
    ((a.polynomialMap i).comp (MvPolynomial.rename (residueSelected s))).toRingHom))
  rw [show Spec.map (CommRingCat.ofHom
    ((a.polynomialMap i).comp (MvPolynomial.rename (residueSelected s))).toRingHom) = full ≫ proj from
      specMapAlgHom_comp _ _]
  rw [← Category.assoc, ← ht, Category.assoc, hproj, Category.comp_id]
  infer_instance

/-- A variety with trivial action has residue charts subordinate to any affine coordinate cover. -/
theorem exists_residueChart (S : Object) (hS : TrivialAction S) (a : AffineCoordinates S) :
    ∃ c : ResidueChart S, c.cover = a := by
  classical
  let hLC := residueStratum_isLocallyClosed a
  let hInv (j : ResidueStratumIndex a) := hS.invariant (residueStratum a j)
  let pieces := fun j => subsetObject S (residueStratum a j) (hLC j) (hInv j)
  let incl := fun j => subsetInclusion S (residueStratum a j) (hLC j) (hInv j)
  have hR (j) : Set.range (incl j).hom = residueStratum a j :=
    subsetInclusion_range _ _ _ _
  have hI (j) : IsImmersion (incl j).hom := subsetInclusion_immersion _ _ _ _
  let pres : ImmersedPresentation S Set.univ :=
    { index := ResidueStratumIndex a
      finite := inferInstance
      piece := pieces
      inclusion := incl
      immersion := hI
      contained := fun _ => Set.subset_univ _
      partition := fun x => by
        refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
        obtain ⟨j, hj, hu⟩ := residueStratum_partition a x
        exact ⟨j, (hR j).symm.subset hj, fun k hk => hu k ((hR k).subset hk)⟩ }
  have hsub (j : ResidueStratumIndex a) : Set.range (incl j).hom ⊆ a.U j.1 := by
    rw [hR]
    exact fun _ hx => hx.1
  let g (j : ResidueStratumIndex a) := residueChartLift a j.1 (incl j).hom (hsub j)
  have hg (j) : g j ≫ (a.affine j.1).fromSpec = (incl j).hom := IsOpenImmersion.lift_fac _ _ _
  let fn (j : ResidueStratumIndex a) (l : Fin j.2.card) :
      MvPolynomial (Fin (a.n j.1)) ℂ := MvPolynomial.X (residueSelected j.2 l)
  let B (j : ResidueStratumIndex a) :=
    MvPolynomial.aeval (R := ℂ) (fun l => a.polynomialMap j.1 (fn j l))
  let e (j : ResidueStratumIndex a) : Morphism (pieces j) (labelSpace j.2.card) :=
    { hom := g j ≫ Spec.map (CommRingCat.ofHom (B j).toRingHom)
      overC := by
        change (g j ≫ Spec.map (CommRingCat.ofHom (B j).toRingHom)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin j.2.card) ℂ))) = _
        rw [Category.assoc, ← Spec.map_comp]
        have hc : CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin j.2.card) ℂ)) ≫
            CommRingCat.ofHom (B j).toRingHom = chartToC S (a.U j.1) := by
          apply CommRingCat.hom_ext
          ext z
          exact (B j).commutes z
        rw [hc, chartToC_spec S (a.affine j.1), ← Category.assoc, hg, (incl j).overC]
      equivariant := fun η => by
        have htr : (pieces j).action η = 1 := by
          let := hI j
          apply Aut.ext
          apply CategoryTheory.Iso.ext
          apply (cancel_mono (incl j).hom).mp
          rw [(incl j).equivariant η, hS η]
          simp
        rw [htr, labelSpace_trivial j.2.card η]
        simp }
  refine ⟨{
    cover := a
    pres := pres
    chart := Sigma.fst
    sub_chart := hsub
    dim := fun j => j.2.card
    fn := fn
    unit := ?_
    emb := e
    emb_immersion := ?_
    emb_coords := fun _ => rfl }, rfl⟩
  · intro j l x hx
    have hm : x ∈ residueStratum a j := (hR j).subset hx
    have hl : residueSelected j.2 l ∈ j.2 := (j.2.equivFin.symm l).2
    simpa [fn, AffineCoordinates.polynomialMap] using (hm.2.2 (residueSelected j.2 l)).mp hl
  · intro j
    let := hI j
    apply residueProjection_isImmersion a j.1 j.2 (incl j) (hsub j)
    intro y l hl hy
    have hm : (incl j).hom y ∈ residueStratum a j :=
      (hR j).subset (Set.mem_range_self y)
    exact hl ((hm.2.2 l).mpr hy)

end ResidueChartConstruction

private abbrev ptCover : AffineCoordinates pt where
  m := 1
  U := fun _ => ⊤
  affine := fun _ => show IsAffineOpen (⊤ : (Spec (.of ℂ)).Opens) from isAffineOpen_top _
  cover := fun _ => ⟨0, trivial⟩
  n := fun _ => 0
  coord := fun _ => Fin.elim0
  generates := by
    intro _ s
    let e : Γ(pt.scheme, ⊤) ≅ CommRingCat.of ℂ := Scheme.ΓSpecIso (CommRingCat.of ℂ)
    refine ⟨MvPolynomial.C (e.hom s), ?_⟩
    rw [MvPolynomial.aeval_C]
    change chartToC pt ⊤ (e.hom s) = s
    have h : chartToC pt ⊤ = e.inv := by
      rw [chartToC, pt_toC]
      have hid : (𝟙 pt.scheme : pt.scheme ⟶ pt.scheme).appLE ⊤ ⊤
          (by rw [Scheme.Hom.preimage_top]) = 𝟙 Γ(pt.scheme, ⊤) := by
        change (𝟙 pt.scheme : pt.scheme ⟶ pt.scheme).appLE ⊤ ((𝟙 pt.scheme) ⁻¹ᵁ ⊤) le_rfl = _
        rw [Scheme.Hom.appLE_eq_app]
        exact Scheme.Hom.id_app _
      change e.inv ≫ _ = e.inv
      rw [hid, Category.comp_id]
    rw [h]
    exact Iso.hom_inv_id_apply e s

private def ptPresentation : ImmersedPresentation pt Set.univ where
  index := PUnit
  finite := inferInstance
  piece := fun _ => pt
  inclusion := fun _ => Morphism.id pt
  immersion := fun _ => inferInstanceAs (IsImmersion (𝟙 pt.scheme))
  contained := fun _ => Set.subset_univ _
  partition := fun p => by
    refine ⟨fun _ => ⟨PUnit.unit, ⟨p, by rfl⟩, fun j _ => Subsingleton.elim _ _⟩,
      fun _ => trivial⟩

private theorem ptLabelToC_isIso : IsIso (labelSpace 0).toC := by
  change IsIso (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 0) ℂ))))
  exact rationalAffineObject_zero_toC_isIso

attribute [local instance] ptLabelToC_isIso

private def ptLabelMap : Morphism pt (labelSpace 0) where
  hom := pt.toC ≫ inv (labelSpace 0).toC
  overC := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  equivariant := fun η => by
    rw [pt_trivial η, labelSpace_trivial 0 η]
    simp

/-- The residue chart on the point has one piece and no label coordinates. -/
def ResidueChart.point : ResidueChart pt where
  cover := ptCover
  pres := ptPresentation
  chart := fun _ => 0
  sub_chart := fun _ => Set.subset_univ _
  dim := fun _ => 0
  fn := fun _ => Fin.elim0
  unit := fun _ l => Fin.elim0 l
  emb := fun _ => ptLabelMap
  emb_immersion := fun _ => by
    change IsImmersion (pt.toC ≫ inv (labelSpace 0).toC)
    infer_instance
  emb_coords := fun j => by
    apply (cancel_mono (labelSpace 0).toC).mp
    rw [ptLabelMap.overC, Category.assoc]
    have h : Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ)
        (fun l => ptCover.polynomialMap 0 (Fin.elim0 l))).toRingHom) ≫ (labelSpace 0).toC =
        Spec.map (chartToC pt (ptCover.U 0)) := by
      change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 0) ℂ))) = _
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      exact (MvPolynomial.aeval (R := ℂ)
        (fun l => ptCover.polynomialMap 0 (Fin.elim0 l))).commutes z
    rw [h, chartToC_spec pt (ptCover.affine 0), ← Category.assoc, residueChartLift_fac]
    exact (ptPresentation.inclusion j).overC

end MotivicDuality.Section2
