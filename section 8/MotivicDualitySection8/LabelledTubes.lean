import Batteries.Tactic.OpenPrivate
import MotivicDualitySection2.NearbyOriginCheck
import MotivicDualitySection8.ExplicitSets
import MotivicDualitySection6.Axes
import MotivicDualitySection4.LogVolume

/-!
# Labelled tubes over the zero locus of a polynomial

For a polynomial `f` in `d` variables, `S` its reduced zero locus, a definable set `A` of `n`-tuples of the valued field and a choice `π` of
`d` of the coordinates, `tubeOver f c hc π A` is the set of the elements of `A` whose coordinates `π` are integral and reduce to a point of
`S`, labelled by that point. The nearby tube of `f` and its thickened cyclic tubes are of this form.

If a polynomial bijection takes `A` to the product of a definable set `D` and of the integral points of an affine space `U` with reduction in
`C`, and the labels correspond under a morphism `U ⟶ S`, then the class of `tubeOver` is the class of `D` times that of a smooth tube.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section7
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm (Rloc Lunit)
open DiamondIntegral.Section8.Milnor (fN tN tN_mem)
open DiamondIntegral.Section5.PuiseuxOriginal (ambientComplexFieldHom)
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4

open private labelSpaceAffineCover labelSpaceAffineCover_coords leadingTermMap from MotivicDualitySection2.ResidueCharts
open private nearbyTubeCentres_constructible nearbyTubeCentres_subset nearbyTubeLabelPoint_closedImage nearbyPolynomial_rv_eq_of_reduce
  from MotivicDualitySection2.NearbyTube

attribute [local instance] Object.reduced

/-- The coordinates of affine space, as an atlas with one chart. -/
abbrev spaceCoordinates (d : ℕ) : AffineCoordinates (labelSpace d) := labelSpaceAffineCover d

theorem spaceCoordinates_inChart {d : ℕ} (i : Fin (spaceCoordinates d).m) {R : Type} [CommRing R] [Algebra ℂ R]
    (x : (labelSpace d).Points R) : (spaceCoordinates d).InChart i x := fun _ _ => trivial

theorem spaceCoordinates_coords {d : ℕ} (i : Fin (spaceCoordinates d).m) {R : Type} [CommRing R] [Algebra ℂ R]
    (x : (labelSpace d).Points R) (hx : (spaceCoordinates d).InChart i x) : (spaceCoordinates d).coords i x hx = labelSpaceCoords x := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact labelSpaceAffineCover_coords x

section Tubes

variable {d n : ℕ} (f : MvPolynomial (Fin d) ℂ)

/-- The reduced zero locus of `f` in affine space. -/
abbrev locus : Object := nearbyZero (labelSpace_trivial d) (originCheckFunction f)

/-- The inclusion of the reduced zero locus. -/
abbrev locusInclusion : Morphism (locus f) (labelSpace d) := nearbyZeroInclusion (labelSpace_trivial d) (originCheckFunction f)

variable (c : ResidueChart (locus f))
  (hc : c.cover = nearbyZeroCoordinates (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d))

/-- The points of affine space on the residue piece `j` of `S`. -/
abbrev centres (j : c.pres.index) : Set (labelSpace d).scheme :=
  nearbyTubeCentres (labelSpace_trivial d) (originCheckFunction f) c j

/-- The polynomials defining the labels on the residue piece `j`. -/
abbrev labelPolynomials (j : c.pres.index) : Fin (c.dim j) → MvPolynomial (Fin d) ℂ :=
  nearbyTubePolynomials (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc j

variable (π : Fin d → Fin n) (A : Set (Fin n → VFU)) (hA : Def A)

private def tubeOverDomain (j : c.pres.index) : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
  ⟨_, (((spaceCoordinates d).integralReductionPoints
      (nearbyTubeChart (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc j) (centres f c j)
      (nearbyTubeCentres_constructible _ _ c j)).definable.preimage (universalMixedCoordinateMap S_base.real π id)).inter hA⟩

private theorem tubeOverDomain_mem (j : c.pres.index) (z : Tup n) :
    z ∈ (tubeOverDomain f c hc π A hA j).carrier ↔
      z.1 ∈ A ∧ ∃ x : (labelSpace d).Points 𝒪U, x.closedImage ∈ centres f c j ∧ ∀ k, z.1 (π k) = ((labelSpaceCoords x k : 𝒪U) : VFU) := by
  let a := spaceCoordinates d
  let i := nearbyTubeChart (labelSpace_trivial d) (originCheckFunction f) a c hc j
  change ((z.1 ∘ π, z.2 ∘ id) ∈
    (a.integralReductionPoints i (centres f c j) (nearbyTubeCentres_constructible _ _ c j)).carrier ∧ z.1 ∈ A) ↔ _
  rw [and_comm]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hz, hcentre⟩
    let x := (a.integralPointsEquiv i).symm ⟨_, hz⟩
    have hx : (a.integralPointsEquiv i x).val = (z.1 ∘ π, z.2 ∘ id) := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    refine ⟨x.val, hcentre, fun k => ?_⟩
    have h := congrFun (congrArg Prod.fst hx) k
    rw [a.integralPointsEquiv_coords, spaceCoordinates_coords] at h
    exact h.symm
  · rintro ⟨x, hcentre, hx⟩
    have h : (z.1 ∘ π, z.2 ∘ id) = (a.integralPointsEquiv i ⟨x, spaceCoordinates_inChart i x⟩).val := by
      refine Prod.ext ?_ (Subsingleton.elim _ _)
      rw [a.integralPointsEquiv_coords, spaceCoordinates_coords]
      exact funext hx
    rw [h]
    exact (a.integralPointsEquiv_mem_integralReductionPoints i _ _ ⟨x, _⟩).mpr hcentre

private def tubeOverRawLabel (j : c.pres.index) :
    GammaGroundMap (tubeOverDomain f c hc π A hA j) (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) (c.dim j))) :=
  let D := tubeOverDomain f c hc π A hA j
  let σ := nativeMixedCoordinateMap D π (id : Fin 0 → Fin 0)
  let P := labelPolynomials f c hc j
  let p := nativeVFPolynomialMap _
    (fun l => MvPolynomial.map (ambientComplexFieldHom ambient.e) (P l))
    (fun l k => DiamondIntegral.Section8.Milnor.fN_coeff_mem ambient (P l) k)
  (leadingTermMap _).comp (p.comp σ)

private theorem tubeOverRawLabel_apply (j : c.pres.index) (z : tubeOverDomain f c hc π A hA j) :
    (tubeOverRawLabel f c hc π A hA j z).val =
      fun l => rv 𝕌 (MvPolynomial.aeval (z.val.1 ∘ π) (labelPolynomials f c hc j l)) := by
  funext l
  change rv 𝕌 (MvPolynomial.eval (z.val.1 ∘ π)
      (MvPolynomial.map (ambientComplexFieldHom ambient.e) (labelPolynomials f c hc j l))) = _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  rfl

private theorem tubeOverRawLabel_mem (j : c.pres.index) (z : tubeOverDomain f c hc π A hA j) :
    (tubeOverRawLabel f c hc π A hA j z).val ∈ (c.labels j).carrier := by
  obtain ⟨_, x, hcentre, hz⟩ := (tubeOverDomain_mem f c hc π A hA j z.val).mp z.property
  let P := labelPolynomials f c hc j
  let i := nearbyTubeChart (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc j
  let hx := spaceCoordinates_inChart i x
  let w := labelSpacePoint (fun l => MvPolynomial.aeval ((spaceCoordinates d).coords _ x hx) (P l))
  have hu (l : Fin (c.dim j)) : IsUnit (labelSpaceCoords w l) := by
    simpa only [w, labelSpaceCoords_point] using
      nearbyTube_label_isUnit (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc j x hx hcentre l
  have hl := (mem_resPoints_iff_closedImage (c.image j) (c.image_constructible j)
    (c.image_subset_torusLocus j) w hu).mpr
      (nearbyTubeLabelPoint_closedImage (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc j x hx hcentre)
  rw [tubeOverRawLabel_apply, show z.val.1 ∘ π = fun k => ((labelSpaceCoords x k : 𝒪U) : VFU) from funext hz]
  simp only [aeval_coe_𝒪U]
  simpa only [w, labelSpaceCoords_point, ResidueChart.labels, spaceCoordinates_coords] using hl

/-- The elements of `A` whose coordinates `π` are integral and reduce to a point of `S`, labelled by that point. -/
def tubeOver : SVF (locus f) c where
  piece j := ⟨⟨n, 0, tubeOverDomain f c hc π A hA j, fun _ => Set.toFinite _⟩,
    (tubeOverRawLabel f c hc π A hA j).corestrict (tubeOverRawLabel_mem f c hc π A hA j)⟩

theorem tubeOver_mem (j : c.pres.index) (z : Tup n) :
    z ∈ ((tubeOver f c hc π A hA).piece j).A.domain.carrier ↔
      z.1 ∈ A ∧ ∃ x : (labelSpace d).Points 𝒪U, x.closedImage ∈ centres f c j ∧ ∀ k, z.1 (π k) = ((labelSpaceCoords x k : 𝒪U) : VFU) :=
  tubeOverDomain_mem f c hc π A hA j z

theorem tubeOver_label (j : c.pres.index) (z : ((tubeOver f c hc π A hA).piece j).A.domain) :
    (((tubeOver f c hc π A hA).piece j).h z).val =
      fun l => rv 𝕌 (MvPolynomial.aeval (z.val.1 ∘ π) (labelPolynomials f c hc j l)) :=
  tubeOverRawLabel_apply f c hc π A hA j z

variable {A}

/-- Only the elements over `S` count. -/
theorem cls_tubeOver_congr {B : Set (Fin n → VFU)} (hB : Def B)
    (h : ∀ z x, (∀ k, z (π k) = ((labelSpaceCoords x k : 𝒪U) : VFU)) → x.closedImage ∈ Set.range (locusInclusion f).hom → (z ∈ A ↔ z ∈ B)) :
    KVF.cls (tubeOver f c hc π A hA) = KVF.cls (tubeOver f c hc π B hB) := by
  refine KVF.cls_iso ⟨fun j => ⟨GammaGroundBijection.ofCarrierEq (Set.ext fun z => ?_), fun z => Subtype.ext ?_⟩⟩
  · rw [tubeOver_mem, tubeOver_mem]
    refine and_congr_left ?_
    rintro ⟨x, ⟨y, hy⟩, hx⟩
    exact h z.1 x hx ⟨_, hy⟩
  · rw [tubeOver_label, tubeOver_label]
    rfl

/-- Labelled tubes are additive. -/
theorem cls_tubeOver_union {B C : Set (Fin n → VFU)} (hB : Def B) (hC : Def C) (h : A = B ∪ C) (hd : Disjoint B C) :
    KVF.cls (tubeOver f c hc π A hA) = KVF.cls (tubeOver f c hc π B hB) + KVF.cls (tubeOver f c hc π C hC) := by
  have hBA : B ⊆ A := h ▸ Set.subset_union_left
  let X := tubeOver f c hc π A hA
  have hsub (j) : ((tubeOver f c hc π B hB).piece j).A.domain.carrier ⊆ (X.piece j).A.domain.carrier := fun z hz => by
    rw [tubeOver_mem] at hz ⊢
    exact ⟨hBA hz.1, hz.2⟩
  rw [KVF.cls_scissor X (fun j => ((tubeOver f c hc π B hB).piece j).A.domain) hsub]
  congr 1
  refine KVF.cls_iso ⟨fun j => ⟨GammaGroundBijection.ofCarrierEq (Set.ext fun z => ?_), fun z => Subtype.ext ?_⟩⟩
  · change (z ∈ (X.piece j).A.domain.carrier ∧ z ∉ ((tubeOver f c hc π B hB).piece j).A.domain.carrier) ↔ _
    rw [tubeOver_mem, tubeOver_mem, tubeOver_mem, h]
    constructor
    · rintro ⟨⟨h1 | h1, h2⟩, h3⟩
      · exact absurd ⟨h1, h2⟩ h3
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨Or.inr h1, h2⟩, fun h3 => Set.disjoint_left.mp hd h3.1 h1⟩
  · rw [tubeOver_label]
    exact (tubeOver_label f c hc π A hA j ⟨z.val, z.property.1⟩).symm

/-- The labels of a tube, computed at any integral point of `S` with the same reduction. -/
theorem labelOf_eq_of_reduce (j : c.pres.index) (x : (labelSpace d).Points 𝒪U) (hx : x.closedImage ∈ centres f c j)
    (y : (locus f).Points 𝒪U) (hy : c.cover.InChart (c.chart j) y)
    (hyj : (c.cover.integralPointsEquiv (c.chart j) ⟨y, hy⟩).val ∈ (c.integralLocus j).carrier)
    (h : reduceLocalPoint (y.map (locusInclusion f)) = reduceLocalPoint x) :
    (c.labelOf j ⟨_, hyj⟩).val =
      fun l => rv 𝕌 (MvPolynomial.aeval (fun k => ((labelSpaceCoords x k : 𝒪U) : VFU)) (labelPolynomials f c hc j l)) := by
  have hu := nearbyTube_label_isUnit (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc j x
    (spaceCoordinates_inChart _ x) hx
  rw [c.labelOf_apply j]
  funext l
  have hul := hu l
  clear hu
  revert hul
  unfold labelPolynomials
  cases c with
  | mk cover pres chart sub_chart dim fn unit emb emb_immersion emb_coords =>
    cases hc
    intro hul
    change rv 𝕌 (MvPolynomial.aeval ((nearbyZeroCoordinates _ _ (spaceCoordinates d)).integralPointsEquiv (chart j) ⟨y, hy⟩).val.1
      (fn j l)) = rv 𝕌 (MvPolynomial.aeval _ (fn j l))
    rw [AffineCoordinates.integralPointsEquiv_coords]
    simp only [nearbyZeroCoordinates_coords]
    have h1 := nearbyPolynomial_rv_eq_of_reduce (spaceCoordinates d) (chart j) (fn j l) (spaceCoordinates_inChart _ (y.map (locusInclusion f)))
      (spaceCoordinates_inChart _ x) h hul
    simpa only [spaceCoordinates_coords] using h1

end Tubes

section Comparison

open private vfUnpack_snd vfScale_label from MotivicDualitySection2.BaseClasses

variable {d n m k : ℕ} (f : MvPolynomial (Fin d) ℂ) (c : ResidueChart (locus f))
  (hc : c.cover = nearbyZeroCoordinates (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d))

/-- The integral points of an affine space with reduction in `C`. -/
def integralOver (C : Set (labelSpace k).scheme) : Set (Fin k → VFU) :=
  {x | ∃ y : (labelSpace k).Points 𝒪U, y.closedImage ∈ C ∧ ∀ i, x i = ((labelSpaceCoords y i : 𝒪U) : VFU)}

/-- The identity of the space of labels, as a closed immersion in an affine space with trivial weights. -/
def flatEmbedding (k : ℕ) : Morphism (labelSpace k) (rationalAffineObject (fun _ : Fin k => (0 : ℚ))) := Morphism.id (labelSpace k)

instance flatEmbedding_closed (k : ℕ) : IsClosedImmersion (flatEmbedding k).hom :=
  inferInstanceAs (IsClosedImmersion (𝟙 (labelSpace k).scheme))

theorem flatEmbedding_coords (y : (labelSpace k).Points 𝒪U) (i : Fin k) :
    affinePointsEquiv (fun _ : Fin k => (0 : ℚ)) VFU ((y.baseChange ambientIntegralInclusion).map (flatEmbedding k)) i =
      ((labelSpaceCoords y i : 𝒪U) : VFU) := by
  have h : (y.baseChange ambientIntegralInclusion).map (flatEmbedding k) = y.baseChange ambientIntegralInclusion :=
    Object.Points.ext (Category.comp_id _)
  rw [h]
  exact congrFun (labelSpaceCoords_baseChange y ambientIntegralInclusion) i

variable (p : Morphism (labelSpace k) (locus f)) (C : Set (labelSpace k).scheme) (hC : Topology.IsConstructible C)

/-- The labelled integral points of an affine space over `S`, with reduction in `C`. -/
def flatTube : SVF (locus f) c :=
  smoothTube (flatEmbedding k) 1 (fun _ => 0) p c C (fun _ => by simp)
    (nearbyZero_trivial (labelSpace_trivial d) (originCheckFunction f)) hC

theorem flatTube_mem (j : c.pres.index) (z : Tup k) :
    z ∈ ((flatTube f c p C hC).piece j).A.domain.carrier ↔ ∃ y : (labelSpace k).Points 𝒪U, y.closedImage ∈ C ∧
      p.hom y.closedImage ∈ Set.range (c.pres.inclusion j).hom ∧ ∀ i, z.1 i = ((labelSpaceCoords y i : 𝒪U) : VFU) := by
  refine (smoothTube_piece_mem_iff (flatEmbedding k) p c C hC j 1 (fun _ => 0) _ _ z).trans ?_
  simp only [flatEmbedding_coords, zpow_zero, one_mul]
  constructor
  · rintro ⟨s, y, _, h⟩
    exact ⟨y, h⟩
  · rintro ⟨y, h⟩
    exact ⟨twistUniformizer, y, by simp, h⟩

theorem flatTube_label (j : c.pres.index) (z : ((flatTube f c p C hC).piece j).A.domain) (y : (labelSpace k).Points 𝒪U)
    (hy : y.closedImage ∈ C) (hp : (y.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom)
    (hz : ∀ i, z.val.1 i = ((labelSpaceCoords y i : 𝒪U) : VFU)) :
    ((flatTube f c p C hC).piece j).h z = c.labelOf j (smoothTubeImageTuple p c j y hp) :=
  smoothTube_piece_label (flatEmbedding k) p c C hC j 1 (fun _ => 0) _ _ twistUniformizer (by simp) y hy hp z
    fun i => by rw [flatEmbedding_coords, zpow_zero, one_mul]; exact hz i

variable (π : Fin d → Fin n) {A : Set (Fin n → VFU)} (hA : Def A) {D : Set (Fin m → VFU)} (hD : Def D)

/-- **Comparison of labelled tubes.** If the polynomial map `P` is a bijection from `A` to the product of `D` and of the integral points
with reduction in `C`, and the reduction of the coordinates `π` of a point of `A` is the image under `p` of the reduction of the last
coordinates of its image, then the class of the tube of `A` is the class of `D` times the class of the integral points. -/
theorem cls_tubeOver_eq (P : Fin (m + k) → MvPolynomial (Fin (n + 1)) ℂ) (hP : Set.BijOn (polyMap P) A (pair D (integralOver C)))
    (hred : ∀ z ∈ A, ∀ y : (labelSpace k).Points 𝒪U, (∀ i, polyMap P z (Fin.natAdd m i) = ((labelSpaceCoords y i : 𝒪U) : VFU)) →
      ∃ x : (labelSpace d).Points 𝒪U, (∀ i, z (π i) = ((labelSpaceCoords x i : 𝒪U) : VFU)) ∧
        reduceLocalPoint ((y.map p).map (locusInclusion f)) = reduceLocalPoint x) :
    KVF.cls (tubeOver f c hc π A hA) = KVF.smul c (cl D hD) (KVF.cls (flatTube f c p C hC)) := by
  refine Eq.trans ?_ (KVF.smul_cls (c := c) (obj D hD) (flatTube f c p C hC)).symm
  refine KVF.cls_iso ⟨fun j => ?_⟩
  let X := (tubeOver f c hc π A hA).piece j
  let T := (flatTube f c p C hC).piece j
  let A' : Set (Fin n → VFU) := {x | tup x ∈ X.A.domain.carrier}
  let T' : Set (Fin k → VFU) := {x | tup x ∈ T.A.domain.carrier}
  have hA' : Def A' := X.A.domain.definable.congr fun z => by change _ ↔ tup z.1 ∈ X.A.domain.carrier; rw [tup_fst]
  have hT' : Def T' := T.A.domain.definable.congr fun z => by change _ ↔ tup z.1 ∈ T.A.domain.carrier; rw [tup_fst]
  have key : ∀ z ∈ A, ∀ y : (labelSpace k).Points 𝒪U, (∀ i, polyMap P z (Fin.natAdd m i) = ((labelSpaceCoords y i : 𝒪U) : VFU)) →
      ∃ x : (labelSpace d).Points 𝒪U, (∀ i, z (π i) = ((labelSpaceCoords x i : 𝒪U) : VFU)) ∧
        reduceLocalPoint ((y.map p).map (locusInclusion f)) = reduceLocalPoint x ∧
        (x.closedImage ∈ centres f c j ↔ p.hom y.closedImage ∈ Set.range (c.pres.inclusion j).hom) := by
    intro z hz y hy
    obtain ⟨x, hx, hr⟩ := hred z hz y hy
    refine ⟨x, hx, hr, ?_⟩
    have h1 : (locusInclusion f).hom (p.hom y.closedImage) = x.closedImage := by
      rw [← reduceLocalPoint_closedImage x, ← hr, reduceLocalPoint_closedImage]
      rfl
    rw [← h1]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, (locusInclusion f).hom.isClosedEmbedding.injective hw⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, congrArg (locusInclusion f).hom hw⟩
  have hpoint : ∀ x x' : (labelSpace d).Points 𝒪U, (∀ i, ((labelSpaceCoords x i : 𝒪U) : VFU) = ((labelSpaceCoords x' i : 𝒪U) : VFU)) →
      x = x' := fun x x' h => by
    rw [← labelSpacePoint_coords x, ← labelSpacePoint_coords x']
    exact congrArg _ (funext fun i => Subtype.ext (h i))
  have hbij : Set.BijOn (polyMap P) A' (pair D T') := by
    refine ⟨fun z hz => ?_, hP.injOn.mono fun z hz => ((tubeOver_mem f c hc π A hA j _).mp hz).1, fun u hu => ?_⟩
    · obtain ⟨hzA, x₀, hx₀, hzx⟩ := (tubeOver_mem f c hc π A hA j _).mp hz
      obtain ⟨hzD, y, hy, hzy⟩ := hP.mapsTo hzA
      obtain ⟨x, hx, _, hiff⟩ := key z hzA y hzy
      obtain rfl := hpoint x x₀ fun i => (hx i).symm.trans (hzx i)
      exact ⟨hzD, (flatTube_mem f c p C hC j _).mpr ⟨y, hy, hiff.mp hx₀, hzy⟩⟩
    · obtain ⟨y, hy, hyj, huy⟩ := (flatTube_mem f c p C hC j _).mp hu.2
      obtain ⟨z, hzA, rfl⟩ := hP.surjOn ⟨hu.1, y, hy, huy⟩
      obtain ⟨x, hx, _, hiff⟩ := key z hzA y huy
      exact ⟨z, (tubeOver_mem f c hc π A hA j _).mpr ⟨hzA, x, hiff.mpr hyj, hx⟩, rfl⟩
  let e₁ : GammaGroundBijection X.A.domain (dom A' hA') :=
    GammaGroundBijection.ofCarrierEq (Set.ext fun z => by change _ ↔ tup z.1 ∈ X.A.domain.carrier; rw [tup_fst])
  let e₂ := polyBijection hA' (pair_def hD hT') P hbij
  let e₃ : GammaGroundBijection (dom (pair D T') (pair_def hD hT')) (T.scale (obj D hD)).A.domain :=
    GammaGroundBijection.ofCarrierEq (Set.ext fun z => by
      refine Iff.trans ?_ (mem_gammaGroundMixedProductDomain (dom D hD) T.A.domain z).symm
      change _ ∧ tup (z.1 ∘ Fin.natAdd m) ∈ T.A.domain.carrier ↔ _ ∧ _
      refine and_congr Iff.rfl ?_
      rw [show tup (z.1 ∘ Fin.natAdd m) = (z.1 ∘ Fin.natAdd m, z.2 ∘ Fin.natAdd 0) from Prod.ext rfl (Subsingleton.elim _ _)])
  refine ⟨e₃.comp (e₂.comp e₁), fun z => ?_⟩
  obtain ⟨hzA, x₀, hx₀, hzx⟩ := (tubeOver_mem f c hc π A hA j _).mp z.property
  obtain ⟨hzD, y, hy, hzy⟩ := hP.mapsTo hzA
  obtain ⟨x, hx, hr, hiff⟩ := key z.val.1 hzA y hzy
  obtain rfl := hpoint x x₀ fun i => (hx i).symm.trans (hzx i)
  have hw := ((e₃.comp (e₂.comp e₁)).map z).property
  let w : T.A.domain := ⟨_, (gammaGroundMixedUnpack (dom D hD) T.A.domain ((e₃.comp (e₂.comp e₁)).map z)).property.2⟩
  have hw1 : w.val.1 = polyMap P z.val.1 ∘ Fin.natAdd m :=
    congrArg Prod.fst (vfUnpack_snd (dom D hD) T.A.domain ((e₃.comp (e₂.comp e₁)).map z))
  refine (vfScale_label (obj D hD) T ((e₃.comp (e₂.comp e₁)).map z)).trans ?_
  change T.h w = X.h z
  have hp := hiff.mp hx₀
  rw [flatTube_label f c p C hC j w y hy hp fun i => (congrFun hw1 i).trans (hzy i)]
  apply Subtype.ext
  rw [tubeOver_label]
  refine (labelOf_eq_of_reduce f c hc j x hx₀ (y.map p) _ _ hr).trans ?_
  rw [show z.val.1 ∘ π = fun k => ((labelSpaceCoords x k : 𝒪U) : VFU) from funext hzx]

end Comparison

end MotivicDuality.Section8
