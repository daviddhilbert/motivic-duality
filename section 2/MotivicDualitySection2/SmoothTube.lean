import Batteries.Tactic.OpenPrivate
import MotivicDualitySection2.BaseClasses
import MotivicDualitySection2.LabelledVolumeLaws
import MotivicDualitySection2.TwistedPoints
import MotivicDualitySection2.HenselGraph
import MotivicDualitySection2.SmoothTubeDecomposition
import MotivicDualitySection2.SmoothTubeEvaluation

/-! # Labelled smooth tubes in a closed affine embedding -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open scoped AlgebraicGeometry

attribute [local instance] chartAlgebra
open DiamondIntegral.Section3 DiamondIntegral.Section5 EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open Labelled

variable {m : ℕ} {q : Fin m → ℚ} {U B : Object}
variable (f : Morphism U (rationalAffineObject q)) [IsClosedImmersion f.hom]

open private embeddingCoordinates from MotivicDualitySection2.TwistedPoints in
private abbrev tubeEmbeddingCoordinates := @embeddingCoordinates

/-- The whole source of the closed embedding, charted by the pulled-back affine coordinates. -/
abbrev embeddingCoordinates : AffineCoordinates U :=
  tubeEmbeddingCoordinates f

/-- Every algebra-valued point lies in the chart of the closed embedding. -/
theorem embeddingCoordinates_inChart {R : Type} [CommRing R] [Algebra ℂ R]
    (x : U.Points R) : (embeddingCoordinates f).InChart 0 x :=
  fun _ _ => trivial

open private embeddingCoordinates_coords from MotivicDualitySection2.TwistedPoints in
private theorem tubeEmbeddingCoordinates_coords {R : Type} [CommRing R] [Algebra ℂ R]
    (x : U.Points R) :
    (embeddingCoordinates f).coords 0 x (embeddingCoordinates_inChart f x) =
      affinePointsEquiv q R (x.map f) :=
  embeddingCoordinates_coords f x

/-- Evaluating the chart coordinates gives the coordinates of the embedded point. -/
theorem embeddingCoordinates_coords {R : Type} [CommRing R] [Algebra ℂ R]
    (x : U.Points R) :
    (embeddingCoordinates f).coords 0 x (embeddingCoordinates_inChart f x) =
      affinePointsEquiv q R (x.map f) :=
  tubeEmbeddingCoordinates_coords f x

open private embeddingPullback embeddingPullback_spec from MotivicDualitySection2.TwistedPoints in
/-- Each pulled-back coordinate is an eigenvector for the action on global sections. -/
theorem embeddingCoordinates_eigen (N : ℕ+) (b : Fin m → ℤ)
    (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) (g : CompatibleRoots ℂ) (i : Fin m) :
    (U.action g).asIso.hom.appLE ⊤ ⊤ (by simp) ((embeddingCoordinates f).coord 0 i) =
      (((g.val N) ^ b i : ℂˣ) : ℂ) • (embeddingCoordinates f).coord 0 i := by
  let a := embeddingCoordinates f
  let α := (U.action g).asIso.hom
  let pull := α.appLE ⊤ ⊤ (by simp)
  let d := polynomialDiagonalAction b (g.val N)
  have htarget : ((rationalAffineObject q).action g).asIso.hom =
      Spec.map (CommRingCat.ofHom d.toRingHom) := by
    rw [show q = fun i => (b i : ℚ) / (N : ℕ) from funext hb, rationalAffineObject_common_level]
    change (algebraSpecAction (finiteDiagonalAlgebraAction N (fun j => -b j))
      (finiteRootProjection N g)).asIso.hom = _
    rw [algebraSpecAction_hom]
    change Spec.map (CommRingCat.ofHom
      (polynomialDiagonalAction (fun j => -b j) (g.val N)⁻¹).toRingHom) = _
    rw [polynomialDiagonalAction_neg_inv]
  have hSpec : Spec.map pull ≫ (a.affine 0).fromSpec = (a.affine 0).fromSpec ≫ α :=
    IsAffineOpen.SpecMap_appLE_fromSpec α (a.affine 0) (a.affine 0) _
  have h : CommRingCat.ofHom (embeddingPullback f).toRingHom ≫ pull =
      CommRingCat.ofHom (d.toRingHom) ≫ CommRingCat.ofHom (embeddingPullback f).toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, embeddingPullback_spec]
    change Spec.map pull ≫ ((a.affine 0).fromSpec ≫ f.hom) =
      ((a.affine 0).fromSpec ≫ f.hom) ≫ _
    rw [← Category.assoc, hSpec, Category.assoc, Category.assoc, ← htarget, f.equivariant]
  have he := congrArg (fun u : CommRingCat.of (MvPolynomial (Fin m) ℂ) ⟶ Γ(U.scheme, ⊤) =>
    u (MvPolynomial.X i)) h
  change pull (embeddingPullback f (MvPolynomial.X i)) = embeddingPullback f (d (MvPolynomial.X i)) at he
  change pull (embeddingPullback f (MvPolynomial.X i)) =
    (((g.val N) ^ b i : ℂˣ) : ℂ) • embeddingPullback f (MvPolynomial.X i)
  rw [he]
  simp [d, polynomialDiagonalAction, Algebra.smul_def]

private theorem map_closedImage (p : Morphism U B) (x : U.Points 𝒪U) :
    (x.map p).closedImage = p.hom x.closedImage :=
  rfl

variable (p : Morphism U B) (c : ResidueChart B) (C : Set U.scheme)
variable (hC : IsConstructible C) (j : c.pres.index)

private abbrev chartArity := c.cover.n (c.chart j)

private def originalPairs :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (m + chartArity c j) 0) :=
  let a := embeddingCoordinates f
  let left := universalMixedCoordinateMap S_base.real (Fin.castAdd (chartArity c j))
    (id : Fin 0 → Fin 0)
  let right := universalMixedCoordinateMap S_base.real (Fin.natAdd m) (id : Fin 0 → Fin 0)
  ⟨_, ((a.vfGraph c.cover p 0 (c.chart j)).definable.inter
    (((a.integralReductionPoints 0 C hC).definable.preimage left).inter
      ((c.integralLocus j).definable.preimage right)))⟩

private def integralTuple (x : U.Points 𝒪U) :
    (rawMixedSpace (M := 𝕌) m 0).Carrier :=
  ((embeddingCoordinates f).integralPointsEquiv 0 ⟨x, embeddingCoordinates_inChart f x⟩).val

private theorem pointChart (x : U.Points 𝒪U)
    (hx : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom) :
    c.cover.InChart (c.chart j) (x.map p) :=
  (c.cover.inChart_iff_closedImage (c.chart j) (x.map p)).mpr (c.sub_chart j hx)

/-- The integral chart tuple of the image of a point over the selected base piece. -/
def smoothTubeImageTuple (x : U.Points 𝒪U)
    (hx : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom) :
    c.integralLocus j :=
  ⟨(c.cover.integralPointsEquiv (c.chart j) ⟨x.map p, pointChart p c j x hx⟩).val,
    (c.mem_integralLocus_iff j _ _).mpr hx⟩

private theorem integralTuple_coords (x : U.Points 𝒪U) :
    (integralTuple f x).1 =
      affinePointsEquiv q VFU ((x.baseChange ambientIntegralInclusion).map f) := by
  rw [integralTuple, (embeddingCoordinates f).integralPointsEquiv_baseChange,
    AffineCoordinates.vfPointsEquiv_coords, embeddingCoordinates_coords]

private theorem integralTuple_eq_fieldCoords {Y : Object} (a : AffineCoordinates Y) (i : Fin a.m)
    (x : Y.Points 𝒪U) (hx : a.InChart i x) (y : Y.Points VFU) (hy : a.InChart i y)
    (hxy : x.baseChange ambientIntegralInclusion = y) :
    (a.integralPointsEquiv i ⟨x, hx⟩).val.1 = a.coords i y hy := by
  subst y
  rw [a.integralPointsEquiv_baseChange, a.vfPointsEquiv_coords]

set_option maxHeartbeats 1000000 in
private theorem originalPairs_mem
    (u : (rawMixedSpace (M := 𝕌) (m + chartArity c j) 0).Carrier) :
    u ∈ (originalPairs f p c C hC j).carrier ↔
      ∃ (x : U.Points 𝒪U) (_ : x.closedImage ∈ C)
        (hx : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom),
        u.1 = Fin.append (integralTuple f x).1 (smoothTubeImageTuple p c j x hx).val.1 := by
  let a := embeddingCoordinates f
  let k := c.chart j
  change (u ∈ (a.vfGraph c.cover p 0 k).carrier ∧
    (u.1 ∘ Fin.castAdd (chartArity c j), u.2) ∈ (a.integralReductionPoints 0 C hC).carrier ∧
    (u.1 ∘ Fin.natAdd m, u.2) ∈ (c.integralLocus j).carrier) ↔ _
  rw [AffineCoordinates.mem_vfGraph_iff]
  constructor
  · rintro ⟨⟨x, hx, hp, hl, hr⟩, ⟨hi, hc⟩, hB⟩
    let y := (a.integralPointsEquiv 0).symm ⟨_, hi⟩
    have hy : (a.integralPointsEquiv 0 y).val =
        (u.1 ∘ Fin.castAdd (chartArity c j), u.2) :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have he : y.val.baseChange ambientIntegralInclusion = x := by
      have he' := congrArg Prod.fst hy
      rw [AffineCoordinates.integralPointsEquiv_baseChange, AffineCoordinates.vfPointsEquiv_coords] at he'
      have hpoints : (⟨y.val.baseChange ambientIntegralInclusion,
          a.inChart_baseChange 0 y.val y.property ambientIntegralInclusion⟩ :
          {x : U.Points VFU // a.InChart 0 x}) = ⟨x, hx⟩ :=
        a.coords_injective 0 (he'.trans hl)
      exact congrArg Subtype.val hpoints
    let v := (c.cover.integralPointsEquiv k).symm ⟨_, hB.choose⟩
    have hv : (c.cover.integralPointsEquiv k v).val = (u.1 ∘ Fin.natAdd m, u.2) :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hev : v.val = y.val.map p := by
      apply (Object.Points.baseChange_injective (X := B) (O := 𝒪U) (K := VFU))
      change v.val.baseChange ambientIntegralInclusion = (y.val.map p).baseChange ambientIntegralInclusion
      rw [Object.Points.map_baseChange, he]
      have hv' := congrArg Prod.fst hv
      rw [AffineCoordinates.integralPointsEquiv_baseChange, AffineCoordinates.vfPointsEquiv_coords] at hv'
      have hpoints : (⟨v.val.baseChange ambientIntegralInclusion,
          c.cover.inChart_baseChange k v.val v.property ambientIntegralInclusion⟩ :
          {x : B.Points VFU // c.cover.InChart k x}) = ⟨x.map p, hp⟩ :=
        c.cover.coords_injective k (hv'.trans hr)
      exact congrArg Subtype.val hpoints
    have hpiece : (y.val.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom :=
      hev ▸ hB.choose_spec
    refine ⟨y.val, hc, hpiece, ?_⟩
    have hleft : (integralTuple f y.val).1 = u.1 ∘ Fin.castAdd (chartArity c j) :=
      congrArg Prod.fst hy
    have hright : (smoothTubeImageTuple p c j y.val hpiece).val.1 = u.1 ∘ Fin.natAdd m := by
      have hh : (⟨y.val.map p, pointChart p c j y.val hpiece⟩ :
          {x : B.Points 𝒪U // c.cover.InChart k x}) = v := Subtype.ext hev.symm
      exact (congrArg (fun w => (c.cover.integralPointsEquiv k w).val.1) hh).trans
        (congrArg Prod.fst hv)
    rw [hleft, hright]
    exact Fin.append_castAdd_natAdd.symm
  · rintro ⟨x, hx, hp, h⟩
    have hl : (u.1 ∘ Fin.castAdd (chartArity c j), u.2) = integralTuple f x := by
      apply Prod.ext
      · funext i
        exact (congrFun h (Fin.castAdd _ i)).trans (Fin.append_left _ _ i)
      · exact Subsingleton.elim _ _
    have hr : (u.1 ∘ Fin.natAdd m, u.2) = (smoothTubeImageTuple p c j x hp).val := by
      apply Prod.ext
      · funext i
        exact (congrFun h (Fin.natAdd _ i)).trans (Fin.append_right _ _ i)
      · exact Subsingleton.elim _ _
    have hpx : c.cover.InChart k ((x.baseChange ambientIntegralInclusion).map p) := by
      rw [← Object.Points.map_baseChange]
      exact c.cover.inChart_baseChange k _ (pointChart p c j x hp) _
    refine ⟨⟨x.baseChange ambientIntegralInclusion, embeddingCoordinates_inChart f _,
      hpx, ?_, ?_⟩, ?_, ?_⟩
    · exact (congrArg Prod.fst hl).trans (by
        rw [integralTuple, AffineCoordinates.integralPointsEquiv_baseChange,
          AffineCoordinates.vfPointsEquiv_coords])
    · exact (congrArg Prod.fst hr).trans
        (integralTuple_eq_fieldCoords c.cover k (x.map p) (pointChart p c j x hp)
          ((x.baseChange ambientIntegralInclusion).map p) hpx
          (Object.Points.map_baseChange x p ambientIntegralInclusion))
    · rw [hl]
      exact (a.integralPointsEquiv_mem_integralReductionPoints 0 C hC _).mpr hx
    · rw [hr]
      exact (smoothTubeImageTuple p c j x hp).property

variable (N : ℕ+) (b : Fin m → ℤ)

open private twistProjection_definable from MotivicDualitySection2.TwistedPoints in
private def twistedPairs :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (m + chartArity c j) 0) :=
  ⟨_, twistProjection_definable (originalPairs f p c C hC j) N
    (Fin.append b (fun _ : Fin (chartArity c j) => 0))⟩

private theorem twistedPairs_mem
    (u : (rawMixedSpace (M := 𝕌) (m + chartArity c j) 0).Carrier) :
    u ∈ (twistedPairs f p c C hC j N b).carrier ↔
      ∃ (s : VFU) (x : U.Points 𝒪U) (_ : x.closedImage ∈ C)
        (hx : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom),
        s ^ (N : ℕ) = twistUniformizer ∧
        (∀ i, u.1 (Fin.castAdd (chartArity c j) i) = s ^ b i * (integralTuple f x).1 i) ∧
        u.1 ∘ Fin.natAdd m = (smoothTubeImageTuple p c j x hx).val.1 := by
  change (∃ (s : VFU) (a : (rawMixedSpace (M := 𝕌) (m + chartArity c j) 0).Carrier),
    s ^ (N : ℕ) = twistUniformizer ∧ a ∈ (originalPairs f p c C hC j).carrier ∧
    ∀ i, u.1 i = s ^ (Fin.append b (fun _ : Fin (chartArity c j) => 0) i) * a.1 i) ↔ _
  constructor
  · rintro ⟨s, a, hs, ha, h⟩
    obtain ⟨x, hx, hp, he⟩ := (originalPairs_mem f p c C hC j a).mp ha
    refine ⟨s, x, hx, hp, hs, fun i => ?_, funext fun i => ?_⟩
    · simpa only [he, Fin.append_left] using h (Fin.castAdd _ i)
    · simpa only [he, Fin.append_right, zpow_zero, one_mul, Function.comp_apply] using h (Fin.natAdd _ i)
  · rintro ⟨s, x, hx, hp, hs, hl, hr⟩
    refine ⟨s, (Fin.append (integralTuple f x).1 (smoothTubeImageTuple p c j x hp).val.1, Fin.elim0),
      hs, (originalPairs_mem f p c C hC j _).mpr ⟨x, hx, hp, rfl⟩, ?_⟩
    intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa only [Fin.append_left] using hl k
    · simpa only [Fin.append_right, zpow_zero, one_mul, Function.comp_apply] using congrFun hr k

private def twistedPairsLeft :
    GammaGroundMap (twistedPairs f p c C hC j N b)
      (GammaGroundDefSet.univ ambient.hc S_base (rawMixedSpace (M := 𝕌) m 0)) :=
  GammaGroundMap.ofGlobal _ _
    (universalMixedCoordinateMap S_base.real (Fin.castAdd (chartArity c j)) (id : Fin 0 → Fin 0))
    (fun _ => Set.mem_univ _)

private def twistedPairsRight :
    GammaGroundMap (twistedPairs f p c C hC j N b) (c.integralLocus j) :=
  GammaGroundMap.ofGlobal _ _
    (universalMixedCoordinateMap S_base.real (Fin.natAdd m) (id : Fin 0 → Fin 0)) (by
      intro u
      obtain ⟨s, x, hx, hp, hs, hl, hr⟩ := (twistedPairs_mem f p c C hC j N b _).mp u.property
      change (u.val.1 ∘ Fin.natAdd m, u.val.2) ∈ (c.integralLocus j).carrier
      rw [show (u.val.1 ∘ Fin.natAdd m, u.val.2) = (smoothTubeImageTuple p c j x hp).val from
        Prod.ext hr (Subsingleton.elim _ _)]
      exact (smoothTubeImageTuple p c j x hp).property)

variable (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) (hB : TrivialAction B)

include hb hB in
/-- Integral representatives of one twisted tuple have the same image in a trivial-action base. -/
theorem smoothTube_map_eq {s s' : VFU} (hs : s ^ (N : ℕ) = twistUniformizer)
    (hs' : s' ^ (N : ℕ) = twistUniformizer) (x x' : U.Points 𝒪U)
    (h : ∀ i, s ^ b i * affinePointsEquiv q VFU ((x.baseChange ambientIntegralInclusion).map f) i =
      s' ^ b i * affinePointsEquiv q VFU ((x'.baseChange ambientIntegralInclusion).map f) i) :
    x.map p = x'.map p := by
  obtain ⟨ζ, hζ, _, he⟩ := (twisted_fibre_iff_action f N b hb hs hs'
    (x.baseChange ambientIntegralInclusion) (x'.baseChange ambientIntegralInclusion)).mp h
  apply (Object.Points.baseChange_injective (X := B) (O := 𝒪U) (K := VFU))
  change (x.map p).baseChange ambientIntegralInclusion = (x'.map p).baseChange ambientIntegralInclusion
  rw [Object.Points.map_baseChange, Object.Points.map_baseChange, he]
  change (x.baseChange ambientIntegralInclusion).map p =
    (pointAction (Classical.choose (exists_rootPointAction_lift N hζ))⁻¹
      (x.baseChange ambientIntegralInclusion)).map p
  rw [pointAction_map]
  apply Object.Points.ext
  change _ = _ ≫ (B.action ((Classical.choose (exists_rootPointAction_lift N hζ))⁻¹)).asIso.hom
  rw [hB]
  simp

include hb hB in
private theorem twistedPairsLeft_injective :
    Function.Injective (twistedPairsLeft f p c C hC j N b) := by
  intro u v huv
  obtain ⟨s, x, hx, hp, hs, hu, hur⟩ := (twistedPairs_mem f p c C hC j N b _).mp u.property
  obtain ⟨s', x', hx', hp', hs', hv, hvr⟩ := (twistedPairs_mem f p c C hC j N b _).mp v.property
  have hl : u.val.1 ∘ Fin.castAdd (chartArity c j) = v.val.1 ∘ Fin.castAdd (chartArity c j) :=
    congrArg (fun a => a.val.1) huv
  have he := smoothTube_map_eq f p N b hb hB hs hs' x x' (fun i => by
    rw [← integralTuple_coords f x, ← integralTuple_coords f x', ← hu i, ← hv i]
    exact congrFun hl i)
  have hright : (smoothTubeImageTuple p c j x hp).val.1 = (smoothTubeImageTuple p c j x' hp').val.1 := by
    exact congrArg (fun w => (c.cover.integralPointsEquiv (c.chart j) w).val.1)
      (Subtype.ext he)
  apply Subtype.ext
  apply Prod.ext
  · funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · exact congrFun hl k
    · exact congrFun (hur.trans (hright.trans hvr.symm)) k
  · exact Subsingleton.elim _ _

/-- The labelled tube of integral points with closed image in the given constructible set. -/
def smoothTube (f : Morphism U (rationalAffineObject q)) [IsClosedImmersion f.hom]
    (N : ℕ+) (b : Fin m → ℤ) (p : Morphism U B) (c : ResidueChart B) (C : Set U.scheme)
    (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) (hB : TrivialAction B)
    (hC : IsConstructible C) : SVF B c where
  piece j :=
    let l := twistedPairsLeft f p c C hC j N b
    let r := twistedPairsRight f p c C hC j N b
    ⟨⟨m, 0, l.image, fun _ => Set.Subsingleton.finite (fun _ _ _ _ => Subsingleton.elim _ _)⟩,
      ((c.labelOf j).comp r).comp
        (l.toImage.inverse (l.toImage_bijective (twistedPairsLeft_injective f p c C hC j N b hb hB)))⟩

/-- Tube membership is represented by a twist of an integral point on the prescribed base piece. -/
theorem smoothTube_piece_mem_iff (z : (rawMixedSpace (M := 𝕌) m 0).Carrier) :
    z ∈ ((smoothTube f N b p c C hb hB hC).piece j).A.domain.carrier ↔
      ∃ (s : VFU) (x : U.Points 𝒪U), s ^ (N : ℕ) = twistUniformizer ∧
        x.closedImage ∈ C ∧ p.hom x.closedImage ∈ Set.range (c.pres.inclusion j).hom ∧
        ∀ i, z.1 i = s ^ b i * affinePointsEquiv q VFU ((x.baseChange ambientIntegralInclusion).map f) i := by
  let l := twistedPairsLeft f p c C hC j N b
  change (∃ u : twistedPairs f p c C hC j N b, (l u).val = z) ↔ _
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨s, x, hx, hp, hs, hl, _⟩ := (twistedPairs_mem f p c C hC j N b _).mp u.property
    refine ⟨s, x, hs, hx, hp, fun i => ?_⟩
    rw [← integralTuple_coords f x]
    exact hl i
  · rintro ⟨s, x, hs, hx, hp, hl⟩
    let u : (rawMixedSpace (M := 𝕌) (m + chartArity c j) 0).Carrier :=
      (Fin.append z.1 (smoothTubeImageTuple p c j x hp).val.1, Fin.elim0)
    have hu : u ∈ (twistedPairs f p c C hC j N b).carrier := by
      refine (twistedPairs_mem f p c C hC j N b _).mpr ⟨s, x, hx, hp, hs, ?_, ?_⟩
      · intro i
        simpa only [u, Fin.append_left, integralTuple_coords] using hl i
      · exact funext (Fin.append_right _ _)
    exact ⟨⟨u, hu⟩, Prod.ext (funext (Fin.append_left _ _)) (Subsingleton.elim _ _)⟩

/-- The carrier of each labelled tube piece lies in the definable integral twist. -/
theorem smoothTube_piece_subset_twistedIntegral :
    ((smoothTube f N b p c C hb hB hC).piece j).A.domain.carrier ⊆
      (twistedIntegralDefSet f N b).carrier := by
  intro z hz
  obtain ⟨s, x, hs, _, _, he⟩ := (smoothTube_piece_mem_iff f p c C hC j N b hb hB z).mp hz
  let y := affinePointsEquiv q VFU ((x.baseChange ambientIntegralInclusion).map f)
  have hy : y ∈ embeddedPoints f VFU := ⟨x.baseChange ambientIntegralInclusion, rfl⟩
  have hi : ∀ i, y i ∈ 𝒪U := (embeddedTuple_integral_iff f hy).mpr ⟨x, rfl⟩
  exact ⟨s, y, hs, hy, hi, he⟩

/-- The label on a represented tube point is the residue label of its image under the base morphism. -/
theorem smoothTube_piece_label (s : VFU) (hs : s ^ (N : ℕ) = twistUniformizer)
    (x : U.Points 𝒪U) (hx : x.closedImage ∈ C)
    (hp : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom)
    (z : ((smoothTube f N b p c C hb hB hC).piece j).A.domain)
    (hz : ∀ i, z.val.1 i =
      s ^ b i * affinePointsEquiv q VFU ((x.baseChange ambientIntegralInclusion).map f) i) :
    ((smoothTube f N b p c C hb hB hC).piece j).h z =
      c.labelOf j (smoothTubeImageTuple p c j x hp) := by
  let l := twistedPairsLeft f p c C hC j N b
  let r := twistedPairsRight f p c C hC j N b
  let u : (rawMixedSpace (M := 𝕌) (m + chartArity c j) 0).Carrier :=
    (Fin.append z.val.1 (smoothTubeImageTuple p c j x hp).val.1, Fin.elim0)
  have hu : u ∈ (twistedPairs f p c C hC j N b).carrier := by
    refine (twistedPairs_mem f p c C hC j N b _).mpr ⟨s, x, hx, hp, hs, ?_, ?_⟩
    · intro i
      simpa only [u, Fin.append_left, integralTuple_coords] using hz i
    · exact funext (Fin.append_right _ _)
  let w : twistedPairs f p c C hC j N b := ⟨u, hu⟩
  have hw : l.toImage w = z :=
    Subtype.ext (Prod.ext (funext (Fin.append_left _ _)) (Subsingleton.elim _ _))
  change c.labelOf j (r (l.toImage.inverse _ z)) = _
  rw [← hw, GammaGroundMap.inverse_apply]
  exact congrArg (c.labelOf j) (Subtype.ext
    (Prod.ext (funext (Fin.append_right _ _)) (Subsingleton.elim _ _)))

private theorem tubePointAction_baseChange (g : CompatibleRoots ℂ) (x : U.Points 𝒪U) :
    (pointAction g x).baseChange ambientIntegralInclusion =
      pointAction g (x.baseChange ambientIntegralInclusion) := by
  apply Object.Points.ext
  simp [pointAction, Object.Points.baseChange, Category.assoc]

/-- An invariant tube may be represented at any fixed root of the uniformizer. -/
theorem smoothTube_piece_mem_iff_atRoot (hCinv : U.Invariant C)
    (s : VFU) (hs : s ^ (N : ℕ) = twistUniformizer)
    (z : (rawMixedSpace (M := 𝕌) m 0).Carrier) :
    z ∈ ((smoothTube f N b p c C hb hB hC).piece j).A.domain.carrier ↔
      ∃ x : U.Points 𝒪U, x.closedImage ∈ C ∧
        p.hom x.closedImage ∈ Set.range (c.pres.inclusion j).hom ∧
        ∀ i, z.1 i = s ^ b i * affinePointsEquiv q VFU ((x.baseChange ambientIntegralInclusion).map f) i := by
  rw [smoothTube_piece_mem_iff]
  constructor
  · rintro ⟨r, x, hr, hx, hp, hz⟩
    have hr0 : r ≠ 0 := by
      intro h
      exact twistUniformizer_ne_zero (hr.symm.trans (by simp [h, N.ne_zero]))
    let ζ := s / r
    have hζ : ζ ^ (N : ℕ) = 1 := by
      dsimp [ζ]
      rw [div_pow, hs, hr, div_self twistUniformizer_ne_zero]
    have hsr : s = ζ * r := (div_mul_cancel₀ _ hr0).symm
    let g := Classical.choose (exists_rootPointAction_lift N hζ)
    let y := pointAction g⁻¹ x
    have hy : y.closedImage ∈ C := (hCinv g⁻¹ x.closedImage).mpr hx
    have hyF : y.baseChange ambientIntegralInclusion =
        (pointActionAtRoot U N hζ).symm (x.baseChange ambientIntegralInclusion) :=
      tubePointAction_baseChange g⁻¹ x
    have h := (twisted_fibre_iff_action f N b hb hr hs _ _).mpr ⟨ζ, hζ, hsr, hyF⟩
    have he : x.map p = y.map p := smoothTube_map_eq f p N b hb hB hr hs x y h
    have hp' : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom := hp
    rw [he] at hp'
    exact ⟨y, hy, hp', fun i => (hz i).trans (h i)⟩
  · rintro ⟨x, hx, hp, hz⟩
    exact ⟨s, x, hs, hx, hp, hz⟩

section ResidueCentre

open DiamondIntegral.Section2 (rv)
open SpecialTransformations.Section3.GammaParameters

variable {e d : ℕ} {Λ : ResidueLabels e}
variable (X : LabelledVFObject Λ.toGammaGroundDefSet) (a : Fin d → Fin X.A.vfArity)

open private leadingTermMap from MotivicDualitySection2.ResidueCharts in
private def tubeCentreMap :
    GammaGroundMap X.A.domain
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) d)) :=
  (leadingTermMap _).comp (nativeMixedCoordinateMap X.A.domain a Fin.elim0)

private def tubeCentreGraph :
    GammaGroundMap X.A.domain
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) (d + e))) :=
  (gammaGroundRVPack _ _).comp ((tubeCentreMap X a).pair X.h)

/-- The residue centre records the leading terms on the retained coordinates and the base label. -/
def smoothTubeResidueCentre (γ : Fin d → GammaU)
    (hγ : ∀ (z : X.A.domain) i, Values.vrv (rv 𝕌 (z.val.1 (a i))) = (γ i).val) :
    LabelledRESSet Λ where
  arity := d + e
  domain := (tubeCentreGraph X a).image
  label := (gammaGroundRVSelectCoordinates (Fin.natAdd d) _).corestrict (by
    rintro ⟨_, z, rfl⟩
    change (Fin.append (fun i => rv 𝕌 (z.val.1 (a i))) (X.h z).val ∘ Fin.natAdd d) ∈ Λ.carrier
    have h : Fin.append (fun i => rv 𝕌 (z.val.1 (a i))) (X.h z).val ∘ Fin.natAdd d =
        (X.h z).val := funext (Fin.append_right _ _)
    exact h.symm ▸ (X.h z).property)
  finite_values i := by
    let v := Fin.append (fun j => (γ j).val) (fun _ : Fin e => 1)
    apply (Set.finite_singleton (v i)).subset
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    apply Set.mem_singleton_iff.mpr
    change Values.vrv (Fin.append (fun j => rv 𝕌 (z.val.1 (a j))) (X.h z).val i) = v i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [v, Fin.append_left] using hγ z j
    · simpa only [v, Fin.append_right] using Λ.value_one _ (X.h z).property j

/-- Membership in the residue centre records exactly the tuples attained by the labelled tube. -/
theorem smoothTubeResidueCentre_mem_iff
    (γ : Fin d → GammaU)
    (hγ : ∀ (z : X.A.domain) i, Values.vrv (rv 𝕌 (z.val.1 (a i))) = (γ i).val)
    (u : Fin (d + e) → RV0U) :
    u ∈ (smoothTubeResidueCentre X a γ hγ).domain.carrier ↔
      ∃ z : X.A.domain, Fin.append (fun i => rv 𝕌 (z.val.1 (a i))) (X.h z).val = u :=
  Iff.rfl

variable {k l : ℕ} (γ : Fin d → GammaU)
variable (hγ : ∀ (z : X.A.domain) i, Values.vrv (rv 𝕌 (z.val.1 (a i))) = (γ i).val)
variable (β : Fin k → Fin d)

/-- Projection from a packed residue centre onto its selected leading terms. -/
abbrev smoothTubeCentreProjection :=
  gammaGroundRVSelectCoordinates (Fin.castAdd e ∘ β) (smoothTubeResidueCentre X a γ hγ).domain

variable (hf : (smoothTubeCentreProjection X a γ hγ β).FiniteFibres)

/-- The residue centre has the structural map given by the nonvanishing projected coordinates. -/
def smoothTubeResidueObject : LabelledRVObject Λ.toGammaGroundDefSet k where
  arity := d + e
  domain := (smoothTubeResidueCentre X a γ hγ).domain
  p := smoothTubeCentreProjection X a γ hγ β
  label := (smoothTubeResidueCentre X a γ hγ).label
  nonzero u i := by
    obtain ⟨z, hz⟩ := (smoothTubeResidueCentre_mem_iff X a γ hγ u.val).mp u.property
    change (u.val (Fin.castAdd e (β i))).val ≠ SpecialTransformations.Milestone0.iRVZero
    rw [← hz, Fin.append_left]
    intro hz
    exact (γ (β i)).property ((hγ z (β i)).symm.trans
      ((Values.vrv_eq_infinity_iff _).mpr hz))
  fibre_finite r y := (hf ⟨y, Set.mem_univ _⟩).subset fun _ hu => Subtype.ext hu.2

/-- The residue centre has finite structural fibres when its projected coordinates do. -/
theorem smoothTubeResidueObject_isTotallyFinite :
    IsTotallyFinite (smoothTubeResidueObject X a γ hγ β hf) :=
  hf

private abbrev tubeBallObject
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) l 0)) :
    VFStarObject S_base :=
  ⟨l, 0, D, fun _ => Set.Subsingleton.finite (fun _ _ _ _ => Subsingleton.elim _ _)⟩

private def tubeLiftMap :
    GammaGroundMap X.A.domain
      (labelledLift (smoothTubeResidueObject X a γ hγ β hf)) :=
  let D := (smoothTubeResidueCentre X a γ hγ).domain
  let w := nativeMixedCoordinateMap X.A.domain (a ∘ β) (Fin.elim0 : Fin 0 → Fin X.A.rvArity)
  let S := GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) k)
  let w₁ := GammaGroundMap.ofGlobal _ S
    (universalProductFst (rawVFSpace (M := 𝕌) k) (rawRVSpace 0) S_base.real)
    (fun _ => Set.mem_univ _)
  ((w₁.comp w).pair (tubeCentreGraph X a).toImage).corestrict (by
    intro z
    change ∃ hh : (tubeCentreGraph X a z).val ∈ D.carrier, _
    refine ⟨Set.mem_range_self z, ?_⟩
    funext i
    change rv 𝕌 (z.val.1 (a (β i))) =
      Fin.append (fun j => rv 𝕌 (z.val.1 (a j))) (X.h z).val (Fin.castAdd e (β i))
    rw [Fin.append_left])

/-- The coordinate map to the zero-coordinate factor and the lift of the residue centre. -/
def smoothTubeBallAndLiftMap
    (δ : Fin l → Fin X.A.vfArity)
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) l 0))
    (hD : ∀ z : X.A.domain, (z.val.1 ∘ δ, Fin.elim0) ∈ D.carrier) :
    GammaGroundMap X.A.domain (D.prod (labelledLift (smoothTubeResidueObject X a γ hγ β hf))) :=
  ((nativeMixedCoordinateMap X.A.domain δ Fin.elim0).corestrict (fun z => by
    change (z.val.1 ∘ δ, z.val.2 ∘ Fin.elim0) ∈ D.carrier
    rw [show z.val.2 ∘ Fin.elim0 = Fin.elim0 from Subsingleton.elim _ _]
    exact hD z)).pair (tubeLiftMap X a γ hγ β hf)

open private vfPack vfScale_label_pack from MotivicDualitySection2.BaseClasses in
/-- A pointwise product decomposition of the coordinate map gives a labelled definable isomorphism. -/
def smoothTubeProductIso
    (δ : Fin l → Fin X.A.vfArity)
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) l 0))
    (hD : ∀ z : X.A.domain, (z.val.1 ∘ δ, Fin.elim0) ∈ D.carrier)
    (hbij : Function.Bijective (smoothTubeBallAndLiftMap X a γ hγ β hf δ D hD)) :
    LabelledVFIso X (((smoothTubeResidueObject X a γ hγ β hf).liftObject
      (smoothTubeResidueObject_isTotallyFinite X a γ hγ β hf)).scale (tubeBallObject D)) where
  bij := (vfPack _ _).comp ⟨smoothTubeBallAndLiftMap X a γ hγ β hf δ D hD, hbij⟩
  map_label z := by
    let Y := (smoothTubeResidueObject X a γ hγ β hf).liftObject
      (smoothTubeResidueObject_isTotallyFinite X a γ hγ β hf)
    change (Y.scale (tubeBallObject D)).h
      ((vfPack (tubeBallObject D).domain Y.A.domain).map
        (smoothTubeBallAndLiftMap X a γ hγ β hf δ D hD z)) = _
    rw [vfScale_label_pack]
    apply Subtype.ext
    change Fin.append (fun i => rv 𝕌 (z.val.1 (a i))) (X.h z).val ∘ Fin.natAdd d = (X.h z).val
    exact funext (Fin.append_right _ _)

end ResidueCentre

section Strata

open Classical
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.GammaCells (qpow)
open DiamondIntegral.Section8.PuiseuxValues (uniformizerValue)

variable {n : ℕ}

include hC hb in
/-- A smooth closed affine embedding admits invariant étale strata with fixed vanishing coordinates. -/
theorem smoothTube_embedding_strata [SmoothOfRelativeDimension n U.toC] (hCinv : U.Invariant C) :
    ∃ (S : (Fin n ↪ Fin m) × Finset (Fin m) → Set U.scheme),
      (∀ j, IsConstructible (S j)) ∧ (∀ j, U.Invariant (S j)) ∧
      (∀ j, S j ⊆ C ∩ (embeddingCoordinates f).etaleLocus 0 j.1 ∩
        smoothTubeZeroPattern (embeddingCoordinates f) 0 j.2) ∧
      (∀ x, x ∈ C ↔ ∃! j, x ∈ S j) := by
  let a := embeddingCoordinates f
  refine smoothTube_exists_strata a 0 C hC hCinv (fun _ _ => trivial) ?_ ?_
  · intro β
    refine smoothTube_etaleLocus_invariant a 0 β ?_ (fun g i => (g.val N) ^ b i) ?_
    · intro g
      change (U.action g).asIso.hom ''ᵁ (⊤ : U.scheme.Opens) = ⊤
      ext x
      change x ∈ (U.action g).asIso.hom ''ᵁ (⊤ : U.scheme.Opens) ↔ True
      exact ⟨fun _ => trivial, fun _ => ⟨(U.action g).asIso.inv x, trivial, by simp⟩⟩
    · exact embeddingCoordinates_eigen f N b hb
  · intro i
    refine smoothTube_coordinateOpen_invariant a 0 i (fun g => (U.action g).asIso.hom.preimage_top)
      (fun g => (g.val N) ^ b i) (fun g => embeddingCoordinates_eigen f N b hb g i)

variable (hCinv : U.Invariant C) (β : Fin n ↪ Fin m) (Z : Finset (Fin m))
variable (hstratum : C ⊆ (embeddingCoordinates f).etaleLocus 0 β ∩
  smoothTubeZeroPattern (embeddingCoordinates f) 0 Z)

private abbrev keptCount := Fintype.card {i : Fin m // i ∉ Z}
private abbrev positiveCount := Fintype.card {i : Fin n // β i ∉ Z}
private abbrev zeroCount := Fintype.card {i : Fin n // β i ∈ Z}

private noncomputable def keptIndex : Fin (keptCount Z) ≃ {i : Fin m // i ∉ Z} :=
  (Fintype.equivFin _).symm
private noncomputable def positiveIndex : Fin (positiveCount β Z) ≃ {i : Fin n // β i ∉ Z} :=
  (Fintype.equivFin _).symm
private noncomputable def zeroIndex : Fin (zeroCount β Z) ≃ {i : Fin n // β i ∈ Z} :=
  (Fintype.equivFin _).symm

private abbrev stratumPiece := (smoothTube f N b p c C hb hB hC).piece j
private def stratumKeep (i : Fin (keptCount Z)) : Fin m := (keptIndex Z i).val
private def stratumPositive (i : Fin (positiveCount β Z)) : Fin (keptCount Z) :=
  (keptIndex Z).symm ⟨β (positiveIndex β Z i).val, (positiveIndex β Z i).property⟩
private def stratumZero (i : Fin (zeroCount β Z)) : Fin m := β (zeroIndex β Z i).val

private theorem stratumPositive_spec (i : Fin (positiveCount β Z)) :
    stratumKeep Z (stratumPositive β Z i) = β (positiveIndex β Z i).val :=
  congrArg Subtype.val ((keptIndex Z).apply_symm_apply _)

private def scaleValue (i : Fin m) : GammaU := qpow (uniformizerValue ambient) (q i)

/-- The fractional open balls for the zero projected coordinates of a stratum. -/
def smoothTubeStratumBalls : VFStarObject S_base :=
  smoothTubeOpenBallProduct (fun i => scaleValue (q := q) (stratumZero β Z i))
    (fun i => smoothTube_qpow_definable (q (stratumZero β Z i)))

include hb in
private theorem stratumScaleValue_eq {s : VFU} (hs : s ^ (N : ℕ) = twistUniformizer) (i : Fin m) :
    (scaleValue (q := q) i).val = Values.vfValueHom (s ^ b i) := by
  change (qpow (uniformizerValue ambient) (q i)).val = _
  rw [hb i, smoothTube_twist_value N (b i) hs]

private abbrev stratumCoords (x : U.Points 𝒪U) :=
  (embeddingCoordinates f).coords 0 x (embeddingCoordinates_inChart f x)

private theorem stratumCoords_field (x : U.Points 𝒪U) (i : Fin m) :
    (stratumCoords f x i : VFU) =
      affinePointsEquiv q VFU ((x.baseChange ambientIntegralInclusion).map f) i := by
  exact (congrFun ((embeddingCoordinates f).integralPointsEquiv_coords 0
    ⟨x, embeddingCoordinates_inChart f x⟩) i).symm.trans (congrFun (integralTuple_coords f x) i)

private theorem stratum_root_nonzero {s : VFU} (hs : s ^ (N : ℕ) = twistUniformizer) : s ≠ 0 := by
  rintro rfl
  exact twistUniformizer_ne_zero (hs.symm.trans (zero_pow N.ne_zero))

private theorem stratum_exists_root : ∃ s : VFU, s ^ (N : ℕ) = twistUniformizer := by
  let smoothTubeAlgClosed : IsAlgClosed VFU := VFAlgClosed.isAlgClosed_vfType
  exact IsAlgClosed.exists_pow_nat_eq twistUniformizer N.pos

include hCinv in
private theorem stratum_represent {s : VFU} (hs : s ^ (N : ℕ) = twistUniformizer)
    (z : (stratumPiece f p c C hC j N b hb hB).A.domain) :
    ∃ (x : U.Points 𝒪U) (_ : x.closedImage ∈ C)
      (_ : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom),
      ∀ i, z.val.1 i = s ^ b i * (stratumCoords f x i : VFU) := by
  obtain ⟨x, hx, hp, hz⟩ := (smoothTube_piece_mem_iff_atRoot f p c C hC j N b hb hB hCinv
    s hs z.val).mp z.property
  exact ⟨x, hx, hp, fun i => (hz i).trans (congrArg (s ^ b i * ·) (stratumCoords_field f x i).symm)⟩

include hCinv hstratum in
private theorem stratum_kept_value
    (z : (stratumPiece f p c C hC j N b hb hB).A.domain) (i : Fin (keptCount Z)) :
    Values.vrv (rv 𝕌 (z.val.1 (stratumKeep Z i))) = (scaleValue (q := q) (stratumKeep Z i)).val := by
  obtain ⟨s, hs⟩ := stratum_exists_root N
  obtain ⟨x, hx, hp, hz⟩ := stratum_represent f p c C hC j N b hb hB hCinv hs z
  let a := embeddingCoordinates f
  let u := a.coords 0 x (embeddingCoordinates_inChart f x) (stratumKeep Z i)
  have hne : IsLocalRing.residue 𝒪U u ≠ 0 := fun h =>
    (keptIndex Z i).property ((smoothTube_integral_zeroPattern_iff a 0 x
      (embeddingCoordinates_inChart f x) Z).mp (hstratum hx).2 _ |>.mpr h)
  have hu : IsUnit u := IsLocalRing.notMem_maximalIdeal.mp
    (fun h => hne ((IsLocalRing.residue_eq_zero_iff _).mpr h))
  change Values.vfValueHom (z.val.1 (stratumKeep Z i)) = _
  rw [hz, map_mul, (isUnit_𝒪U_iff u).mp hu, mul_one, stratumScaleValue_eq N b hb hs]

include hCinv hstratum in
private theorem stratum_zero_value
    (z : (stratumPiece f p c C hC j N b hb hB).A.domain) (i : Fin (zeroCount β Z)) :
    (scaleValue (q := q) (stratumZero β Z i)).val <
      Values.vfValueHom (z.val.1 (stratumZero β Z i)) := by
  obtain ⟨s, hs⟩ := stratum_exists_root N
  obtain ⟨x, hx, hp, hz⟩ := stratum_represent f p c C hC j N b hb hB hCinv hs z
  rw [stratumScaleValue_eq N b hb hs]
  apply (smoothTube_scaled_zero_residue _ (zpow_ne_zero _ (stratum_root_nonzero N hs)) _).mpr
  exact ⟨stratumCoords f x (stratumZero β Z i), hz _, (smoothTube_integral_zeroPattern_iff
    (embeddingCoordinates f) 0 x (embeddingCoordinates_inChart f x) Z).mp (hstratum hx).2 _ |>.mp
      (zeroIndex β Z i).property⟩

include hCinv hstratum in
private theorem stratum_ball_mem
    (z : (stratumPiece f p c C hC j N b hb hB).A.domain) :
    (z.val.1 ∘ stratumZero β Z, Fin.elim0) ∈ (smoothTubeStratumBalls (q := q) β Z).domain.carrier :=
  stratum_zero_value f p c C hC j N b hb hB hCinv β Z hstratum z

/-- The residue centre of an étale stratum uses exactly the coordinates with nonzero residue. -/
def smoothTubeStratumCentre :=
  smoothTubeResidueCentre (stratumPiece f p c C hC j N b hb hB) (stratumKeep Z)
    (fun i => scaleValue (q := q) (stratumKeep Z i))
    (stratum_kept_value f p c C hC j N b hb hB hCinv β Z hstratum)

private theorem stratum_label_eq {x y : U.Points 𝒪U}
    (hred : reduceLocalPoint x = reduceLocalPoint y)
    (hx : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom)
    (hy : (y.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom) :
    c.labelOf j (smoothTubeImageTuple p c j x hx) = c.labelOf j (smoothTubeImageTuple p c j y hy) := by
  apply smoothTube_labelOf_eq_of_reduce_eq c j (x.map p) (y.map p)
    (pointChart p c j x hx) (pointChart p c j y hy) hx hy
  rw [smoothTube_reduce_map, smoothTube_reduce_map, hred]

private theorem stratum_centreWitness {s : VFU} (hs : s ^ (N : ℕ) = twistUniformizer)
    (u : (smoothTubeStratumCentre f p c C hC j N b hb hB hCinv β Z hstratum).domain) :
    ∃ (x : U.Points 𝒪U) (_ : x.closedImage ∈ C)
      (hp : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom),
      u.val = Fin.append
        (fun i => rv 𝕌 (s ^ b (stratumKeep Z i) * (stratumCoords f x (stratumKeep Z i) : VFU)))
        (c.labelOf j (smoothTubeImageTuple p c j x hp)).val := by
  obtain ⟨z, hz⟩ := u.property
  obtain ⟨x, hx, hp, hw⟩ := stratum_represent f p c C hC j N b hb hB hCinv hs z
  have hlabel := smoothTube_piece_label f p c C hC j N b hb hB s hs x hx hp z (fun i =>
    (hw i).trans (congrArg (s ^ b i * ·) (stratumCoords_field f x i)))
  refine ⟨x, hx, hp, hz.symm.trans ?_⟩
  change Fin.append (fun i => rv 𝕌 (z.val.1 (stratumKeep Z i)))
    ((stratumPiece f p c C hC j N b hb hB).h z).val = _
  rw [hlabel]
  exact congrArg (fun t => Fin.append t (c.labelOf j (smoothTubeImageTuple p c j x hp)).val)
    (funext fun i => congrArg (rv 𝕌) (hw (stratumKeep Z i)))

set_option maxHeartbeats 1000000 in
private theorem stratum_projection_finite :
    (gammaGroundRVSelectCoordinates (Fin.castAdd (c.dim j) ∘ stratumPositive β Z)
      (smoothTubeStratumCentre f p c C hC j N b hb hB hCinv β Z hstratum).domain).FiniteFibres := by
  let F := smoothTubeStratumCentre f p c C hC j N b hb hB hCinv β Z hstratum
  let a := embeddingCoordinates f
  let P := gammaGroundRVSelectCoordinates (Fin.castAdd (c.dim j) ∘ stratumPositive β Z) F.domain
  obtain ⟨s, hs⟩ := stratum_exists_root N
  let r (i : Fin m) : VFU := s ^ b i
  have hr (i : Fin m) : r i ≠ 0 := zpow_ne_zero _ (stratum_root_nonzero N hs)
  choose x hx hp hval using stratum_centreWitness f p c C hC j N b hb hB hCinv β Z hstratum hs
  intro v
  let D : Set F.domain := {u | P u = v}
  by_cases hD : D.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hD
    let coords (i : {i // β i ∉ Z}) := IsLocalRing.residue 𝒪U (stratumCoords f (x u₀) (β i.val))
    let red (u : F.domain) := reduceLocalPoint (x u)
    have hfin := smoothTube_finite_nonzero_etale_fibre a 0 β Z coords
    apply hfin.of_injOn (f := red)
    · intro u hu
      have hclose : (red u).closedImage = (x u).closedImage := reduceLocalPoint_closedImage _
      have har : a.InChart 0 (red u) := embeddingCoordinates_inChart f _
      refine ⟨hclose.symm ▸ hstratum (hx u), har, ?_⟩
      intro i
      let t := (positiveIndex β Z).symm i
      have he := congrFun (congrArg Subtype.val (hu.trans hu₀.symm : P u = P u₀)) t
      change u.val (Fin.castAdd (c.dim j) (stratumPositive β Z t)) =
        u₀.val (Fin.castAdd (c.dim j) (stratumPositive β Z t)) at he
      rw [hval u, hval u₀, Fin.append_left, Fin.append_left, stratumPositive_spec] at he
      have het : positiveIndex β Z t = i := (positiveIndex β Z).apply_symm_apply i
      rw [het] at he
      have hn : IsLocalRing.residue 𝒪U (stratumCoords f (x u₀) (β i.val)) ≠ 0 := fun hz =>
        i.property ((smoothTube_integral_zeroPattern_iff a 0 (x u₀)
          (embeddingCoordinates_inChart f _) Z).mp (hstratum (hx u₀)).2 _ |>.mpr hz)
      obtain ⟨w, hw, hwr⟩ := (smoothTube_scaled_nonzero_residue (r (β i.val))
        (hr _) _ hn _).mp he
      have hcoord : stratumCoords f (x u) (β i.val) = w :=
        Subtype.ext (mul_left_cancel₀ (hr _) hw)
      exact (smoothTube_coords_reduce a 0 _ (embeddingCoordinates_inChart f _) har _).trans
        ((congrArg (IsLocalRing.residue 𝒪U) hcoord).trans hwr)
    · intro u _ w _ he
      apply Subtype.ext
      rw [hval u, hval w, stratum_label_eq p c j he (hp u) (hp w)]
      have hn := (smoothTube_scaledCentre_eq_iff_reduce a 0 r hr Z (x u) (x w)
        (embeddingCoordinates_inChart f _) (embeddingCoordinates_inChart f _)
        (hstratum (hx u)).2 (hstratum (hx w)).2).mpr he
      exact congrArg (fun t => Fin.append t (c.labelOf j (smoothTubeImageTuple p c j (x w) (hp w))).val)
        (funext fun i => hn (stratumKeep Z i) (keptIndex Z i).property)
  · exact Set.finite_empty.subset (fun u hu => (hD ⟨u, hu⟩).elim)

/-- The centre of a smooth stratum as a labelled RV object in the nonzero projected degree. -/
def smoothTubeStratumRV :=
  smoothTubeResidueObject (stratumPiece f p c C hC j N b hb hB) (stratumKeep Z)
    (fun i => scaleValue (q := q) (stratumKeep Z i))
    (stratum_kept_value f p c C hC j N b hb hB hCinv β Z hstratum) (stratumPositive β Z)
    (stratum_projection_finite f p c C hC j N b hb hB hCinv β Z hstratum)

/-- The stratum's RV structural map is finite-to-one. -/
theorem smoothTubeStratumRV_finite :
    IsTotallyFinite (smoothTubeStratumRV f p c C hC j N b hb hB hCinv β Z hstratum) :=
  stratum_projection_finite f p c C hC j N b hb hB hCinv β Z hstratum

private def stratumProductMap :=
  smoothTubeBallAndLiftMap (stratumPiece f p c C hC j N b hb hB) (stratumKeep Z)
    (fun i => scaleValue (q := q) (stratumKeep Z i))
    (stratum_kept_value f p c C hC j N b hb hB hCinv β Z hstratum) (stratumPositive β Z)
    (stratum_projection_finite f p c C hC j N b hb hB hCinv β Z hstratum)
    (stratumZero β Z) (smoothTubeStratumBalls (q := q) β Z).domain
    (stratum_ball_mem f p c C hC j N b hb hB hCinv β Z hstratum)

set_option maxHeartbeats 1500000 in
private theorem stratumProductMap_bijective :
    Function.Bijective (stratumProductMap f p c C hC j N b hb hB hCinv β Z hstratum) := by
  let a := embeddingCoordinates f
  let X := stratumPiece f p c C hC j N b hb hB
  let V := smoothTubeStratumRV f p c C hC j N b hb hB hCinv β Z hstratum
  let W := smoothTubeStratumBalls (q := q) β Z
  let F := stratumProductMap f p c C hC j N b hb hB hCinv β Z hstratum
  obtain ⟨s, hs⟩ := stratum_exists_root N
  let r (i : Fin m) : VFU := s ^ b i
  have hr (i : Fin m) : r i ≠ 0 := zpow_ne_zero _ (stratum_root_nonzero N hs)
  change Function.Bijective F
  constructor
  · intro z z' hz
    obtain ⟨x, hx, hp, hxz⟩ := stratum_represent f p c C hC j N b hb hB hCinv hs z
    obtain ⟨y, hy, hq, hyz⟩ := stratum_represent f p c C hC j N b hb hB hCinv hs z'
    have h₀ : z.val.1 ∘ stratumZero β Z = z'.val.1 ∘ stratumZero β Z :=
      congrArg (fun t : W.domain.prod (labelledLift V) => t.val.1.1) hz
    have h₁ : z.val.1 ∘ stratumKeep Z ∘ stratumPositive β Z =
        z'.val.1 ∘ stratumKeep Z ∘ stratumPositive β Z :=
      congrArg (fun t : W.domain.prod (labelledLift V) => t.val.2.1) hz
    have h₂ : Fin.append (fun i => rv 𝕌 (z.val.1 (stratumKeep Z i))) (X.h z).val =
        Fin.append (fun i => rv 𝕌 (z'.val.1 (stratumKeep Z i))) (X.h z').val :=
      congrArg (fun t : W.domain.prod (labelledLift V) => t.val.2.2) hz
    have hred : reduceLocalPoint x = reduceLocalPoint y := by
      apply (smoothTube_scaledCentre_eq_iff_reduce a 0 r hr Z x y
        (embeddingCoordinates_inChart f x) (embeddingCoordinates_inChart f y)
        (hstratum hx).2 (hstratum hy).2).mp
      intro i hi
      let t := (keptIndex Z).symm ⟨i, hi⟩
      have hv := congrFun h₂ (Fin.castAdd (c.dim j) t)
      rw [Fin.append_left, Fin.append_left] at hv
      have ht : stratumKeep Z t = i := congrArg Subtype.val ((keptIndex Z).apply_symm_apply _)
      rw [ht, hxz, hyz] at hv
      exact hv
    have he : x = y := by
      apply a.eq_of_integralCoords_eq_of_reduction_eq 0 β
        (embeddingCoordinates_inChart f x) (embeddingCoordinates_inChart f y)
        (hstratum hx).1 hred
      intro i
      have hc : z.val.1 (β i) = z'.val.1 (β i) := by
        by_cases hi : β i ∈ Z
        · let j₀ := (zeroIndex β Z).symm ⟨i, hi⟩
          have ht : stratumZero β Z j₀ = β i :=
            congrArg (fun w : {i // β i ∈ Z} => β w.val) ((zeroIndex β Z).apply_symm_apply _)
          exact (congrArg z.val.1 ht).symm.trans ((congrFun h₀ j₀).trans (congrArg z'.val.1 ht))
        · let j₁ := (positiveIndex β Z).symm ⟨i, hi⟩
          have ht : stratumKeep Z (stratumPositive β Z j₁) = β i :=
            (stratumPositive_spec β Z j₁).trans
              (congrArg (fun w : {i // β i ∉ Z} => β w.val) ((positiveIndex β Z).apply_symm_apply _))
          exact (congrArg z.val.1 ht).symm.trans ((congrFun h₁ j₁).trans (congrArg z'.val.1 ht))
      rw [hxz, hyz] at hc
      exact Subtype.ext (mul_left_cancel₀ (hr _) hc)
    apply Subtype.ext
    apply Prod.ext
    · exact funext fun i => (hxz i).trans (he ▸ (hyz i).symm)
    · exact funext (fun i : Fin 0 => Fin.elim0 i)
  · intro t
    have htC : t.val.2.2 ∈ V.domain.carrier := t.property.2.choose
    obtain ⟨x, hx, hp, hcentre⟩ := stratum_centreWitness f p c C hC j N b hb hB hCinv β Z
      hstratum hs ⟨t.val.2.2, htC⟩
    let z (i : Fin n) : VFU :=
      if hi : β i ∈ Z then t.val.1.1 ((zeroIndex β Z).symm ⟨i, hi⟩)
      else t.val.2.1 ((positiveIndex β Z).symm ⟨i, hi⟩)
    have hrv (k : Fin (positiveCount β Z)) :
        rv 𝕌 (t.val.2.1 k) = rv 𝕌 (r (β (positiveIndex β Z k).val) *
          (stratumCoords f x (β (positiveIndex β Z k).val) : VFU)) := by
      have h := congrFun t.property.2.choose_spec k
      change rv 𝕌 (t.val.2.1 k) =
        t.val.2.2 (Fin.castAdd (c.dim j) (stratumPositive β Z k)) at h
      change t.val.2.2 = _ at hcentre
      rw [hcentre, Fin.append_left, stratumPositive_spec] at h
      exact h
    have hzero (k : Fin (zeroCount β Z)) :
        Values.vfValueHom (r (stratumZero β Z k)) < Values.vfValueHom (t.val.1.1 k) := by
      rw [← stratumScaleValue_eq N b hb hs]
      exact t.property.1 k
    have hz₀ (k : Fin (zeroCount β Z)) : z (zeroIndex β Z k).val = t.val.1.1 k := by
      simp only [z, dite_eq_left (zeroIndex β Z k).property]
      rw [Equiv.symm_apply_apply]
    have hz₁ (k : Fin (positiveCount β Z)) : z (positiveIndex β Z k).val = t.val.2.1 k := by
      simp only [z, dite_eq_right (positiveIndex β Z k).property]
      rw [Equiv.symm_apply_apply]
    obtain ⟨y, ⟨hy, hyC, hyz, hytag⟩, _⟩ :=
      (smoothTube_existsUnique_scaledProduct a 0 β r hr Z C hstratum x
        (embeddingCoordinates_inChart f x) hx z).mp (by
          constructor
          · intro i hi
            let k := (zeroIndex β Z).symm ⟨i, hi⟩
            have hk : (zeroIndex β Z k).val = i :=
              congrArg Subtype.val ((zeroIndex β Z).apply_symm_apply _)
            simpa only [stratumZero, ← hz₀ k, hk] using hzero k
          · intro i hi
            let k := (positiveIndex β Z).symm ⟨i, hi⟩
            have hk : (positiveIndex β Z k).val = i :=
              congrArg Subtype.val ((positiveIndex β Z).apply_symm_apply _)
            simpa only [← hz₁ k, hk] using hrv k)
    have hred := (smoothTube_scaledCentre_eq_iff_reduce a 0 r hr Z y x hy
      (embeddingCoordinates_inChart f x) (hstratum hyC).2 (hstratum hx).2).mp hytag
    have hpy : (y.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom := by
      rw [map_closedImage, ← reduceLocalPoint_closedImage y, hred, reduceLocalPoint_closedImage,
        ← map_closedImage]
      exact hp
    let w : (rawMixedSpace (M := 𝕌) m 0).Carrier :=
      (fun i => r i * (stratumCoords f y i : VFU), Fin.elim0)
    have hwC : w ∈ X.A.domain.carrier :=
      (smoothTube_piece_mem_iff f p c C hC j N b hb hB w).mpr
        ⟨s, y, hs, hyC, hpy, fun i => congrArg (r i * ·) (stratumCoords_field f y i)⟩
    let w' : X.A.domain := ⟨w, hwC⟩
    refine ⟨w', Subtype.ext (Prod.ext (Prod.ext ?_ (Subsingleton.elim _ _)) (Prod.ext ?_ ?_))⟩
    · funext i
      change w.1 (stratumZero β Z i) = t.val.1.1 i
      exact (hyz (zeroIndex β Z i).val).symm.trans (hz₀ i)
    · funext i
      change w.1 (stratumKeep Z (stratumPositive β Z i)) = t.val.2.1 i
      rw [stratumPositive_spec]
      exact (hyz (positiveIndex β Z i).val).symm.trans (hz₁ i)
    · change Fin.append (fun i => rv 𝕌 (w.1 (stratumKeep Z i))) (X.h w').val = t.val.2.2
      rw [smoothTube_piece_label f p c C hC j N b hb hB s hs y hyC hpy w'
        (fun i => congrArg (r i * ·) (stratumCoords_field f y i)), stratum_label_eq p c j hred hpy hp]
      exact (congrArg (fun v => Fin.append v (c.labelOf j (smoothTubeImageTuple p c j x hp)).val)
        (funext fun i => hytag (stratumKeep Z i) (keptIndex Z i).property)).trans hcentre.symm

/-- The tube over an étale stratum is the labelled lift of its residue centre times the open balls. -/
def smoothTube_stratum_product :
    LabelledVFIso (stratumPiece f p c C hC j N b hb hB)
      (((smoothTubeStratumRV f p c C hC j N b hb hB hCinv β Z hstratum).liftObject
        (smoothTubeStratumRV_finite f p c C hC j N b hb hB hCinv β Z hstratum)).scale
        (smoothTubeStratumBalls (q := q) β Z)) :=
  smoothTubeProductIso _ _ _ _ _ _ _ _ _
    (stratumProductMap_bijective f p c C hC j N b hb hB hCinv β Z hstratum)

private theorem stratum_arity : positiveCount β Z + zeroCount β Z = n := by
  classical
  let e := Equiv.sumCompl (fun i : Fin n => β i ∉ Z)
  have h := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_fin] at h
  have hcompl : Fintype.card {i : Fin n // ¬ β i ∉ Z} = zeroCount β Z := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight fun i => not_not
  exact (congrArg (positiveCount β Z + ·) hcompl).symm.trans h

/-- The bounded volume on an étale stratum is the relative realization of its residue centre. -/
theorem smoothTube_stratum_volB :
    labelledVolB (stratumPiece f p c C hC j N b hb hB) =
      RelRES.realize (c.labels j) (RelRES.classOf
        (smoothTubeStratumCentre f p c C hC j N b hb hB hCinv β Z hstratum)) := by
  rw [labelledVolB_iso (smoothTube_stratum_product f p c C hC j N b hb hB hCinv β Z hstratum)]
  exact smoothTubeLift_ballProduct_volB _ (smoothTubeStratumCentre f p c C hC j N b hb hB hCinv
    β Z hstratum).finite_values (smoothTubeStratumRV_finite f p c C hC j N b hb hB hCinv β Z hstratum)
    _ (fun i => smoothTube_qpow_definable (q (stratumZero β Z i)))

/-- The geometric volume on an étale stratum is its realized centre times the inverse Lefschetz power. -/
theorem smoothTube_stratum_volG :
    labelledVolG (stratumPiece f p c C hC j N b hb hB) =
      (↑(Lunit⁻¹ ^ n) : Rloc) • RS.ofK0 (labelSpace (c.dim j))
        (RelRES.realize (c.labels j) (RelRES.classOf
          (smoothTubeStratumCentre f p c C hC j N b hb hB hCinv β Z hstratum))) := by
  rw [labelledVolG_iso (smoothTube_stratum_product f p c C hC j N b hb hB hCinv β Z hstratum)]
  let R := RS.ofK0 (labelSpace (c.dim j)) (RelRES.realize (c.labels j)
    (RelRES.classOf (smoothTubeStratumCentre f p c C hC j N b hb hB hCinv β Z hstratum)))
  refine (smoothTubeLift_ballProduct_volG _ (smoothTubeStratumCentre f p c C hC j N b hb hB
    hCinv β Z hstratum).finite_values (smoothTubeStratumRV_finite f p c C hC j N b hb hB hCinv β Z hstratum)
    _ (fun i => smoothTube_qpow_definable (q (stratumZero β Z i)))).trans ?_
  exact congrArg (fun k : ℕ => (↑(Lunit⁻¹ ^ k) : Rloc) • R) (stratum_arity β Z)

end Strata

section Scissors

open scoped BigOperators

/-- The labelled class of a tube is the sum of the tube classes of an invariant finite partition. -/
theorem smoothTube_class_partition {I : Type} [Fintype I] (hCinv : U.Invariant C)
    (S : I → Set U.scheme) (hS : ∀ i, IsConstructible (S i)) (hSinv : ∀ i, U.Invariant (S i))
    (hSC : ∀ i, S i ⊆ C) (hpart : ∀ x, x ∈ C ↔ ∃! i, x ∈ S i) :
    KLabelledVF.cls ((smoothTube f N b p c C hb hB hC).piece j) =
      ∑ i, KLabelledVF.cls ((smoothTube f N b p c (S i) hb hB (hS i)).piece j) := by
  classical
  let X := (smoothTube f N b p c C hb hB hC).piece j
  let Y (i : I) := (smoothTube f N b p c (S i) hb hB (hS i)).piece j
  let D (i : I) := (Y i).A.domain
  obtain ⟨s, hs⟩ := stratum_exists_root N
  have hsub (i : I) : (D i).carrier ⊆ X.A.domain.carrier := by
    intro z hz
    obtain ⟨x, hx, hp, he⟩ := (smoothTube_piece_mem_iff_atRoot f p c (S i) (hS i) j N b hb hB
      (hSinv i) s hs z).mp hz
    exact (smoothTube_piece_mem_iff_atRoot f p c C hC j N b hb hB hCinv s hs z).mpr
      ⟨x, hSC i hx, hp, he⟩
  have hdisj : Pairwise fun i j => Disjoint (D i).carrier (D j).carrier := by
    intro i l hil
    apply Set.disjoint_left.mpr
    intro z hz hw
    obtain ⟨x, hx, _, hzx⟩ := (smoothTube_piece_mem_iff_atRoot f p c (S i) (hS i) j N b hb hB
      (hSinv i) s hs z).mp hz
    obtain ⟨y, hy, _, hzy⟩ := (smoothTube_piece_mem_iff_atRoot f p c (S l) (hS l) j N b hb hB
      (hSinv l) s hs z).mp hw
    have he : x = y := by
      apply (Object.Points.baseChange_injective (X := U) (O := 𝒪U) (K := VFU))
      apply (embeddedPointsEquiv f VFU).injective
      apply Subtype.ext
      funext k
      exact mul_left_cancel₀ (zpow_ne_zero _ (stratum_root_nonzero N hs)) ((hzx k).symm.trans (hzy k))
    obtain ⟨k, _, hk⟩ := (hpart _).mp (hSC i hx)
    exact hil ((hk i hx).trans (hk l (he.symm ▸ hy)).symm)
  have hcover : (⋃ i, (D i).carrier) = X.A.domain.carrier := by
    ext z
    constructor
    · intro h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact hsub i hi
    · intro h
      obtain ⟨x, hx, hp, he⟩ := (smoothTube_piece_mem_iff_atRoot f p c C hC j N b hb hB
        hCinv s hs z).mp h
      obtain ⟨i, hi, _⟩ := (hpart _).mp hx
      exact Set.mem_iUnion.mpr ⟨i, (smoothTube_piece_mem_iff_atRoot f p c (S i) (hS i)
        j N b hb hB (hSinv i) s hs z).mpr ⟨x, hi, hp, he⟩⟩
  change KLabelledVF.cls X = ∑ i, KLabelledVF.cls (Y i)
  rw [KLabelledVF.cls_partition X D hsub hdisj hcover]
  apply Finset.sum_congr rfl
  intro i _
  exact KLabelledVF.cls_iso ⟨GammaGroundBijection.id _, fun z => by
    obtain ⟨x, hx, hp, hz⟩ := (smoothTube_piece_mem_iff_atRoot f p c (S i) (hS i) j N b hb hB
      (hSinv i) s hs z.val).mp z.property
    change (Y i).h z = X.h ⟨z.val, hsub i z.property⟩
    rw [smoothTube_piece_label f p c (S i) (hS i) j N b hb hB s hs x hx hp z hz,
      smoothTube_piece_label f p c C hC j N b hb hB s hs x (hSC i hx) hp
        ⟨z.val, hsub i z.property⟩ hz]⟩

open DiamondIntegral.Section8.Hm

/-- On each base piece, the volume of a smooth tube is the sum of the realized strata. -/
theorem smoothTube_piece_volumes {n : ℕ} {I : Type} [Fintype I] (hCinv : U.Invariant C)
    (S : I → Set U.scheme) (hS : ∀ i, IsConstructible (S i)) (hSinv : ∀ i, U.Invariant (S i))
    (hSC : ∀ i, S i ⊆ C) (hpart : ∀ x, x ∈ C ↔ ∃! i, x ∈ S i)
    (β : I → Fin n ↪ Fin m) (Z : I → Finset (Fin m))
    (hstratum : ∀ i, S i ⊆ (embeddingCoordinates f).etaleLocus 0 (β i) ∩
      smoothTubeZeroPattern (embeddingCoordinates f) 0 (Z i)) :
    let v i := RelRES.realize (c.labels j) (RelRES.classOf
      (smoothTubeStratumCentre f p c (S i) (hS i) j N b hb hB (hSinv i) (β i) (Z i) (hstratum i)))
    labelledVolB ((smoothTube f N b p c C hb hB hC).piece j) = (∑ i, v i) ∧
      labelledVolG ((smoothTube f N b p c C hb hB hC).piece j) =
        (↑(Lunit⁻¹ ^ n) : Rloc) • RS.ofK0 (labelSpace (c.dim j)) (∑ i, v i) := by
  let volB := KLabelledVF.lift labelledVolB (fun h => labelledVolB_iso h) labelledVolB_scissors
    (labelledVolB_empty (c.labels j))
  let volG := KLabelledVF.lift labelledVolG (fun h => labelledVolG_iso h) labelledVolG_scissors
    (labelledVolG_empty (c.labels j))
  have h := smoothTube_class_partition f p c C hC j N b hb hB hCinv S hS hSinv hSC hpart
  have hBsum := congrArg volB h
  have hGsum := congrArg volG h
  simp only [map_sum, volB, volG, KLabelledVF.lift_cls] at hBsum hGsum
  dsimp only
  constructor
  · rw [hBsum]
    exact Finset.sum_congr rfl fun i _ =>
      smoothTube_stratum_volB f p c (S i) (hS i) j N b hb hB (hSinv i) (β i) (Z i) (hstratum i)
  · rw [hGsum, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      smoothTube_stratum_volG f p c (S i) (hS i) j N b hb hB (hSinv i) (β i) (Z i) (hstratum i)

attribute [local instance] ImmersedPresentation.finite

/-- Pushing the restrictions to the residue chart pieces recovers the class over the base. -/
theorem smoothTube_base_scissors (x : K0 B) :
    letI _smoothTubePieceImmersion (i : c.pres.index) : IsImmersion (c.pres.inclusion i).hom :=
      c.pres.immersion i
    (∑ i, K0.push (c.pres.inclusion i) (K0.restrict (c.pres.inclusion i) x)) = x := by
  let smoothTubePieceImmersion (i : c.pres.index) : IsImmersion (c.pres.inclusion i).hom :=
    c.pres.immersion i
  have h := K0.restrictTo_eq_sum Set.univ IsConstructible.univ (Object.Invariant.univ B) c.pres
  rw [K0.restrictTo_univ] at h
  simpa only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
    using (congrArg (fun k : K0 B →+ K0 B => k x) h).symm

/-- Base scissors also holds after applying the coefficient localization. -/
theorem smoothTube_base_scissorsG (x : K0 B) :
    letI _smoothTubePieceImmersion (i : c.pres.index) : IsImmersion (c.pres.inclusion i).hom :=
      c.pres.immersion i
    (∑ i, RS.push (c.pres.inclusion i)
      (RS.restrict (c.pres.inclusion i) (RS.ofK0 B x))) = RS.ofK0 B x := by
  let smoothTubePieceImmersion (i : c.pres.index) : IsImmersion (c.pres.inclusion i).hom :=
    c.pres.immersion i
  simp only [RS.restrict_ofK0, RS.push_ofK0, ← map_sum, smoothTube_base_scissors c x]

open private constructibleCls_congr constructibleCls_finset from MotivicDualitySection2.RelativeRealization in
/-- The constructible class of the centres is the sum of the classes of their finite partition. -/
theorem smoothTube_centres_class_partition {I : Type} [Fintype I] (hCinv : U.Invariant C)
    (S : I → Set U.scheme) (hS : ∀ i, IsConstructible (S i)) (hSinv : ∀ i, U.Invariant (S i))
    (hSC : ∀ i, S i ⊆ C) (hpart : ∀ x, x ∈ C ↔ ∃! i, x ∈ S i) :
    K0.constructibleCls ⟨U, p⟩ C hC hCinv = ∑ i, K0.constructibleCls ⟨U, p⟩ (S i) (hS i) (hSinv i) := by
  classical
  have hd : Set.PairwiseDisjoint ((Finset.univ : Finset I) : Set I) S := by
    intro i _ k _ hik
    apply Set.disjoint_left.mpr
    intro x hi hk
    obtain ⟨l, _, hl⟩ := (hpart _).mp (hSC i hi)
    exact hik ((hl i hi).trans (hl k hk).symm)
  refine (constructibleCls_congr ⟨U, p⟩ ?_).trans
    (constructibleCls_finset ⟨U, p⟩ Finset.univ S hS hSinv hd)
  ext x
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
  exact ⟨fun hx => ((hpart x).mp hx).exists, fun ⟨i, hi⟩ => hSC i hi⟩

end Scissors


end MotivicDuality.Section2
