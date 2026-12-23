import MotivicDualitySection7.CyclicTube
import MotivicDualitySection2.NearbyOriginCheck
import MotivicDualitySection6.AffineOrigin

/-!
# The power function on the affine line

The nearby tube and the cyclic tube of a power function split over the finite set
of roots of the uniformizer. The two remaining factors are an open ball and a
punctured open ball, respectively.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section7

open scoped AlgebraicGeometry

open Classical AlgebraicGeometry CategoryTheory Topology
open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section6
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section3 DiamondIntegral.Section5 EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6 (vfValue_eq_of_rv_eq)
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.GammaCells (qpow)
open DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.Milnor (fN)
open DiamondIntegral.Section8.PuiseuxValues (uniformizerValue uniformizerValue_val one_lt_uniformizerValue gamma_val_npow)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4

open private labelSpaceAffineCover ptLabelToC_isIso from MotivicDualitySection2.ResidueCharts
open private nearbyOrigin_functionValue nearbyOrigin_integralCoords nearbyOrigin_closedImage_iff
  nearbyOrigin_hom_fac from MotivicDualitySection2.NearbyOriginCheck
open private tubeProductBijection from MotivicDualitySection7.CyclicTube
open private vfPack from MotivicDualitySection2.BaseClasses

private abbrev powerPolynomial (r : ℕ+) : MvPolynomial (Fin 1) ℂ :=
  MvPolynomial.X 0 ^ (r : ℕ)

private abbrev powerFunction (r : ℕ+) : Γ((labelSpace 1).scheme, ⊤) :=
  originCheckFunction (powerPolynomial r)

private abbrev powerZero (r : ℕ+) : Object :=
  nearbyZero affineLine_trivial (powerFunction r)

private abbrev powerZeroInclusion (r : ℕ+) : Morphism (powerZero r) (labelSpace 1) :=
  nearbyZeroInclusion affineLine_trivial (powerFunction r)

private theorem powerPolynomial_at_origin (r : ℕ+) :
    MvPolynomial.aeval (0 : Fin 1 → ℂ) (powerPolynomial r) = 0 := by
  simp [powerPolynomial, zero_pow r.ne_zero]

private theorem powerZero_range (r : ℕ+) :
    Set.range (powerZeroInclusion r).hom =
      {(labelSpacePoint (0 : Fin 1 → ℂ)).closedImage} := by
  rw [powerZeroInclusion, nearbyZeroInclusion_range]
  rw [show (labelSpace 1).scheme.basicOpen (powerFunction r) =
    PrimeSpectrum.basicOpen (powerPolynomial r) from basicOpen_eq_of_affine _]
  ext p
  let q : PrimeSpectrum (MvPolynomial (Fin 1) ℂ) := p
  change q ∉ PrimeSpectrum.basicOpen (powerPolynomial r) ↔ _
  rw [PrimeSpectrum.mem_basicOpen, not_not, powerPolynomial,
    q.isPrime.pow_mem_iff_mem _ r.pos]
  have h : Set.range (MvPolynomial.X : Fin 1 → MvPolynomial (Fin 1) ℂ) = {MvPolynomial.X (0 : Fin 1)} := by
    ext b
    constructor
    · rintro ⟨i, rfl⟩
      rw [Subsingleton.elim i 0]
      rfl
    · rintro rfl
      exact Set.mem_range_self _
  have he := range_affineOrigin 1
  rw [h] at he
  have hq : MvPolynomial.X (0 : Fin 1) ∈ q.asIdeal ↔
      q ∈ PrimeSpectrum.zeroLocus {MvPolynomial.X (0 : Fin 1)} := by
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    rfl
  rw [hq, ← he]
  change p ∈ Set.range (labelSpacePoint (0 : Fin 1 → ℂ)).hom ↔ _
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    rw [hx]
    rfl
  · rintro rfl
    exact Set.mem_range_self (IsLocalRing.closedPoint ℂ)

private theorem powerZero_toC_isIso (r : ℕ+) : IsIso (powerZero r).toC := by
  let o := originCheckOrigin (powerPolynomial r) (powerPolynomial_at_origin r)
  have ho : o.hom ≫ (powerZeroInclusion r).hom =
      (labelSpacePoint (0 : Fin 1 → ℂ)).hom :=
    nearbyOrigin_hom_fac _ (powerPolynomial_at_origin r)
  let zeroReduced : IsReduced (powerZero r).scheme := (powerZero r).reduced
  let originSurj : Surjective o.hom := ⟨by
    intro s
    refine ⟨IsLocalRing.closedPoint ℂ, (powerZeroInclusion r).hom.isClosedEmbedding.injective ?_⟩
    have hs : (powerZeroInclusion r).hom s =
        (labelSpacePoint (0 : Fin 1 → ℂ)).closedImage :=
      Set.mem_singleton_iff.mp ((powerZero_range r).le (Set.mem_range_self s))
    rw [← Scheme.Hom.comp_apply, ho, hs]
    rfl⟩
  let originIso : IsIso o.hom := isIso_of_isClosedImmersion_of_surjective o.hom
  rw [(IsIso.eq_inv_comp o.hom).mpr o.overC, pt_toC, Category.comp_id]
  infer_instance

private abbrev powerZeroPoints (r : ℕ+) (R : Type) [CommRing R] [Algebra ℂ R] :
    Unique ((powerZero r).Points R) := by
  letI zeroIso : IsIso (powerZero r).toC := powerZero_toC_isIso r
  refine ⟨⟨⟨Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) ≫ inv (powerZero r).toC, by simp⟩⟩,
    fun x => ?_⟩
  apply Object.Points.ext
  apply (cancel_mono (powerZero r).toC).mp
  simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using x.overC

private theorem powerFunction_value (r : ℕ+) (i : Fin (labelSpaceAffineCover 1).m)
    (x : (labelSpace 1).Points 𝒪U) (hx : (labelSpaceAffineCover 1).InChart i x) :
    (nearbyFunctionValue (powerFunction r) (labelSpaceAffineCover 1) i x hx : VFU) =
      ((labelSpaceCoords x 0 : 𝒪U) : VFU) ^ (r : ℕ) := by
  rw [nearbyOrigin_functionValue]
  simp [powerPolynomial, fN]

private theorem powerNear_value (r : ℕ+) {x : VFU}
    (hx : rv 𝕌 (x ^ (r : ℕ)) = rv 𝕌 twistUniformizer) :
    1 < Values.vfValueHom x := by
  have he := vfValue_eq_of_rv_eq hx
  change Values.vfValueHom (x ^ (r : ℕ)) = Values.vfValueHom twistUniformizer at he
  have ht : 1 < Values.vfValueHom twistUniformizer := by
    rw [← uniformizerValue_val]
    exact one_lt_uniformizerValue ambient
  rw [map_pow] at he
  by_contra! hn
  exact (not_lt_of_ge (pow_le_one' hn (r : ℕ))) (he.symm ▸ ht)

private abbrev powerCoords := labelSpaceAffineCover 1

private theorem powerCentre (r : ℕ+) (c : ResidueChart (powerZero r)) (j : c.pres.index)
    (x : (labelSpace 1).Points 𝒪U)
    (hx : x.closedImage ∈ nearbyTubeCentres affineLine_trivial (powerFunction r) c j) :
    1 < Values.vfValueHom ((labelSpaceCoords x 0 : 𝒪U) : VFU) := by
  apply (nearbyOrigin_closedImage_iff x).mp _ 0
  apply Set.mem_singleton_iff.mp
  rw [← powerZero_range r]
  obtain ⟨y, hy⟩ := hx
  exact ⟨(c.pres.inclusion j).hom y, hy⟩

private def powerIntegralPoint (u : VFU) (hu : 1 < Values.vfValueHom u) :
    (labelSpace 1).Points 𝒪U :=
  labelSpacePoint fun _ : Fin 1 => ⟨u, (mem_𝒪U_iff _).mpr hu.le⟩

private theorem powerIntegralPoint_coords (u : VFU) (hu : 1 < Values.vfValueHom u) (k : Fin 1) :
    ((labelSpaceCoords (powerIntegralPoint u hu) k : 𝒪U) : VFU) = u := by
  rw [powerIntegralPoint, labelSpaceCoords_point]

private theorem powerIntegralPoint_at_origin (u : VFU) (hu : 1 < Values.vfValueHom u) :
    (powerIntegralPoint u hu).closedImage = (labelSpacePoint (0 : Fin 1 → ℂ)).closedImage :=
  (nearbyOrigin_closedImage_iff _).mpr fun k => by rw [powerIntegralPoint_coords]; exact hu

section Tubes

variable (r : ℕ+) (c : ResidueChart (powerZero r))
  (hc : c.cover = nearbyZeroCoordinates affineLine_trivial (powerFunction r) powerCoords)
  (j : c.pres.index)
  (hj : (labelSpacePoint (0 : Fin 1 → ℂ)).closedImage ∈
    nearbyTubeCentres affineLine_trivial (powerFunction r) c j)

include hj in
private theorem powerNearby_mem (z : (rawMixedSpace (M := 𝕌) 1 0).Carrier) :
    z ∈ ((nearbyTube affineLine_trivial (powerFunction r) powerCoords c hc).piece j).A.domain.carrier ↔
      rv 𝕌 (z.1 0 ^ (r : ℕ)) = rv 𝕌 twistUniformizer := by
  let i := nearbyTubeChart affineLine_trivial (powerFunction r) powerCoords c hc j
  rw [nearbyTube_mem_iff affineLine_trivial (powerFunction r) powerCoords c hc j z]
  constructor
  · rintro ⟨x, hx, _, hf, hcoord⟩
    have hz := (congrArg Prod.fst hcoord).symm.trans (nearbyOrigin_integralCoords i x hx)
    rw [hz, ← powerFunction_value]
    exact hf
  · intro hz
    let u := z.1 0
    have hu : 1 < Values.vfValueHom u := powerNear_value r hz
    let x := powerIntegralPoint u hu
    have hx : powerCoords.InChart i x := fun _ _ => trivial
    refine ⟨x, hx, powerIntegralPoint_at_origin u hu ▸ hj, ?_, ?_⟩
    · rw [powerFunction_value, powerIntegralPoint_coords]
      exact hz
    · apply Prod.ext
      · rw [nearbyOrigin_integralCoords]
        funext k
        rw [powerIntegralPoint_coords, Subsingleton.elim k 0]
      · exact Subsingleton.elim _ _

include hj in
private theorem powerCyclic_mem (m : ℕ+) (z : (rawMixedSpace (M := 𝕌) 2 0).Carrier) :
    z ∈ ((cyclicTubeSet affineLine_trivial (powerFunction r) powerCoords c hc m).piece j).A.domain.carrier ↔
      1 < Values.vfValueHom (z.1 0) ∧ z.1 1 ≠ 0 ∧
        z.1 0 ^ (r : ℕ) = twistUniformizer * z.1 1 ^ (m : ℕ) := by
  let i := nearbyTubeChart affineLine_trivial (powerFunction r) powerCoords c hc j
  rw [cyclicTubeSet_mem_iff affineLine_trivial (powerFunction r) powerCoords c hc m j z]
  constructor
  · rintro ⟨x, hx, hcentre, hw, hf, hcoord⟩
    have hz := congrFun ((congrArg Prod.fst hcoord).symm.trans
      (nearbyOrigin_integralCoords i x hx)) 0
    change z.1 0 = ((labelSpaceCoords x 0 : 𝒪U) : VFU) at hz
    refine ⟨hz ▸ powerCentre r c j x hcentre, hw, ?_⟩
    rw [hz, ← powerFunction_value]
    exact hf
  · rintro ⟨hu, hw, hz⟩
    let u := z.1 0
    let x := powerIntegralPoint u hu
    have hx : powerCoords.InChart i x := fun _ _ => trivial
    refine ⟨x, hx, powerIntegralPoint_at_origin u hu ▸ hj, hw, ?_, ?_⟩
    · rw [powerFunction_value, powerIntegralPoint_coords]
      exact hz
    · apply Prod.ext
      · rw [nearbyOrigin_integralCoords]
        funext k
        rw [powerIntegralPoint_coords]
        change z.1 0 = z.1 k.castSucc
        rw [Subsingleton.elim k 0]
        rfl
      · exact Subsingleton.elim _ _

end Tubes

private abbrev PowerTuple (n : ℕ) := (rawMixedSpace (M := 𝕌) n 0).Carrier

private abbrev PowerTupleDomain (n : ℕ) :=
  GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)

private abbrev powerUnitBall := smoothTubeOpenBall 1 (gammaDefinableClosure_one S_base)

/-- The principal-unit decomposition for the equation `t x^r = t²` splits its
leading-term fibre into the exact roots and an open unit ball. -/
private def powerNearbyBijection (r : ℕ+)
    (C B : PowerTupleDomain 1)
    (hC : ∀ z : PowerTuple 1, z ∈ C.carrier ↔ z.1 0 ^ (r : ℕ) = twistUniformizer)
    (hB : ∀ z : PowerTuple 1, z ∈ B.carrier ↔
      rv 𝕌 (z.1 0 ^ (r : ℕ)) = rv 𝕌 twistUniformizer) :
    GammaGroundBijection B (powerUnitBall.domain.prod C) := by
  refine tubeProductBijection (n := 0) r C B (fun _ => True)
    (fun _ => twistUniformizer * twistUniformizer) ?_ ?_
  · intro z
    rw [hC, true_and]
    change _ ↔ z.1 0 ≠ 0 ∧
      twistUniformizer * twistUniformizer = twistUniformizer * z.1 0 ^ (r : ℕ)
    rw [mul_right_inj' twistUniformizer_ne_zero]
    constructor
    · intro hz
      refine ⟨?_, hz.symm⟩
      intro he
      rw [he, zero_pow r.ne_zero] at hz
      exact twistUniformizer_ne_zero hz.symm
    · exact fun hz => hz.2.symm
  · intro z
    rw [hB, true_and]
    change RVOperations.rvHom (z.1 0 ^ (r : ℕ)) = RVOperations.rvHom twistUniformizer ↔
      z.1 0 ≠ 0 ∧ RVOperations.rvHom (twistUniformizer * twistUniformizer) =
        RVOperations.rvHom (twistUniformizer * z.1 0 ^ (r : ℕ))
    have ht : RVOperations.rvHom twistUniformizer ≠ 0 :=
      (RVOperations.rv_ne_zero twistUniformizer).mpr twistUniformizer_ne_zero
    rw [map_mul, map_mul, mul_right_inj' ht]
    constructor
    · intro hz
      refine ⟨?_, hz.symm⟩
      intro he
      rw [he, zero_pow r.ne_zero, map_zero] at hz
      exact ht hz.symm
    · exact fun hz => hz.2.symm

/-- A point on an affine chart needs a single residue piece and no label coordinates. -/
private def powerPointChart {S : Object} (hS : TrivialAction S) [pointIso : IsIso S.toC]
    (a : AffineCoordinates S) (i : Fin a.m) (hi : ∀ s : S.scheme, s ∈ a.U i) : ResidueChart S := by
  let chartScalar : Algebra ℂ Γ(S.scheme, a.U i) := chartAlgebra S (a.U i)
  let labelIso : IsIso (labelSpace 0).toC := ptLabelToC_isIso
  let p : ImmersedPresentation S Set.univ :=
    { index := PUnit
      finite := inferInstance
      piece := fun _ => S
      inclusion := fun _ => Morphism.id S
      immersion := fun _ => inferInstanceAs (IsImmersion (𝟙 S.scheme))
      contained := fun _ => Set.subset_univ _
      partition := fun s => ⟨fun _ => ⟨PUnit.unit, ⟨s, rfl⟩, fun _ _ => Subsingleton.elim _ _⟩, fun _ => trivial⟩ }
  let e : Morphism S (labelSpace 0) :=
    { hom := S.toC ≫ inv (labelSpace 0).toC
      overC := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      equivariant := fun η => by rw [hS η, labelSpace_trivial 0 η]; simp }
  refine
    { cover := a
      pres := p
      chart := fun _ => i
      sub_chart := fun _ _ _ => hi _
      dim := fun _ => 0
      fn := fun _ => Fin.elim0
      unit := fun _ l => l.elim0
      emb := fun _ => e
      emb_immersion := fun _ => inferInstanceAs (IsImmersion (S.toC ≫ inv (labelSpace 0).toC))
      emb_coords := ?_ }
  intro j
  apply (cancel_mono (labelSpace 0).toC).mp
  rw [e.overC, Category.assoc]
  have h : Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ)
      (fun l : Fin 0 => a.polynomialMap i (Fin.elim0 l))).toRingHom) ≫ (labelSpace 0).toC =
      Spec.map (chartToC S (a.U i)) := by
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 0) ℂ))) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact (MvPolynomial.aeval (R := ℂ)
      (fun l : Fin 0 => a.polynomialMap i (Fin.elim0 l))).commutes z
  rw [h, chartToC_spec S (a.affine i), ← Category.assoc, residueChartLift_fac]
  exact (p.inclusion j).overC

private def inverseCoordinateMap {n e : ℕ}
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n e)) (k : Fin n)
    (hne : ∀ z : D, z.val.1 k ≠ 0) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc S_base (rawMixedSpace (M := 𝕌) 1 0)) where
  toFun z := ⟨(fun _ => (z.val.1 k)⁻¹, Fin.elim0), Set.mem_univ _⟩
  graph_definable := by
    let Q := rawMixedSpace (M := 𝕌) n e
    let R := rawMixedSpace (M := 𝕌) 1 0
    let P := rawMixedSpace (M := 𝕌) 2 0
    let F := (mixedAppendMap S_base.real 1 0 1 0).comp
      (Map.prodUnivMap (universalMixedCoordinateMap S_base.real (fun _ : Fin 1 => k) (Fin.elim0 : Fin 0 → Fin e))
        (Map.id (DefSet.univ R S_base.real)))
    have hP : GammaGroundDefinable ambient.hc S_base P {z | z.1 0 * z.1 1 = 1} := by
      apply GammaGroundDefinable.of_real
      convert (ambientPolynomial_zero_definable
        (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 - 1)) using 1
      ext z
      change z.1 0 * z.1 1 = 1 ↔ (MvPolynomial.aeval z.1) _ = (0 : VFU)
      simp only [map_sub, map_mul, map_one, MvPolynomial.aeval_X, sub_eq_zero]
    have hD := D.definable.preimage (universalProductFst Q R S_base.real)
    apply (hD.inter (hP.preimage F)).congr
    intro z
    change (z.1 ∈ D.carrier ∧ z.1.1 k * z.2.1 0 = 1) ↔ _
    constructor
    · rintro ⟨hD, h⟩
      let x : D := ⟨z.1, hD⟩
      refine ⟨x, rfl, Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      change (z.1.1 k)⁻¹ = z.2.1 0
      apply mul_left_cancel₀ (hne x)
      exact (mul_inv_cancel₀ (hne x)).trans h.symm
    · rintro ⟨x, hx, h⟩
      rw [← hx, ← h]
      exact ⟨x.property, mul_inv_cancel₀ (hne x)⟩

section RootTwist

variable {S : Object} (hS : TrivialAction S)
  (i : Morphism S (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))))
  (hi : IsClosedImmersion i.hom) (c : ResidueChart S) (r : ℕ+)

private abbrev powerRootCover : Rel S :=
  ⟨kummerCover hS 1 isUnit_one r, kummerMap hS 1 isUnit_one r⟩

private abbrev powerRootBaseChart : Chart S where
  U := S
  u := Morphism.id S
  n := 1
  q := fun _ => 0
  f := i
  closed := hi

private abbrev powerRootChart : Chart (powerRootCover hS r).source :=
  kummerChart hS 1 isUnit_one r (powerRootBaseChart i hi) (fun _ => rfl)

local notation "C" => powerRootChart hS i hi r
local notation "Y" => powerRootCover hS r
local notation "E" => kummerPointsEquiv (R := VFU) hS 1 isUnit_one r
private abbrev powerRootTwisted (j : c.pres.index) := (baseSet hS c j).pullback (Y).map
private abbrev powerRootObject (j : c.pres.index) := (powerRootTwisted hS c r j).obj (C)
local notation "T" => powerRootTwisted hS c r
local notation "Z" => powerRootObject hS i hi c r

private theorem powerRootChart_covers (y : (Y).source.Points VFU) :
    ∃! p : (C).U.Points VFU, p.map (C).u = y := by
  apply (kummerChart_unique_iff hS 1 isUnit_one r (powerRootBaseChart i hi) (fun _ => rfl) y).mpr
  simpa only [powerRootBaseChart, Object.Points.map_id] using
    (show ∃! x, x = y.map (Y).map from existsUnique_eq)

private theorem powerRoot_frame (p : (C).U.Points VFU) :
    frame (C).f p (Fin.last 1) =
      (tRoot r)⁻¹ * (E (p.map (C).u)).val.2 := by
  rw [frame_kummerChart hS 1 isUnit_one r (powerRootBaseChart i hi) (fun _ => rfl) p
    (p.map (kummerChartBase hS 1 isUnit_one r (powerRootBaseChart i hi) (fun _ => rfl))) rfl,
    Fin.snoc_last, neg_div, tPow_neg]
  rfl

private theorem powerRoot_eval_one (x : S.Points VFU) :
    kummerFunctionValue 1 x = 1 := map_one (x.hom.appTop ≫ (Scheme.ΓSpecIso (.of VFU)).hom).hom

private theorem powerRoot_pow (y : (Y).source.Points VFU) :
    (E y).val.2 ^ (r : ℕ) = 1 :=
  (E y).property.trans (powerRoot_eval_one (E y).val.1)

private theorem powerRoot_frame_ne (p : (C).U.Points VFU) :
    frame (C).f p (Fin.last 1) ≠ 0 := by
  rw [powerRoot_frame]
  refine mul_ne_zero (inv_ne_zero (tPow_ne_zero _)) ?_
  intro hz
  have hp := powerRoot_pow hS r (p.map (C).u)
  rw [hz, zero_pow r.ne_zero] at hp
  exact zero_ne_one hp

private theorem powerRoot_frame_inverse_pow (p : (C).U.Points VFU) :
    (frame (C).f p (Fin.last 1))⁻¹ ^ (r : ℕ) = twistUniformizer := by
  rw [powerRoot_frame, inv_pow, mul_pow, inv_pow, tRoot_pow, powerRoot_pow, mul_one, inv_inv]

private theorem powerRootObj_ne (j : c.pres.index) (z : (Z j).A.domain) :
    z.val.1 (Fin.last 1) ≠ 0 := by
  obtain ⟨⟨p, ρ⟩, hp, hz⟩ := z.property
  rw [congrArg Prod.fst hz]
  exact powerRoot_frame_ne hS i hi r p

private def powerRootMap (j : c.pres.index) :=
  inverseCoordinateMap (Z j).A.domain (Fin.last 1) (powerRootObj_ne hS i hi c r j)

variable (b : S.Points 𝒪U) [pointVF : Subsingleton (S.Points VFU)] [pointIntegral : Subsingleton (S.Points 𝒪U)]

private theorem powerRootGraph_iff (j : c.pres.index) (y : (Y).source.Points VFU)
    (ρ : Fin (c.dim j) → RV0U) :
    (y, ρ) ∈ (T j).graph ↔ IsLabel c j b ρ := by
  rw [mem_relTwist_iff hS c (Y) j y ρ]
  constructor
  · rintro ⟨w, hw, hl⟩
    rw [Subsingleton.elim b w]
    exact hl
  · intro hl
    exact ⟨b, Subsingleton.elim _ _, hl⟩

include b pointVF pointIntegral in
private theorem powerRootMap_injective (j : c.pres.index) :
    Function.Injective (powerRootMap hS i hi c r j) := by
  intro z z' he
  obtain ⟨⟨p, ρ⟩, hp, hz⟩ := z.property
  obtain ⟨⟨p', ρ'⟩, hp', hz'⟩ := z'.property
  have hz₁ : z.val.1 = frame (C).f p := congrArg Prod.fst hz
  have hz₂ : z.val.2 = ρ := congrArg Prod.snd hz
  have hz₁' : z'.val.1 = frame (C).f p' := congrArg Prod.fst hz'
  have hz₂' : z'.val.2 = ρ' := congrArg Prod.snd hz'
  have hpp : p.map (C).u = p'.map (C).u := by
    apply (E).injective
    apply Subtype.ext
    apply Prod.ext (Subsingleton.elim _ _)
    have he' := congrArg (fun a => a.val.1 (0 : Fin 1)) he
    change (z.val.1 (Fin.last 1))⁻¹ = (z'.val.1 (Fin.last 1))⁻¹ at he'
    rw [hz₁, hz₁', powerRoot_frame, powerRoot_frame] at he'
    exact mul_left_cancel₀ (inv_ne_zero (tPow_ne_zero _)) (inv_injective he')
  obtain ⟨q, hq, hu⟩ := powerRootChart_covers hS i hi r (p.map (C).u)
  have hp_eq := (hu p rfl).trans (hu p' hpp.symm).symm
  have hρ : ρ = ρ' := (powerRootGraph_iff hS c r b j _ ρ).mp hp |>.unique
    ((powerRootGraph_iff hS c r b j _ ρ').mp hp')
  exact Subtype.ext (Prod.ext (hz₁.trans (hp_eq ▸ hz₁'.symm)) (hz₂.trans (hρ.trans hz₂'.symm)))

/-- Inversion of the framed Kummer coordinate gives the exact-root family. -/
private def powerRootSet : SVF S c where
  piece j :=
    let F := powerRootMap hS i hi c r j
    let hF := F.toImage_bijective (powerRootMap_injective hS i hi c r b j)
    ⟨⟨1, 0, F.image, fun _ => Set.toFinite _⟩, (Z j).h.comp (F.toImage.inverse hF)⟩

private theorem powerRootSet_mem (j : c.pres.index) (z : PowerTuple 1) :
    z ∈ ((powerRootSet hS i hi c r b).piece j).A.domain.carrier ↔
      z.1 0 ^ (r : ℕ) = twistUniformizer ∧ ∃ ρ, IsLabel c j b ρ := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨⟨p, ρ⟩, hp, hx⟩ := x.property
    have hx₁ : x.val.1 = frame (C).f p := congrArg Prod.fst hx
    constructor
    · change (x.val.1 (Fin.last 1))⁻¹ ^ (r : ℕ) = twistUniformizer
      rw [hx₁]
      exact powerRoot_frame_inverse_pow hS i hi r p
    · exact ⟨ρ, (powerRootGraph_iff hS c r b j _ ρ).mp hp⟩
  · rintro ⟨hz, ρ, hρ⟩
    let w := (z.1 0)⁻¹
    have hw : (tRoot r * w) ^ (r : ℕ) = 1 := by
      change (tRoot r * (z.1 0)⁻¹) ^ (r : ℕ) = 1
      rw [mul_pow, inv_pow, tRoot_pow, hz, mul_inv_cancel₀ twistUniformizer_ne_zero]
    let u := b.baseChange ambientIntegralInclusion
    let d : {p : S.Points VFU × VFU // p.2 ^ (r : ℕ) = kummerFunctionValue 1 p.1} :=
      ⟨(u, tRoot r * w), hw.trans (powerRoot_eval_one u).symm⟩
    let y := (E).symm d
    obtain ⟨p, hp, _⟩ := powerRootChart_covers hS i hi r y
    have hy : (y, ρ) ∈ (T j).graph := (powerRootGraph_iff hS c r b j y ρ).mpr hρ
    have hpull : (p, ρ) ∈ pull (C).u (T j).graph := by
      change (p.map (C).u, ρ) ∈ (T j).graph
      rw [hp]
      exact hy
    let x : (Z j).A.domain := ⟨(frame (C).f p, ρ), ⟨(p, ρ), hpull, rfl⟩⟩
    refine ⟨x, Prod.ext (funext fun k => ?_) (Subsingleton.elim _ _)⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    change (frame (C).f p (Fin.last 1))⁻¹ = z.1 0
    rw [powerRoot_frame, hp]
    change ((tRoot r)⁻¹ * ((E) ((E).symm d)).val.2)⁻¹ = z.1 0
    rw [Equiv.apply_symm_apply]
    change ((tRoot r)⁻¹ * (tRoot r * w))⁻¹ = z.1 0
    have ht : tRoot r ≠ 0 := tPow_ne_zero _
    rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
    exact inv_inv _

private theorem powerRootSet_cls :
    KVF.cls (powerRootSet hS i hi c r b) = relTwist hS c (K0.cls (Y)) := by
  funext j
  rw [relTwist_cls]
  have hC : (T j).Covers (fun _ : Unit => C) := by
    intro y ρ hy
    obtain ⟨p, hp, hu⟩ := powerRootChart_covers hS i hi r y
    exact ⟨⟨(), p⟩, hp, fun ⟨(), q⟩ hq => by rw [hu q hq]⟩
  rw [(T j).cls_eq_sum _ hC, Fintype.sum_unique]
  symm
  let F := powerRootMap hS i hi c r j
  let hF := F.toImage_bijective (powerRootMap_injective hS i hi c r b j)
  refine KLabelledVF.cls_iso ⟨⟨F.toImage, hF⟩, fun x => ?_⟩
  change (Z j).h (F.toImage.inverse hF (F.toImage x)) = (Z j).h x
  rw [GammaGroundMap.inverse_apply]

end RootTwist
private abbrev powerRadius (m : ℕ+) : GammaU :=
  qpow (uniformizerValue ambient) ((-1 : ℚ) / (m : ℕ))

private abbrev powerPuncturedBall (m : ℕ+) : VFStarObject S_base :=
  puncturedOpenBall (powerRadius m) (smoothTube_qpow_definable _)

private theorem power_value_pow_iff (n : ℕ+) {x : VFU} (hx : x ≠ 0) :
    1 < Values.vfValueHom x ↔ 1 < Values.vfValueHom (x ^ (n : ℕ)) := by
  let v : VFU →*₀ Values.GammaTop (M := 𝕌) := Values.vfValueHom
  let γ : GammaU := ⟨v x, fun h => ((map_ne_zero v).mpr hx) (h.trans Values.infinity_eq_zero)⟩
  have h := (pow_left_strictMono (M := GammaU) n.ne_zero).lt_iff_lt (a := 1) (b := γ)
  rw [one_pow] at h
  rw [map_pow]
  change (1 : GammaU) < γ ↔ _
  rw [← h]
  change (1 : Values.GammaTop (M := 𝕌)) < (γ ^ (n : ℕ)).val ↔ _
  rw [gamma_val_npow]

/-- In the cyclic equation the first coordinate is integral with zero residue
exactly when the normalized Kummer coordinate lies in the indicated open ball. -/
private theorem powerCyclic_value_iff (r h : ℕ+) {x w : VFU} (hw : w ≠ 0)
    (heq : x ^ (r : ℕ) = twistUniformizer * w ^ ((r * h : ℕ+) : ℕ)) :
    1 < Values.vfValueHom x ↔ (powerRadius (r * h)).val < Values.vfValueHom w := by
  let m := r * h
  let s := tRoot m
  let v : VFU →*₀ Values.GammaTop (M := 𝕌) := Values.vfValueHom
  have hs : s ≠ 0 := tPow_ne_zero _
  have hx : x ≠ 0 := by
    intro hx
    rw [hx, zero_pow r.ne_zero] at heq
    exact mul_ne_zero twistUniformizer_ne_zero (pow_ne_zero _ hw) heq.symm
  have hp : x ^ (r : ℕ) = (s * w) ^ (m : ℕ) := by
    rw [heq, mul_pow, tRoot_pow]
  have hv : (powerRadius m).val = (v s)⁻¹ := by
    rw [show (powerRadius m).val = v (s ^ (-1 : ℤ)) from
      smoothTube_twist_value m (-1) (tRoot_pow m), zpow_neg_one, map_inv₀]
  rw [power_value_pow_iff r hx, hp, ← power_value_pow_iff m (mul_ne_zero hs hw)]
  change 1 < v (s * w) ↔ (powerRadius m).val < v w
  rw [map_mul, hv, lt_iff_not_ge, lt_iff_not_ge]
  have hc := DiamondIntegral.Section5.GammaQE.gammaTop_mul_le_mul_iff
    (v w) ((v s)⁻¹) (v s) ((map_ne_zero v).mpr hs)
  rw [mul_comm (v w), inv_mul_cancel₀ ((map_ne_zero v).mpr hs)] at hc
  exact not_congr hc

private theorem power_mul_equation (r h : ℕ+) {y w : VFU}
    (hy : y ^ (r : ℕ) = twistUniformizer) :
    (y * w ^ (h : ℕ)) ^ (r : ℕ) = twistUniformizer * w ^ ((r * h : ℕ+) : ℕ) := by
  rw [mul_pow, hy, ← pow_mul, Nat.mul_comm (h : ℕ)]
  rfl

/-- Multiplication by the `h`-th power of the punctured-ball coordinate
recovers the affine coordinate of the cyclic tube. -/
private def powerCyclicBijection (r h : ℕ+) (D : PowerTupleDomain 1) (B : PowerTupleDomain 2)
    (hD : ∀ y, y ∈ D.carrier ↔ y.1 0 ^ (r : ℕ) = twistUniformizer)
    (hB : ∀ z, z ∈ B.carrier ↔
      1 < Values.vfValueHom (z.1 0) ∧ z.1 1 ≠ 0 ∧
        z.1 0 ^ (r : ℕ) = twistUniformizer * z.1 1 ^ ((r * h : ℕ+) : ℕ)) :
    GammaGroundBijection ((powerPuncturedBall (r * h)).domain.prod D) B := by
  let W : PowerTupleDomain 1 := (powerPuncturedBall (r * h)).domain
  let P : Fin 2 → MvPolynomial (Fin 2) ℂ :=
    ![MvPolynomial.X 1 * MvPolynomial.X 0 ^ (h : ℕ), MvPolynomial.X 0]
  let pack := gammaGroundMixedPack W D
  let polynomial := nativeVFPolynomialMap (GammaGroundDefSet.univ ambient.hc S_base (rawMixedSpace (M := 𝕌) 2 0)) (fun i =>
    MvPolynomial.map (ambientComplexFieldHom ambient.e) (P i))
    (fun i k => DiamondIntegral.Section8.Milnor.fN_coeff_mem ambient (P i) k)
  let mulMap := polynomial.comp pack
  have hmap (p : W.prod D) :
      (mulMap p).val.1 = ![p.val.2.1 0 * p.val.1.1 0 ^ (h : ℕ), p.val.1.1 0] := by
    funext i
    rw [GammaGroundMap.comp_apply, nativeVFPolynomialMap_value]
    change (MvPolynomial.eval (Fin.append p.val.1.1 p.val.2.1))
      (MvPolynomial.map (ambientComplexFieldHom ambient.e) (P i)) = _
    have h₀ : (Fin.append p.val.1.1 p.val.2.1) (0 : Fin 2) = p.val.1.1 0 :=
      Fin.append_left p.val.1.1 p.val.2.1 0
    have h₁ : (Fin.append p.val.1.1 p.val.2.1) (1 : Fin 2) = p.val.2.1 0 :=
      Fin.append_right p.val.1.1 p.val.2.1 0
    fin_cases i <;> simp [P, h₀, h₁]
  have hW (w : PowerTuple 1) :
      w ∈ W.carrier ↔ w.1 0 ≠ 0 ∧
        (powerRadius (r * h)).val < Values.vfValueHom (w.1 0) :=
    mem_puncturedOpenBall _ _ _
  have hmem (p : W.prod D) : (mulMap p).val ∈ B.carrier := by
    have hw := (hW _).mp p.property.1
    have hy := (hD _).mp p.property.2
    have heq := power_mul_equation r h (w := p.val.1.1 0) hy
    rw [hB, hmap]
    exact ⟨(powerCyclic_value_iff r h hw.1 heq).mpr hw.2, hw.1, heq⟩
  let F : GammaGroundMap (W.prod D) B := mulMap.corestrict hmem
  have hF (p : W.prod D) :
      (F p).val.1 = ![p.val.2.1 0 * p.val.1.1 0 ^ (h : ℕ), p.val.1.1 0] := hmap p
  suffices hbij : Function.Bijective F from ⟨F, hbij⟩
  constructor
  · intro p q hpq
    have hcoords := congrArg (fun z : B => z.val.1) hpq
    rw [hF, hF] at hcoords
    have hw : p.val.1.1 0 = q.val.1.1 0 := congrFun hcoords 1
    have hy : p.val.2.1 0 = q.val.2.1 0 := by
      have he := congrFun hcoords 0
      change p.val.2.1 0 * p.val.1.1 0 ^ (h : ℕ) =
        q.val.2.1 0 * q.val.1.1 0 ^ (h : ℕ) at he
      rw [← hw] at he
      exact mul_right_cancel₀ (pow_ne_zero _ ((hW _).mp p.property.1).1) he
    exact Subtype.ext (Prod.ext
      (Prod.ext (funext fun i => (Subsingleton.elim i 0) ▸ hw) (Subsingleton.elim _ _))
      (Prod.ext (funext fun i => (Subsingleton.elim i 0) ▸ hy) (Subsingleton.elim _ _)))
  · intro z
    obtain ⟨hx, hw, heq⟩ := (hB z.val).mp z.property
    let w := z.val.1 1
    let y := z.val.1 0 / w ^ (h : ℕ)
    have hx' : y * w ^ (h : ℕ) = z.val.1 0 := div_mul_cancel₀ _ (pow_ne_zero _ hw)
    have hy : y ^ (r : ℕ) = twistUniformizer := by
      rw [div_pow, ← pow_mul, Nat.mul_comm (h : ℕ) (r : ℕ)]
      change z.val.1 0 ^ (r : ℕ) / w ^ ((r * h : ℕ+) : ℕ) = twistUniformizer
      rw [heq, mul_div_cancel_right₀ _ (pow_ne_zero _ hw)]
    let wTuple : PowerTuple 1 := (fun _ => w, Fin.elim0)
    let yTuple : PowerTuple 1 := (fun _ => y, Fin.elim0)
    let p : W.prod D := ⟨(wTuple, yTuple),
      (hW _).mpr ⟨hw, (powerCyclic_value_iff r h hw heq).mp hx⟩, (hD _).mpr hy⟩
    refine ⟨p, Subtype.ext (Prod.ext ?_ (Subsingleton.elim _ _))⟩
    rw [hF]
    funext i
    fin_cases i
    · exact hx'
    · rfl

private theorem powerClass_scale {S : Object} {c : ResidueChart S}
    (A : VFStarObject S_base) (B T : SVF S c)
    (e : ∀ j, GammaGroundBijection (B.piece j).A.domain (A.domain.prod (T.piece j).A.domain))
    (hdim : ∀ j, c.dim j = 0) :
    KVF.cls B = KVF.smul c (vfClass A) (KVF.cls T) := by
  rw [KVF.smul_cls]
  apply KVF.cls_iso
  refine ⟨fun j => ⟨(vfPack A.domain (T.piece j).A.domain).comp (e j), ?_⟩⟩
  intro x
  apply Subtype.ext
  funext k
  exact (Fin.cast (hdim j) k).elim0

/-- For `f = x^r` on the affine line and `m = r h`, the nearby class and the normalized
boundary of the cyclic cover are the class of the cover of `1` by the `r`-th power map
over the reduced zero fibre. The deck action on this cover is multiplication by
`ζ⁻¹`, which is conjugate to multiplication by `ζ` via inversion. The refined boundary
is the same class multiplied by `P`. This is the check after Proposition 7.5. -/
theorem power_check (r h : ℕ+) :
    let f : Γ((labelSpace 1).scheme, ⊤) :=
      originCheckFunction (MvPolynomial.X 0 ^ (r : ℕ))
    let hS := nearbyZero_trivial affineLine_trivial f
    let μ : RS (nearbyZero affineLine_trivial f) :=
      RS.cls ⟨kummerCover hS 1 isUnit_one r, kummerMap hS 1 isUnit_one r⟩
    nearbyClass affineLine_trivial f = μ ∧
      (nearbyPair affineLine_trivial f).boundary (beta affineLine_trivial f (r * h)) = μ ∧
      (nearbyPair affineLine_trivial f).boundaryF
          (RefinedModule.of Lunit (beta affineLine_trivial f (r * h))) =
        CoeffAlg.P Lunit • RefinedModule.of Lunit μ := by
  dsimp only
  let f := powerFunction r
  let hS := nearbyZero_trivial affineLine_trivial f
  let Y := powerRootCover hS r
  let μ := RS.cls Y
  let baseIso : IsIso (powerZero r).toC := powerZero_toC_isIso r
  let integralPoints : Unique ((powerZero r).Points 𝒪U) := powerZeroPoints r 𝒪U
  let fieldPoints : Unique ((powerZero r).Points VFU) := powerZeroPoints r VFU
  let b : (powerZero r).Points 𝒪U := integralPoints.default
  let inclClosed : IsClosedImmersion (powerZeroInclusion r).hom :=
    nearbyZeroInclusion_isClosedImmersion affineLine_trivial f
  let c := powerPointChart hS (nearbyZeroCoordinates affineLine_trivial f powerCoords) 0
    (fun _ => trivial)
  have hc : c.cover = nearbyZeroCoordinates affineLine_trivial f powerCoords := rfl
  have hcentre (j : c.pres.index) :
      (labelSpacePoint (0 : Fin 1 → ℂ)).closedImage ∈ nearbyTubeCentres affineLine_trivial f c j := by
    obtain ⟨s, hs⟩ := (powerZero_range r).ge (Set.mem_singleton _)
    exact ⟨s, hs⟩
  let T := powerRootSet hS (powerZeroInclusion r) inclClosed c r b
  have hT : KVF.cls T = relTwist hS c (K0.cls Y) :=
    powerRootSet_cls hS (powerZeroInclusion r) inclClosed c r b
  have hroot (j : c.pres.index) (z : PowerTuple 1) :
      z ∈ (T.piece j).A.domain.carrier ↔ z.1 0 ^ (r : ℕ) = twistUniformizer := by
    obtain ⟨k, hk, _⟩ := MotivicDuality.Section3.existsUnique_piece c b
    have hj : k = j := Subsingleton.elim (α := PUnit) k j
    rw [powerRootSet_mem hS (powerZeroInclusion r) inclClosed c r b, and_iff_left (hj ▸ hk)]
  let mapEtale : Etale Y.map.hom := kummerMap_etale hS 1 isUnit_one r
  let mapFinite : IsFinite Y.map.hom := kummerMap_isFinite hS 1 isUnit_one r
  let mapProper : IsProper Y.map.hom := inferInstance
  let sourceSmooth : SmoothOfRelativeDimension 0 Y.source.toC := by
    rw [← Y.map.overC]
    infer_instance
  let lineSmooth : SmoothOfRelativeDimension 1 (labelSpace 1).toC := affineSpace_smooth 1

  have hnear :
      KVF.cls (nearbyTube affineLine_trivial f powerCoords c hc) =
        KVF.smul c (vfClass powerUnitBall) (KVF.cls T) :=
    powerClass_scale powerUnitBall _ T
      (fun j => powerNearbyBijection r _ _ (hroot j) (powerNearby_mem r c hc j (hcentre j)))
      (fun _ => rfl)
  have hμ : nearbyClass affineLine_trivial f = μ := by
    rw [nearbyClass_eq affineLine_trivial f powerCoords c hc, hnear, volB_smul,
      smoothTubeOpenBall_vol_b, one_smul, hT, volB_relTwist_proper Y.map c hS 0]
    rfl
  have hcyc :
      KVF.cls (cyclicTubeSet affineLine_trivial f powerCoords c hc (r * h)) =
        KVF.smul c (vfClass (powerPuncturedBall (r * h))) (KVF.cls T) :=
    powerClass_scale (powerPuncturedBall (r * h)) _ T
      (fun j => (powerCyclicBijection r h _ _ (hroot j)
        (powerCyclic_mem r c hc j (hcentre j) (r * h))).symm)
      (fun _ => rfl)
  have hlog : volLog c (KVF.cls T) = RefinedModule.of Lunit μ := by
    rw [hT, ← FS_ofK0]
    change FS hS (RefinedModule.of Lunit μ) = _
    simpa only [pow_zero, one_smul, μ] using FS_smoothProper hS Y.map 0
  let c₀ := someChart affineLine_trivial
  have hv : volLog (c₀.restrict (nearbyPair affineLine_trivial f).i
      (nearbyPair affineLine_trivial f).trivial_S) (cyclicTube affineLine_trivial f c₀ (r * h)) =
        CoeffAlg.a Lunit ^ 1 • CoeffAlg.P Lunit • RefinedModule.of Lunit (nearbyClass affineLine_trivial f) := by
    rw [volLog_cyclicTube affineLine_trivial f powerCoords c hc, hcyc, volLog_smul,
      volLogAbs_puncturedOpenBall, hlog, mul_smul, pow_one, hμ]
  obtain ⟨hrefined, hnormalized, _⟩ :=
    boundaries_of_cyclicTube affineLine_trivial f (d := 1) c₀ (r * h) hv
  exact ⟨hμ, hnormalized.trans hμ, hrefined.trans (congrArg (fun x =>
    CoeffAlg.P Lunit • RefinedModule.of Lunit x) hμ)⟩

end MotivicDuality.Section7
