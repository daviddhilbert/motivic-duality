import MotivicDualitySection2.NearbyFormOne
import MotivicDualitySection2.NearbyTubeIndependence
import MotivicDualitySection2.NearbyArcs
import MotivicDualitySection2.NearbyArcsIndependence

/-! # Coordinate strata of the nearby tube -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open FirstOrder FirstOrder.Language Opposite
open scoped AlgebraicGeometry BigOperators
open DiamondIntegral.Section2 (rv vfValue)
open DiamondIntegral.Section3 DiamondIntegral.Section5 EquivariantVariety
open DiamondIntegral.Section6
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Milnor (piV)
open DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section8.Hm Labelled
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4

open private nearbyTubeCentres_constructible nearbyTubeCentres_subset nearbyStratumPoint
  nearbyPolynomial_rv_eq_of_reduce
  from MotivicDualitySection2.NearbyTube

section NearbyStrataAmbient

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6 DiamondIntegral.Section7
open DiamondIntegral.Section8.Truncation DiamondIntegral.Section8.Closed
open Labelled

open private totalGraph_finite toTotalGraph nativeObject nativeObject_domain nativeObject_volume
  labelNativeObject labelledLift_nativeObject labelNativeObject_doublyBounded singlePresentation
  from MotivicDualitySection2.LabelledBounded

local instance nearbyStrataBridgeStructure : LRV.Structure Carrier := canonicalInterpret
local instance nearbyStrataBridgeModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

private abbrev nearbyStrataReal := (ambient.G.real : Set 𝕌)

variable {e : ℕ} {Λ : ResidueLabels e}

/-- The final block of the total graph consists of the residue-label coordinates. -/
def nearbyStrataLabelBlock (X : LabelledVFObject Λ.toGammaGroundDefSet) :
    Fin e → Fin (X.A.rvArity + e) :=
  rvTailIndex (Nat.le_add_left e X.A.rvArity)

private theorem nearbyStrataToGraph_label (X : LabelledVFObject Λ.toGammaGroundDefSet)
    (p : X.A.domain) (i : Fin e) :
    ((toTotalGraph X).map p).val.2 (nearbyStrataLabelBlock X i) = (X.h p).val i :=
  append_rvTailIndex p.val.2 (X.h p).val (Nat.le_add_left e X.A.rvArity) i

/-- The labelled total graph as a diamond object with the constant form one. -/
def nearbyStrataDiamond (X : LabelledVFObject Λ.toGammaGroundDefSet)
    (proper : ProperInvariant nearbyStrataReal X.totalGraph.carrier) :
    DiamondCategory.VFObject nearbyStrataReal X.A.vfArity :=
  trivialGaugeObject ambient.hc X.totalGraph proper (totalGraph_finite X)

/-- The diamond object of the labelled total graph has form one. -/
private theorem nearbyStrataDiamond_form (X : LabelledVFObject Λ.toGammaGroundDefSet)
    (proper : ProperInvariant nearbyStrataReal X.totalGraph.carrier)
    (p : (nearbyStrataDiamond X proper).carrier) :
    gammaMapValue (nearbyStrataDiamond X proper).form p = 1 :=
  gammaOneMap_value ambient.hc X.totalGraph p

/-- Forgetting the form and retaining the total graph gives the ordinary class of the labelled domain. -/
theorem nearbyStrataDiamond_forget (X : LabelledVFObject Λ.toGammaGroundDefSet)
    (proper : ProperInvariant nearbyStrataReal X.totalGraph.carrier) :
    vfClass (Remark728.forgetVF ambient.hc ambient.G (nearbyStrataDiamond X proper)) = vfClass X.A := by
  unfold vfClass
  congr 1
  symm
  apply gammaGroundVFSemiringClass_iso
  exact (CategoryTheory.Groupoid.isoEquivHom _ _).symm (toTotalGraph X)

/-- The ordinary integral of the labelled domain is the image of the diamond bounded integral
under the comparison to the ground with value-group names. -/
theorem nearbyStrataDiamond_ordinaryIntegral (X : LabelledVFObject Λ.toGammaGroundDefSet)
    (proper : ProperInvariant nearbyStrataReal X.totalGraph.carrier) :
    nativeVFChartIntegral (completed18GroundLiftInput ambient.G ambient.hc) (vfClass X.A) =
      Corollary727.bottomLeft ambient.G (eq_2_7
        (DiamondRing.ringClass ValueGroup ambient.hc
          (Corollary727Rings.one ValueGroup ambient.G ambient.hc compatible
            (DiamondIntegral.Section8.Hm.base_nontrivial ambient))
          (nearbyStrataDiamond X proper))) := by
  let a := DiamondRing.ringClass ValueGroup ambient.hc
    (Corollary727Rings.one ValueGroup ambient.G ambient.hc compatible
      (DiamondIntegral.Section8.Hm.base_nontrivial ambient)) (nearbyStrataDiamond X proper)
  have h := DFunLike.congr_fun proposition_2_1_integrals.1 a
  dsimp only [a] at h
  rw [RingHom.comp_apply, RingHom.comp_apply, Corollary727Rings.topLeft_ringClass] at h
  change nativeVFChartIntegral (completed18GroundLiftInput ambient.G ambient.hc)
    (vfClass (Remark728.forgetVF ambient.hc ambient.G (nearbyStrataDiamond X proper))) = _ at h
  rwa [nearbyStrataDiamond_forget] at h

private theorem nearbyStrata_eRV_value_zero (r : RV) (hr : Values.vrv (eRV ambient r) = 1) :
    value r = 0 := by
  have hOne : eVF ambient (1 : Ser) = (1 : VFU) := by
    have he : eVF ambient (puiseuxConstant 1) = ambientComplexFieldHom ambient.e 1 := rfl
    simpa only [map_one] using he
  have hvOne : Values.vrv (eRV ambient (rvOfField (1 : Ser))) = 1 := by
    rw [← encodedRv_eVF, hOne]
    exact Values.vf_value_one
  obtain ⟨h₁, h₂⟩ := (Values.vrv_eq_iff _ _).mp (hr.trans hvOne.symm)
  have hle := (iLe_rvTag r (rvOfField (1 : Ser))).mp ((e_iLe ambient _ _).mp h₁)
  have hge := (iLe_rvTag (rvOfField (1 : Ser)) r).mp ((e_iLe ambient _ _).mp h₂)
  calc
    value r = value (rvOfField (1 : Ser)) := le_antisymm hle hge
    _ = ordS (1 : Ser) := rvOfField_value _
    _ = 0 := HahnSeries.orderTop_one

/-- The residue block of each concrete point of the graph has additive value zero. -/
private theorem nearbyStrataDiamond_hval (X : LabelledVFObject Λ.toGammaGroundDefSet)
    (proper : ProperInvariant nearbyStrataReal X.totalGraph.carrier)
    (p : (Fin X.A.vfArity → Ser) × (Fin (X.A.rvArity + e) → RV))
    (hp : ePoint ambient p ∈ (nearbyStrataDiamond X proper).carrier.carrier) :
    ∀ i : Fin e, value (p.2 (nearbyStrataLabelBlock X i)) = 0 := by
  obtain ⟨x, hx⟩ := (toTotalGraph X).bijective.surjective ⟨ePoint ambient p, hp⟩
  intro i
  apply nearbyStrata_eRV_value_zero
  change Values.vrv ((⟨ePoint ambient p, hp⟩ : X.totalGraph).val.2
    (nearbyStrataLabelBlock X i)) = 1
  rw [← show (toTotalGraph X).map x = (⟨ePoint ambient p, hp⟩ : X.totalGraph) from hx,
    nearbyStrataToGraph_label]
  exact Λ.value_one (X.h x).val (X.h x).property i

section MeasuredLift

variable (X : LabelledVFObject Λ.toGammaGroundDefSet)
variable (proper : ProperInvariant nearbyStrataReal X.totalGraph.carrier)
variable {ω : Map (nearbyStrataDiamond X proper).carrier
  (DefSet.univ (rawGammaPresentation (M := 𝕌)) nearbyStrataReal)}
variable (L : MeasuredRVLiftData (G := ValueGroup) (nearbyStrataDiamond X proper).carrier ω)

/-- The residue-label positions retained by the measured contraction of the total graph. -/
def nearbyStrataLiftLabelBlock : Fin e → Fin L.object.arity :=
  rvTailIndex (chain_rv_le ambient ValueGroup L.special) ∘ nearbyStrataLabelBlock X

private theorem nearbyStrataLift_retainsLabel (p : X.A.domain) :
    (L.map ((toTotalGraph X).map p)).val.2 ∘ nearbyStrataLiftLabelBlock X proper L = (X.h p).val := by
  funext i
  exact (chain_retains ambient ValueGroup L.special (chain_rv_le ambient ValueGroup L.special)
    ((toTotalGraph X).map p) (nearbyStrataLabelBlock X i)).trans (nearbyStrataToGraph_label X p i)

private theorem nearbyStrataLift_labelMem
    (u : (nativeObject (DiamondSurjectivity.liftDataObject L)).domain) :
    u.val ∘ nearbyStrataLiftLabelBlock X proper L ∈ Λ.carrier := by
  let v : L.object.domain := ⟨u.val, (nativeObject_domain _).le u.property⟩
  obtain ⟨z, hz⟩ := SpecialTransformations.Section4.tupleRV_surjective (L.object.value v)
  let q : SpecialTransformations.Section4.rvLift L.object := ⟨(z, u.val), v, rfl, hz.symm⟩
  obtain ⟨a, ha⟩ := (L.special.bijective ambient.G.model00).surjective q
  obtain ⟨p, hp⟩ := (toTotalGraph X).bijective.surjective a
  have h := nearbyStrataLift_retainsLabel X proper L p
  rw [hp, ha] at h
  change u.val ∘ nearbyStrataLiftLabelBlock X proper L = (X.h p).val at h
  exact h ▸ (X.h p).property

/-- The base-extended chart of the measured contraction with its original residue-label block. -/
def nearbyStrataContracted : LabelledRVObject Λ.toGammaGroundDefSet X.A.vfArity :=
  labelNativeObject (DiamondSurjectivity.liftDataObject L) (nearbyStrataLiftLabelBlock X proper L)
    (nearbyStrataLift_labelMem X proper L)

/-- The labelled chart has the same domain as the measured contraction. -/
theorem nearbyStrataContracted_domain :
    (nearbyStrataContracted X proper L).domain.carrier = L.object.domain.carrier :=
  nativeObject_domain (DiamondSurjectivity.liftDataObject L)

/-- The labelled chart has the structural map of the measured contraction and uses its
retained residue coordinates as labels. -/
theorem nearbyStrataContracted_coordinates (u : (nearbyStrataContracted X proper L).domain) :
    ((nearbyStrataContracted X proper L).p u).val =
      L.object.value ⟨u.val, (nearbyStrataContracted_domain X proper L).le u.property⟩ ∧
    ((nearbyStrataContracted X proper L).label u).val = u.val ∘ nearbyStrataLiftLabelBlock X proper L :=
  ⟨nativeObject_volume (DiamondSurjectivity.liftDataObject L) u _, rfl⟩

/-- The measured contraction is totally finite and doubly bounded over the labelled ground. -/
theorem nearbyStrataContracted_bounded :
    IsTotallyFinite (nearbyStrataContracted X proper L) ∧
      (nearbyStrataContracted X proper L).doublyBounded :=
  ⟨(nativeObject _).finite, labelNativeObject_doublyBounded
    (DiamondSurjectivity.liftDataObject_doublyBounded L) _ _⟩

/-- The labelled integral is represented by the same measured contraction as the
form-one coefficient formula. -/
theorem nearbyStrataContracted_integral :
    integral X = labelledClass (nearbyStrataContracted X proper L) := by
  let Y := nearbyStrataContracted X proper L
  let liftEq : GammaGroundBijection
      (GammaGroundDefSet.ofReal (SpecialTransformations.Section4.rvLift L.object)) (labelledLift Y) :=
    GammaGroundBijection.ofCarrierEq
      (labelledLift_nativeObject (DiamondSurjectivity.liftDataObject L)
        (nearbyStrataLiftLabelBlock X proper L) (nearbyStrataLift_labelMem X proper L)).symm
  let f : Map X.totalGraph (SpecialTransformations.Section4.rvLift L.object) := L.map
  let g := GammaGroundMap.ofReal (hc := ambient.hc) (ground := S_base) f
  have hg : Function.Bijective g := L.special.bijective ambient.G.model00
  let contraction := GammaGroundBijection.mk g hg
  let b := liftEq.comp (contraction.comp (toTotalGraph X))
  have hb (p : X.A.domain) : Y.label (labelledLiftProjection Y (b.map p)) = X.h p :=
    Subtype.ext (nearbyStrataLift_retainsLabel X proper L p)
  let P := singlePresentation X Y (nearbyStrataContracted_bounded X proper L).1 b hb
  rw [integral_eq P]
  simp [P, Y, Presentation.cls, singlePresentation]

/-- Applying bounded labelled evaluation to this measured lift computes the bounded volume. -/
theorem nearbyStrataContracted_volB :
    labelledVolB X = RelRES.realize Λ (evalBMod Λ (labelledClass (nearbyStrataContracted X proper L))) := by
  rw [labelledVolB, nearbyStrataContracted_integral X proper L]

end MeasuredLift

end NearbyStrataAmbient

section StratumGraph

open private nearbyPurePiece nearbyStratumPoint nearbyStratumPoint_coords nearbyCentreArity nearbyCentreIndices
  nearbyStratumProjection nearbyStratumProjection_value nearbyCentre_eq_iff
  nearbyStratumProjection_injective nearbyStratumProjection_finite nearbyStratumProjection_unit
  nearbyTubeRadius nearbyTubeRadius_named
  from MotivicDualitySection2.NearbyTube

variable {X : Object} {d e : ℕ} {Λ : ResidueLabels e}
variable (a : AffineCoordinates X) (i : Fin a.m) (β : Fin d ↪ Fin (a.n i))
variable (Z : Finset (Fin (a.n i)))
variable (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (a.n i) 0))
variable (hD : D.carrier ⊆ (a.integralPoints i).carrier)

variable (hE : ∀ z : D, (nearbyStratumPoint a i D hD z).val.closedImage ∈ a.etaleLocus i β)
variable (hZ : ∀ z : D,
  (nearbyStratumPoint a i D hD z).val.closedImage ∈ smoothTubeZeroPattern a i Z)

variable (h : GammaGroundMap D Λ.toGammaGroundDefSet)
variable (hlift : ∀ (z : D) (v : Fin d → VFU),
    Congruent (fun _ => nearbyTubeRadius) (z.val.1 ∘ β) v →
    ∃ w : D, w.val.1 ∘ β = v ∧
      reduceLocalPoint (nearbyStratumPoint a i D hD w).val =
        reduceLocalPoint (nearbyStratumPoint a i D hD z).val ∧ h w = h z)

private def nearbyStratumProjectionBijection : GammaGroundBijection D
    (nearbyStratumProjection a i β Z D).image :=
  ⟨(nearbyStratumProjection a i β Z D).toImage,
    (nearbyStratumProjection a i β Z D).toImage_bijective
      (nearbyStratumProjection_injective a i β Z D hD hE hZ)⟩

/-- The projected stratum has the selected valued-field coordinates, residue centre, and original label. -/
private def nearbyStratumGraph : LabelledVFObject Λ.toGammaGroundDefSet :=
  ⟨⟨d, nearbyCentreArity a i Z, (nearbyStratumProjection a i β Z D).image,
      nearbyStratumProjection_finite a i β Z D hD hE hZ⟩,
    h.comp (nearbyStratumProjectionBijection a i β Z D hD hE hZ).symm.map⟩

private theorem nearbyStratumGraph_label (z : D) :
    (nearbyStratumGraph a i β Z D hD hE hZ h).h
      ⟨(nearbyStratumProjection a i β Z D z).val, Set.mem_range_self z⟩ = h z := by
  let b := nearbyStratumProjectionBijection a i β Z D hD hE hZ
  change (h.comp b.symm.map) (b.map z) = h z
  rw [GammaGroundMap.comp_apply, b.symm_apply_apply]

/-- The graph projection is a definable bijection preserving the original label. -/
private def nearbyStratumGraphIso : LabelledVFIso (nearbyPurePiece D h)
    (nearbyStratumGraph a i β Z D hD hE hZ h) :=
  ⟨nearbyStratumProjectionBijection a i β Z D hD hE hZ,
    nearbyStratumGraph_label a i β Z D hD hE hZ h⟩

/-- The centre coordinates are indexed by the chart coordinates with nonzero reduction. -/
private def nearbyStratumCentreIndices :
    Fin (nearbyStratumGraph a i β Z D hD hE hZ h).A.rvArity ≃ {k : Fin (a.n i) // k ∉ Z} :=
  nearbyCentreIndices a i Z

/-- The total graph is the image of the coordinate projection with the centre and label blocks appended. -/
private theorem nearbyStratumGraph_totalGraph_carrier :
    (nearbyStratumGraph a i β Z D hD hE hZ h).totalGraph.carrier =
      Set.range (fun z : D => (z.val.1 ∘ β,
        Fin.append (fun k => rv 𝕌 (z.val.1 (nearbyStratumCentreIndices a i β Z D hD hE hZ h k).val))
          (h z).val)) := by
  let Y := nearbyStratumGraph a i β Z D hD hE hZ h
  let b := nearbyStratumProjectionBijection a i β Z D hD hE hZ
  ext p
  change (∃ q : Y.A.domain, (q.val.1, Fin.append q.val.2 (Y.h q).val) = p) ↔ _
  have image_eq (z : D) :
      ((b.map z).val.1, Fin.append (b.map z).val.2 (Y.h (b.map z)).val) =
        (z.val.1 ∘ β,
          Fin.append (fun k => rv 𝕌 (z.val.1 (nearbyStratumCentreIndices a i β Z D hD hE hZ h k).val))
            (h z).val) := by
    rw [show Y.h (b.map z) = h z from nearbyStratumGraph_label a i β Z D hD hE hZ h z]
    rfl
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨z, rfl⟩ := b.bijective.surjective q
    exact ⟨z, (image_eq z).symm.trans hq⟩
  · rintro ⟨z, hz⟩
    exact ⟨b.map z, (image_eq z).trans hz⟩

include hlift in
/-- Fixing all residue coordinates, the graph is invariant under congruence at the uniformizer value. -/
private theorem nearbyStratumGraph_congruent
    (t : Fin ((nearbyStratumGraph a i β Z D hD hE hZ h).A.rvArity + e) → RV0U)
    (x y : Fin d → VFU)
    (hxy : Congruent (fun _ => piV ambient) x y) :
    (x, t) ∈ (nearbyStratumGraph a i β Z D hD hE hZ h).totalGraph.carrier ↔
    (y, t) ∈ (nearbyStratumGraph a i β Z D hD hE hZ h).totalGraph.carrier := by
  rw [nearbyStratumGraph_totalGraph_carrier]
  have step (u v : Fin d → VFU) (huv : Congruent (fun _ => piV ambient) u v)
      (hu : ∃ z : D, (z.val.1 ∘ β,
        Fin.append (fun k => rv 𝕌 (z.val.1 (nearbyStratumCentreIndices a i β Z D hD hE hZ h k).val))
          (h z).val) = (u, t)) : ∃ w : D, (w.val.1 ∘ β,
        Fin.append (fun k => rv 𝕌 (w.val.1 (nearbyStratumCentreIndices a i β Z D hD hE hZ h k).val))
          (h w).val) = (v, t) := by
    obtain ⟨z, hz⟩ := hu
    have hcoord : z.val.1 ∘ β = u := congrArg Prod.fst hz
    obtain ⟨w, hw, hred, hlabel⟩ := hlift z v (hcoord.symm ▸ huv)
    have hcentre := (nearbyCentre_eq_iff a i β Z D hD hZ w z).mpr hred
    rw [nearbyStratumProjection_value, nearbyStratumProjection_value] at hcentre
    refine ⟨w, Prod.ext hw ?_⟩
    change Fin.append (fun k => rv 𝕌 (w.val.1 (nearbyStratumCentreIndices a i β Z D hD hE hZ h k).val)) (h w).val = t
    rw [hlabel]
    exact (congrArg (fun c => Fin.append c (h z).val) hcentre).trans (congrArg Prod.snd hz)
  exact ⟨step x y hxy, step y x hxy.symm⟩

include hlift in
/-- The total graph is proper invariant at the value of the uniformizer. -/
private theorem nearbyStratumGraph_proper :
    ProperInvariant (ambient.G.real : Set 𝕌)
      (nearbyStratumGraph a i β Z D hD hE hZ h).totalGraph.carrier := by
  let Y := nearbyStratumGraph a i β Z D hD hE hZ h
  refine ⟨Y.totalGraph.definable, ⟨1, ?_⟩, ⟨1, ?_⟩, ?_⟩
  · rintro ⟨x, t⟩ hxt j
    rw [nearbyStratumGraph_totalGraph_carrier] at hxt
    obtain ⟨z, hz⟩ := hxt
    have he := congrFun (congrArg Prod.fst hz) j
    change z.val.1 (β j) = x j at he
    change (1 : Values.GammaTop (M := 𝕌)) ≤ vfValue (x j)
    rw [← he, ← nearbyStratumPoint_coords a i D hD z (β j)]
    exact (mem_𝒪U_iff _).mp (a.coords i (nearbyStratumPoint a i D hD z).val
      (nearbyStratumPoint a i D hD z).property (β j)).property
  · rintro ⟨x, t⟩ hxt j
    rw [nearbyStratumGraph_totalGraph_carrier] at hxt
    obtain ⟨z, hz⟩ := hxt
    rw [← congrArg Prod.snd hz]
    have hv : Values.vrv
        (Fin.append (fun k =>
          rv 𝕌 (z.val.1 (nearbyStratumCentreIndices a i β Z D hD hE hZ h k).val)) (h z).val j) = 1 := by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · rw [Fin.append_left]
        exact nearbyStratumProjection_unit a i β Z D hD hZ z l
      · rw [Fin.append_right]
        exact Λ.value_one _ (h z).property l
    rw [hv, inv_one]
    exact ⟨le_rfl, le_rfl⟩
  · intro t
    exact ⟨fun _ => nearbyTubeRadius, fun _ => nearbyTubeRadius_named.mono Set.subset_union_left,
      fun x y hxy => nearbyStratumGraph_congruent a i β Z D hD hE hZ h hlift t x y hxy⟩

end StratumGraph

section StratumLift

open private nearbyTubeRadius nearbyStratumPoint nearbyStratumPoint_coords nearbyLift_congruent
  nearbyFunctionLocus_mem_iff nearbyFunctionValue_rv_perturb nearbyPolynomial_rv_eq_of_reduce
  from MotivicDualitySection2.NearbyTube

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))
variable (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f))
variable (hc : c.cover = nearbyZeroCoordinates hX f a)
variable (j : c.pres.index)

private abbrev nearbyPieceChart := nearbyTubeChart hX f a c hc j

variable {d : ℕ}
variable (β : Fin d ↪ Fin (a.n (nearbyPieceChart hX f a c hc j)))
variable (C : Set X.scheme) (hC : IsConstructible C)

private abbrev nearbyPieceStratumDomain :=
  ((nearbyTube hX f a c hc).piece j).A.domain.inter
    (a.integralReductionPoints (nearbyPieceChart hX f a c hc j) C hC)

private abbrev nearbyPieceStratumIntegral :
    (nearbyPieceStratumDomain hX f a c hc j C hC).carrier ⊆
    (a.integralPoints (nearbyPieceChart hX f a c hc j)).carrier :=
  fun _ hz => hz.2.1

private abbrev nearbyPieceStratumLabel :=
  (((nearbyTube hX f a c hc).piece j).restrict (nearbyPieceStratumDomain hX f a c hc j C hC)
    (fun _ hz => hz.1)).h

private theorem nearbyPieceStratum_lift
    (hE : C ⊆ a.etaleLocus (nearbyPieceChart hX f a c hc j) β)
    (z : nearbyPieceStratumDomain hX f a c hc j C hC) (v : Fin d → VFU)
    (hv : Congruent (fun _ => nearbyTubeRadius) (z.val.1 ∘ β) v) :
    ∃ w : nearbyPieceStratumDomain hX f a c hc j C hC,
      w.val.1 ∘ β = v ∧
      reduceLocalPoint (nearbyStratumPoint a _ _ (nearbyPieceStratumIntegral hX f a c hc j C hC) w).val =
        reduceLocalPoint (nearbyStratumPoint a _ _ (nearbyPieceStratumIntegral hX f a c hc j C hC) z).val ∧
      nearbyPieceStratumLabel hX f a c hc j C hC w = nearbyPieceStratumLabel hX f a c hc j C hC z := by
  let i := nearbyPieceChart hX f a c hc j
  let A := (nearbyTube hX f a c hc).piece j
  let D := nearbyPieceStratumDomain hX f a c hc j C hC
  let hD := nearbyPieceStratumIntegral hX f a c hc j C hC
  let x := nearbyStratumPoint a i D hD z
  have hxTuple : (a.integralPointsEquiv i x).val = z.val :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hxS : x.val.closedImage ∈ C := z.property.2.2
  have hxC : x.val.closedImage ∈ nearbyTubeCentres hX f c j := by
    obtain ⟨x', hx', hcentre, _, hpoint⟩ := (nearbyTube_mem_iff hX f a c hc j z.val).mp z.property.1
    have he : x = ⟨x', hx'⟩ := (a.integralPointsEquiv i).injective
      (Subtype.ext (hxTuple.trans hpoint.symm))
    rw [he]
    exact hcentre
  have hfx : rv 𝕌 (nearbyFunctionValue f a i x.val x.property : VFU) = rv 𝕌 twistUniformizer :=
    (nearbyFunctionLocus_mem_iff f a i x).mp (hxTuple.symm ▸ z.property.1.2)
  obtain ⟨y, hy, hyv, hred, hclose⟩ := nearbyLift_congruent a i β x.property (hE hxS)
    v (fun l => by
      change nearbyTubeRadius.val < vfValue (((a.coords i x.val x.property (β l) : 𝒪U) : VFU) - v l)
      rw [nearbyStratumPoint_coords a i D hD z (β l)]
      exact hv l)
  have hclosed : y.closedImage = x.val.closedImage := by
    rw [← reduceLocalPoint_closedImage y, hred, reduceLocalPoint_closedImage]
  have hyS : y.closedImage ∈ C := hclosed.symm ▸ hxS
  have hyC : y.closedImage ∈ nearbyTubeCentres hX f c j := hclosed.symm ▸ hxC
  have hfy := nearbyFunctionValue_rv_perturb f a i β x.property hy (hE hyS) hred hclose hfx
  let q := (a.integralPointsEquiv i ⟨y, hy⟩).val
  have hq : q ∈ A.A.domain.carrier := (nearbyTube_mem_iff hX f a c hc j q).mpr
    ⟨y, hy, hyC, hfy, rfl⟩
  let w : D := ⟨q, hq,
    (a.integralPointsEquiv_mem_integralReductionPoints i C hC ⟨y, hy⟩).mpr hyS⟩
  have hw : nearbyStratumPoint a i D hD w = ⟨y, hy⟩ :=
    (a.integralPointsEquiv i).symm_apply_apply _
  refine ⟨w, ?_, ?_, ?_⟩
  · funext l
    change q.1 (β l) = v l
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

end StratumLift

section Stratification

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))
variable (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f))
variable (hc : c.cover = nearbyZeroCoordinates hX f a)
variable (d : ℕ) (j : c.pres.index)

private abbrev tubePiece := (nearbyTube hX f a c hc).piece j

private theorem nearbyTube_zeroInChart (y : (nearbyZero hX f).Points 𝒪U)
    (hy : c.cover.InChart (c.chart j) y) :
    a.InChart (nearbyTubeChart hX f a c hc j) (y.map (nearbyZeroInclusion hX f)) := by
  cases c
  cases hc
  exact (nearbyZeroCoordinates_inChart hX f a _ y).mp hy

private theorem nearbyTube_labelOf_apply (y : (nearbyZero hX f).Points 𝒪U)
    (hy : c.cover.InChart (c.chart j) y)
    (hw : (c.cover.integralPointsEquiv _ ⟨y, hy⟩).val ∈ (c.integralLocus j).carrier) :
    (c.labelOf j ⟨_, hw⟩).val =
      fun l => rv 𝕌 (MvPolynomial.aeval
        (fun k => ((a.coords _ (y.map (nearbyZeroInclusion hX f))
          (nearbyTube_zeroInChart hX f a c hc j y hy) k : 𝒪U) : VFU))
        (nearbyTubePolynomials hX f a c hc j l)) := by
  rw [ResidueChart.labelOf_apply, AffineCoordinates.integralPointsEquiv_coords]
  cases c
  cases hc
  rw [nearbyZeroCoordinates_coords]
  rfl

/-- The tube label agrees with the chart label of an integral point of the zero locus
whose reduction agrees with the reduction of the tube point. -/
theorem nearbyTube_label_eq_labelOf (x : X.Points 𝒪U)
    (hx : a.InChart (nearbyTubeChart hX f a c hc j) x)
    (hz : (a.integralPointsEquiv _ ⟨x, hx⟩).val ∈ (tubePiece hX f a c hc j).A.domain.carrier)
    (y : (nearbyZero hX f).Points 𝒪U) (hy : c.cover.InChart (c.chart j) y)
    (hw : (c.cover.integralPointsEquiv _ ⟨y, hy⟩).val ∈ (c.integralLocus j).carrier)
    (hr : reduceLocalPoint (y.map (nearbyZeroInclusion hX f)) = reduceLocalPoint x) :
    (tubePiece hX f a c hc j).h ⟨_, hz⟩ = c.labelOf j ⟨_, hw⟩ := by
  let i := nearbyTubeChart hX f a c hc j
  obtain ⟨x', hx', hx'C, _, he⟩ := (nearbyTube_mem_iff hX f a c hc j _).mp hz
  have hxEq : (⟨x', hx'⟩ : {x : X.Points 𝒪U // a.InChart i x}) =
      ⟨x, hx⟩ := (a.integralPointsEquiv i).injective (Subtype.ext he)
  have heq : x' = x := congrArg Subtype.val hxEq
  have hxC : x.closedImage ∈ nearbyTubeCentres hX f c j := heq ▸ hx'C
  apply Subtype.ext
  rw [nearbyTube_label_atPoint, nearbyTube_labelOf_apply]
  funext l
  exact (nearbyPolynomial_rv_eq_of_reduce a i (nearbyTubePolynomials hX f a c hc j l)
    (nearbyTube_zeroInChart hX f a c hc j y hy) hx hr
    (nearbyTube_label_isUnit hX f a c hc j x hx hxC l)).symm

open private independenceCentreLift independenceLabelPoint_reduce
  from MotivicDualitySection2.NearbyTubeIndependence

/-- The reductions of the label polynomials are the coordinates of the residue centre in the label space. -/
theorem nearbyTube_label_residue (x : X.Points 𝒪U)
    (hx : a.InChart (nearbyTubeChart hX f a c hc j) x)
    (hcentre : x.closedImage ∈ nearbyTubeCentres hX f c j) :
    ∃ y : (c.pres.piece j).Points (IsLocalRing.ResidueField 𝒪U),
      (y.map (c.pres.inclusion j)).map (nearbyZeroInclusion hX f) = reduceLocalPoint x ∧
      reduceLocalPoint (labelSpacePoint (fun l => MvPolynomial.aeval (a.coords _ x hx)
        (nearbyTubePolynomials hX f a c hc j l))) = y.map (c.emb j) := by
  obtain ⟨y, hy⟩ := independenceCentreLift hX f c j x hcentre
  exact ⟨y, hy, independenceLabelPoint_reduce hX f a c hc j x hx y hy⟩

/-- Indices for the coordinate projections and vanishing patterns on one residue piece. -/
abbrev NearbyTubeStratumIndex :=
  let i := nearbyTubeChart hX f a c hc j
  (Fin d ↪ Fin (a.n i)) × Finset (Fin (a.n i))

/-- A finite constructible partition of the centres subordinate to the coordinate étale loci. -/
structure NearbyTubeStratification where
  /-- The centre set for each projection and vanishing pattern. -/
  centres : NearbyTubeStratumIndex hX f a c hc d j → Set X.scheme
  /-- Each centre set is constructible. -/
  constructible : ∀ k, IsConstructible (centres k)
  /-- Each centre set lies in the specified residue piece, étale locus, and vanishing pattern. -/
  subset : ∀ k, centres k ⊆
    nearbyTubeCentres hX f c j ∩ a.etaleLocus (nearbyTubeChart hX f a c hc j) k.1 ∩
      smoothTubeZeroPattern a (nearbyTubeChart hX f a c hc j) k.2
  /-- Each centre in the residue piece belongs to exactly one centre set. -/
  partition : ∀ x, x ∈ nearbyTubeCentres hX f c j ↔ ∃! k, x ∈ centres k

/-- A smooth variety admits such a stratification on each residue piece. -/
def nearbyTubeStratification [SmoothOfRelativeDimension d X.toC] :
    NearbyTubeStratification hX f a c hc d j :=
  Classical.choice (by
    obtain ⟨S, hS, _, hSC, hpart⟩ := smoothTube_exists_strata (n := d) a
      (nearbyTubeChart hX f a c hc j) (nearbyTubeCentres hX f c j)
      (nearbyTubeCentres_constructible hX f c j) (hX.invariant _)
      (nearbyTubeCentres_subset hX f a c hc j) (fun _ => hX.invariant _) (fun _ => hX.invariant _)
    exact ⟨⟨S, hS, hSC, hpart⟩⟩)

namespace NearbyTubeStratification

variable {hX f a c hc d j} (T : NearbyTubeStratification hX f a c hc d j)

local notation "A" => tubePiece hX f a c hc j
local notation "i" => nearbyTubeChart hX f a c hc j
local notation "I" => NearbyTubeStratumIndex hX f a c hc d j

/-- The definable stratum consists of the tube points reducing to its centre set. -/
def domain (k : I) :=
  (A).A.domain.inter (a.integralReductionPoints i (T.centres k) (T.constructible k))

/-- The restriction of the tube to a stratum with the original chart label. -/
def source (k : I) : LabelledVFObject (c.labels j).toGammaGroundDefSet :=
  (A).restrict (T.domain k) (fun _ hz => hz.1)

private theorem domain_subset_integral (k : I) :
    (T.domain k).carrier ⊆ (a.integralPoints i).carrier := fun _ hz => hz.2.1

/-- The integral point represented by a member of the stratum. -/
abbrev point (k : I) (z : T.domain k) : {x : X.Points 𝒪U // a.InChart i x} :=
  nearbyStratumPoint a i (T.domain k) (T.domain_subset_integral k) z

/-- The integral representative has its centre in the specified centre set. -/
theorem point_mem_centres (k : I) (z : T.domain k) : (T.point k z).val.closedImage ∈ T.centres k :=
  z.property.2.2

/-- The integral representative has its centre in the coordinate étale locus. -/
theorem point_mem_etale (k : I) (z : T.domain k) :
    (T.point k z).val.closedImage ∈ a.etaleLocus i k.1 :=
  (T.subset k (T.point_mem_centres k z)).1.2

/-- The integral representative has the specified vanishing pattern at its centre. -/
theorem point_mem_zeroPattern (k : I) (z : T.domain k) :
    (T.point k z).val.closedImage ∈ smoothTubeZeroPattern a i k.2 :=
  (T.subset k (T.point_mem_centres k z)).2

/-- Distinct strata have disjoint domains in the original tube coordinates. -/
theorem domain_disjoint : Pairwise fun k l : I => Disjoint (T.domain k).carrier (T.domain l).carrier := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro z hz hw
  have hk := hz.2.2
  have hl := hw.2.2
  obtain ⟨b, _, hb⟩ := (T.partition _).mp (T.subset k hk).1.1
  exact hkl ((hb k hk).trans (hb l hl).symm)

/-- The strata cover the tube on its residue piece. -/
theorem domain_cover : (⋃ k : I, (T.domain k).carrier) = (A).A.domain.carrier := by
  ext z
  constructor
  · intro hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    exact hk.1
  · intro hz
    obtain ⟨x, hx, hC, _, rfl⟩ := (nearbyTube_mem_iff hX f a c hc j z).mp hz
    obtain ⟨k, hk, _⟩ := (T.partition _).mp hC
    exact Set.mem_iUnion.mpr ⟨k, hz,
      (a.integralPointsEquiv_mem_integralReductionPoints i (T.centres k) (T.constructible k) ⟨x, hx⟩).mpr hk⟩

/-- The projected stratum as a labelled object over the residue piece. -/
def graph (k : I) : LabelledVFObject (c.labels j).toGammaGroundDefSet :=
  nearbyStratumGraph a i k.1 k.2 (T.domain k) (T.domain_subset_integral k)
    (T.point_mem_etale k) (T.point_mem_zeroPattern k) (T.source k).h

/-- The projection together with the centre coordinates is a label-preserving definable bijection. -/
def graphIso (k : I) : LabelledVFIso (T.source k) (T.graph k) :=
  nearbyStratumGraphIso a i k.1 k.2 (T.domain k) (T.domain_subset_integral k)
    (T.point_mem_etale k) (T.point_mem_zeroPattern k) (T.source k).h

private theorem lift (k : I) (z : T.domain k) (v : Fin d → VFU)
    (hv : Congruent (fun _ => piV ambient) (z.val.1 ∘ k.1) v) :
    ∃ w : T.domain k, w.val.1 ∘ k.1 = v ∧
      reduceLocalPoint (T.point k w).val = reduceLocalPoint (T.point k z).val ∧
      (T.source k).h w = (T.source k).h z :=
  nearbyPieceStratum_lift hX f a c hc j k.1 (T.centres k) (T.constructible k)
    (fun _ hz => (T.subset k hz).1.2) z v hv

/-- With the residue coordinates fixed, graph membership is invariant at the uniformizer value. -/
theorem graph_congruent (k : I) (t : Fin ((T.graph k).A.rvArity + c.dim j) → RV0U)
    (x y : Fin d → VFU) (hxy : Congruent (fun _ => piV ambient) x y) :
    (x, t) ∈ (T.graph k).totalGraph.carrier ↔ (y, t) ∈ (T.graph k).totalGraph.carrier :=
  nearbyStratumGraph_congruent a i k.1 k.2 (T.domain k) (T.domain_subset_integral k)
    (T.point_mem_etale k) (T.point_mem_zeroPattern k) (T.source k).h (T.lift k) t x y hxy

/-- The total graph has bounded VF coordinates, bounded RV coordinates, and invariant fibres. -/
theorem graph_proper (k : I) :
    ProperInvariant (ambient.G.real : Set 𝕌) (T.graph k).totalGraph.carrier :=
  nearbyStratumGraph_proper a i k.1 k.2 (T.domain k) (T.domain_subset_integral k)
    (T.point_mem_etale k) (T.point_mem_zeroPattern k) (T.source k).h (T.lift k)

/-- The stratum as a diamond object of degree equal to the dimension of the variety. -/
def diamond (k : I) : DiamondCategory.VFObject (ambient.G.real : Set 𝕌) d :=
  nearbyStrataDiamond (T.graph k) (T.graph_proper k)

/-- The centre block indexes the ambient chart coordinates with nonzero reduction. -/
def centreIndices (k : I) : Fin (T.graph k).A.rvArity ≃ {l : Fin (a.n i) // l ∉ k.2} :=
  nearbyStratumCentreIndices a i k.1 k.2 (T.domain k) (T.domain_subset_integral k)
    (T.point_mem_etale k) (T.point_mem_zeroPattern k) (T.source k).h

/-- The diamond carrier is the image with the selected VF, centre, and residue-label coordinates. -/
theorem diamond_carrier (k : I) :
    (T.diamond k).carrier.carrier = Set.range (fun z : T.domain k => (z.val.1 ∘ k.1,
      Fin.append (fun l => rv 𝕌 (z.val.1 (T.centreIndices k l).val)) ((T.source k).h z).val)) :=
  nearbyStratumGraph_totalGraph_carrier a i k.1 k.2 (T.domain k) (T.domain_subset_integral k)
    (T.point_mem_etale k) (T.point_mem_zeroPattern k) (T.source k).h

/-- The form of the stratum's diamond object is constant one. -/
theorem diamond_form (k : I) (p : (T.diamond k).carrier) :
    gammaMapValue (T.diamond k).form p = 1 :=
  nearbyStrataDiamond_form (T.graph k) (T.graph_proper k) p

/-- The tail coordinates of the diamond object carry the labels of the residue piece. -/
def labelBlock (k : I) : Fin (c.dim j) → Fin (T.diamond k).labels :=
  nearbyStrataLabelBlock (T.graph k)

open private toTotalGraph from MotivicDualitySection2.LabelledBounded

/-- The label-preserving projection to the stratum's diamond carrier viewed over the labelled ground. -/
def toDiamond (k : I) :
    GammaGroundBijection (T.domain k) (GammaGroundDefSet.ofReal (T.diamond k).carrier) :=
  (toTotalGraph (T.graph k)).comp (T.graphIso k).bij

/-- The bijection uses the selected projection, centre coordinates, and chart label. -/
theorem toDiamond_apply (k : I) (z : T.domain k) :
    ((T.toDiamond k).map z).val = (z.val.1 ∘ k.1,
      Fin.append (fun l => rv 𝕌 (z.val.1 (T.centreIndices k l).val)) ((T.source k).h z).val) := by
  change (z.val.1 ∘ k.1, Fin.append (fun l => rv 𝕌 (z.val.1 (T.centreIndices k l).val))
    ((T.graph k).h ((T.graphIso k).bij.map z)).val) = _
  rw [(T.graphIso k).map_label z]

/-- The diamond image carries the original residue label in its tail coordinates. -/
theorem toDiamond_label (k : I) (z : T.domain k) (l : Fin (c.dim j)) :
    ((T.toDiamond k).map z).val.2 (T.labelBlock k l) = ((T.source k).h z).val l := by
  change ((toTotalGraph (T.graph k)).map ((T.graphIso k).bij.map z)).val.2 (T.labelBlock k l) = _
  rw [show T.labelBlock k l = nearbyStrataLabelBlock (T.graph k) l from rfl,
    nearbyStrataToGraph_label, (T.graphIso k).map_label z]

/-- The projected strata add up to the tube class on the residue piece. -/
theorem sum_cls :
    (∑ k : I, KLabelledVF.cls (T.graph k)) = KVF.cls (nearbyTube hX f a c hc) j := by
  calc
    (∑ k : I, KLabelledVF.cls (T.graph k)) = ∑ k : I, KLabelledVF.cls (T.source k) :=
      Finset.sum_congr rfl (fun k _ => (KLabelledVF.cls_iso (T.graphIso k)).symm)
    _ = KVF.cls (nearbyTube hX f a c hc) j :=
      (KLabelledVF.cls_partition A T.domain (fun _ _ hz => hz.1) T.domain_disjoint T.domain_cover).symm

/-- The stratum volumes add up to the piecewise volume before restriction and pushforward. -/
theorem sum_labelledVolB :
    (∑ k : I, labelledVolB (T.graph k)) =
      labelledVolBLift (c.labels j) (KVF.cls (nearbyTube hX f a c hc) j) := by
  simpa only [map_sum, labelledVolBLift_cls] using congrArg (labelledVolBLift (c.labels j)) T.sum_cls

end NearbyTubeStratification

variable {hX f a c hc d j}

open DiamondIntegral.Section5.PuiseuxOriginal (RV)

/-- The residue-label coordinates of the concrete points of a nearby stratum have value zero. -/
theorem nearbyStratum_hval
    (T : NearbyTubeStratification hX f a c hc d j)
    (k : NearbyTubeStratumIndex hX f a c hc d j)
    (p : (Fin d → Ser) × (Fin (T.diamond k).labels → RV))
    (hp : ePoint ambient p ∈ (T.diamond k).carrier.carrier) :
    ∀ l, PuiseuxOriginal.value (p.2 (T.labelBlock k l)) = 0 :=
  nearbyStrataDiamond_hval (T.graph k) (T.graph_proper k) p hp

/-- The stratum satisfies the bounds for the relative truncation comparison at every level. -/
theorem nearbyStratum_goodOver
    (T : NearbyTubeStratification hX f a c hc d j)
    (k : NearbyTubeStratumIndex hX f a c hc d j) (m : ℕ+) :
    GoodOver ambient m (T.diamond k).carrier (T.labelBlock k) := by
  let A := T.diamond k
  have hGood := good_of_proper ambient m DiamondIntegral.Section8.Closed.ValueGroup
    DiamondIntegral.Section8.Closed.compatible A.carrier A.proper
  exact goodOver_of_values ambient m hGood (T.labelBlock k)
    (labelValues_strace ambient A.carrier (T.labelBlock k) (nearbyStratum_hval T k))

attribute [local instance] ImmersedPresentation.finite

local instance nearbyStrataChartImmersion (j : c.pres.index) : IsImmersion (c.emb j).hom :=
  c.emb_immersion j

/-- The bounded volume of the tube is the sum of the stratum volumes pushed from the residue pieces. -/
theorem nearbyTube_volB_eq_sum_strata
    (T : ∀ j, NearbyTubeStratification hX f a c hc d j) :
    volB c (KVF.cls (nearbyTube hX f a c hc)) =
      ∑ j, K0.push (c.pres.inclusion j) (K0.restrict (c.emb j)
        (∑ k, labelledVolB ((T j).graph k))) := by
  change (∑ j, K0.push (c.pres.inclusion j)
    (K0.restrict (c.emb j) (labelledVolBLift (c.labels j) (KVF.cls (nearbyTube hX f a c hc) j)))) = _
  exact Finset.sum_congr rfl (fun j _ => by rw [(T j).sum_labelledVolB])

end Stratification

section NearbyDimensionZero

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TopologicalSpace
open DiamondIntegral.Section2 (rv rv_eq_zero_iff rv_zero)
open SpecialTransformations.Section3
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8 DiamondIntegral.Section8.Hm Labelled
open scoped AlgebraicGeometry BigOperators

private theorem nearbyZeroDim_specResidue {K : Type} [Field K] (x : Spec (CommRingCat.of K)) :
    Spec.map (Scheme.Spec.residueFieldIsoOfField x).inv =
      (Spec (CommRingCat.of K)).fromSpecResidueField x := by
  rw [Scheme.Spec.residueFieldIsoOfField_inv, Scheme.fromSpecResidueField,
    AlgebraicGeometry.Spec.fromSpecStalk_eq, ← Spec.map_comp]
  rfl

private def nearbyZeroDim_residueIso {X : Object} [Etale X.toC] (x : X.scheme) :
    CommRingCat.of ℂ ≅ X.scheme.residueField x := by
  let s := X.toC.residueFieldMap x
  let i := Scheme.Spec.residueFieldIsoOfField (X.toC x)
  let nearbyTubeStrataClosedField : IsAlgClosed ((Spec (CommRingCat.of ℂ)).residueField (X.toC x)) :=
    IsAlgClosed.of_ringEquiv _ _ i.commRingCatIsoToRingEquiv.symm
  let nearbyTubeStrataResidue : Algebra ((Spec (CommRingCat.of ℂ)).residueField (X.toC x))
      (X.scheme.residueField x) := s.hom.toAlgebra
  have hsep : Algebra.IsSeparable ((Spec (CommRingCat.of ℂ)).residueField (X.toC x))
      (X.scheme.residueField x) := by
    exact inferInstance
  have hint : s.hom.IsIntegral := fun y =>
    Algebra.IsSeparable.isIntegral ((Spec (CommRingCat.of ℂ)).residueField (X.toC x)) y
  exact i.symm ≪≫ (RingEquiv.ofBijective s.hom
    (IsAlgClosed.ringHom_bijective_of_isIntegral _ hint)).toCommRingCatIso

private theorem nearbyZeroDim_residueIso_hom {X : Object} [Etale X.toC] (x : X.scheme) :
    (nearbyZeroDim_residueIso x).hom =
      (Scheme.Spec.residueFieldIsoOfField (X.toC x)).inv ≫ X.toC.residueFieldMap x := by
  rfl

private def nearbyZeroDim_point {X : Object} [Etale X.toC] (x : X.scheme) : X.Points ℂ where
  hom := Spec.map (nearbyZeroDim_residueIso x).inv ≫ X.scheme.fromSpecResidueField x
  overC := by
    have he := X.toC.SpecMap_residueFieldMap_fromSpecResidueField x
    change Spec.map (nearbyZeroDim_residueIso x).inv ≫ X.scheme.fromSpecResidueField x ≫ X.toC = _
    rw [← he, ← nearbyZeroDim_specResidue, ← Spec.map_comp, ← Spec.map_comp,
      ← nearbyZeroDim_residueIso_hom, Iso.hom_inv_id]
    simp

private theorem nearbyZeroDim_residueIso_spec {X : Object} [Etale X.toC] (x : X.scheme) :
    Spec.map (nearbyZeroDim_residueIso x).hom = X.scheme.fromSpecResidueField x ≫ X.toC := by
  rw [nearbyZeroDim_residueIso_hom, Spec.map_comp, nearbyZeroDim_specResidue,
    X.toC.SpecMap_residueFieldMap_fromSpecResidueField]

private theorem nearbyZeroDim_point_constant {X : Object} [SmoothOfRelativeDimension 0 X.toC]
    {R : Type} [CommRing R] [Algebra ℂ R] (x : X.Points R)
    (p : Spec (CommRingCat.of R)) (hp : ∀ q, q ⤳ p) :
    ∃ y : X.Points ℂ, x = y.baseChange (Algebra.ofId ℂ R) := by
  let nearbyTubeStrataEtale : Etale X.toC :=
    (Etale.iff_smoothOfRelativeDimension_zero X.toC).mpr inferInstance
  let y := nearbyZeroDim_point (x.hom p)
  let z := y.baseChange (Algebra.ofId ℂ R)
  let i := (Spec (CommRingCat.of R)).fromSpecResidueField p
  let a := X.scheme.fromSpecResidueField (x.hom p)
  let u := nearbyZeroDim_residueIso (x.hom p)
  let r := X.toC
  let s := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
  have hres : Spec.map (x.hom.residueFieldMap p) ≫ a = i ≫ x.hom :=
    x.hom.SpecMap_residueFieldMap_fromSpecResidueField p
  have hmap : Spec.map (x.hom.residueFieldMap p) = i ≫ s ≫ Spec.map u.inv := by
    apply (cancel_mono (Spec.map u.hom)).mp
    have hu : Spec.map u.inv ≫ Spec.map u.hom = 𝟙 _ := by
      rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
    rw [Category.assoc, Category.assoc, hu, Category.comp_id,
      show Spec.map u.hom = a ≫ r from nearbyZeroDim_residueIso_spec (x.hom p),
      ← Category.assoc, hres, Category.assoc, x.overC]
  have he : i ≫ x.hom = i ≫ z.hom := by
    rw [← hres, hmap, Category.assoc, Category.assoc]
    rfl
  let F := pullback.lift x.hom z.hom (x.overC.trans z.overC.symm)
  let δ := pullback.diagonal X.toC
  have hδ : i ≫ F = (i ≫ x.hom) ≫ δ := by
    apply pullback.hom_ext <;> simp [F, δ, he]
  have hmem : F p ∈ Set.range δ := by
    let q : Spec ((Spec (CommRingCat.of R)).residueField p) :=
      IsLocalRing.closedPoint ((Spec (CommRingCat.of R)).residueField p)
    exact ⟨(i ≫ x.hom) q, by
      change ((i ≫ x.hom) ≫ δ) q = _
      rw [← hδ, Scheme.Hom.comp_apply]
      exact congrArg F (Scheme.fromSpecResidueField_apply _ _)⟩
  have hsub : Set.range F ⊆ Set.range δ := by
    rintro _ ⟨q, rfl⟩
    exact (hp q).mem_open (δ.isOpenEmbedding.isOpen_range.preimage F.continuous) hmem
  let L := IsOpenImmersion.lift δ F hsub
  have hL : L ≫ δ = F := IsOpenImmersion.lift_fac δ F hsub
  refine ⟨y, Object.Points.ext ?_⟩
  change x.hom = z.hom
  calc
    x.hom = F ≫ pullback.fst X.toC X.toC := (pullback.lift_fst _ _ _).symm
    _ = L := by rw [← hL, Category.assoc, pullback.diagonal_fst, Category.comp_id]
    _ = F ≫ pullback.snd X.toC X.toC := by
      rw [← hL, Category.assoc, pullback.diagonal_snd, Category.comp_id]
    _ = z.hom := pullback.lift_snd _ _ _

private theorem nearbyZeroDim_eval_baseChange {X : Object} {R S : Type}
    [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (x : X.Points R) (f : Γ(X.scheme, ⊤)) :
    (((x.baseChange φ).hom.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom) f) =
      φ ((x.hom.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) f) := by
  change (((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x.hom).appTop ≫ _)
    f) = _
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality,
    ← Category.assoc]
  rfl

open private nearbyFunctionValue_eq_global nearbyTubeRadius_gt_one nearbyTubeRadius
  from MotivicDualitySection2.NearbyTube

variable {X : Object} [SmoothOfRelativeDimension 0 X.toC]

/-- Every labelled piece of the nearby tube of a smooth zero-dimensional variety is empty. -/
theorem nearbyTube_piece_empty_of_dim_zero (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))
    (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f))
    (hc : c.cover = nearbyZeroCoordinates hX f a) (j : c.pres.index) :
    ((nearbyTube hX f a c hc).piece j).A.domain.carrier = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨x, hx, _, hf, _⟩ := (nearbyTube_mem_iff hX f a c hc j z).mp hz
  have h := nearbyFunctionValue_eq_global f a _ x hx
  obtain ⟨y, hy⟩ := nearbyZeroDim_point_constant x (IsLocalRing.closedPoint 𝒪U)
    IsLocalRing.specializes_closedPoint
  rw [h, hy, nearbyZeroDim_eval_baseChange] at hf
  let r := (y.hom.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) f
  change rv 𝕌 ((algebraMap ℂ 𝒪U r : 𝒪U) : VFU) = rv 𝕌 twistUniformizer at hf
  have hv := congrArg Values.vrv hf
  change Values.vfValueHom ((algebraMap ℂ 𝒪U r : 𝒪U) : VFU) = nearbyTubeRadius.val at hv
  by_cases hr : r = 0
  · have hb : (algebraMap ℂ 𝒪U r : 𝒪U) = 0 := by simp [hr]
    rw [hb, show ((0 : 𝒪U) : VFU) = 0 from rfl, rv_zero] at hf
    exact twistUniformizer_ne_zero ((rv_eq_zero_iff _).mp hf.symm)
  · have hu : IsUnit (algebraMap ℂ 𝒪U r) :=
      (isUnit_iff_ne_zero.mpr hr).map (algebraMap ℂ 𝒪U)
    exact (ne_of_gt nearbyTubeRadius_gt_one) (hv.symm.trans ((isUnit_𝒪U_iff _).mp hu))

open private arcJetCoeffs arcJetCoeffs_top arcJetCoeffs_zero arcTuple_closedImage
  from MotivicDualitySection2.NearbyArcs
open private truncatedAtZero_surjective_spec arcIndependence_constructibleCls_congr
  from MotivicDualitySection2.NearbyArcsIndependence

private theorem nearbyZeroDim_arcJet_spec_subsingleton (n : ℕ+) :
    Subsingleton (Spec (CommRingCat.of (arcJetRing n))) := by
  have hs : Function.Surjective
      (Spec.map (CommRingCat.ofHom (arcJetAtZero n).toRingHom)) :=
    truncatedAtZero_surjective_spec ℂ n
  exact hs.subsingleton

private theorem nearbyZeroDim_arcJet_pow_ne_zero (n : ℕ+) :
    arcJetT n ^ (n : ℕ) ≠ 0 := by
  intro h
  let k : Fin ((n : ℕ) + 1) := ⟨n, Nat.lt_succ_self _⟩
  have he := congrArg (fun x => arcJetCoeffs n x k) h
  rw [arcJetCoeffs_top, arcJetCoeffs_zero] at he
  simp [k] at he

private theorem nearbyZeroDim_arc_locus_empty {U : Object} {m : ℕ}
    (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ))) [IsClosedImmersion e.hom]
    (g : MvPolynomial (Fin m) ℂ) (n : ℕ+) (u : Morphism U X) (f : Γ(X.scheme, ⊤))
    (hg : arcPullback e g = u.hom.appTop f) : arcLocus e g n = ∅ := by
  have hp (w : (arcObject e g n).Points ℂ) : False := by
    let φ := (arcObject_points_f e g n u f hg w).val.map u
    have hf := (arcObject_points_f e g n u f hg w).property
    change ((φ.hom.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (arcJetRing n))).hom) f) =
      arcJetT n ^ (n : ℕ) at hf
    let p := Spec.map (CommRingCat.ofHom (arcJetAtZero n).toRingHom) (IsLocalRing.closedPoint ℂ)
    have hs := nearbyZeroDim_arcJet_spec_subsingleton n
    obtain ⟨y, hy⟩ := nearbyZeroDim_point_constant φ p
      (fun q => (Subsingleton.elim q p) ▸ specializes_rfl)
    rw [hy, nearbyZeroDim_eval_baseChange] at hf
    let r := (y.hom.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) f
    change algebraMap ℂ (arcJetRing n) r = arcJetT n ^ (n : ℕ) at hf
    have hr := congrArg (arcJetAtZero n) hf
    rw [AlgHom.commutes, map_pow] at hr
    have ht : arcJetAtZero n (arcJetT n) = 0 :=
      AdjoinRoot.liftAlgHom_root _ _ _ _
    rw [ht, zero_pow n.ne_zero] at hr
    change r = 0 at hr
    exact nearbyZeroDim_arcJet_pow_ne_zero n (by rw [← hf, hr, map_zero])
  let nearbyTubeStrataAffineNoetherian := (rationalAffineObject (jetWeights m n)).noetherian
  apply constructible_eq_of_complex_points _ _
    (locallyClosed_constructible_of_noetherian (arcLocus_isClosed e g n).isLocallyClosed)
    IsConstructible.empty
  intro ψ
  rw [← complexTupleSpectrumPoint_algHom ψ, ← arcTuple_closedImage n]
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  let z := (affinePointsEquiv (jetWeights m n) ℂ).symm (fun i => ψ (MvPolynomial.X i))
  have hr : Set.range z.hom ⊆ Set.range (arcInclusion e g n).hom := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ), arcInclusion_range e g n]
    exact hz
  let nearbyTubeStrataArcReduced : IsReduced (arcObject e g n).scheme := (arcObject e g n).reduced
  obtain ⟨v, hv, _⟩ := reduced_immersion_lift (arcInclusion e g n).hom z.hom hr
  have hc : v ≫ (arcObject e g n).toC = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := by
    rw [← (arcInclusion e g n).overC, ← Category.assoc, hv]
    exact z.overC
  exact hp ⟨v, hc⟩

attribute [local instance] TubePresentation.fintype

/-- The relative class of positive-order arcs on a smooth zero-dimensional variety vanishes. -/
theorem arcClass_eq_zero_of_dim_zero (hX : TrivialAction X) (P : TubePresentation X)
    (hP : ∀ α i, P.b α i = 0) (f : Γ(X.scheme, ⊤)) (g : ArcPolynomialRepresentatives P f)
    (n : ℕ+) :
    arcClass hX P hP f g n = 0 := by
  unfold arcClass
  apply Finset.sum_eq_zero
  intro α _
  let e := arcChartEmbedding P hP α
  let nearbyTubeStrataArcClosed : IsClosedImmersion e.hom := arcChartEmbedding_isClosed P hP α
  let hrep := (arcChartEmbedding_pullback P hP α _).trans (g.represents α)
  let B : Rel (nearbyZero hX f) := ⟨arcObject e (g.polynomial α) n,
    arcCentre e (g.polynomial α) n hX f (P.incl α) hrep⟩
  have he := nearbyZeroDim_arc_locus_empty e (g.polynomial α) n (P.incl α) f hrep
  have hi : IsEmpty B.source.scheme := by
    refine ⟨fun x => ?_⟩
    have hx := Set.mem_range_self (f := (arcInclusion e (g.polynomial α) n).hom) x
    rw [arcInclusion_range, he] at hx
    exact hx
  refine (arcIndependence_constructibleCls_congr B
    (hE := IsConstructible.empty) (hiE := Object.Invariant.empty _) ?_).trans
    (K0.constructibleCls_empty B)
  ext x
  exact hi.elim x

/-- The normalized zeta series of a smooth zero-dimensional variety is zero. -/
theorem zetaCoeff_eq_zero_of_dim_zero (hX : TrivialAction X) (P : TubePresentation X)
    (hP : ∀ α i, P.b α i = 0) (f : Γ(X.scheme, ⊤)) (g : ArcPolynomialRepresentatives P f) :
    zetaCoeff hX P hP f g 0 = 0 := by
  funext n
  by_cases hn : n = 0
  · simp [zetaCoeff, hn]
  · simp [zetaCoeff, hn, arcClass_eq_zero_of_dim_zero]

/-- The first nearby-cycle comparison formula holds in dimension zero. -/
theorem prop23FirstFormula_dim_zero (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) :
    Prop23FirstFormula X hX f 0 := by
  intro P hP g a c hc
  have hcls : KVF.cls (nearbyTube hX f a c hc) = 0 := by
    funext j
    exact KLabelledVF.cls_eq_zero_of_carrier_empty _
      (nearbyTube_piece_empty_of_dim_zero hX f a c hc j)
  rw [hcls, map_zero, map_zero, neg_zero, zetaCoeff_eq_zero_of_dim_zero]
  exact ⟨1, one_mem _, by simp [seriesConv]⟩

end NearbyDimensionZero

end MotivicDuality.Section2
