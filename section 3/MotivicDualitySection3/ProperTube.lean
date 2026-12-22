import MotivicDualitySection3.Relabelling
import MotivicDualitySection2.SmoothTubeGlobal

/-!
# Proper maps and smooth tubes (Lemma 3.2)

For a proper map to the base, a point of `T_S(Y)` is the generic point of a unique integral point of the source, by the valuative
criterion. Sorting these integral points by the position of their closed points identifies the class `T_S(Y)`, with its labels, with
the class of the labelled smooth tubes. The evaluations (3.6) and the bound on the degree follow.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4

open scoped BigOperators

attribute [local instance] ImmersedPresentation.finite TubePresentation.fintype

variable {S U Y : Object} {e : ℕ} {Λ : Labels e}

/-- The set of field coordinates and labels of a labelled object without leading-term coordinates is definable. -/
theorem labelGraph_definable {n : ℕ} (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D Λ) :
    GDef {z : Mix n e | ∃ a : D, (a.val : Mix n 0).1 = z.1 ∧ (h a).val = z.2} := by
  refine (GammaGroundDefinable.preimage h.graph_definable (blockMap id)).congr fun z => ?_
  constructor
  · rintro ⟨a, ha, hz⟩
    exact ⟨a, congrArg Prod.fst ha, hz⟩
  · rintro ⟨a, ha, hz⟩
    exact ⟨a, Prod.ext ha (Subsingleton.elim (α := Fin 0 → RV0U) _ _), hz⟩

/-- Integral points of an open piece of the source with closed point in a given set, with the label of their image. -/
def centrePoints (i : Morphism U Y) (C : Set U.scheme) (p : Morphism Y S) (c : ResidueChart S) (j : c.pres.index) :
    PointSet Y (c.dim j) :=
  {a | ∃ x : U.Points 𝒪U, x.closedImage ∈ C ∧ (x.baseChange ambientIntegralInclusion).map i = a.1 ∧
    IsLabel c j (x.map (p.comp i)) a.2}

section Chart

variable {n : ℕ} {q : Fin n → ℚ} (f : Morphism U (rationalAffineObject q)) [IsClosedImmersion f.hom]
  (N : ℕ+) (b : Fin n → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) (hS : TrivialAction S)
  (i : Morphism U Y) [IsOpenImmersion i.hom] {C : Set U.scheme} (hC : Topology.IsConstructible C) (hinv : U.Invariant C)
  (p : Morphism Y S) (c : ResidueChart S) (j : c.pres.index)

omit [IsClosedImmersion f.hom] in
theorem frame_eq_zpow (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) (x : U.Points VFU) (l : Fin n) :
    frame f x l = tRoot N ^ b l * affinePointsEquiv q VFU (x.map f) l := by
  rw [frame, tPow_eq_zpow N (b l) (hb l)]

include hinv in
/-- The labelled centre points in framed coordinates are the graph of the label map of the smooth tube. -/
theorem centrePoints_chart :
    framed f (pull i (centrePoints i C p c j)) =
      {z : Mix n (c.dim j) | ∃ a : ((smoothTube f N b (p.comp i) c C hb hS hC).piece j).A.domain,
        (a.val : Mix n 0).1 = z.1 ∧ (((smoothTube f N b (p.comp i) c C hb hS hC).piece j).h a).val = z.2} := by
  have hlabel (x : U.Points 𝒪U) (hx : x.closedImage ∈ C)
      (hp : (x.map (p.comp i)).closedImage ∈ Set.range (c.pres.inclusion j).hom)
      (a : ((smoothTube f N b (p.comp i) c C hb hS hC).piece j).A.domain)
      (ha : (a.val : Mix n 0).1 = frame f (x.baseChange ambientIntegralInclusion)) :
      IsLabel c j (x.map (p.comp i)) (((smoothTube f N b (p.comp i) c C hb hS hC).piece j).h a).val := by
    rw [smoothTube_piece_label f (p.comp i) c C hC j N b hb hS (tRoot N) (tRoot_pow N) x hx hp a
      (fun l => (congrFun ha l).trans (frame_eq_zpow f N b hb _ l))]
    exact isLabel_labelOf c j _ ((c.cover.inChart_iff_closedImage _ _).mpr (c.sub_chart j hp)) hp
  ext z
  constructor
  · rintro ⟨⟨u, ρ⟩, ⟨x, hx, hu, hl⟩, rfl⟩
    obtain rfl : x.baseChange ambientIntegralInclusion = u := points_map_injective i hu
    let z : (rawMixedSpace (M := 𝕌) n 0).Carrier := (frame f (x.baseChange ambientIntegralInclusion), Fin.elim0)
    have hz : z ∈ ((smoothTube f N b (p.comp i) c C hb hS hC).piece j).A.domain.carrier :=
      (smoothTube_piece_mem_iff f (p.comp i) c C hC j N b hb hS z).mpr
        ⟨tRoot N, x, tRoot_pow N, hx, hl.closedImage_mem, fun l => frame_eq_zpow f N b hb _ l⟩
    exact ⟨⟨z, hz⟩, rfl, (hlabel x hx hl.closedImage_mem ⟨z, hz⟩ rfl).unique hl⟩
  · rintro ⟨a, ha, hρ⟩
    obtain ⟨x, hx, hp, hz⟩ := (smoothTube_piece_mem_iff_atRoot f (p.comp i) c C hC j N b hb hS hinv (tRoot N) (tRoot_pow N)
      a.val).mp a.property
    have hfr : (a.val : Mix n 0).1 = frame f (x.baseChange ambientIntegralInclusion) :=
      funext fun l => (hz l).trans (frame_eq_zpow f N b hb _ l).symm
    exact ⟨(x.baseChange ambientIntegralInclusion, z.2), ⟨x, hx, rfl, hρ ▸ hlabel x hx hp a hfr⟩,
      Prod.ext (ha.symm.trans hfr) rfl⟩

end Chart

attribute [local instance] TubePresentation.incl_openImmersion TubePresentation.emb_closed

section Presentation

variable (P : TubePresentation Y) (p : Morphism Y S) (c : ResidueChart S) (hS : TrivialAction S) (j : c.pres.index)

/-- The chart of a piece of a tube presentation. -/
def tubeChart (α : P.ι) : Chart Y := ⟨P.U α, P.incl α, P.m α, P.q α, P.emb α, P.emb_closed α⟩

/-- The part of `T_S(Y)` whose integral extensions have closed point in a given centre. -/
def centreSet (α : P.ι) : TwistedSet Y (c.labels j).toGammaGroundDefSet where
  graph := centrePoints (P.incl α) (P.C α) p c j
  functional := by
    rintro y ρ σ ⟨x, _, hx, h⟩ ⟨x', _, hx', h'⟩
    have h1 : x.baseChange ambientIntegralInclusion = x'.baseChange ambientIntegralInclusion :=
      points_map_injective (P.incl α) (hx.trans hx'.symm)
    obtain rfl := integralExtension_unique h1
    exact h.unique h'
  mem_label := by
    rintro y ρ ⟨x, _, _, h⟩
    exact h.mem_labels
  tame := by
    refine isTame_of_cover (ι := Unit) (fun _ => tubeChart P α) _ ?_ ?_
    · rintro y ρ ⟨x, _, hx, _⟩
      exact ⟨(), _, hx⟩
    · rintro ⟨⟩
      have h := labelGraph_definable _ ((smoothTube (P.emb α) (P.N α) (P.b α) (p.comp (P.incl α)) c (P.C α)
        (P.hb α) hS (P.C_constructible α)).piece j).h
      exact h.congr fun z => iff_of_eq (congrArg (z ∈ ·) (centrePoints_chart (P.emb α) (P.N α) (P.b α) (P.hb α) hS
        (P.incl α) (P.C_constructible α) (P.C_invariant α) p c j).symm)

theorem cls_centreSet (α : P.ι) : (centreSet P p c hS j α).cls =
    KLabelledVF.cls ((smoothTube (P.emb α) (P.N α) (P.b α) (p.comp (P.incl α)) c (P.C α)
      (P.hb α) hS (P.C_constructible α)).piece j) := by
  rw [(centreSet P p c hS j α).cls_eq_sum (ι := Unit) (fun _ => tubeChart P α) ?_, Fintype.sum_unique]
  · symm
    let A := (smoothTube (P.emb α) (P.N α) (P.b α) (p.comp (P.incl α)) c (P.C α) (P.hb α) hS (P.C_constructible α)).piece j
    have hset (z : Mix (P.m α) (c.dim j)) : z ∈ (tubeChart P α).set (centreSet P p c hS j α).graph ↔
        ∃ a : A.A.domain, (a.val : Mix (P.m α) 0).1 = z.1 ∧ (A.h a).val = z.2 :=
      iff_of_eq (congrArg (z ∈ ·) (centrePoints_chart (P.emb α) (P.N α) (P.b α) (P.hb α) hS
        (P.incl α) (P.C_constructible α) (P.C_invariant α) p c j))
    refine cls_eq_of_label_graph A ⟨(tubeChart P α).set (centreSet P p c hS j α).graph, (centreSet P p c hS j α).tame (tubeChart P α)⟩
      ((centreSet P p c hS j α).obj (tubeChart P α)).A.finite
      (fun z => (((centreSet P p c hS j α).obj (tubeChart P α)).h z).property) ?_ ?_
    · exact fun a => (hset _).mpr ⟨a, rfl, rfl⟩
    · intro z hz
      obtain ⟨a, ha, hρ⟩ := (hset z).mp hz
      refine ⟨a, Prod.ext ha hρ, fun a' ha' => Subtype.ext (Prod.ext ?_ (Subsingleton.elim (α := Fin 0 → RV0U) _ _))⟩
      exact (congrArg Prod.fst ha').trans ha.symm
  · rintro y ρ ⟨x, _, hx, _⟩
    refine ⟨⟨(), _⟩, hx, ?_⟩
    rintro ⟨_, u⟩ hu
    obtain rfl := points_map_injective (P.incl α) (hu.trans hx.symm)
    rfl

/-- For a proper map, the centres of a tube presentation partition the points of `T_S(Y)`. -/
theorem centreSet_partition [IsProper p.hom] (a : Y.Points VFU × (Fin (c.dim j) → RV0U))
    (ha : a ∈ ((baseSet hS c j).pullback p).graph) : ∃! α, a ∈ (centreSet P p c hS j α).graph := by
  obtain ⟨y, ρ⟩ := a
  obtain ⟨w, hw, hl⟩ := ha
  obtain ⟨x, ⟨rfl, rfl⟩, -⟩ := existsUnique_integralLift_proper p y w hw
  obtain ⟨α, ⟨u, hu, hux⟩, hα⟩ := P.partition x.closedImage
  obtain ⟨v, rfl⟩ := exists_lift_openImmersion (P.incl α) x ⟨u, hux⟩
  have hv : v.closedImage = u := (P.incl α).hom.isOpenEmbedding.injective hux.symm
  refine ⟨α, ⟨v, hv ▸ hu, (Object.Points.map_baseChange _ _ _).symm, ?_⟩, ?_⟩
  · rw [← Object.Points.map_comp]
    exact hl
  · rintro β ⟨v', hv', hx', _⟩
    refine hα β ⟨v'.closedImage, hv', ?_⟩
    have h1 : v'.map (P.incl β) = v.map (P.incl α) := integralExtension_unique (by
      rw [Object.Points.map_baseChange]
      exact hx')
    exact congrArg Object.Points.closedImage h1

theorem centreSet_subset (α : P.ι) : (centreSet P p c hS j α).graph ⊆ ((baseSet hS c j).pullback p).graph := by
  rintro ⟨y, ρ⟩ ⟨x, _, hx, hl⟩
  refine ⟨x.map (p.comp (P.incl α)), ?_, hl⟩
  replace hx : (x.baseChange ambientIntegralInclusion).map (P.incl α) = y := hx
  rw [Object.Points.map_baseChange, ← Object.Points.map_comp, hx]

/-- Lemma 3.2, before evaluation: for a proper map the class `T_S(Y)`, with its labels, is the class of the smooth tubes. -/
theorem relTwist_eq_smoothTubeClass [IsProper p.hom] :
    relTwist hS c (K0.cls ⟨Y, p⟩) = smoothTubeClass P p c hS := by
  funext j
  rw [relTwist_cls, TwistedSet.cls_partition _ (centreSet P p c hS j) (centreSet_subset P p c hS j)
    (centreSet_partition P p c hS j), smoothTubeClass, Finset.sum_apply]
  exact Finset.sum_congr rfl fun α _ => cls_centreSet P p c hS j α

end Presentation

/-! ### The evaluations of Lemma 3.2 -/

section Evaluation

variable (p : Morphism Y S) [IsProper p.hom] (c : ResidueChart S) (hS : TrivialAction S)

/-- The first formula of (3.6): the bounded volume of `T_S(Y)` is the class of `Y`. -/
theorem volB_relTwist_proper (n : ℕ) [SmoothOfRelativeDimension n Y.toC] :
    volB c (relTwist hS c (K0.cls ⟨Y, p⟩)) = K0.cls ⟨Y, p⟩ := by
  obtain ⟨P⟩ := exists_tubePresentation Y
  rw [relTwist_eq_smoothTubeClass P p c hS]
  exact lemma_2_4_volB P p c hS (n := n)

/-- For smooth `Y` of pure dimension `n` and proper `p`, the class `T_S(Y)` is bounded of degree `n`. -/
theorem relTwist_mem_boundedOfDegree (n : ℕ) [SmoothOfRelativeDimension n Y.toC] :
    relTwist hS c (K0.cls ⟨Y, p⟩) ∈ KVF.boundedOfDegree c n := by
  obtain ⟨P⟩ := exists_tubePresentation Y
  rw [relTwist_eq_smoothTubeClass P p c hS]
  exact smoothTubeClass_bounded P p c hS (n := n)

/-- The second formula of (3.6): the geometric volume of `T_S(Y)` is the class of `Y` divided by the power of the Lefschetz
class given by the dimension. -/
theorem volG_relTwist_proper (n : ℕ) [SmoothOfRelativeDimension n Y.toC] :
    volG c (relTwist hS c (K0.cls ⟨Y, p⟩)) = (↑(Lunit⁻¹ ^ n) : Rloc) • RS.ofK0 S (K0.cls ⟨Y, p⟩) := by
  obtain ⟨P⟩ := exists_tubePresentation Y
  rw [relTwist_eq_smoothTubeClass P p c hS]
  exact lemma_2_4_volG P p c hS (n := n)

end Evaluation

end MotivicDuality.Section3
