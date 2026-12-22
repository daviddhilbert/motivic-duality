import MotivicDualitySection3.RelativeTwist

/-!
# Change of labels, proper maps and open restriction (Section 3.1)

A definable partial map of labels transports twisted sets, compatibly with the transport of classes. For a proper map of bases an
integral extension downstairs lifts uniquely upstairs, which is (3.3); for an open immersion an integral point factors through the
open subset when its closed point does, which is (3.4).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4

open scoped BigOperators

attribute [local instance] ImmersedPresentation.finite

variable {S T V X Y : Object} {e e' : ℕ} {Λ C : Labels e} {Λ' : Labels e'}

/-- A labelled object whose label and leading-term coordinates are determined by the field coordinates has the class of the graph
of its label map. -/
theorem cls_eq_of_label_graph (A : LabelledVFObject Λ')
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) A.A.vfArity e')) (hfin)
    (hl : ∀ z : D, (z.val : Mix A.A.vfArity e').2 ∈ Λ'.carrier)
    (h1 : ∀ a : A.A.domain, (((a.val : Mix A.A.vfArity A.A.rvArity).1, (A.h a).val) : Mix A.A.vfArity e') ∈ D.carrier)
    (h2 : ∀ z ∈ D.carrier, ∃! a : A.A.domain,
      (((a.val : Mix A.A.vfArity A.A.rvArity).1, (A.h a).val) : Mix A.A.vfArity e') = z) :
    KLabelledVF.cls A = KLabelledVF.cls ⟨⟨A.A.vfArity, e', D, hfin⟩, GammaGroundMap.ofGlobal _ Λ'
      (universalProductSnd (rawVFSpace (M := 𝕌) A.A.vfArity) (rawRVSpace e') S_base.real) hl⟩ := by
  let W : GammaGroundDefSet ambient.hc S_base (rawVFSpace (M := 𝕌) A.A.vfArity) :=
    GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) A.A.vfArity)
  let p : GammaGroundMap A.A.domain W := GammaGroundMap.ofGlobal A.A.domain W
    (universalProductFst (rawVFSpace (M := 𝕌) A.A.vfArity) (rawRVSpace A.A.rvArity) S_base.real) (fun _ => trivial)
  let g : GammaGroundMap A.A.domain D := (p.pair A.h).corestrict h1
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      exact (h2 _ (g b).property).unique (congrArg Subtype.val hab) rfl
    · intro w
      obtain ⟨a, ha, _⟩ := h2 w.val w.property
      exact ⟨a, Subtype.ext ha⟩
  exact KLabelledVF.cls_iso ⟨⟨g, hg⟩, fun x => Subtype.ext rfl⟩

/-- The two blocks of leading-term coordinates of a point. -/
private def labelBlocks (n e e' : ℕ) :
    SpecialTransformations.DefinableGeometry.Map (DefSet.univ (rawMixedSpace (M := 𝕌) n (e + e')) S_base.real)
      (DefSet.univ ((rawRVSpace (M := 𝕌) e).prod (rawRVSpace e')) S_base.real) :=
  (((universalProductSnd (rawVFSpace (M := 𝕌) 0) (rawRVSpace e) S_base.real).comp
    (universalMixedCoordinateMap S_base.real Fin.elim0 (Fin.castAdd e'))).pair
    ((universalProductSnd (rawVFSpace (M := 𝕌) 0) (rawRVSpace e') S_base.real).comp
      (universalMixedCoordinateMap S_base.real Fin.elim0 (Fin.natAdd e)))).toUniv

/-- Definable sets are preserved by definable partial maps of the leading-term coordinates. -/
theorem GDef.labelImage {n : ℕ} {A : Set (Mix n e)} (hA : GDef A) (f : GammaGroundMap C Λ') :
    GDef {z : Mix n e' | ∃ a : C, ((z.1, a.val) : Mix n e) ∈ A ∧ (f a).val = z.2} := by
  have h1 := hA.coordPreimage (n' := n) (e' := e + e') id (Fin.castAdd e')
  have h2 : GDef {z : Mix n (e + e') | ∃ a : C, a.val = z.2 ∘ Fin.castAdd e' ∧ (f a).val = z.2 ∘ Fin.natAdd e} :=
    GammaGroundDefinable.preimage f.graph_definable (labelBlocks n e e')
  refine (GDef.coordImage (GammaGroundDefinable.inter h1 h2) id (Fin.natAdd e)).congr fun z => ?_
  constructor
  · rintro ⟨y, ⟨hy, a, ha, hf⟩, rfl⟩
    refine ⟨a, ?_, hf⟩
    rw [ha]
    exact hy
  · rintro ⟨a, ha, hf⟩
    have h3 : (Fin.append a.val z.2 : Fin (e + e') → RV0U) ∘ Fin.castAdd e' = a.val := funext (Fin.append_left _ _)
    have h4 : (Fin.append a.val z.2 : Fin (e + e') → RV0U) ∘ Fin.natAdd e = z.2 := funext (Fin.append_right _ _)
    refine ⟨(z.1, Fin.append a.val z.2), ⟨?_, a, h3.symm, hf.trans h4.symm⟩, Prod.ext rfl h4⟩
    change ((z.1, Fin.append a.val z.2 ∘ Fin.castAdd e') : Mix n e) ∈ A
    rw [h3]
    exact ha

namespace TwistedSet

/-- Transport the labels of a twisted set by a definable partial map; points with labels outside the domain are dropped. -/
def relabel (A : TwistedSet Y Λ) (f : GammaGroundMap C Λ') : TwistedSet Y Λ' where
  graph := {p | ∃ a : C, (p.1, a.val) ∈ A.graph ∧ (f a).val = p.2}
  functional := by
    rintro x ρ σ ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    obtain rfl : a = b := Subtype.ext (A.functional _ _ _ ha hb)
    exact h.symm.trans h'
  mem_label := by
    rintro x ρ ⟨a, _, h⟩
    exact (show (f a).val = ρ from h) ▸ (f a).property
  tame c := by
    refine ((A.tame c).labelImage f).congr fun z => ?_
    constructor
    · rintro ⟨a, ⟨⟨x, ρ⟩, hx, hz⟩, hf⟩
      have h1 : z.1 = frame c.f x := congrArg Prod.fst hz
      have h2 : a.val = ρ := congrArg Prod.snd hz
      exact ⟨(x, z.2), ⟨a, h2 ▸ hx, hf⟩, Prod.ext h1 rfl⟩
    · rintro ⟨⟨x, σ⟩, ⟨a, ha, hf⟩, rfl⟩
      exact ⟨a, ⟨(x, a.val), ha, rfl⟩, hf⟩

theorem mem_relabel_iff (A : TwistedSet Y Λ) (f : GammaGroundMap C Λ') (x : Y.Points VFU) (σ : Fin e' → RV0U) :
    (x, σ) ∈ (A.relabel f).graph ↔ ∃ a : C, (x, a.val) ∈ A.graph ∧ (f a).val = σ := Iff.rfl

theorem relabel_pullback (A : TwistedSet Y Λ) (f : GammaGroundMap C Λ') (φ : Morphism X Y) :
    (A.pullback φ).relabel f = (A.relabel f).pullback φ := rfl

/-- The class of a relabelled set is the transported class. -/
theorem cls_relabel (A : TwistedSet Y Λ) (f : GammaGroundMap C Λ') :
    (A.relabel f).cls = KLabelledVF.partialRelabel f A.cls := by
  unfold cls
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [KLabelledVF.partialRelabel_cls]
  let c := stdChart Y i
  have key (a : ((A.obj c).partialRelabel f).A.domain) :
      ∃ (x : c.U.Points VFU) (b : C), (x.map c.u, b.val) ∈ A.graph ∧ a.val = ((frame c.f x, b.val) : Mix c.n e) ∧
        (((A.obj c).partialRelabel f).h a).val = (f b).val := by
    obtain ⟨y, hy, hC⟩ := (show a.val ∈ ((A.obj c).h.preimage C).carrier from a.property)
    obtain ⟨⟨x, ρ⟩, hx, hz⟩ := (show y.val ∈ framed c.f (pull c.u A.graph) from y.property)
    have hρ : ((A.obj c).h y).val = ρ := congrArg Prod.snd hz
    refine ⟨x, ⟨ρ, hρ ▸ hC⟩, hx, hy.symm.trans hz, ?_⟩
    exact LabelledVFObject.partialRelabel_label (A.obj c) f a y hy ⟨ρ, hρ ▸ hC⟩ hρ.symm
  symm
  refine cls_eq_of_label_graph ((A.obj c).partialRelabel f)
    ⟨framed c.f (pull c.u (A.relabel f).graph), (A.relabel f).tame c⟩ ((A.relabel f).obj c).A.finite
    (fun z => (((A.relabel f).obj c).h z).property) ?_ ?_
  · intro a
    obtain ⟨x, b, hx, ha, hb⟩ := key a
    have h1 : (a.val : Mix c.n e).1 = frame c.f x := congrArg Prod.fst ha
    exact ⟨(x, (f b).val), ⟨b, hx, rfl⟩, Prod.ext h1 hb⟩
  · rintro _ ⟨⟨x, σ⟩, ⟨b, hx, hb⟩, rfl⟩
    have hmem : ((frame c.f x, b.val) : Mix c.n e) ∈ framed c.f (pull c.u A.graph) := ⟨(x, b.val), hx, rfl⟩
    let a : ((A.obj c).partialRelabel f).A.domain := ⟨(frame c.f x, b.val), ⟨⟨_, hmem⟩, rfl, b.property⟩⟩
    refine ⟨a, Prod.ext rfl ?_, ?_⟩
    · exact (LabelledVFObject.partialRelabel_label (A.obj c) f a ⟨_, hmem⟩ rfl b rfl).trans hb
    · intro a' ha'
      obtain ⟨x', b', hx', h1, h2⟩ := key a'
      have h3 : frame c.f x' = frame c.f x := (congrArg Prod.fst h1).symm.trans (congrArg Prod.fst ha')
      obtain rfl := frame_injective c.f h3
      have h4 : b'.val = b.val := A.functional _ _ _ hx' hx
      exact Subtype.ext (h1.trans (Prod.ext rfl h4))

end TwistedSet

/-! ### Proper maps of bases -/

/-- The set that defines `T_T` pulled back to `S` along a proper map is the relabelling of the set that defines `T_S`. -/
theorem mem_pullback_baseSet_proper (hS : TrivialAction S) (hT : TrivialAction T) (g : Morphism S T) [IsProper g.hom]
    (c : ResidueChart S) (d : ResidueChart T) (k : d.pres.index) (x : S.Points VFU) (σ : Fin (d.dim k) → RV0U) :
    (x, σ) ∈ ((baseSet hT d k).pullback g).graph ↔
      ∃ j, (x, σ) ∈ ((baseSet hS c j).relabel (ResidueChart.relabelLabels (.ofMorphism g) c d j k)).graph := by
  constructor
  · rintro ⟨w, hw, hl⟩
    obtain ⟨v, ⟨hv, rfl⟩, -⟩ := existsUnique_integralLift_proper g x w hw
    obtain ⟨j, ⟨ρ, hρ⟩, -⟩ := existsUnique_piece c v
    obtain ⟨hm, he⟩ := hρ.relabel g hl
    exact ⟨j, ⟨ρ, hm⟩, ⟨v, hv, hρ⟩, he⟩
  · rintro ⟨j, ⟨ρ, hm⟩, ⟨v, hv, hρ⟩, he⟩
    obtain ⟨τ, hτ⟩ := hρ.exists_of_mem_relabelDomain g hm
    obtain ⟨_, he'⟩ := hρ.relabel g hτ
    refine ⟨v.map g, ?_, ?_⟩
    · rw [Object.Points.map_baseChange]
      exact congrArg (Object.Points.map · g) hv
    · exact (he'.symm.trans he) ▸ hτ

/-- (3.3): for a proper map of bases, the tube over the target is the tube over the source with the composed label. -/
theorem relTwist_push (hS : TrivialAction S) (hT : TrivialAction T) (g : Morphism S T) [IsProper g.hom]
    (c : ResidueChart S) (d : ResidueChart T) (x : K0 S) :
    relTwist hT d (K0.push g x) = KVF.relabel g c d (relTwist hS c x) := by
  have h : (relTwist hT d).comp (K0.push g) = (KVF.relabel g c d).comp (relTwist hS c) := by
    refine K0.hom_ext fun Y => funext fun k => ?_
    change relTwist hT d (K0.push g (K0.cls Y)) k =
      ∑ j, KLabelledVF.partialRelabel (ResidueChart.relabelLabels (.ofMorphism g) c d j k) (relTwist hS c (K0.cls Y) j)
    simp only [K0.push_cls, relTwist_cls, ← TwistedSet.cls_relabel]
    refine TwistedSet.cls_partition _ _ (fun j => ?_) ?_
    · rintro ⟨y, σ⟩ hy
      have := (mem_pullback_baseSet_proper hS hT g c d k (y.map Y.map) σ).mpr ⟨j, hy⟩
      change (y.map (g.comp Y.map), σ) ∈ (baseSet hT d k).graph
      rw [← Object.Points.map_comp]
      exact this
    · rintro ⟨y, σ⟩ hy
      replace hy : (y.map (g.comp Y.map), σ) ∈ (baseSet hT d k).graph := hy
      rw [← Object.Points.map_comp] at hy
      obtain ⟨j, hj⟩ := (mem_pullback_baseSet_proper hS hT g c d k (y.map Y.map) σ).mp hy
      refine ⟨j, hj, ?_⟩
      rintro j' ⟨b, ⟨w', hw', hl'⟩, -⟩
      obtain ⟨a, ⟨w, hw, hl⟩, -⟩ := hj
      obtain rfl := integralExtension_unique (hw.trans hw'.symm)
      exact (existsUnique_piece c w).unique ⟨_, hl'⟩ ⟨_, hl⟩
  exact DFunLike.congr_fun h x

/-! ### Restriction to an open subset -/

/-- (3.4) on points: a labelled point of the twist of `Y` restricted to an open subset `V` of the base belongs to the realization over
`V` exactly when its image in the twist of `Y` belongs to the realization over the base, with the corresponding label. -/
theorem mem_pullback_baseSet_restrict (hS : TrivialAction S) (hV : TrivialAction V) (i : Morphism V S) [IsOpenImmersion i.hom]
    (c : ResidueChart S) (Y : Rel S) (k : (c.restrict i hV).pres.index) (y : (Y.restrict i).source.Points VFU)
    (σ : Fin ((c.restrict i hV).dim k) → RV0U) :
    (y, σ) ∈ ((baseSet hV (c.restrict i hV) k).pullback (Y.restrict i).map).graph ↔
      (y.map (commonImmersionLeft Y.map i), σ) ∈
        (((baseSet hS c (c.restrictParent i hV k)).pullback Y.map).relabel (c.restrictLabelMap i hV k)).graph := by
  have hcomm : i.comp (commonImmersionRight Y.map i) = Y.map.comp (commonImmersionLeft Y.map i) :=
    Section3.morphism_ext (reducedPullback_condition Y.map.hom i.hom).symm
  have hy : (y.map (commonImmersionLeft Y.map i)).map Y.map = (y.map (Y.restrict i).map).map i := by
    rw [Object.Points.map_comp, Object.Points.map_comp]
    exact congrArg (y.map ·) hcomm.symm
  constructor
  · rintro ⟨w, hw, hl⟩
    obtain ⟨ρ, hρ, hm, he⟩ := hl.restrict i hV
    refine ⟨⟨ρ, hm⟩, ⟨w.map i, ?_, hρ⟩, he⟩
    rw [Object.Points.map_baseChange]
    exact (congrArg (Object.Points.map · i) hw).trans hy.symm
  · rintro ⟨⟨ρ, hm⟩, ⟨w, hw, hl⟩, he⟩
    replace hw : w.baseChange ambientIntegralInclusion = (y.map (commonImmersionLeft Y.map i)).map Y.map := hw
    obtain ⟨v, rfl⟩ : ∃ v : V.Points 𝒪U, v.map i = w := by
      exact exists_lift_openImmersion i w (hl.closedImage_mem_of_restrict i hV hm)
    obtain ⟨τ, hτ⟩ := hl.exists_of_mem_restrict i hV hm
    obtain ⟨ρ', hρ', _, he'⟩ := hτ.restrict i hV
    obtain rfl := hl.unique hρ'
    refine ⟨v, ?_, (he'.symm.trans he) ▸ hτ⟩
    apply points_map_injective i
    change (v.baseChange _).map i = (y.map (Y.restrict i).map).map i
    rw [← hy, ← hw, Object.Points.map_baseChange]

/-- (3.4) on points: every labelled point of the realization over the base with label in the open subset comes from exactly one point
of the twist of the restriction. -/
theorem existsUnique_restrict_point (hS : TrivialAction S) (hV : TrivialAction V) (i : Morphism V S) [IsOpenImmersion i.hom]
    (c : ResidueChart S) (Y : Rel S) (k : (c.restrict i hV).pres.index) (y : Y.source.Points VFU)
    (σ : Fin ((c.restrict i hV).dim k) → RV0U)
    (h : (y, σ) ∈ (((baseSet hS c (c.restrictParent i hV k)).pullback Y.map).relabel (c.restrictLabelMap i hV k)).graph) :
    ∃! x : (Y.restrict i).source.Points VFU, x.map (commonImmersionLeft Y.map i) = y := by
  have hφ : IsImmersion (commonImmersionLeft Y.map i).hom := reducedPullbackFst_immersion _ _
  obtain ⟨⟨ρ, hm⟩, ⟨w, hw, hl⟩, he⟩ := h
  apply existsUnique_lift_immersion
  obtain ⟨v, rfl⟩ := exists_lift_openImmersion i w (hl.closedImage_mem_of_restrict i hV hm)
  change y.closedImage ∈ Set.range (reducedPullbackFst Y.map.hom i.hom)
  rw [reducedPullbackFst_range]
  refine ⟨(v.baseChange ambientIntegralInclusion).closedImage, ?_⟩
  have h1 : (v.baseChange ambientIntegralInclusion).map i = y.map Y.map :=
    (Object.Points.map_baseChange _ _ _).symm.trans hw
  exact congrArg Object.Points.closedImage h1

/-- (3.4): the part of the tube with label in an open subset is the tube of the restriction. -/
theorem relTwist_restrict (hS : TrivialAction S) (hV : TrivialAction V) (i : Morphism V S) [IsOpenImmersion i.hom]
    (c : ResidueChart S) (x : K0 S) :
    relTwist hV (c.restrict i hV) (K0.restrict i x) = KVF.restrictLabel i c hV (relTwist hS c x) := by
  have h : (relTwist hV (c.restrict i hV)).comp (K0.restrict i) = (KVF.restrictLabel i c hV).comp (relTwist hS c) := by
    refine K0.hom_ext fun Y => funext fun k => ?_
    change relTwist hV (c.restrict i hV) (K0.restrict i (K0.cls Y)) k =
      KLabelledVF.partialRelabel (c.restrictLabelMap i hV k) (relTwist hS c (K0.cls Y) (c.restrictParent i hV k))
    simp only [K0.restrict_cls, relTwist_cls, ← TwistedSet.cls_relabel]
    have hpull : (baseSet hV (c.restrict i hV) k).pullback (Y.restrict i).map =
        (((baseSet hS c (c.restrictParent i hV k)).pullback Y.map).relabel (c.restrictLabelMap i hV k)).pullback
          (commonImmersionLeft Y.map i) :=
      TwistedSet.ext (Set.ext fun ⟨y, σ⟩ => mem_pullback_baseSet_restrict hS hV i c Y k y σ)
    rw [hpull]
    exact TwistedSet.cls_pullback_of_bijective _ _ fun y σ h' => existsUnique_restrict_point hS hV i c Y k y σ h'
  exact DFunLike.congr_fun h x

end MotivicDuality.Section3
