import MotivicDualitySection3.TwistedSets
import MotivicDualitySection3.LabelTransfer
import MotivicDualitySection2.SmoothTubeGlobal

/-!
# The labelled set of integral points of the base (Section 3.1)

For a base `S` with trivial action and a residue chart, the points of `S` with an integral extension are partitioned by the
pieces of the chart and labelled by their residue points. Each part is a twisted set over `S`. The relative twisted class of a
variety over `S` is the class of its preimage.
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

variable {S T C : Object} {e : ℕ}

/-- An integral extension of a field-valued point is unique. -/
theorem integralExtension_unique {w w' : S.Points 𝒪U}
    (h : w.baseChange ambientIntegralInclusion = w'.baseChange ambientIntegralInclusion) : w = w' :=
  Object.Points.baseChange_injective (X := S) (O := 𝒪U) (K := VFU) h

/-- The points of `S` with an integral extension reducing to the piece `j`, with their residue labels. -/
def basePoints (c : ResidueChart S) (j : c.pres.index) : PointSet S (c.dim j) :=
  {p | ∃ w : S.Points 𝒪U, w.baseChange ambientIntegralInclusion = p.1 ∧ IsLabel c j w p.2}

theorem mem_basePoints_iff (c : ResidueChart S) (j : c.pres.index) (w : S.Points 𝒪U) (ρ) :
    (w.baseChange ambientIntegralInclusion, ρ) ∈ basePoints c j ↔ IsLabel c j w ρ := by
  constructor
  · rintro ⟨w', hw, h⟩
    exact integralExtension_unique hw ▸ h
  · exact fun h => ⟨w, rfl, h⟩

/-- The projection to a block of field coordinates together with all leading-term coordinates. -/
def blockMap {n m e : ℕ} (j : Fin m → Fin n) :
    SpecialTransformations.DefinableGeometry.Map (DefSet.univ (rawMixedSpace (M := 𝕌) n e) S_base.real)
      (DefSet.univ ((rawMixedSpace (M := 𝕌) m 0).prod (rawRVSpace e)) S_base.real) :=
  ((universalMixedCoordinateMap S_base.real j Fin.elim0).pair
    (universalProductSnd (rawVFSpace (M := 𝕌) n) (rawRVSpace e) S_base.real)).toUniv

theorem basePoints_definable_chart (c : ResidueChart S) (j : c.pres.index) {U : Object} {m : ℕ} {q : Fin m → ℚ}
    (hq : ∀ i, q i = 0) (u : Morphism U S) (f : Morphism U (rationalAffineObject q)) [IsClosedImmersion f.hom] :
    GDef (framed f (pull u (basePoints c j))) := by
  let a := Section2.embeddingCoordinates f
  let n := c.cover.n (c.chart j)
  have h1 : GDef {z : Mix (m + n) (c.dim j) | ((z.1 ∘ id, z.2 ∘ Fin.elim0) : Mix (m + n) 0) ∈
      (a.vfGraph c.cover u 0 (c.chart j)).carrier} :=
    GDef.coordPreimage (a.vfGraph c.cover u 0 (c.chart j)).definable id Fin.elim0
  have h2 : GDef {z : Mix (m + n) (c.dim j) | (((z.1 ∘ Fin.natAdd m, z.2 ∘ Fin.elim0) : Mix n 0), z.2) ∈
      {z : ((rawMixedSpace (M := 𝕌) n 0).prod (rawRVSpace (c.dim j))).Carrier |
        ∃ x : c.integralLocus j, x.val = z.1 ∧ (c.labelOf j x).val = z.2}} :=
    GammaGroundDefinable.preimage (c.labelOf j).graph_definable (blockMap (Fin.natAdd m))
  have hfr (x : U.Points VFU) : frame f x = a.coords 0 x (Section2.embeddingCoordinates_inChart f x) := by
    rw [Section2.embeddingCoordinates_coords]
    funext i
    change tPow (q i) * _ = _
    rw [hq, tPow_zero, one_mul]
  refine (GDef.coordImage (GammaGroundDefinable.inter h1 h2) (Fin.castAdd n) id).congr ?_
  intro z
  constructor
  · rintro ⟨y, ⟨⟨x, hx, hy, hl, hr⟩, ⟨v, hv, hρ⟩⟩, hz⟩
    obtain ⟨hv1, hv2⟩ := v.property
    let w := (c.cover.integralPointsEquiv (c.chart j)).symm ⟨v.val, hv1⟩
    have hw : c.cover.integralPointsEquiv (c.chart j) w = ⟨v.val, hv1⟩ := Equiv.apply_symm_apply _ _
    have hvw : v.val.1 = fun k => ((c.cover.coords (c.chart j) w.val w.property k : 𝒪U) : VFU) := by
      rw [← c.cover.integralPointsEquiv_coords (c.chart j) w, hw]
    have hmem : (c.cover.integralPointsEquiv (c.chart j) ⟨w.val, w.property⟩).val ∈ (c.integralLocus j).carrier := by
      rw [show (c.cover.integralPointsEquiv (c.chart j) ⟨w.val, w.property⟩).val = v.val from congrArg Subtype.val hw]
      exact v.property
    have hlab : IsLabel c j w.val y.2 := by
      refine (isLabel_iff c j w.val _).mpr ⟨w.property, hmem, ?_⟩
      rw [← hρ]
      exact congrArg (fun v => (c.labelOf j v).val) (Subtype.ext (congrArg Subtype.val hw).symm)
    have hgen : w.val.baseChange ambientIntegralInclusion = x.map u := by
      have hin := c.cover.inChart_baseChange (c.chart j) w.val w.property ambientIntegralInclusion
      refine congrArg Subtype.val (c.cover.coords_injective (c.chart j) (R := VFU)
        (a₁ := ⟨_, hin⟩) (a₂ := ⟨_, hy⟩) ?_)
      change c.cover.coords (c.chart j) _ hin = c.cover.coords (c.chart j) _ hy
      rw [c.cover.coords_baseChange, ← hr]
      exact hvw.symm.trans (congrArg Prod.fst hv)
    refine ⟨(x, y.2), ⟨w.val, hgen, hlab⟩, hz.symm.trans (Prod.ext ?_ rfl)⟩
    change y.1 ∘ Fin.castAdd n = frame f x
    rw [hfr]
    exact hl
  · rintro ⟨⟨x, ρ⟩, ⟨w, hw, hlab⟩, rfl⟩
    replace hw : w.baseChange ambientIntegralInclusion = x.map u := hw
    replace hlab : IsLabel c j w ρ := hlab
    obtain ⟨hin, hmem, hρ⟩ := (isLabel_iff c j w ρ).mp hlab
    have hin' : c.cover.InChart (c.chart j) (x.map u) := by
      rw [← hw]
      exact c.cover.inChart_baseChange (c.chart j) w hin ambientIntegralInclusion
    refine ⟨(Fin.append (frame f x) (c.cover.coords (c.chart j) (x.map u) hin'), ρ), ⟨⟨x, Section2.embeddingCoordinates_inChart f x, hin', ?_, ?_⟩,
      ⟨⟨_, hmem⟩, ?_, hρ.symm⟩⟩, Prod.ext (append_comp_left _ _) rfl⟩
    · exact (append_comp_left _ _).trans (hfr x)
    · exact append_comp_right _ _
    · refine Prod.ext ?_ (Subsingleton.elim _ _)
      refine (c.cover.integralPointsEquiv_coords (c.chart j) ⟨w, hin⟩).trans (Eq.trans ?_ (append_comp_right _ _).symm)
      have hc (y : S.Points VFU) (hy : c.cover.InChart (c.chart j) y) (h : y = x.map u) :
          c.cover.coords (c.chart j) y hy = c.cover.coords (c.chart j) (x.map u) hin' := by
        subst h
        rfl
      exact (c.cover.coords_baseChange (c.chart j) w hin ambientIntegralInclusion).symm.trans (hc _ _ hw)

attribute [local instance] TubePresentation.fintype

/-- The labelled integral points of a base with trivial action are definable in framed coordinates. -/
theorem basePoints_tame (hS : TrivialAction S) (c : ResidueChart S) (j : c.pres.index) : IsTame (basePoints c j) := by
  obtain ⟨P, hP⟩ := exists_tubePresentation_zero_weights S hS
  have hcl := P.emb_closed
  have hop := P.incl_openImmersion
  refine isTame_of_cover (fun α => ⟨P.U α, P.incl α, P.m α, P.q α, P.emb α, hcl α⟩) _ ?_ ?_
  · intro x ρ _
    obtain ⟨α, ⟨y, _, hy⟩, _⟩ := P.partition x.closedImage
    exact ⟨α, (existsUnique_lift_immersion (P.incl α) x ⟨y, hy⟩).exists⟩
  · intro α
    refine basePoints_definable_chart c j (fun i => ?_) (P.incl α) (P.emb α)
    rw [P.hb, hP]
    simp

/-- The labelled integral points of the base over a piece of a residue chart, as a twisted set. -/
def baseSet (hS : TrivialAction S) (c : ResidueChart S) (j : c.pres.index) :
    TwistedSet S (c.labels j).toGammaGroundDefSet where
  graph := basePoints c j
  functional := by
    rintro x ρ σ ⟨w, hw, h⟩ ⟨w', hw', h'⟩
    obtain rfl := integralExtension_unique (hw.trans hw'.symm)
    exact h.unique h'
  mem_label := by
    rintro x ρ ⟨w, _, h⟩
    exact h.mem_labels
  tame := basePoints_tame hS c j

end MotivicDuality.Section3
