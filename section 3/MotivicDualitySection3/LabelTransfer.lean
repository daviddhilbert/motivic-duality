import MotivicDualitySection3.ResidueLabels

/-!
# Transfer of residue labels (Section 3.1)

The label of an integral point of the base in a residue chart is the leading term of the coordinates of its residue point.
Labels are compatible with morphisms of the base, with restriction to an immersed subvariety, and with products.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4

attribute [local instance] chartAlgebra Object.reduced

variable {S T C : Object} {e e' : ℕ}

open private aeval_ambientIntegralInclusion from MotivicDualitySection2.VarietyPoints
open private ResidueChart.labelHom ResidueChart.labelSpacePoint_chart_hom from MotivicDualitySection2.ResidueCharts

/-- On a piece of a residue chart, the label polynomials are the coordinates of the label immersion. -/
theorem labelPoint_eq (c : ResidueChart S) (j : c.pres.index) {R : Type} [CommRing R] [Algebra ℂ R]
    (x : S.Points R) (hx : c.cover.InChart (c.chart j) x) (y : (c.pres.piece j).Points R)
    (hy : y.map (c.pres.inclusion j) = x) :
    labelSpacePoint (fun l => MvPolynomial.aeval (c.cover.coords (c.chart j) x hx) (c.fn j l)) = y.map (c.emb j) := by
  apply Object.Points.ext
  rw [ResidueChart.labelSpacePoint_chart_hom]
  have h : Spec.map (CommRingCat.ofHom (c.cover.eval (c.chart j) x hx).toRingHom) =
      y.hom ≫ residueChartLift c.cover (c.chart j) (c.pres.inclusion j).hom (c.sub_chart j) := by
    apply (cancel_mono (c.cover.affine (c.chart j)).fromSpec).mp
    rw [c.cover.eval_spec, Category.assoc, residueChartLift_fac]
    exact (congrArg Object.Points.hom hy).symm
  rw [h, Category.assoc]
  exact congrArg (y.hom ≫ ·) (c.emb_coords j)

/-- The tuple `ρ` is the label of the integral point `w` on the piece `j` of a residue chart. -/
def IsLabel (c : ResidueChart S) (j : c.pres.index) (w : S.Points 𝒪U) (ρ : Fin (c.dim j) → RV0U) : Prop :=
  ∃ y : (c.pres.piece j).Points KU, y.map (c.pres.inclusion j) = reduceLocalPoint w ∧
    ρ = resRV (labelSpaceCoords (y.map (c.emb j)))

namespace IsLabel

variable {c : ResidueChart S} {j : c.pres.index} {w : S.Points 𝒪U} {ρ σ : Fin (c.dim j) → RV0U}

theorem unique (h : IsLabel c j w ρ) (h' : IsLabel c j w σ) : ρ = σ := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨z, hz, rfl⟩ := h'
  have := c.pres.immersion j
  obtain rfl := points_map_injective (c.pres.inclusion j) (hy.trans hz.symm)
  rfl

theorem closedImage_mem (h : IsLabel c j w ρ) : w.closedImage ∈ Set.range (c.pres.inclusion j).hom := by
  obtain ⟨y, hy, -⟩ := h
  rw [← reduceLocalPoint_closedImage w, ← hy]
  exact ⟨y.closedImage, rfl⟩

theorem coords_ne_zero (c : ResidueChart S) (j : c.pres.index) (y : (c.pres.piece j).Points KU) (l) :
    labelSpaceCoords (y.map (c.emb j)) l ≠ 0 :=
  Section3.coords_ne_zero _ (c.image_subset_torusLocus j ⟨y.closedImage, rfl⟩) l

end IsLabel

theorem exists_isLabel_iff (c : ResidueChart S) (j : c.pres.index) (w : S.Points 𝒪U) :
    (∃ ρ, IsLabel c j w ρ) ↔ w.closedImage ∈ Set.range (c.pres.inclusion j).hom := by
  refine ⟨fun ⟨_, h⟩ => h.closedImage_mem, fun h => ?_⟩
  have := c.pres.immersion j
  obtain ⟨y, hy, -⟩ := existsUnique_lift_immersion (c.pres.inclusion j) (reduceLocalPoint w)
    (by rw [reduceLocalPoint_closedImage]; exact h)
  exact ⟨_, y, hy, rfl⟩

/-- Every integral point has a label on exactly one piece. -/
theorem existsUnique_piece (c : ResidueChart S) (w : S.Points 𝒪U) : ∃! j, ∃ ρ, IsLabel c j w ρ := by
  simp only [exists_isLabel_iff]
  exact (c.pres.partition w.closedImage).mp trivial

/-- The label is the value of the definable residue label map of the chart. -/
theorem isLabel_labelOf (c : ResidueChart S) (j : c.pres.index) (w : S.Points 𝒪U)
    (hx : c.cover.InChart (c.chart j) w) (h : w.closedImage ∈ Set.range (c.pres.inclusion j).hom) :
    IsLabel c j w (c.labelOf j ⟨(c.cover.integralPointsEquiv (c.chart j) ⟨w, hx⟩).val,
      (c.mem_integralLocus_iff j w hx).mpr h⟩).val := by
  obtain ⟨_, y, hy, -⟩ := (exists_isLabel_iff c j w).mpr h
  refine ⟨y, hy, ?_⟩
  let q := IsScalarTower.toAlgHom ℂ 𝒪U KU
  let a : Fin (c.dim j) → 𝒪U := fun l => MvPolynomial.aeval (c.cover.coords (c.chart j) w hx) (c.fn j l)
  have hq : labelSpaceCoords (y.map (c.emb j)) = fun l => IsLocalRing.residue 𝒪U (a l) := by
    rw [← labelPoint_eq c j (reduceLocalPoint w) (c.cover.inChart_baseChange _ w hx q) y hy, labelSpaceCoords_point]
    funext l
    change MvPolynomial.aeval (c.cover.coords (c.chart j) (w.baseChange q) _) (c.fn j l) = q (a l)
    rw [c.cover.coords_baseChange]
    exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  have hu (l) : IsUnit (a l) :=
    isUnit_of_residue_ne_zero (by rw [← congrFun hq l]; exact IsLabel.coords_ne_zero c j y l)
  rw [hq, resRV_residue a hu, c.labelOf_apply]
  funext l
  rw [c.cover.integralPointsEquiv_coords, aeval_ambientIntegralInclusion]
  rfl

theorem isLabel_iff (c : ResidueChart S) (j : c.pres.index) (w : S.Points 𝒪U) (ρ : Fin (c.dim j) → RV0U) :
    IsLabel c j w ρ ↔ ∃ (hx : c.cover.InChart (c.chart j) w)
      (h : (c.cover.integralPointsEquiv (c.chart j) ⟨w, hx⟩).val ∈ (c.integralLocus j).carrier),
      ρ = (c.labelOf j ⟨_, h⟩).val := by
  constructor
  · intro h
    have hx : c.cover.InChart (c.chart j) w :=
      (c.cover.inChart_iff_closedImage _ _).mpr (c.sub_chart j h.closedImage_mem)
    exact ⟨hx, (c.mem_integralLocus_iff j w hx).mpr h.closedImage_mem, h.unique (isLabel_labelOf c j w hx h.closedImage_mem)⟩
  · rintro ⟨hx, h, hρ⟩
    exact hρ ▸ isLabel_labelOf c j w hx ((c.mem_integralLocus_iff j w hx).mp h)

theorem IsLabel.mem_labels {c : ResidueChart S} {j : c.pres.index} {w : S.Points 𝒪U} {ρ : Fin (c.dim j) → RV0U}
    (h : IsLabel c j w ρ) : ρ ∈ (c.labels j).carrier := by
  obtain ⟨_, hm, hρ⟩ := (isLabel_iff c j w ρ).mp h
  exact hρ ▸ (c.labelOf j ⟨_, hm⟩).property

section Relabel

variable {c : ResidueChart S} {d : ResidueChart T} {j : c.pres.index} {k : d.pres.index} {w : S.Points 𝒪U}
  {ρ : Fin (c.dim j) → RV0U}

theorem reduceLocalPoint_map (w : S.Points 𝒪U) (f : Morphism S T) :
    reduceLocalPoint (w.map f) = (reduceLocalPoint w).map f :=
  Object.Points.map_baseChange _ _ _

/-- The label map of a morphism of the base sends the label of a point to the label of its image. -/
theorem IsLabel.relabel (f : Morphism S T) {σ : Fin (d.dim k) → RV0U} (h : IsLabel c j w ρ) (h' : IsLabel d k (w.map f) σ) :
    ∃ hρ : ρ ∈ (ResidueChart.relabelDomain (.ofMorphism f) c d j k).carrier,
      (ResidueChart.relabelLabels (.ofMorphism f) c d j k ⟨ρ, hρ⟩).val = σ := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨z, hz, rfl⟩ := h'
  have hyz : (y.map (c.pres.inclusion j)).map f = z.map (d.pres.inclusion k) := by
    rw [hy, hz, reduceLocalPoint_map]
  let g := PiecewiseMorphism.ofMorphism f
  obtain ⟨v, ⟨hv1, hv2⟩, -⟩ := existsUnique_pullbackPoint (c.pres.inclusion j) (g.inclusion PUnit.unit) y
    (y.map (c.pres.inclusion j)) (Object.Points.map_id _).symm
  obtain ⟨u, ⟨hu1, hu2⟩, -⟩ := existsUnique_pullbackPoint
    ((g.map PUnit.unit).comp (pullbackSnd (c.pres.inclusion j) (g.inclusion PUnit.unit))) (d.pres.inclusion k) v z (by
      rw [← hyz, ← hv2]
      exact (Object.Points.map_comp _ _ _).symm)
  let m := ResidueChart.relabelMap g c d j k
  have h1 : u.map (m.inclusion PUnit.unit) = y.map (c.emb j) := by
    change u.map ((c.emb j).comp ((pullbackFst (c.pres.inclusion j) (g.inclusion PUnit.unit)).comp
      (pullbackFst ((g.map PUnit.unit).comp (pullbackSnd (c.pres.inclusion j) (g.inclusion PUnit.unit)))
        (d.pres.inclusion k)))) = _
    rw [← Object.Points.map_comp, ← Object.Points.map_comp, hu1, hv1]
  have h2 : u.map (m.map PUnit.unit) = z.map (d.emb k) := by
    change u.map ((d.emb k).comp (pullbackSnd ((g.map PUnit.unit).comp
      (pullbackSnd (c.pres.inclusion j) (g.inclusion PUnit.unit))) (d.pres.inclusion k))) = _
    rw [← Object.Points.map_comp, hu2]
  have hmem : resRV (labelSpaceCoords (u.map (m.inclusion PUnit.unit))) ∈
      (ResidueChart.relabelDomain g c d j k).carrier := by
    refine (resRV_mem_resPoints_iff _ _ _ _ ?_).mpr (m.contained PUnit.unit ⟨u.closedImage, rfl⟩)
    rw [h1]
    exact IsLabel.coords_ne_zero c j y
  have h3 := resMap_resRV _ _ (d.image_constructible k) (d.image_subset_torusLocus k) m (ResidueChart.relabelMap_mem g c d j k) PUnit.unit u hmem
  rw [h2] at h3
  have key (a : Fin (c.dim j) → RV0U) (ha : resRV (labelSpaceCoords (u.map (m.inclusion PUnit.unit))) = a) :
      ∃ hρ : a ∈ (ResidueChart.relabelDomain g c d j k).carrier,
        (ResidueChart.relabelLabels g c d j k ⟨a, hρ⟩).val = resRV (labelSpaceCoords (z.map (d.emb k))) := by
    subst ha
    exact ⟨hmem, h3⟩
  exact key _ (by rw [h1])

/-- A label in the domain of the label map comes from a point whose image has a label on the target piece. -/
theorem IsLabel.exists_of_mem_relabelDomain (f : Morphism S T) (h : IsLabel c j w ρ)
    (hρ : ρ ∈ (ResidueChart.relabelDomain (.ofMorphism f) c d j k).carrier) : ∃ σ, IsLabel d k (w.map f) σ := by
  rw [exists_isLabel_iff]
  obtain ⟨y, hy, rfl⟩ := h
  have hc := (resRV_mem_resPoints_iff _ _ _ _ (IsLabel.coords_ne_zero c j y)).mp hρ
  obtain ⟨x, z, hx, -, hz⟩ := (ResidueChart.relabelMap_graph _ c d j k _ _).mp ⟨hc, rfl⟩
  have := c.emb_immersion j
  obtain rfl : x = y.closedImage := (c.emb j).hom.isEmbedding.injective hx
  refine ⟨z, ?_⟩
  rw [← hz, PiecewiseMorphism.pointMap_ofMorphism]
  change f.hom (y.map (c.pres.inclusion j)).closedImage = f.hom w.closedImage
  rw [hy, reduceLocalPoint_closedImage]

end Relabel

section Restrict

variable {c : ResidueChart S} {w : C.Points 𝒪U}

open private ResidueChart.restrictLabelPiecewise ResidueChart.restrictLabelPiecewise_mem from MotivicDualitySection2.BaseClasses

/-- Restriction of labels to an immersed subvariety. -/
theorem IsLabel.restrict (i : Morphism C S) [IsImmersion i.hom] (hC : TrivialAction C)
    {k : (c.restrict i hC).pres.index} {σ} (h : IsLabel (c.restrict i hC) k w σ) :
    ∃ (ρ : Fin (c.dim (c.restrictParent i hC k)) → RV0U) (_ : IsLabel c (c.restrictParent i hC k) (w.map i) ρ)
      (hρ : ρ ∈ (resPoints (c.restrictLabelLocus i hC k) (c.restrictLabelLocus_constructible i hC k)
        ((c.restrictLabelLocus_subset i hC k).trans (c.image_subset_torusLocus (c.restrictParent i hC k)))).carrier),
      (c.restrictLabelMap i hC k ⟨ρ, hρ⟩).val = σ := by
  obtain ⟨y, hy, rfl⟩ := h
  have hp : (y.map (c.restrictToParent i hC k)).map (c.pres.inclusion (c.restrictParent i hC k)) =
      reduceLocalPoint (w.map i) := by
    rw [reduceLocalPoint_map, ← hy, Object.Points.map_comp, Object.Points.map_comp]
    exact congrArg y.map (morphism_ext (c.restrictToParent_fac i hC k))
  refine ⟨resRV (labelSpaceCoords ((y.map (c.restrictToParent i hC k)).map (c.emb _))), ⟨_, hp, rfl⟩, ?_, ?_⟩
  · refine (resRV_mem_resPoints_iff _ _ _ _ (IsLabel.coords_ne_zero c _ _)).mpr ⟨y.closedImage, rfl⟩
  · exact resMap_resRV _ _ _ _ (ResidueChart.restrictLabelPiecewise c i hC k)
      (ResidueChart.restrictLabelPiecewise_mem c i hC k) PUnit.unit y _

/-- A label in the domain of restriction belongs to a point of the subvariety on that piece. -/
theorem IsLabel.exists_parent_point (i : Morphism C S) [IsImmersion i.hom] (hC : TrivialAction C)
    {k : (c.restrict i hC).pres.index} {ρ} {v : S.Points 𝒪U} (h : IsLabel c (c.restrictParent i hC k) v ρ)
    (hρ : ρ ∈ (resPoints (c.restrictLabelLocus i hC k) (c.restrictLabelLocus_constructible i hC k)
        ((c.restrictLabelLocus_subset i hC k).trans (c.image_subset_torusLocus (c.restrictParent i hC k)))).carrier) :
    ∃ z, i.hom (((c.restrict i hC).pres.inclusion k).hom z) = v.closedImage := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨z, hz⟩ := (resRV_mem_resPoints_iff _ _ _ _ (IsLabel.coords_ne_zero c _ y)).mp hρ
  have := c.emb_immersion (c.restrictParent i hC k)
  have hz' : (c.restrictToParent i hC k).hom z = y.closedImage := (c.emb _).hom.isEmbedding.injective hz
  refine ⟨z, ?_⟩
  have h1 := congrArg (fun f : ((c.restrict i hC).pres.piece k).scheme ⟶ S.scheme => f z) (c.restrictToParent_fac i hC k)
  refine h1.symm.trans ?_
  change (c.pres.inclusion _).hom ((c.restrictToParent i hC k).hom z) = _
  rw [hz']
  exact (congrArg Object.Points.closedImage hy).trans (reduceLocalPoint_closedImage _)

/-- An integral point whose label lies in the label locus of an immersed subvariety reduces to that subvariety. -/
theorem IsLabel.closedImage_mem_of_restrict (i : Morphism C S) [IsImmersion i.hom] (hC : TrivialAction C)
    {k : (c.restrict i hC).pres.index} {ρ} {v : S.Points 𝒪U} (h : IsLabel c (c.restrictParent i hC k) v ρ)
    (hρ : ρ ∈ (resPoints (c.restrictLabelLocus i hC k) (c.restrictLabelLocus_constructible i hC k)
        ((c.restrictLabelLocus_subset i hC k).trans (c.image_subset_torusLocus (c.restrictParent i hC k)))).carrier) :
    v.closedImage ∈ Set.range i.hom := by
  obtain ⟨z, hz⟩ := h.exists_parent_point i hC hρ
  exact ⟨_, hz⟩

/-- An integral point of the subvariety has a label in the restricted chart when its image has a label in the label locus. -/
theorem IsLabel.exists_of_mem_restrict (i : Morphism C S) [IsImmersion i.hom] (hC : TrivialAction C)
    {k : (c.restrict i hC).pres.index} {ρ} (h : IsLabel c (c.restrictParent i hC k) (w.map i) ρ)
    (hρ : ρ ∈ (resPoints (c.restrictLabelLocus i hC k) (c.restrictLabelLocus_constructible i hC k)
        ((c.restrictLabelLocus_subset i hC k).trans (c.image_subset_torusLocus (c.restrictParent i hC k)))).carrier) :
    ∃ σ, IsLabel (c.restrict i hC) k w σ := by
  rw [exists_isLabel_iff]
  obtain ⟨z, hz⟩ := h.exists_parent_point i hC hρ
  exact ⟨z, i.hom.isEmbedding.injective hz⟩

end Restrict

end MotivicDuality.Section3
