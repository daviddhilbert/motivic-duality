import MotivicDualitySection3.Duality

/-!
# The boundary visible in the tube (Section 3.3)

For the inclusion of the punctured line in the affine line, the realization over the affine line consists of the nonzero integral
elements, whereas the realization over the punctured line itself consists of the units. The nonzero elements of the maximal ideal are
the fibre over the origin, and they contribute the boundary term of the duality map.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

/-! ### The affine line, its origin and the punctured line -/

/-- The affine line with trivial action. -/
abbrev affineLine : Object := labelSpace 1

theorem affineLine_trivial : TrivialAction affineLine := labelSpace_trivial 1

/-- The coordinate of a point of the affine line. -/
def coordinate {R : Type} [CommRing R] [Algebra ℂ R] : affineLine.Points R ≃ R :=
  (affinePointsEquiv _ R).trans (Equiv.funUnique (Fin 1) R)

theorem coordinate_baseChange {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']
    (x : affineLine.Points R) (φ : R →ₐ[ℂ] R') : coordinate (x.baseChange φ) = φ (coordinate x) := by
  have : IsClosedImmersion (Morphism.id affineLine).hom := inferInstanceAs (IsClosedImmersion (𝟙 affineLine.scheme))
  let a := embeddingCoordinates (q := fun _ : Fin 1 => (0 : ℚ)) (Morphism.id affineLine)
  have h := a.coords_baseChange 0 x (embeddingCoordinates_inChart _ x) φ
  rw [embeddingCoordinates_coords] at h
  exact (congrFun h 0).trans (congrArg φ (congrFun (embeddingCoordinates_coords _ x) 0))

/-- The structure point of the point object with values in a ring. -/
def structurePoint (R : Type) [CommRing R] [Algebra ℂ R] : pt.Points R where
  hom := Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) ≫ inv pt.toC
  overC := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

theorem structurePoint_unique {R : Type} [CommRing R] [Algebra ℂ R] (x : pt.Points R) : x = structurePoint R := by
  apply Object.Points.ext
  apply (cancel_mono pt.toC).mp
  rw [x.overC, (structurePoint R).overC]

/-- The origin of the affine line. -/
def origin : Morphism pt affineLine where
  hom := pt.toC ≫ (coordinate.symm (0 : ℂ)).hom
  overC := by
    rw [Category.assoc, (coordinate.symm (0 : ℂ)).overC, Algebra.algebraMap_self]
    exact (congrArg (pt.toC ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)
  equivariant g := by
    rw [pt_trivial g, affineLine_trivial g]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem coordinate_origin {R : Type} [CommRing R] [Algebra ℂ R] (x : pt.Points R) : coordinate (x.map origin) = 0 := by
  have h : x.map origin = (coordinate.symm (0 : ℂ)).baseChange (Algebra.ofId ℂ R) := by
    rw [structurePoint_unique x]
    apply Object.Points.ext
    change (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) ≫ inv pt.toC) ≫ pt.toC ≫ _ = _
    rw [Category.assoc, IsIso.inv_hom_id_assoc]
    rfl
  rw [h, coordinate_baseChange, Equiv.apply_symm_apply, map_zero]

instance origin_closedImmersion : IsClosedImmersion origin.hom := by
  have : IsSeparated affineLine.toC := affineLine.separated
  have h : IsClosedImmersion (origin.hom ≫ affineLine.toC) := by
    rw [origin.overC]
    infer_instance
  exact IsClosedImmersion.of_comp origin.hom affineLine.toC

/-- A field-valued point of the affine line lies at the origin exactly when its coordinate vanishes. -/
theorem closedImage_mem_origin_iff {K : Type} [Field K] [Algebra ℂ K] (x : affineLine.Points K) :
    x.closedImage ∈ Set.range origin.hom ↔ coordinate x = 0 := by
  constructor
  · intro h
    obtain ⟨y, rfl, -⟩ := existsUnique_lift_immersion origin x h
    exact coordinate_origin y
  · intro h
    have hx : x = (structurePoint K).map origin := coordinate.injective (h.trans (coordinate_origin _).symm)
    rw [hx]
    exact ⟨_, rfl⟩

/-- The complement of the origin. -/
def puncturedOpen : affineLine.scheme.Opens := ⟨(Set.range origin.hom)ᶜ, origin.hom.isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- The punctured line. -/
def puncturedLine : Object :=
  have := affineLine.reduced
  invariantImmersedObject affineLine puncturedOpen.ι (affineLine_trivial.invariant _)

/-- The inclusion of the punctured line in the affine line. -/
def puncturedInclusion : Morphism puncturedLine affineLine :=
  have := affineLine.reduced
  invariantImmersedInclusion affineLine puncturedOpen.ι (affineLine_trivial.invariant _)

instance puncturedInclusion_open : IsOpenImmersion puncturedInclusion.hom :=
  inferInstanceAs (IsOpenImmersion puncturedOpen.ι)

theorem range_puncturedInclusion : Set.range puncturedInclusion.hom = (Set.range origin.hom)ᶜ :=
  puncturedOpen.range_ι

/-- The coordinate identifies the field-valued points of the punctured line with the nonzero elements. -/
theorem range_coordinate_punctured {K : Type} [Field K] [Algebra ℂ K] :
    Set.range (fun x : puncturedLine.Points K => coordinate (x.map puncturedInclusion)) = {a | a ≠ 0} := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩ h
    have h1 := (closedImage_mem_origin_iff _).mpr h
    exact (range_puncturedInclusion.subset ⟨x.closedImage, rfl⟩) h1
  · intro ha
    have h : (coordinate.symm a).closedImage ∈ Set.range puncturedInclusion.hom := by
      rw [range_puncturedInclusion]
      intro h
      exact ha ((Equiv.apply_symm_apply _ _).symm.trans ((closedImage_mem_origin_iff _).mp h))
    obtain ⟨x, hx⟩ := exists_lift_openImmersion puncturedInclusion _ h
    exact ⟨x, by change coordinate (x.map _) = a; rw [hx, Equiv.apply_symm_apply]⟩

/-- The closed point of an integral point of the affine line is the origin exactly when its coordinate lies in the maximal ideal. -/
theorem closedImage_mem_origin_iff_integral (w : affineLine.Points 𝒪U) :
    w.closedImage ∈ Set.range origin.hom ↔ coordinate w ∈ IsLocalRing.maximalIdeal 𝒪U := by
  rw [← reduceLocalPoint_closedImage w, closedImage_mem_origin_iff]
  have h : coordinate (reduceLocalPoint w) = IsLocalRing.residue 𝒪U (coordinate w) := coordinate_baseChange w _
  rw [h, IsLocalRing.residue_eq_zero_iff]

/-- The punctured line has trivial action. -/
theorem puncturedLine_trivial : TrivialAction puncturedLine := by
  intro η
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  rw [← cancel_mono puncturedInclusion.hom]
  have h := puncturedInclusion.equivariant η
  rw [affineLine_trivial η] at h
  exact h.trans ((Category.comp_id _).trans (Category.id_comp _).symm)

/-! ### The realizations over the two bases -/

/-- The underlying set of points of the realization `T_S(Y)`. -/
def realization {S Y : Object} (hS : TrivialAction S) (c : ResidueChart S) (p : Morphism Y S) : Set (Y.Points VFU) :=
  {x | ∃ j ρ, (x, ρ) ∈ ((baseSet hS c j).pullback p).graph}

/-- The realization consists of the points whose image in the base is integral, as in (3.2). -/
theorem mem_realization_iff {S Y : Object} (hS : TrivialAction S) (c : ResidueChart S) (p : Morphism Y S) (x : Y.Points VFU) :
    x ∈ realization hS c p ↔ ∃ w : S.Points 𝒪U, w.baseChange ambientIntegralInclusion = x.map p := by
  constructor
  · rintro ⟨j, ρ, w, hw, _⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    obtain ⟨j, ⟨ρ, h⟩, _⟩ := existsUnique_piece c w
    exact ⟨j, ρ, w, hw, h⟩

/-- Integrality over the source of a map of bases implies integrality over its target. For a proper map the two realizations are equal, by
(3.3); in general the second is larger. -/
theorem realization_subset {S T Y : Object} (hS : TrivialAction S) (hT : TrivialAction T) (c : ResidueChart S) (d : ResidueChart T)
    (g : Morphism S T) (p : Morphism Y S) : realization hS c p ⊆ realization hT d (g.comp p) := by
  intro x hx
  obtain ⟨w, hw⟩ := (mem_realization_iff _ _ _ _).mp hx
  refine (mem_realization_iff _ _ _ _).mpr ⟨w.map g, ?_⟩
  rw [Object.Points.map_baseChange, hw, Object.Points.map_comp]

/-- Over the affine line the realization of the punctured line consists of the nonzero integral elements. -/
theorem realization_punctured_over_line (c : ResidueChart affineLine) :
    (fun x : puncturedLine.Points VFU => coordinate (x.map puncturedInclusion)) ''
      realization affineLine_trivial c puncturedInclusion = {a | a ≠ 0 ∧ ∃ u : 𝒪U, (u : VFU) = a} := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := (mem_realization_iff _ _ _ _).mp hx
    refine ⟨range_coordinate_punctured.subset ⟨x, rfl⟩, coordinate w, ?_⟩
    change _ = coordinate (x.map puncturedInclusion)
    rw [← hw, coordinate_baseChange]
    rfl
  · rintro ⟨ha, u, rfl⟩
    obtain ⟨x, hx⟩ := range_coordinate_punctured.symm.subset ha
    refine ⟨x, (mem_realization_iff _ _ _ _).mpr ⟨coordinate.symm u, coordinate.injective ?_⟩, hx⟩
    rw [coordinate_baseChange, Equiv.apply_symm_apply]
    exact hx.symm

/-- Over itself the realization of the punctured line consists of the units. -/
theorem realization_punctured (d : ResidueChart puncturedLine) :
    (fun x : puncturedLine.Points VFU => coordinate (x.map puncturedInclusion)) ''
      realization puncturedLine_trivial d (Morphism.id puncturedLine) = {a | ∃ u : 𝒪U, IsUnit u ∧ (u : VFU) = a} := by
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := (mem_realization_iff _ _ _ _).mp hx
    rw [Object.Points.map_id] at hw
    refine ⟨coordinate (w.map puncturedInclusion), ?_, ?_⟩
    · by_contra hu
      have h1 := (closedImage_mem_origin_iff_integral (w.map puncturedInclusion)).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hu)
      exact (range_puncturedInclusion.subset ⟨w.closedImage, rfl⟩) h1
    · change _ = coordinate (x.map puncturedInclusion)
      rw [← hw, ← Object.Points.map_baseChange, coordinate_baseChange]
      rfl
  · rintro ⟨u, hu, rfl⟩
    have h : (coordinate.symm u).closedImage ∈ Set.range puncturedInclusion.hom := by
      rw [range_puncturedInclusion]
      intro h
      have h1 := (closedImage_mem_origin_iff_integral _).mp h
      rw [Equiv.apply_symm_apply, IsLocalRing.mem_maximalIdeal] at h1
      exact h1 hu
    obtain ⟨w, hw⟩ := exists_lift_openImmersion puncturedInclusion _ h
    refine ⟨w.baseChange ambientIntegralInclusion, (mem_realization_iff _ _ _ _).mpr ⟨w, (Object.Points.map_id _).symm⟩, ?_⟩
    change coordinate ((w.baseChange ambientIntegralInclusion).map puncturedInclusion) = _
    rw [← Object.Points.map_baseChange, hw, coordinate_baseChange, Equiv.apply_symm_apply]
    rfl

/-- The uniformizer `t` lies in the maximal ideal. -/
theorem one_lt_value_twistUniformizer : 1 < SpecialTransformations.Section3.Values.vfValueHom twistUniformizer :=
  DiamondIntegral.Section8.PuiseuxValues.one_lt_uniformizerValue DiamondIntegral.Section8.Closed.ambient

/-- The realization of the punctured line over the affine line is strictly larger than the realization over itself: it contains the
point with coordinate `t`. -/
theorem realization_punctured_ssubset (c : ResidueChart affineLine) (d : ResidueChart puncturedLine) :
    realization puncturedLine_trivial d (Morphism.id puncturedLine) ⊂ realization affineLine_trivial c puncturedInclusion := by
  have h1 := realization_subset puncturedLine_trivial affineLine_trivial d c puncturedInclusion (Morphism.id puncturedLine)
  have h2 : puncturedInclusion.comp (Morphism.id puncturedLine) = puncturedInclusion := morphism_ext (Category.id_comp _)
  rw [h2] at h1
  refine h1.ssubset_of_ne fun he => ?_
  have h3 := (realization_punctured d).symm.trans ((congrArg _ he).trans (realization_punctured_over_line c))
  let u : 𝒪U := ⟨twistUniformizer, (mem_𝒪U_iff _).mpr one_lt_value_twistUniformizer.le⟩
  have hu : u ∈ IsLocalRing.maximalIdeal 𝒪U := (mem_maximalIdeal_𝒪U_iff u).mpr one_lt_value_twistUniformizer
  obtain ⟨v, hv, hvu⟩ := h3.symm.subset ⟨twistUniformizer_ne_zero, u, rfl⟩
  have h4 : v = u := Subtype.ext hvu
  exact (IsLocalRing.mem_maximalIdeal u).mp hu (h4 ▸ hv)

/-- The part of the realization over the affine line with label the origin consists of the nonzero elements of the maximal ideal. -/
theorem realization_punctured_over_origin (c : ResidueChart affineLine) :
    {a : VFU | ∃ x : puncturedLine.Points VFU, coordinate (x.map puncturedInclusion) = a ∧
        ∃ j ρ, ∃ w : affineLine.Points 𝒪U, w.baseChange ambientIntegralInclusion = x.map puncturedInclusion ∧
          IsLabel c j w ρ ∧ w.closedImage ∈ Set.range origin.hom} =
      {a | a ≠ 0 ∧ ∃ u ∈ IsLocalRing.maximalIdeal 𝒪U, (u : VFU) = a} := by
  ext a
  constructor
  · rintro ⟨x, rfl, _, _, w, hw, _, ho⟩
    refine ⟨range_coordinate_punctured.subset ⟨x, rfl⟩, coordinate w, (closedImage_mem_origin_iff_integral w).mp ho, ?_⟩
    rw [← hw, coordinate_baseChange]
    rfl
  · rintro ⟨ha, u, hu, rfl⟩
    obtain ⟨x, hx⟩ := range_coordinate_punctured.symm.subset ha
    obtain ⟨j, ⟨ρ, h⟩, _⟩ := existsUnique_piece c (coordinate.symm u)
    refine ⟨x, hx, j, ρ, coordinate.symm u, coordinate.injective ?_, h, ?_⟩
    · rw [coordinate_baseChange, Equiv.apply_symm_apply]
      exact hx.symm
    · rw [closedImage_mem_origin_iff_integral, Equiv.apply_symm_apply]
      exact hu

/-! ### The duality map on the punctured line -/

instance affineLine_smooth : SmoothOfRelativeDimension 1 affineLine.toC := by
  change SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 1) ℂ))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  change RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap ℂ (MvPolynomial (Fin 1) ℂ))
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  infer_instance

/-- The class of the affine line over itself. -/
abbrev lineClass : RS affineLine := RS.cls ⟨affineLine, Morphism.id affineLine⟩

/-- The class of the origin over the affine line. -/
abbrev originClass : RS affineLine := RS.cls ⟨pt, origin⟩

/-- The class of the punctured line over the affine line. -/
abbrev puncturedClass : RS affineLine := RS.cls ⟨puncturedLine, puncturedInclusion⟩

theorem lineClass_eq : lineClass = originClass + puncturedClass := by
  have h := K0.cls_scissor (B := affineLine) ⟨affineLine, Morphism.id affineLine⟩ pt puncturedLine origin puncturedInclusion
    inferInstance inferInstance range_puncturedInclusion
  have h1 : (Morphism.id affineLine).comp origin = origin := morphism_ext (Category.comp_id _)
  have h2 : (Morphism.id affineLine).comp puncturedInclusion = puncturedInclusion := morphism_ext (Category.comp_id _)
  change K0.cls _ = K0.cls ⟨pt, (Morphism.id affineLine).comp origin⟩ +
    K0.cls ⟨puncturedLine, (Morphism.id affineLine).comp puncturedInclusion⟩ at h
  rw [h1, h2] at h
  exact (congrArg (RS.ofK0 affineLine) h).trans (map_add _ _ _)

theorem relDuality_lineClass : relDuality affineLine_trivial lineClass = (↑(Lunit⁻¹) : Rloc) • lineClass := by
  have : IsProper (Morphism.id affineLine).hom := inferInstanceAs (IsProper (𝟙 affineLine.scheme))
  have h := relDuality_smoothProper affineLine_trivial (Morphism.id affineLine) 1
  rwa [pow_one] at h

theorem relDuality_originClass : relDuality affineLine_trivial originClass = originClass := by
  have h := relDuality_smoothProper affineLine_trivial origin 0
  rwa [pow_zero, Units.val_one, one_smul] at h

/-- If the source is required to be integral, the realization of the punctured line over itself, relabelled by the affine line, has the
geometric volume `𝕃⁻¹ [𝔾ₘ → 𝔸¹]`, without the boundary term at the origin. -/
theorem volG_relabel_punctured (c : ResidueChart affineLine) (d : ResidueChart puncturedLine) :
    volG c (KVF.relabel puncturedInclusion d c
      (relTwist puncturedLine_trivial d (K0.cls ⟨puncturedLine, Morphism.id puncturedLine⟩))) =
        (↑(Lunit⁻¹) : Rloc) • puncturedClass := by
  have : IsProper (Morphism.id puncturedLine).hom := inferInstanceAs (IsProper (𝟙 puncturedLine.scheme))
  have : SmoothOfRelativeDimension 1 puncturedLine.toC := by
    rw [← puncturedInclusion.overC, ← Nat.zero_add 1]
    exact inferInstance
  have h := DFunLike.congr_fun (volG_relabel puncturedInclusion d c)
    (relTwist puncturedLine_trivial d (K0.cls ⟨puncturedLine, Morphism.id puncturedLine⟩))
  have h1 := volG_relTwist_proper (Morphism.id puncturedLine) d puncturedLine_trivial 1
  have h2 : puncturedInclusion.comp (Morphism.id puncturedLine) = puncturedInclusion := morphism_ext (Category.id_comp _)
  refine h.trans ((congrArg (RS.push puncturedInclusion) h1).trans ?_)
  rw [map_smul, pow_one]
  congr 1
  exact (RS.push_ofK0 _ _).trans (congrArg (fun f => RS.ofK0 affineLine (K0.cls ⟨puncturedLine, f⟩)) h2)

/-- The duality map on the punctured line over the affine line, second form. -/
theorem relDuality_puncturedClass :
    relDuality affineLine_trivial puncturedClass = (↑(Lunit⁻¹) : Rloc) • lineClass - originClass := by
  have h : puncturedClass = lineClass - originClass := by rw [lineClass_eq, add_sub_cancel_left]
  rw [h, map_sub, relDuality_lineClass, relDuality_originClass]

/-- The duality map on the punctured line over the affine line, with the boundary term at the origin. -/
theorem relDuality_puncturedClass_boundary :
    relDuality affineLine_trivial puncturedClass =
      (↑(Lunit⁻¹) : Rloc) • puncturedClass + ((↑(Lunit⁻¹) : Rloc) - 1) • originClass := by
  rw [relDuality_puncturedClass, lineClass_eq, smul_add, sub_smul, one_smul]
  abel

/-- The fibre of the realization over the origin has geometric volume `𝕃⁻¹ - 1`. -/
theorem volG_punctured_over_origin (c : ResidueChart affineLine) :
    RS.ptEquiv (volG (c.restrict origin pt_trivial) (KVF.restrictLabel origin c pt_trivial
      (relTwist affineLine_trivial c (K0.cls ⟨puncturedLine, puncturedInclusion⟩)))) = (↑(Lunit⁻¹) : Rloc) - 1 := by
  have h1 := DFunLike.congr_fun (volG_restrictLabel origin c pt_trivial)
    (relTwist affineLine_trivial c (K0.cls ⟨puncturedLine, puncturedInclusion⟩))
  change volG _ (KVF.restrictLabel _ _ _ _) = RS.restrict origin (volG c _) at h1
  rw [h1, ← relDuality_ofK0]
  change RS.ptEquiv (RS.restrict origin (relDuality affineLine_trivial puncturedClass)) = _
  have h0 : RS.restrict origin puncturedClass = 0 := by
    have h : puncturedClass = RS.push puncturedInclusion (RS.cls ⟨puncturedLine, Morphism.id puncturedLine⟩) := by
      rw [RS.push_cls]
      exact congrArg (fun f => RS.cls (B := affineLine) ⟨puncturedLine, f⟩) (morphism_ext (Category.id_comp _)).symm
    rw [h]
    exact RS.restrict_push_disjoint _ _ (by rw [range_puncturedInclusion]; exact disjoint_compl_right) _
  have hp : RS.restrict origin originClass = RS.cls (Rel.toPt pt) := by
    have h : originClass = RS.push origin (RS.cls (Rel.toPt pt)) := by
      rw [RS.push_cls]
      refine congrArg (fun f => RS.cls (B := affineLine) ⟨pt, f⟩) (morphism_ext ?_)
      have hi : (Rel.toPt pt).map.hom = 𝟙 pt.scheme :=
        (cancel_mono pt.toC).mp (((Rel.toPt pt).map.overC).trans (Category.id_comp _).symm)
      change origin.hom = (Rel.toPt pt).map.hom ≫ origin.hom
      rw [hi]
      exact (Category.id_comp _).symm
    rw [h, RS.restrict_push_self]
  rw [relDuality_puncturedClass_boundary, map_add, map_smul, map_smul, h0, hp, smul_zero, zero_add, map_smul, RS.ptEquiv_pt,
    smul_eq_mul, mul_one]

end MotivicDuality.Section3
