import MotivicDualitySection5.Boundaries
import MotivicDualitySection3.PuncturedLine

/-!
# The basic puncture

The pair of the punctured line in the affine line and of the origin. The refined boundary class of the identity of the punctured line is
`P`, so its normalized boundary is `1`. No hypothesis from the literature is used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section5

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

/-- The pair `𝔾ₘ ⊂ 𝔸¹`, with the origin as closed part. -/
def puncture : OpenClosedPair affineLine puncturedLine pt where
  j := puncturedInclusion
  i := origin
  trivial := affineLine_trivial
  isOpenImmersion := inferInstance
  isClosedImmersion := inferInstance
  range_j := range_puncturedInclusion

/-- The class `β` of the identity of the punctured line. -/
abbrev punctureUnit : RS puncturedLine := RS.cls ⟨puncturedLine, Morphism.id puncturedLine⟩

/-- The class of the identity of the point. -/
abbrev pointUnit : RS pt := RS.cls (Rel.toPt pt)

instance puncturedLine_smooth : SmoothOfRelativeDimension 1 puncturedLine.toC := by
  rw [← puncturedInclusion.overC, ← Nat.zero_add 1]
  exact inferInstance

theorem puncture_push_j_eq : RS.push puncture.j punctureUnit = puncturedClass := by
  rw [RS.push_cls]
  exact congrArg (fun f => RS.cls (B := affineLine) ⟨puncturedLine, f⟩) (morphism_ext (Category.id_comp _))

/-- `j_! β = [𝔸¹] - [0]`. -/
theorem puncture_push_j : RS.push puncture.j punctureUnit = lineClass - originClass := by
  rw [puncture_push_j_eq, lineClass_eq, add_sub_cancel_left]

theorem puncture_push_i : RS.push puncture.i pointUnit = originClass := by
  rw [RS.push_cls]
  refine congrArg (fun f => RS.cls (B := affineLine) ⟨pt, f⟩) (morphism_ext ?_)
  have hi : (Rel.toPt pt).map.hom = 𝟙 pt.scheme := (cancel_mono pt.toC).mp (((Rel.toPt pt).map.overC).trans (Category.id_comp _).symm)
  change (Rel.toPt pt).map.hom ≫ origin.hom = origin.hom
  rw [hi]
  exact Category.id_comp _

/-- The class of the line restricts to the class of the point at the origin. -/
theorem puncture_restrict_i_line : RS.restrict puncture.i lineClass = pointUnit := by
  rw [lineClass_eq, map_add, ← puncture_push_i, ← puncture_push_j_eq, puncture.restrict_push_i, puncture.restrict_i_push_j, add_zero]

theorem FS_punctureUnit : FS puncture.trivial_U (RefinedModule.of Lunit punctureUnit) =
    CoeffAlg.a Lunit • RefinedModule.of Lunit punctureUnit := by
  have : IsProper (Morphism.id puncturedLine).hom := inferInstanceAs (IsProper (𝟙 puncturedLine.scheme))
  have h := FS_smoothProper puncture.trivial_U (Morphism.id puncturedLine) 1
  rwa [pow_one] at h

theorem FS_lineClass : FS puncture.trivial (RefinedModule.of Lunit lineClass) = CoeffAlg.a Lunit • RefinedModule.of Lunit lineClass := by
  have : IsProper (Morphism.id affineLine).hom := inferInstanceAs (IsProper (𝟙 affineLine.scheme))
  have h := FS_smoothProper puncture.trivial (Morphism.id affineLine) 1
  rwa [pow_one] at h

theorem FS_originClass : FS puncture.trivial (RefinedModule.of Lunit originClass) = RefinedModule.of Lunit originClass := by
  have h := FS_smoothProper puncture.trivial origin 0
  rwa [pow_zero, one_smul] at h

/-- `j_*^F β = [𝔸¹] - a⁻¹ [0]`. -/
theorem puncture_jStarF : puncture.jStarF (RefinedModule.of Lunit punctureUnit) =
    RefinedModule.of Lunit lineClass -
      (((CoeffAlg.aUnit Lunit)⁻¹ : (CoeffAlg Lunit)ˣ) : CoeffAlg Lunit) • RefinedModule.of Lunit originClass := by
  rw [OpenClosedPair.jStarF_apply, FS_punctureUnit, map_smul, FS_smul, Fpt_a, RefinedModule.map_of, puncture_push_j, map_sub, map_sub,
    FS_lineClass, FS_originClass, smul_sub, smul_smul, ← CoeffAlg.coe_aUnit, Units.inv_mul, one_smul]

/-- `Λ_F β = 1 - a⁻¹`, as a multiple of the class of the point. -/
theorem puncture_boundaryF_eq : puncture.boundaryF (RefinedModule.of Lunit punctureUnit) =
    (1 - (((CoeffAlg.aUnit Lunit)⁻¹ : (CoeffAlg Lunit)ˣ) : CoeffAlg Lunit)) • RefinedModule.of Lunit pointUnit := by
  rw [OpenClosedPair.boundaryF_apply, puncture_jStarF, map_sub, map_smul, RefinedModule.map_of, RefinedModule.map_of,
    puncture_restrict_i_line, ← puncture_push_i, puncture.restrict_push_i, sub_smul, one_smul]

/-- `Λ_F β = P`, as a multiple of the class of the point. -/
theorem puncture_boundaryF : puncture.boundaryF (RefinedModule.of Lunit punctureUnit) =
    CoeffAlg.P Lunit • RefinedModule.of Lunit pointUnit := by
  rw [puncture_boundaryF_eq, CoeffAlg.P_eq_one_sub]

/-- The normalized boundary of the basic puncture is the class of the point. -/
theorem puncture_boundary : puncture.boundary punctureUnit = pointUnit := by
  rw [OpenClosedPair.boundary_apply, puncture_boundaryF, RefinedModule.P_smul_of, RefinedModule.ofP_im]

/-- `Λ_F β = 1 - a⁻¹ = P` in the coefficient algebra. -/
theorem puncture_boundaryF_point : ptRefined (puncture.boundaryF (RefinedModule.of Lunit punctureUnit)) = CoeffAlg.P Lunit := by
  rw [puncture_boundaryF, map_smul, ptRefined_of, RS.ptEquiv_pt, map_one, smul_eq_mul, mul_one]

/-- `∂ β = 1` in the coefficient ring. -/
theorem puncture_boundary_point : RS.ptEquiv (puncture.boundary punctureUnit) = 1 := by rw [puncture_boundary, RS.ptEquiv_pt]

/-- The geometric specialization of the boundary class of the basic puncture is `1 - 𝕃`. -/
theorem puncture_ordinaryBoundary : RS.ptEquiv (puncture.ordinaryBoundary punctureUnit) = 1 - (Lunit : Rloc) := by
  have h := puncture.eg_boundaryF (RefinedModule.of Lunit punctureUnit)
  rw [RefinedModule.eg_of, puncture_boundaryF, RefinedModule.P_smul_of, RefinedModule.eg_ofP] at h
  rw [← h, map_smul, RS.ptEquiv_pt, smul_eq_mul, mul_one]

/-! ### Restriction to a closed subvariety -/

/-- The localized group over an empty variety is zero. -/
theorem RS_eq_zero_of_isEmpty {B : Object} (h : IsEmpty B.scheme) (x : RS B) : x = 0 := by
  have h1 : (LinearMap.id : RS B →ₗ[Rloc] RS B) = 0 := RS.hom_ext fun Y => by
    change RS.ofK0 B (K0.cls Y) = 0
    rw [K0.cls_empty Y ⟨fun y => h.elim (Y.map.hom y)⟩, map_zero]
  exact DFunLike.congr_fun h1 x

instance idPoint_closedImmersion : IsClosedImmersion (Morphism.id pt).hom := inferInstanceAs (IsClosedImmersion (𝟙 pt.scheme))

/-- The empty open part of a point. -/
def emptyPart : Object :=
  subsetObject pt (Set.range (Morphism.id pt).hom)ᶜ (Morphism.id pt).hom.isClosedEmbedding.isClosed_range.isOpen_compl.isLocallyClosed
    (pt_trivial.invariant _)

/-- The inverse image of the basic puncture under the inclusion of the origin: the open part is empty, the closed part is the point. -/
def originPair : OpenClosedPair pt emptyPart pt := OpenClosedPair.ofClosed pt_trivial (Morphism.id pt)

/-- The inclusion of the origin as a map of pairs. -/
def originMap : OpenClosedPair.Map originPair puncture := OpenClosedPair.Map.ofRange _ _ origin (by
  rw [puncture.range_j, originPair.range_j, Set.preimage_compl]
  change (Set.range (𝟙 pt.scheme))ᶜ = (origin.hom ⁻¹' Set.range origin.hom)ᶜ
  rw [Set.preimage_range]
  congr 1
  exact Set.eq_univ_of_forall fun x => ⟨x, rfl⟩)

instance originMap_closedImmersion : IsClosedImmersion originMap.p.hom := inferInstanceAs (IsClosedImmersion origin.hom)

theorem emptyPart_isEmpty : IsEmpty emptyPart.scheme := ⟨fun x =>
  (originPair.range_j.subset ⟨x, rfl⟩) ⟨originPair.j.hom x, rfl⟩⟩

/-- The two sides of the second identity of Proposition 5.2 for the closed immersion of the origin in the affine line, and the class `β` of the identity
of the punctured line: `(v_S)^* ∂ β` is the element `1` of the coefficient ring, and `∂' (v_U)^* β` is `0`. -/
theorem boundary_restrict_origin : RS.ptEquiv (RS.restrict originMap.pS (puncture.boundary punctureUnit)) = 1 ∧
    RS.ptEquiv (originPair.boundary (RS.restrict originMap.pU punctureUnit)) = 0 := by
  constructor
  · have h : originMap.pS = Morphism.id pt :=
      morphism_ext ((cancel_mono origin.hom).mp originMap.comm_i.symm)
    have h1 (k : Morphism pt pt) [IsImmersion k.hom] (hk : k = Morphism.id pt) (x : RS pt) : RS.restrict k x = x := by
      subst hk
      conv_lhs => rw [← RS.push_id x]
      exact RS.restrict_push_self _ _
    rw [h1 _ h, puncture_boundary_point]
  · rw [RS_eq_zero_of_isEmpty emptyPart_isEmpty (RS.restrict originMap.pU punctureUnit), map_zero, map_zero]

/-- If the second identity of Proposition 5.2 held for the closed immersion of the origin in the affine line, then `1 = 0` in the coefficient ring. -/
theorem one_eq_zero_of_restrict_origin
    (h : ∀ x : RS puncturedLine, RS.restrict originMap.pS (puncture.boundary x) = originPair.boundary (RS.restrict originMap.pU x)) :
    (1 : Rloc) = 0 := by
  rw [← boundary_restrict_origin.1, h, boundary_restrict_origin.2]

end MotivicDuality.Section5
