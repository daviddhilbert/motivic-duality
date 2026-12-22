import MotivicDualitySection6.Cylinder

/-!
# The limits of the criterion (Section 6.5)

The projection `𝔾ₘ × 𝔾ₘ → 𝔾ₘ` has a smooth source of dimension two but is not proper. Its normalized boundary for the pair `(𝔸¹, 0)` is `[𝔾ₘ]`, which satisfies the equation with the
opposite sign. So it satisfies the equation predicted for a proper source only if `2 (𝕃 - 1) = 0` in `R`, which is excluded in the module `Sharpness`. The equivalence (6.10)
describes all classes whose boundary satisfies the equation with a given exponent, and Proposition 6.5 describes all solutions up to a factor of
two.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section6

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

variable {X U S : Object}

/-! ### A source that is not proper -/

/-- The projection `𝔾ₘ × 𝔾ₘ → 𝔾ₘ`, as a source over the open part of the pair `(𝔸¹, 0)`. -/
noncomputable def torusProjection : Rel puncturedLine := (idRel puncturedLine).ext puncturedLine

/-- The source `𝔾ₘ × 𝔾ₘ` is smooth of pure dimension two. -/
theorem torusProjection_smooth : SmoothOfRelativeDimension 2 torusProjection.source.toC :=
  product_smooth (prodPres puncturedLine puncturedLine) puncturedLine_smooth puncturedLine_smooth

/-- `[𝔾ₘ] = 𝕃 - 1` in `R`. -/
theorem rClass_puncturedLine : rClass puncturedLine = (Lunit : Rloc) - 1 := by
  have h := congrArg (fun x => RS.ptEquiv (RS.push (toPoint affineLine) x)) lineClass_eq
  have h1 (W : Object) (f : Morphism W affineLine) : RS.ptEquiv (RS.push (toPoint affineLine) (RS.cls ⟨W, f⟩)) = rClass W := by
    rw [RS.push_cls, Rel.eq_toPt ((⟨W, f⟩ : Rel affineLine).push (toPoint affineLine))]
    change RS.ptEquiv (RS.ofK0 pt (K0.cls (Rel.toPt W))) = _
    rw [RS.ptEquiv_ofK0]
    exact congrArg _ (K0.ptRing_cls (Rel.toPt W))
  simp only [map_add] at h
  rw [h1, h1, h1] at h
  have h2 : rClass pt = 1 := by
    have h3 := RS.ptEquiv_pt
    rw [RS.cls, RS.ptEquiv_ofK0] at h3
    exact (congrArg _ (K0.ptRing_cls (Rel.toPt pt)).symm).trans h3
  rw [h2] at h
  rw [show (Lunit : Rloc) = rClass affineLine from Lunit_eq, h]
  ring

/-- The normalized boundary of the class of the projection is `[𝔾ₘ] = 𝕃 - 1`. -/
theorem torusProjection_boundary (hC : EquivariantCompactification) : RS.ptEquiv (puncture.boundary (RS.cls torusProjection)) = (Lunit : Rloc) - 1 := by
  rw [torusProjection, ← RS.rClass_smul_cls, puncture.boundary_smul hC, map_smul]
  have h : RS.ptEquiv (puncture.boundary (RS.cls (idRel puncturedLine))) = 1 := puncture_boundary_point
  rw [h, smul_eq_mul, mul_one, rClass_puncturedLine]

/-- `D [𝔾ₘ] = 𝕃⁻¹ - 1`, whereas `𝕃⁻¹ [𝔾ₘ] = 1 - 𝕃⁻¹`: the opposite sign to the equation with exponent one. -/
theorem duality_torus : duality ((Lunit : Rloc) - 1) = (↑(Lunit⁻¹) : Rloc) - 1 ∧ (↑(Lunit⁻¹) : Rloc) * ((Lunit : Rloc) - 1) = 1 - (↑(Lunit⁻¹) : Rloc) := by
  refine ⟨by rw [map_sub, map_one, duality_Lunit], ?_⟩
  rw [mul_sub, mul_one, Units.inv_mul]

/-- For the projection `𝔾ₘ × 𝔾ₘ → 𝔾ₘ`, with source of dimension two, the boundary `β` satisfies `D β = -𝕃⁻¹ β`. For a proper source the equation would be `D β = 𝕃⁻¹ β`. -/
theorem relDuality_torusProjection_boundary (hC : EquivariantCompactification) :
    relDuality pt_trivial (puncture.boundary (RS.cls torusProjection)) = -((↑(Lunit ^ (1 - 2 : ℤ)) : Rloc) • puncture.boundary (RS.cls torusProjection)) := by
  apply RS.ptEquiv.injective
  rw [ptEquiv_relDuality, map_neg, map_smul, torusProjection_boundary hC, duality_torus.1, smul_eq_mul, show (1 - 2 : ℤ) = -1 from rfl, zpow_neg_one, duality_torus.2]
  ring

/-- So the boundary satisfies the equation with the exponent predicted for a proper source exactly when `2 (𝕃 - 1) = 0` in `R`. -/
theorem torusProjection_boundary_eigen_iff (hC : EquivariantCompactification) :
    puncture.boundary (RS.cls torusProjection) ∈ eigen puncture.trivial_S (2 - 1) ↔ 2 * ((Lunit : Rloc) - 1) = 0 := by
  rw [mem_eigen, show -(2 - 1 : ℤ) = 1 - 2 by norm_num, relDuality_torusProjection_boundary hC, neg_eq_iff_add_eq_zero, ← two_smul Rloc, smul_smul, mul_comm (2 : Rloc),
    ← smul_smul]
  constructor
  · intro h
    have h2 := congrArg RS.ptEquiv h
    rw [map_smul, map_smul, torusProjection_boundary hC, map_zero, smul_eq_mul, smul_eq_mul] at h2
    exact ((Lunit ^ (1 - 2 : ℤ)).isUnit.mul_right_eq_zero).mp h2
  · intro h
    apply RS.ptEquiv.injective
    rw [map_smul, map_smul, torusProjection_boundary hC, map_zero, smul_eq_mul, smul_eq_mul, h, mul_zero]

theorem affineLine_preconnected : PreconnectedSpace affineLine.scheme := by
  have h : IrreducibleSpace (Spec (.of (MvPolynomial (Fin 1) ℂ))) := inferInstance
  exact h.toPreirreducibleSpace.preconnectedSpace

/-- The projection `𝔾ₘ × 𝔾ₘ → 𝔾ₘ` is not proper. -/
theorem torusProjection_not_proper : ¬IsProper torusProjection.map.hom := by
  intro hp
  -- the open immersion of `𝔾ₘ × 𝔾ₘ` in `𝔸¹ × 𝔾ₘ` would be proper, so its image would be closed
  let u : Morphism (prodObj puncturedLine puncturedLine) (prodObj affineLine puncturedLine) := prodMap puncturedInclusion (Morphism.id puncturedLine)
  have hu : IsProper u.hom := by
    have h1 : u.hom ≫ (prodPres affineLine puncturedLine).snd.hom = torusProjection.map.hom := prodMap_snd _ _
    have h2 : IsProper (u.hom ≫ (prodPres affineLine puncturedLine).snd.hom) := by rw [h1]; exact hp
    have h3 : IsSeparated (prodPres affineLine puncturedLine).snd.hom := by
      have h4 : IsSeparated ((prodPres affineLine puncturedLine).snd.hom ≫ puncturedLine.toC) := by
        rw [(prodPres affineLine puncturedLine).snd.overC]
        exact (prodObj affineLine puncturedLine).separated
      exact IsSeparated.of_comp _ puncturedLine.toC
    exact IsProper.of_comp u.hom (prodPres affineLine puncturedLine).snd.hom
  have hr : Set.range u.hom = (prodPres affineLine puncturedLine).fst.hom ⁻¹' Set.range puncturedInclusion.hom := by
    have h1 := (prodPres affineLine puncturedLine).map_range (prodPres puncturedLine puncturedLine) puncturedInclusion (Morphism.id puncturedLine)
    have h2 : Set.range (Morphism.id puncturedLine).hom = Set.univ := Set.range_id
    rw [h2, Set.preimage_univ, Set.inter_univ] at h1
    exact h1
  -- restrict to the section `x ↦ (x, c)` for a point `c` of `𝔾ₘ`
  obtain ⟨c, -⟩ : (1 : ℂ) ∈ Set.range (fun x : puncturedLine.Points ℂ => coordinate (x.map puncturedInclusion)) := by
    rw [range_coordinate_punctured]
    exact one_ne_zero
  let c' : Morphism pt puncturedLine :=
    { hom := pt.toC ≫ c.hom
      overC := by
        rw [Category.assoc, c.overC, Algebra.algebraMap_self]
        exact (congrArg (pt.toC ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)
      equivariant := fun g => by
        rw [pt_trivial g, puncture.trivial_U g]
        exact (Category.id_comp _).trans (Category.comp_id _).symm }
  obtain ⟨σ, hσ, -⟩ := exists_pair (prodPres affineLine puncturedLine) (Morphism.id affineLine) (c'.comp (toPoint affineLine))
  have hcl : IsClosed (Set.range puncturedInclusion.hom) := by
    have h1 : Set.range puncturedInclusion.hom = σ.hom ⁻¹' Set.range u.hom := by
      rw [hr, ← Set.preimage_comp]
      have h2 : σ.hom ≫ (prodPres affineLine puncturedLine).fst.hom = 𝟙 _ := congrArg Morphism.hom hσ
      exact (congrArg (fun f : affineLine.scheme ⟶ affineLine.scheme => f ⁻¹' Set.range puncturedInclusion.hom) h2).symm
    rw [h1]
    exact u.hom.isClosedMap.isClosed_range.preimage σ.hom.continuous
  -- the affine line is connected
  have hirr : PreconnectedSpace affineLine.scheme := affineLine_preconnected
  have hne : (Set.range puncturedInclusion.hom).Nonempty := ⟨_, c.closedImage, rfl⟩
  have huniv := IsClopen.eq_univ ⟨hcl, puncturedInclusion.hom.isOpenEmbedding.isOpen_range⟩ hne
  rw [range_puncturedInclusion, Set.compl_univ_iff] at huniv
  exact huniv.subset (⟨(structurePoint ℂ).closedImage, rfl⟩ : origin.hom (structurePoint ℂ).closedImage ∈ Set.range origin.hom)

/-! ### The defect of a source -/

/-- (6.10): for every class `β` on `U` and every integer `d`, the boundary satisfies `D_S ∂ β = 𝕃 ^ (1 - d) ∂ β` exactly when the boundary of `D_U β - 𝕃 ^ (-d) β` is zero. -/
theorem boundary_defect (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (β : RS U) (d : ℤ) :
    relDuality T.trivial_S (T.boundary β) = (↑(Lunit ^ (1 - d)) : Rloc) • T.boundary β ↔
      T.boundary (relDuality T.trivial_U β - (↑(Lunit ^ (-d)) : Rloc) • β) = 0 := by
  rw [T.relDuality_boundary hC, map_sub, T.boundary_smul hC, sub_eq_zero, sub_eq_add_neg, zpow_one_add, Units.val_mul, ← smul_smul]
  exact Lunit.isUnit.smul_left_cancel

/-! ### All solutions up to a factor of two -/

/-- `E_n(S) / T_n(S)` is annihilated by two. -/
theorem two_smul_quotient_eq_zero (hC : EquivariantCompactification) (hS : TrivialAction S) (n : ℤ) (x : eigen hS n ⧸ (tate S n).addSubgroupOf (eigen hS n)) :
    2 • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact two_nsmul_eigen_mem_tate hC hS n x.2

/-- The inclusion `T_n(S) → E_n(S)`. -/
noncomputable def tateToEigen (hS : TrivialAction S) (n : ℤ) : tate S n →ₗ[ℤ] eigen hS n := (AddSubgroup.inclusion (tate_le_eigen hS n)).toIntLinearMap

/-- The groups `T_n(S)` and `E_n(S)` agree after adjoining `1/2`: the inclusion becomes an isomorphism after localization at the powers of two. -/
theorem tateToEigen_localized_bijective (hC : EquivariantCompactification) (hS : TrivialAction S) (n : ℤ) :
    Function.Bijective (LocalizedModule.map (Submonoid.powers (2 : ℤ)) (tateToEigen hS n)) := by
  constructor
  · refine LocalizedModule.map_injective _ _ ?_
    exact AddSubgroup.inclusion_injective (tate_le_eigen hS n)
  · intro y
    induction y using LocalizedModule.induction_on with
    | h x s =>
      let t : tate S n := ⟨2 • (x : RS S), two_nsmul_eigen_mem_tate hC hS n x.2⟩
      let u : Submonoid.powers (2 : ℤ) := ⟨2, Submonoid.mem_powers 2⟩
      refine ⟨LocalizedModule.mk t (u * s), ?_⟩
      rw [LocalizedModule.map_mk]
      have h : tateToEigen hS n t = u • x := by
        apply Subtype.ext
        change 2 • (x : RS S) = ((2 : ℤ) • x : eigen hS n)
        rw [AddSubgroupClass.coe_zsmul]
        exact (ofNat_zsmul (x : RS S) 2).symm
      rw [h]
      exact LocalizedModule.mk_cancel_common_left u s x

end MotivicDuality.Section6
