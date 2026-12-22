import MotivicDualitySection6.Criterion
import MotivicDualitySection6.Transcendence

/-!
# Examples which limit the statements of Section 6

These examples use that `𝕃` is transcendental over `ℤ` in the coefficient ring `R`.

* The boundary of the class of the projection `𝔾ₘ × 𝔾ₘ → 𝔾ₘ` does not satisfy the equation predicted for a proper source of dimension two.
* The groups `E_n(S)` are not `R`-submodules, and closed pullback does not preserve them.
* The inclusion `G_n(S) ⊆ E_n(S)` can be strict, also for `n = -1`, the index of the boundary of a source of dimension zero.
* The boundary can kill a nonzero defect `D_U β - 𝕃 ^ (-d) β`.
* Multiplication by `P` is not injective on `𝓜_S`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section6

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

theorem two_mul_lunit_sub_one_ne_zero : 2 * ((Lunit : Rloc) - 1) ≠ 0 := by
  have h := intCast_mul_lunit_pow_sub_one_ne_zero two_ne_zero one_pos
  rw [pow_one, Int.cast_ofNat] at h
  exact h

/-- Properness over the open part cannot be dropped: the boundary of the class of the projection `𝔾ₘ × 𝔾ₘ → 𝔾ₘ`, with smooth source of dimension two, is not in `E_1`. -/
theorem torusProjection_boundary_notMem_eigen (hC : EquivariantCompactification) :
    puncture.boundary (RS.cls torusProjection) ∉ eigen puncture.trivial_S (2 - 1) :=
  fun h => two_mul_lunit_sub_one_ne_zero ((torusProjection_boundary_eigen_iff hC).mp h)

/-! ### The groups `E_n` of a point -/

theorem pt_smooth : SmoothOfRelativeDimension 0 pt.toC := by
  rw [pt_toC]
  infer_instance

theorem ptEquiv_idRel_pt : RS.ptEquiv (RS.cls (idRel pt)) = 1 := by
  rw [Rel.eq_toPt (idRel pt)]
  exact RS.ptEquiv_pt

/-- For a class `x` of the ring `R = R_pt`: `x` is in `E_n(pt)` if and only if `D x = 𝕃 ^ (-n) x`. -/
theorem mem_eigen_pt_iff (n : ℤ) (x : RS pt) : x ∈ eigen pt_trivial n ↔ duality (RS.ptEquiv x) = (↑(Lunit ^ (-n)) : Rloc) * RS.ptEquiv x := by
  rw [mem_eigen, ← RS.ptEquiv.injective.eq_iff, ptEquiv_relDuality, map_smul, smul_eq_mul]

/-- The class of the point is in `E_n` only for `n = 0`. -/
theorem cls_pt_mem_eigen_iff (n : ℤ) : RS.cls (idRel pt) ∈ eigen pt_trivial n ↔ n = 0 := by
  rw [mem_eigen_pt_iff, ptEquiv_idRel_pt, map_one, mul_one]
  constructor
  · intro h
    by_contra hn
    exact lunit_zpow_ne_one (neg_ne_zero.mpr hn) h.symm
  · rintro rfl
    rw [neg_zero, zpow_zero, Units.val_one]

/-- The groups `E_n(S)` are in general not `R`-submodules: over a point, `[pt]` is in `E_0`, and `𝕃 [pt]` is not. -/
theorem eigen_not_submodule : RS.cls (idRel pt) ∈ eigen pt_trivial 0 ∧ (Lunit : Rloc) • RS.cls (idRel pt) ∉ eigen pt_trivial 0 := by
  refine ⟨(cls_pt_mem_eigen_iff 0).mpr rfl, fun h => ?_⟩
  rw [mem_eigen_pt_iff, map_smul, ptEquiv_idRel_pt, smul_eq_mul, mul_one, duality_Lunit, neg_zero, zpow_zero, Units.val_one, one_mul] at h
  refine lunit_zpow_ne_one (n := 2) two_ne_zero ?_
  rw [zpow_two, Units.val_mul]
  calc (Lunit : Rloc) * Lunit = Lunit * ↑(Lunit⁻¹) := by rw [h]
    _ = 1 := Units.mul_inv _

/-- Closed pullback does not preserve the groups `E_n`: the class of the identity of `𝔸¹` is in `E_1(𝔸¹)`, and its restriction to the origin is not in `E_1`. -/
theorem eigen_not_closed_pullback :
    RS.cls (idRel affineLine) ∈ eigen affineLine_trivial 1 ∧ RS.restrict puncture.i (RS.cls (idRel affineLine)) ∉ eigen puncture.trivial_S 1 := by
  refine ⟨cls_mem_eigen affineLine_trivial (r := 1) (idRel_isSmoothProper affineLine_smooth), fun h => ?_⟩
  rw [restrict_idRel puncture] at h
  exact one_ne_zero ((cls_pt_mem_eigen_iff 1).mp h)

/-- The inclusion `G_n(S) ⊆ E_n(S)` can be strict: over a point, `G_{-1} = 0`, and `𝕃⁻¹ [ℙ¹] = 1 + 𝕃⁻¹` is a nonzero element of `E_{-1}`. -/
theorem geom_ne_eigen : geom pt (-1) = ⊥ ∧ (↑(Lunit⁻¹) : Rloc) • RS.cls ((idRel pt).ext (projSpace 1)) ∈ eigen pt_trivial (-1) ∧
    RS.ptEquiv ((↑(Lunit⁻¹) : Rloc) • RS.cls ((idRel pt).ext (projSpace 1))) = 1 + (↑(Lunit⁻¹) : Rloc) ∧ 1 + (↑(Lunit⁻¹) : Rloc) ≠ 0 := by
  have hP : (idRel pt).ext (projSpace 1) |>.IsSmoothProper (0 + 1) := ext_projSpace_isSmoothProper 1 (idRel_isSmoothProper pt_smooth)
  refine ⟨geom_of_neg pt (by norm_num), ?_, ?_, fun h => ?_⟩
  · have h := zpow_smul_mem_eigen (cls_mem_eigen pt_trivial hP) (-1)
    rw [zpow_neg_one] at h
    exact h
  · rw [← projClass_smul_cls, map_smul, map_smul, ptEquiv_idRel_pt, smul_eq_mul, smul_eq_mul, mul_one, projClass, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      mul_add, mul_one, Units.inv_mul, add_comm]
  · refine lunit_zpow_ne_one (n := 2) two_ne_zero ?_
    have h1 : (Lunit : Rloc) = -1 := by
      have h2 := congrArg (fun x => (Lunit : Rloc) * x) h
      simp only [mul_add, mul_one, Units.mul_inv, mul_zero] at h2
      exact eq_neg_of_add_eq_zero_left h2
    rw [zpow_two, Units.val_mul, h1, neg_one_mul, neg_neg]

/-- Multiplication by `P` is not injective on `𝓜_pt`: it kills the nonzero class `(P - (1 - 𝕃)) [pt]`. So an identity in `𝓜_S` cannot be deduced from its multiple by `P`. -/
theorem exists_P_smul_eq_zero : ∃ z : MS pt, z ≠ 0 ∧ CoeffAlg.P Lunit • z = 0 := by
  refine ⟨⟨((Lunit : Rloc) - 1) • RS.cls (idRel pt), RS.cls (idRel pt)⟩, fun h => ?_, ?_⟩
  · have h1 : RS.cls (idRel pt) = 0 := congrArg RefinedModule.im h
    have h2 := congrArg RS.ptEquiv h1
    rw [ptEquiv_idRel_pt, map_zero] at h2
    exact one_ne_zero h2
  · rw [RefinedModule.P_smul, RefinedModule.eg_apply, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, map_zero]

/-! ### A defect killed by the boundary -/

theorem exists_point_puncturedLine : Nonempty (Morphism pt puncturedLine) := by
  obtain ⟨x, -⟩ := (range_coordinate_punctured (K := ℂ)).ge (show (1 : ℂ) ∈ {a : ℂ | a ≠ 0} from one_ne_zero)
  refine ⟨⟨pt.toC ≫ x.hom, ?_, fun g => ?_⟩⟩
  · rw [Category.assoc, x.overC, Algebra.algebraMap_self]
    exact (congrArg (pt.toC ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)
  · rw [pt_trivial g, puncture.trivial_U g]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem pointSource_isSmoothProper {B : Object} (u : Morphism pt B) : (⟨pt, u⟩ : Rel B).IsSmoothProper 0 where
  smooth := pt_smooth
  proper := by
    have h1 : IsProper (u.hom ≫ B.toC) := by
      rw [u.overC, pt_toC]
      infer_instance
    have h2 : IsSeparated B.toC := B.separated
    exact IsProper.of_comp u.hom B.toC

/-- The boundary can kill a defect: for a point of `𝔾ₘ`, with class `β`, and `d ≠ 0`, the defect `D β - 𝕃 ^ (-d) β` is not zero, and its boundary at the origin of `𝔸¹` is zero. So the class
`∂ β` satisfies the equation with the exponent `1 - d`, although `β` does not satisfy the equation with the exponent `-d`. -/
theorem exists_defect_killed (hC : EquivariantCompactification) {d : ℤ} (hd : d ≠ 0) :
    ∃ β : RS puncturedLine, relDuality puncture.trivial_U β - (↑(Lunit ^ (-d)) : Rloc) • β ≠ 0 ∧
      puncture.boundary (relDuality puncture.trivial_U β - (↑(Lunit ^ (-d)) : Rloc) • β) = 0 := by
  obtain ⟨u⟩ := exists_point_puncturedLine
  have hu := pointSource_isSmoothProper u
  have hD : relDuality puncture.trivial_U (RS.cls ⟨pt, u⟩) = RS.cls ⟨pt, u⟩ := by
    have h := mem_eigen.mp (cls_mem_eigen puncture.trivial_U hu)
    rwa [Nat.cast_zero, neg_zero, zpow_zero, Units.val_one, one_smul] at h
  refine ⟨RS.cls ⟨pt, u⟩, fun h => ?_, ?_⟩
  · rw [hD, sub_eq_zero] at h
    have h1 := congrArg (fun x => RS.ptEquiv (RS.push (toPoint puncturedLine) x)) h
    simp only [map_smul] at h1
    have h2 : RS.ptEquiv (RS.push (toPoint puncturedLine) (RS.cls ⟨pt, u⟩)) = 1 := by
      rw [RS.push_cls, Rel.eq_toPt ((⟨pt, u⟩ : Rel puncturedLine).push (toPoint puncturedLine))]
      exact RS.ptEquiv_pt
    rw [h2, smul_eq_mul, mul_one] at h1
    exact lunit_zpow_ne_one (neg_ne_zero.mpr hd) h1.symm
  · rw [hD, map_sub, puncture.boundary_smul hC, boundary_dimension_zero hC puncture hu, smul_zero, sub_zero]

end MotivicDuality.Section6
