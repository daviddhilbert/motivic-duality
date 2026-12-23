import MotivicDualitySection6.Criterion
import MotivicDualitySection6.Transcendence

/-!
# Examples which limit the statements of Section 6

These examples use that `𝕃` is transcendental over `ℤ` in the coefficient ring `R`.

* The boundary of the class of the projection `𝔾ₘ × 𝔾ₘ → 𝔾ₘ` does not satisfy the equation predicted for a proper source of dimension two.
* The groups `E_n(S)` are not `R`-submodules, and closed pullback does not preserve them.
* The inclusion `G_n(S) ⊆ E_n(S)` can be strict, also for `n = -1`, the index of the boundary of a source of dimension zero.
* The boundary can kill a nonzero defect `D_U β - 𝕃 ^ (-d) β`: the class `β` of a point of `U` has boundary zero and defect `(1 - 𝕃 ^ (-d)) β`, which is not zero for `d ≠ 0`.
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

/-- If `Y` is smooth of pure dimension `n` and proper over `U`, and stays proper over `X`, then `Λ_F [Y → U] = 0`: the source `Y → X` is a proper model with no part over `S`. -/
theorem boundaryF_eq_zero_of_proper_push {X U S : Object} (T : OpenClosedPair X U S) {n : ℕ} {Y : Rel U} (hY : (Y.push T.j).IsSmoothProper n) :
    T.boundaryF (RefinedModule.of Lunit (RS.cls Y)) = 0 := by
  have h := T.boundaryF_restrict (FS_normalized T.trivial n (Y.push T.j) hY)
  rwa [← RS.push_cls, T.restrict_push_j, T.restrict_i_push_j, map_zero, map_zero, smul_zero, sub_zero] at h

/-- For every open-closed pair, the boundary of every `R`-multiple of the class of a point of `U` is zero. -/
theorem boundary_smul_point {X U S : Object} (T : OpenClosedPair X U S) (u : Morphism pt U) (r : Rloc) :
    T.boundary (r • RS.cls ⟨pt, u⟩) = 0 := by
  rw [T.boundary_apply, ← RefinedModule.ofR_smul_of, T.boundaryF_smul', boundaryF_eq_zero_of_proper_push T (Y := ⟨pt, u⟩) (pointSource_isSmoothProper _), smul_zero]
  rfl

theorem boundary_point {X U S : Object} (T : OpenClosedPair X U S) (u : Morphism pt U) : T.boundary (RS.cls ⟨pt, u⟩) = 0 := by
  rw [← one_smul Rloc (RS.cls (⟨pt, u⟩ : Rel U)), boundary_smul_point]

/-- The class of a point of `B` is its own dual. -/
theorem relDuality_point {B : Object} (hB : TrivialAction B) (u : Morphism pt B) : relDuality hB (RS.cls ⟨pt, u⟩) = RS.cls ⟨pt, u⟩ := by
  have h := mem_eigen.mp (cls_mem_eigen hB (pointSource_isSmoothProper u))
  rwa [Nat.cast_zero, neg_zero, zpow_zero, Units.val_one, one_smul] at h

/-- A multiple `r [pt → B]` of the class of a point is zero only for `r = 0`: its image in `R_pt = R` is `r`. -/
theorem smul_point_eq_zero_iff {B : Object} (u : Morphism pt B) (r : Rloc) : r • RS.cls (⟨pt, u⟩ : Rel B) = 0 ↔ r = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  have h1 := congrArg (fun x => RS.ptEquiv (RS.push (toPoint B) x)) h
  have h2 : RS.ptEquiv (RS.push (toPoint B) (RS.cls ⟨pt, u⟩)) = 1 := by
    rw [RS.push_cls, Rel.eq_toPt ((⟨pt, u⟩ : Rel B).push (toPoint B))]
    exact RS.ptEquiv_pt
  simpa only [map_smul, h2, smul_eq_mul, mul_one, map_zero] using h1

/-- The boundary can kill a defect. Let `β` be the class of a point of `U`, for an open-closed pair `(X, U, S)`, and let `d ≠ 0`. Then `∂ β = 0`; the defect `D β - 𝕃 ^ (-d) β` is
`(1 - 𝕃 ^ (-d)) β`, which is not zero; and the boundary of the defect is zero. -/
theorem point_defect {X U S : Object} (T : OpenClosedPair X U S) (u : Morphism pt U) {d : ℤ} (hd : d ≠ 0) :
    T.boundary (RS.cls ⟨pt, u⟩) = 0 ∧
      relDuality T.trivial_U (RS.cls ⟨pt, u⟩) - (↑(Lunit ^ (-d)) : Rloc) • RS.cls ⟨pt, u⟩ = (1 - (↑(Lunit ^ (-d)) : Rloc)) • RS.cls ⟨pt, u⟩ ∧
      relDuality T.trivial_U (RS.cls ⟨pt, u⟩) - (↑(Lunit ^ (-d)) : Rloc) • RS.cls ⟨pt, u⟩ ≠ 0 ∧
      T.boundary (relDuality T.trivial_U (RS.cls ⟨pt, u⟩) - (↑(Lunit ^ (-d)) : Rloc) • RS.cls ⟨pt, u⟩) = 0 := by
  have h : relDuality T.trivial_U (RS.cls ⟨pt, u⟩) - (↑(Lunit ^ (-d)) : Rloc) • RS.cls ⟨pt, u⟩ = (1 - (↑(Lunit ^ (-d)) : Rloc)) • RS.cls ⟨pt, u⟩ := by
    rw [relDuality_point, sub_smul, one_smul]
  refine ⟨boundary_point T u, h, fun h0 => ?_, ?_⟩
  · rw [h, smul_point_eq_zero_iff, sub_eq_zero] at h0
    exact lunit_zpow_ne_one (neg_ne_zero.mpr hd) h0.symm
  · rw [h, boundary_smul_point]

/-- For the pair `(𝔸¹, {0})` and every `d ≠ 0` there is a class `β` on `𝔾ₘ` with a nonzero defect `D β - 𝕃 ^ (-d) β` whose boundary is zero. So the class `∂ β` satisfies the equation with the
exponent `1 - d`, although `β` does not satisfy the equation with the exponent `-d`. -/
theorem exists_defect_killed {d : ℤ} (hd : d ≠ 0) :
    ∃ β : RS puncturedLine, relDuality puncture.trivial_U β - (↑(Lunit ^ (-d)) : Rloc) • β ≠ 0 ∧
      puncture.boundary (relDuality puncture.trivial_U β - (↑(Lunit ^ (-d)) : Rloc) • β) = 0 := by
  obtain ⟨u⟩ := exists_point_puncturedLine
  exact ⟨_, (point_defect puncture u hd).2.2⟩

end MotivicDuality.Section6
