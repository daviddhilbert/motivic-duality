import MotivicDualitySection8.LocalClass
import MotivicDualitySection8.PointCount

/-!
# The boundary class of the complement of the three lines

The boundary of the identity cover of the complement of `S` in the plane is `[L₁] + [L₂] + [L₃] - 2 [ℙ¹ → o]`, by the formula for
arrangements. It satisfies the same duality equation as the nearby class of `xy(x + y)`, and differs from it: the difference is
`[W → o] - [ℙ¹ → o]`, and the classes of `W` and of `ℙ¹` are different.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open MotivicDuality.Section6 MotivicDuality.Section7
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Hm (Rloc Lunit)

/-- The codimension of the stratum of a set of lines. -/
def strataCodim (I : Finset (Fin 3)) : ℕ := if I.card = 1 then 1 else 2

/-- Two closed immersions with the same image have sources of the same dimension. -/
theorem smooth_of_range {X Y Y' : Object} (f : Morphism Y X) (g : Morphism Y' X) [IsClosedImmersion f.hom] [IsClosedImmersion g.hom] {n : ℕ}
    (h : Set.range g.hom = Set.range f.hom) (hY : SmoothOfRelativeDimension n Y.toC) : SmoothOfRelativeDimension n Y'.toC := by
  have _ := Y.reduced
  have _ := Y'.reduced
  let e := reducedImmersionIso g.hom f.hom h
  have he : e.hom ≫ Y.toC = Y'.toC := by
    rw [← f.overC, ← Category.assoc, reducedImmersionIso_fac, g.overC]
  rw [← he]
  have h1 : SmoothOfRelativeDimension (0 + n) (e.hom ≫ Y.toC) := inferInstance
  rwa [zero_add] at h1

/-- The strata of the arrangement are the three lines and the origin, which are smooth of the expected dimensions. -/
theorem strata_smooth (I : Finset (Fin 3)) (hI : I.Nonempty) (_ : (⋂ i ∈ I, lineSet i).Nonempty) :
    0 < strataCodim I ∧ strataCodim I ≤ 2 ∧
      SmoothOfRelativeDimension (2 - strataCodim I) (stratum triplePair lineSet isClosed_lineSet I).toC := by
  by_cases h : I.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
    rw [strataCodim, ite_eq_left h]
    refine ⟨one_pos, one_le_two, smooth_of_range (lineInclusion i) (stratumInclusion triplePair lineSet isClosed_lineSet {i}) ?_ (affineSpace_smooth 1)⟩
    rw [range_lineInclusion, range_stratumInclusion, Finset.set_biInter_singleton]
  · rw [strataCodim, ite_eq_right h]
    refine ⟨two_pos, le_rfl, smooth_of_range planeOrigin (stratumInclusion triplePair lineSet isClosed_lineSet I) ?_ (affineSpace_smooth 0)⟩
    have h1 : 1 < I.card := lt_of_le_of_ne (Finset.card_pos.mpr hI) (Ne.symm h)
    rw [range_planeOrigin, range_stratumInclusion, biInter_lineSet h1]

/-- The boundary class `α_{𝔸², S}` of the complement of the three lines. -/
def arrangementClass : RS tripleLocus := ambientBoundary triplePair

/-- `α_{𝔸², S} = [L₁ → S] + [L₂ → S] + [L₃ → S] - 2 [ℙ¹ → o → S]`. -/
theorem arrangementClass_eq : arrangementClass = (∑ i, RS.cls (lineSource i)) - 2 • RS.cls (overOrigin (projSpace 1)) := by
  rw [arrangementClass, arrangement_boundary triplePair lineSet isClosed_lineSet range_triplePair (d := 2) plane_smooth strataCodim strata_smooth]
  refine sum_strata _ _ _ (fun I i h => ?_) fun I h => ?_
  · rw [stratumSource_line I i h, strataCodim, h, Finset.card_singleton, ite_eq_left rfl, Nat.sub_self, pow_zero, one_smul, rClass_projSpace, projClass]
    simp
  · rw [stratumSource_planeOrigin I h, strataCodim, ite_eq_right (by omega), cls_overOrigin' (projSpace 1)]

/-- `ψ_f - α_{𝔸², S} = [W → o → S] - [ℙ¹ → o → S]`. -/
theorem tripleNearby_sub_arrangementClass :
    tripleNearby - arrangementClass = RS.cls (overOrigin residueCurve) - RS.cls (overOrigin (projSpace 1)) := by
  rw [tripleNearby_closed, arrangementClass_eq, succ_nsmul _ 2]
  abel

/-- `D_S α = 𝕃⁻¹ α` for the boundary class of the complement of the lines. -/
theorem relDuality_arrangementClass : relDuality tripleLocus_trivial arrangementClass = (↑(Lunit⁻¹) : Rloc) • arrangementClass := by
  have h : arrangementClass ∈ geom tripleLocus 1 := by
    rw [arrangementClass_eq]
    exact sub_mem (sum_mem fun i _ => cls_mem_geom_of_eq rfl (lineSource_isSmoothProper i))
      (nsmul_mem (cls_mem_geom_of_eq rfl projSource_isSmoothProper) 2)
  have h1 := geom_le_eigen tripleLocus_trivial 1 h
  rwa [mem_eigen, zpow_neg_one] at h1

/-- The two solutions of the duality equation are different. -/
theorem tripleNearby_ne_arrangementClass : tripleNearby ≠ arrangementClass := by
  intro h
  have h1 := tripleNearby_sub_arrangementClass
  rw [h, sub_self] at h1
  have h2 := congrArg (fun x => RS.ptEquiv (RS.restrict tripleOrigin x)) h1
  simp only [map_zero, map_sub, restrict_overOrigin, ptEquiv_toPt, rClass_projLine] at h2
  exact rClass_residueCurve_ne (by rw [add_comm]; exact (sub_eq_zero.mp h2.symm))

end MotivicDuality.Section8
