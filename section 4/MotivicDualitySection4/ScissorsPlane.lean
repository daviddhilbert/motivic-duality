import MotivicDualitySection4.LogWeight
import FubiniTheorems.Prerequisites.Euler.GammaCoordinateIsomorphisms
import FubiniTheorems.Prerequisites.Euler.RVCoefficientShearGraphs

/-!
# The scissors relation of the quadrant (Section 4.1)

Let `Q` be the open positive quadrant of `Γ ^ 2` and `Δ` its diagonal. The two components of the complement of `Δ` in `Q` are integrally
linearly isomorphic to `Q`, so `[Q] = 2 [Q] + [Δ]`, that is, `[Q] = -[Δ]`, in the Grothendieck ring of the value group. An integral shear
identifies `Δ` with the product of the positive ray and the origin. Hence the value `p` of the positive ray under any weight satisfies
`p ^ 2 = -c p`, with `c = 𝕃 - 1`: this is the relation of the coefficient algebra. The value group is written multiplicatively.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section4

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm (Rloc Lunit)
open GammaOrderLogic GammaDefinableMaps GammaMapOrder
open GammaRelationLogic (inter_definable_base)

/-- Positivity of a coordinate is definable. -/
private theorem positive_coordinate_definable {n : ℕ} (i : Fin n) :
    GammaDefinable S_base {x : Fin n → GammaU | 1 < x i} :=
  lt_maps_definable S_base _ _ (constant_definable S_base 1 (GammaGroupNames.one_definable_base S_base))
    (projection_definable S_base i)

/-- Strict comparison of two coordinates is definable. -/
private theorem coordinate_lt_definable {n : ℕ} (i j : Fin n) :
    GammaDefinable S_base {x : Fin n → GammaU | x i < x j} :=
  lt_maps_definable S_base _ _ (projection_definable S_base i) (projection_definable S_base j)

/-- The open positive quadrant `Q = (0, ∞) ^ 2`. -/
def quadrant : GammaOrdinaryCharts.Chart S_base 2 where
  support := {x | 1 < x 0 ∧ 1 < x 1}
  support_definable := inter_definable_base S_base _ _ (positive_coordinate_definable 0) (positive_coordinate_definable 1)

/-- The positive diagonal `Δ`. -/
def diagonal : GammaOrdinaryCharts.Chart S_base 2 where
  support := {x | 1 < x 0 ∧ x 1 = x 0}
  support_definable := inter_definable_base S_base _ _ (positive_coordinate_definable 0) (eq_definable_base S_base 1 0)

/-- The component `x < y` of the complement of the diagonal in the quadrant. -/
def upperSector : GammaOrdinaryCharts.Chart S_base 2 where
  support := {x | 1 < x 0 ∧ x 0 < x 1}
  support_definable := inter_definable_base S_base _ _ (positive_coordinate_definable 0) (coordinate_lt_definable 0 1)

/-- The component `y < x` of the complement of the diagonal in the quadrant. -/
def lowerSector : GammaOrdinaryCharts.Chart S_base 2 where
  support := {x | 1 < x 1 ∧ x 1 < x 0}
  support_definable := inter_definable_base S_base _ _ (positive_coordinate_definable 1) (coordinate_lt_definable 1 0)

/-- The positive ray in degree one. -/
def positiveRayChart : GammaOrdinaryCharts.Chart S_base 1 :=
  Section3GammaChartBridge.chart (gammaGroundGammaPositiveTail (hc := ambient.hc) (B := S_base))

/-- The origin in degree one. -/
def originChart : GammaOrdinaryCharts.Chart S_base 1 where
  support := {x | x 0 = 1}
  support_definable := equal_maps_definable S_base _ _ (projection_definable S_base 0)
    (constant_definable S_base 1 (GammaGroupNames.one_definable_base S_base))

open GammaOrdinaryCharts GammaOrdinaryRing
open GammaRVChartPresentation (codeValues sharp sharp_definable)
open SpecialTransformations.Milestone0.Transfer

/-- A product of nonzero RV coordinates is again nonzero. -/
private theorem nonzero_rv_mul {t u : 𝕌} (ht : NonzeroRV t) (hu : NonzeroRV u) :
    NonzeroRV (iRVMul t u) :=
  ⟨rv_mul_mem inferInstance ht.1 hu.1,
    fun h => ((rv_mul_eq_zero_of_model inferInstance ht.1 hu.1).mp h).elim ht.2 hu.2⟩

/-- The integral shear `(x, y) ↦ (x, x + y)` of the plane, in multiplicative notation. -/
def planeShear (x : Fin 2 → GammaU) : Fin 2 → GammaU := ![x 0, x 0 * x 1]

/-- The shear is an isomorphism from a chart to its image. -/
private theorem planeShear_iso (a b : Chart S_base 2)
    (h : ∀ x : Fin 2 → GammaU, ![x 0, x 0 * x 1] ∈ b.support ↔ x ∈ a.support) :
    ∃ f : Iso a b, f.map = planeShear := by
  let F (x : Fin 2 → GammaU) : Fin 2 → GammaU := ![x 0, x 0 * x 1]
  let G (z : Fin 2 → 𝕌) : Fin 2 → 𝕌 := ![z 0, iRVMul (z 0) (z 1)]
  have hproper (z : Fin 2 → 𝕌) (hz : Proper z) : Proper (G z) := by
    intro i
    fin_cases i
    · exact hz 0
    · exact nonzero_rv_mul (hz 0) (hz 1)
  have hvalue (z : Fin 2 → 𝕌) (hz : Proper z) : codeValues (G z) = F (codeValues z) := by
    funext i
    fin_cases i
    · rfl
    · exact GammaGroupNames.codeValue_mul _ _ (hz 0) (hz 1)
  refine ⟨{
    map := F
    graph_definable := ?_
    bijective := ?_
    lift := G
    lift_definable := ?_
    lift_bijective := ?_
    contraction := fun z hz => hvalue z hz.1 }, rfl⟩
  · apply GammaTupleMaps.graph_definable S_base _ a.support_definable
    intro i
    fin_cases i
    · exact projection_definable S_base 0
    · exact mul_definable S_base _ _ (projection_definable S_base 0) (projection_definable S_base 1)
  · refine ⟨fun x hx => (h x).mpr hx, ?_, ?_⟩
    · intro x _ y _ e
      have e0 : x 0 = y 0 := congrFun e 0
      have e1 : x 0 * x 1 = y 0 * y 1 := congrFun e 1
      rw [e0] at e1
      funext i
      fin_cases i
      · exact e0
      · exact mul_left_cancel e1
    · intro y hy
      let x : Fin 2 → GammaU := ![y 0, (y 0)⁻¹ * y 1]
      have e : F x = y := by
        funext i
        fin_cases i
        · rfl
        · change y 0 * ((y 0)⁻¹ * y 1) = y 1
          rw [← mul_assoc, mul_inv_cancel, one_mul]
      refine ⟨x, (h x).mp ?_, e⟩
      change F x ∈ b.support
      rwa [e]
  · have e : G = RVCoefficientShearGraphs.shear (a := 1) (0 : Fin 1) := by
      funext z i
      fin_cases i <;> rfl
    rw [e]
    have hg := RVCoefficientShearGraphs.graph_definable S_base _ (sharp_definable _ a.support_definable) (0 : Fin 1)
    convert hg using 1
    ext w
    exact and_congr_right (fun _ => eq_comm)
  · refine ⟨?_, ?_, ?_⟩
    · intro z hz
      exact ⟨hproper z hz.1, (hvalue z hz.1).symm ▸ (h _).mpr hz.2⟩
    · intro z hz w hw e
      have e0 : z 0 = w 0 := congrFun e 0
      have e1 : iRVMul (z 0) (z 1) = iRVMul (w 0) (w 1) := congrFun e 1
      rw [e0] at e1
      funext i
      fin_cases i
      · exact e0
      · exact rv_mul_right_cancel_of_model inferInstance (hw.1 0).1 (hw.1 0).2 (hz.1 1).1 (hw.1 1).1 e1
    · intro w hw
      have hw0 := hw.1 0
      have hw1 := hw.1 1
      obtain ⟨u, hu, hu0, eu⟩ := rv_mul_inv_exists_of_model (M := 𝕌) inferInstance hw0.1 hw0.2
      let z : Fin 2 → 𝕌 := ![w 0, iRVMul u (w 1)]
      have hz : Proper z := by
        intro i
        fin_cases i
        · exact hw0
        · exact nonzero_rv_mul ⟨hu, hu0⟩ hw1
      have e : G z = w := by
        funext i
        fin_cases i
        · rfl
        · change iRVMul (w 0) (iRVMul u (w 1)) = w 1
          rw [← rv_mul_assoc_of_model inferInstance hw0.1 hu hw1.1,
            rv_mul_comm_of_model inferInstance hw0.1 hu, eu, rv_mul_one_any inferInstance hw1.1]
      refine ⟨z, ⟨hz, (h _).mp ?_⟩, e⟩
      change F (codeValues z) ∈ b.support
      rw [← hvalue z hz, e]
      exact hw.2

/-- The shear `(x, y) ↦ (x, x + y)` is an isomorphism from the quadrant to the component `x < y`. -/
theorem upperSector_iso : ∃ f : Iso quadrant upperSector, f.map = planeShear := by
  apply planeShear_iso
  intro x
  change (1 < x 0 ∧ x 0 < x 0 * x 1) ↔ (1 < x 0 ∧ 1 < x 1)
  simpa only [mul_one] using and_congr_right (fun _ => mul_lt_mul_iff_left (x 0) (b := 1) (c := x 1))

/-- The exchange of the coordinates is an isomorphism from the component `y < x` to the component `x < y`. -/
theorem lowerSector_iso : ∃ f : Iso lowerSector upperSector, f.map = fun x => x ∘ Equiv.swap (0 : Fin 2) 1 := by
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have e0 : e 0 = 1 := Equiv.swap_apply_left _ _
  have e1 : e 1 = 0 := Equiv.swap_apply_right _ _
  refine ⟨GammaCoordinateIsomorphisms.ordinary lowerSector upperSector e
    ⟨?_, e.surjective.injective_comp_right.injOn, ?_⟩, rfl⟩
  · intro x hx
    change 1 < x 1 ∧ x 1 < x 0 at hx
    change 1 < x (e 0) ∧ x (e 0) < x (e 1)
    simpa only [e0, e1] using hx
  · intro y hy
    change 1 < y 0 ∧ y 0 < y 1 at hy
    refine ⟨fun i => y (e i), ?_, ?_⟩
    · change 1 < y (e 1) ∧ y (e 1) < y (e 0)
      simpa only [e0, e1] using hy
    · funext i
      change y (e (e i)) = y i
      rw [Equiv.swap_apply_self]

/-- The shear `(x, y) ↦ (x, x + y)` is an isomorphism from the product of the positive ray and the origin to the diagonal. -/
theorem diagonal_iso : ∃ f : Iso (product positiveRayChart originChart) diagonal, f.map = planeShear := by
  apply planeShear_iso
  intro x
  change (1 < x 0 ∧ x 0 * x 1 = x 0) ↔ (1 < x 0 ∧ x 1 = 1)
  simpa only [mul_one] using and_congr_right (fun _ => mul_right_inj (a := x 0) (b := x 1) (c := 1))

/-- The component `x < y` has the class of the quadrant. -/
theorem class_upperSector : GammaOrdinaryRing.objectClass upperSector = GammaOrdinaryRing.objectClass quadrant :=
  (class_iso upperSector_iso.choose).symm

/-- The component `y < x` has the class of the quadrant. -/
theorem class_lowerSector : GammaOrdinaryRing.objectClass lowerSector = GammaOrdinaryRing.objectClass quadrant :=
  (class_iso lowerSector_iso.choose).trans class_upperSector

/-- `[Q] = 2 [Q] + [Δ]`. -/
theorem class_quadrant : GammaOrdinaryRing.objectClass quadrant =
    2 * GammaOrdinaryRing.objectClass quadrant + GammaOrdinaryRing.objectClass diagonal := by
  let sectors := union upperSector lowerSector
  let E := empty S_base 2
  have hsectors : objectClass sectors = objectClass upperSector + objectClass lowerSector := by
    have h := class_scissor upperSector lowerSector sectors E ⟨rfl, ?_⟩
    · simpa only [class_empty E rfl, add_zero] using h
    · ext x
      change False ↔ (1 < x 0 ∧ x 0 < x 1) ∧ (1 < x 1 ∧ x 1 < x 0)
      exact iff_false_intro (fun h => h.1.2.asymm h.2.2) |>.symm
  have hsplit : Scissor sectors diagonal quadrant E := by
    constructor
    · ext x
      change (1 < x 0 ∧ 1 < x 1) ↔
        ((1 < x 0 ∧ x 0 < x 1) ∨ (1 < x 1 ∧ x 1 < x 0)) ∨ (1 < x 0 ∧ x 1 = x 0)
      constructor
      · intro hx
        rcases lt_trichotomy (x 0) (x 1) with h | h | h
        · exact Or.inl (Or.inl ⟨hx.1, h⟩)
        · exact Or.inr ⟨hx.1, h.symm⟩
        · exact Or.inl (Or.inr ⟨hx.2, h⟩)
      · rintro ((⟨h, hlt⟩ | ⟨h, hlt⟩) | ⟨h, he⟩)
        · exact ⟨h, h.trans hlt⟩
        · exact ⟨h.trans hlt, h⟩
        · exact ⟨h, he.symm ▸ h⟩
    · ext x
      change False ↔
        ((1 < x 0 ∧ x 0 < x 1) ∨ (1 < x 1 ∧ x 1 < x 0)) ∧ (1 < x 0 ∧ x 1 = x 0)
      constructor
      · exact False.elim
      · rintro ⟨h | h, _, he⟩
        · exact h.2.ne he.symm
        · exact h.2.ne he
  have h := class_scissor sectors diagonal quadrant E hsplit
  simpa only [class_empty E rfl, add_zero, hsectors, class_upperSector, class_lowerSector, two_mul] using h

/-- `[Q] = -[Δ]`. -/
theorem class_quadrant_eq_neg : GammaOrdinaryRing.objectClass quadrant = -GammaOrdinaryRing.objectClass diagonal := by
  linear_combination -class_quadrant

/-- The quadrant is the square of the positive ray. -/
theorem class_quadrant_eq_mul :
    GammaOrdinaryRing.objectClass quadrant =
      GammaOrdinaryRing.objectClass positiveRayChart * GammaOrdinaryRing.objectClass positiveRayChart := by
  rw [← class_product]
  exact class_iso (sameSupportIso _ _ rfl)

/-- An integral shear identifies `Δ` with the product of the positive ray and the origin, in degree two. -/
theorem class_diagonal :
    GammaOrdinaryRing.objectClass diagonal =
      GammaOrdinaryRing.objectClass positiveRayChart * GammaOrdinaryRing.objectClass originChart := by
  rw [← class_product]
  exact (class_iso diagonal_iso.choose).symm

/-- For every multiplicative evaluation `f` of the Grothendieck ring of the value group, the value `p` of the positive ray satisfies
`p ^ 2 = -(f [0]) p`, with `[0]` the class of the origin in degree one. -/
theorem ray_relation {C : Type*} [CommRing C] (f : GammaOrdinaryRing.Ring S_base →+* C) :
    f (GammaOrdinaryRing.objectClass positiveRayChart) ^ 2 =
      -(f (GammaOrdinaryRing.objectClass originChart) * f (GammaOrdinaryRing.objectClass positiveRayChart)) := by
  rw [pow_two, ← map_mul, ← class_quadrant_eq_mul, class_quadrant_eq_neg, class_diagonal, map_neg, map_mul, mul_comm]

/-- The value `p` of the positive ray under a weight satisfies the relation `p ^ 2 = -c p` of the coefficient algebra. -/
theorem weight_ray_relation {C : Type*} [CommRing C] [Algebra Rloc C] (W : GammaWeight C) :
    W.weight (GammaOrdinaryRing.objectClass positiveRayChart) ^ 2 =
      -(algebraMap Rloc C ((Lunit : Rloc) - 1) * W.weight (GammaOrdinaryRing.objectClass positiveRayChart)) := by
  have hs : (chartPiece originChart).carrier = {fun _ => (1 : GammaU)} := by
    change {x : Fin 1 → GammaU | x 0 = 1} = _
    ext x
    change x 0 = 1 ↔ x ∈ ({fun _ => 1} : Set (Fin 1 → GammaU))
    rw [Set.mem_singleton_iff]
    exact ⟨fun h => funext (fun i => by fin_cases i; exact h), fun h => congrFun h 0⟩
  have h := W.points (chartPiece originChart) (hs.symm ▸ Set.finite_singleton _)
  change W.weight (objectClass originChart) = ((chartPiece originChart).carrier.ncard : C) *
    (algebraMap Rloc C Lunit - 1) ^ 1 at h
  rw [hs, Set.ncard_singleton, Nat.cast_one, one_mul, pow_one, ← map_one (algebraMap Rloc C), ← map_sub] at h
  rw [ray_relation, h]

end MotivicDuality.Section4
