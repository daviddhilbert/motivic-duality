import MotivicDualitySection8.EscapingPoints
import MotivicDualitySection8.ArmCoordinates
import MotivicDualitySection8.ResidueCurve

/-!
# Specialization of the twist of `V` to the curve `W`

Fix a cube root `s` of `t`. A point `(x, y)` of the curve `xy(x + y) = t` over the valued field gives the point `[x : y : s]` of `W`, which
extends uniquely to a point of `W` over the valuation ring. Its reduction lies on `V` exactly for the points of `levelNear`, and it is the point
`[1:0:0]`, `[0:1:0]` or `[1:-1:0]` exactly for the points which escape in the direction `[1:0]`, `[0:1]` or `[1:-1]`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section7
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal

/-- The residue field of the valued field. -/
abbrev ResidueF : Type := IsLocalRing.ResidueField 𝒪U

/-- The three cells of escaping points. -/
def escapeCell : Fin 3 → Set (Fin 2 → VFU) := ![escapeOne, escapeTwo, escapeThree]

/-- The point of the curve over a `ℂ`-algebra given by a point at infinity. -/
def infinityPointOver (k : Fin 3) (R : Type) [CommRing R] [Algebra ℂ R] : residueCurve.Points R :=
  (⟨(infinityPoint k).hom, (infinityPoint k).overC⟩ : residueCurve.Points ℂ).baseChange (Algebra.ofId ℂ R)

theorem residueCurve_points_injective {R : Type} [CommRing R] [Algebra ℂ R] {x y : residueCurve.Points R}
    (h : x.map residueInclusion = y.map residueInclusion) : x = y :=
  Object.Points.ext ((cancel_mono residueInclusion.hom).mp (congrArg Object.Points.hom h))

/-- Integral coordinates with a unit coordinate extend a point of `W` over the valued field, and their residues are the coordinates of the
reduction. -/
theorem exists_integral_reduction {p : Fin 3 → VFU} {j : Fin 3} (hj : IsUnit (p j)) (v : Fin 3 → 𝒪U) (i : Fin 3) (hi : IsUnit (v i))
    (hv : v 0 * v 1 * (v 0 + v 1) = v 2 ^ 3) {c : VFU} (hc : c ≠ 0) (h : ∀ k, p k = c * (v k : VFU)) :
    ∃ z : residueCurve.Points 𝒪U, (z.baseChange ambientIntegralInclusion).map residueInclusion = planePoint p j hj ∧
      (reduceLocalPoint z).map residueInclusion =
        planePoint (fun k => IsLocalRing.residue 𝒪U (v k)) i (hi.map (IsLocalRing.residue 𝒪U)) := by
  obtain ⟨z, hz⟩ := (planePoint_mem_residueCurve_iff v i hi).mpr hv
  refine ⟨z, ?_, ?_⟩
  · rw [← Object.Points.map_baseChange, hz, planePoint_baseChange]
    exact (planePoint_eq_iff _ _ _ _ _ _).mpr ⟨Units.mk0 c hc, h⟩
  · change (z.baseChange (IsScalarTower.toAlgHom ℂ 𝒪U ResidueF)).map residueInclusion = _
    rw [← Object.Points.map_baseChange, hz, planePoint_baseChange]
    rfl

theorem residue_eq_zero_of_lt {x : 𝒪U} (h : w (x : VFU) < 1) : IsLocalRing.residue 𝒪U x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨u, hu⟩ := hu
  have h1 : (x : VFU) * ((u⁻¹ : 𝒪Uˣ) : 𝒪U) = 1 := by
    rw [← hu]
    exact congrArg Subtype.val u.mul_inv
  have h2 : w (((u⁻¹ : 𝒪Uˣ) : 𝒪U) : VFU) ≤ 1 := (mem_integers _).mp ((u⁻¹ : 𝒪Uˣ) : 𝒪U).2
  have h3 := congrArg w h1
  rw [map_mul, map_one] at h3
  exact (mul_lt_one_of_lt_of_le h h2).ne h3

section Points

variable {s : VFU} (hs : s ^ 3 = tU)
include hs

theorem isUnit_root : IsUnit s := isUnit_iff_ne_zero.mpr (ne_zero_of_pow_eq hs)

/-- The point `[x : y : s]` of the plane. -/
def twistPoint (p : Fin 2 → VFU) : weightedPlane.Points VFU := planePoint ![p 0, p 1, s] 2 (isUnit_root hs)

/-- On an escaping cell the long coordinate is longer than `s`. -/
theorem root_lt {x y : VFU} (h : w y < w x) (hc : cubic x y = tU) : w s < w x := by
  have h1 : w s ^ 3 < w x ^ 3 := by
    rw [← map_pow, hs, ← hc, w_cubic h, pow_succ (w x) 2]
    exact mul_lt_mul_of_pos_left h (pow_pos (lt_of_le_of_lt zero_le h) 2)
  exact lt_of_pow_lt_pow_left₀ 3 zero_le h1

/-- Integral coordinates `x = c X`, `y = c Y`, `s = c Z` whose residues are those of a point at infinity. -/
theorem reduction_infinity {x y c : VFU} (hc : c ≠ 0) (hxy : cubic x y = tU) (X Y Z : 𝒪U) (hX : x = c * X) (hY : y = c * Y) (hZ : s = c * Z)
    (k : Fin 3) (hi : IsUnit ((![X, Y, Z] : Fin 3 → 𝒪U) (infinityPivot k)))
    (h0 : IsLocalRing.residue 𝒪U X = algebraMap ℂ ResidueF (infinityVector k 0))
    (h1 : IsLocalRing.residue 𝒪U Y = algebraMap ℂ ResidueF (infinityVector k 1))
    (h2 : IsLocalRing.residue 𝒪U Z = algebraMap ℂ ResidueF (infinityVector k 2)) :
    ∃ z : residueCurve.Points 𝒪U, (z.baseChange ambientIntegralInclusion).map residueInclusion = twistPoint hs ![x, y] ∧
      reduceLocalPoint z = infinityPointOver k ResidueF := by
  have he : X * Y * (X + Y) = Z ^ 3 := by
    apply Subtype.ext
    change (X : VFU) * Y * (X + Y) = (Z : VFU) ^ 3
    apply mul_left_cancel₀ (pow_ne_zero 3 hc)
    rw [← mul_pow, ← hZ, hs, ← hxy, hX, hY]
    simp only [cubic]
    ring
  obtain ⟨z, h3, h4⟩ := exists_integral_reduction (p := ![x, y, s]) (j := 2) (isUnit_root hs) ![X, Y, Z] (infinityPivot k) hi he hc
    (Fin.forall_fin_succ.mpr ⟨hX, Fin.forall_fin_two.mpr ⟨hY, hZ⟩⟩)
  refine ⟨z, h3, residueCurve_points_injective (h4.trans ?_)⟩
  rw [infinityPointOver, ← Object.Points.map_baseChange, infinityPoint_coords, planePoint_baseChange]
  refine (planePoint_eq_iff _ _ _ _ _ _).mpr ⟨1, ?_⟩
  simp only [Units.val_one, one_mul]
  exact Fin.forall_fin_succ.mpr ⟨h0.symm, Fin.forall_fin_two.mpr ⟨h1.symm, h2.symm⟩⟩

omit hs in
theorem quotient_lt {a b : VFU} (h : w a < w b) : b ≠ 0 ∧ w (a / b) < 1 := by
  have h1 : 0 < w b := lt_of_le_of_lt zero_le h
  refine ⟨w.ne_zero_iff.mp h1.ne', ?_⟩
  rw [map_div₀]
  exact (div_lt_one₀ h1).mpr h

/-- The points escaping in the direction `[1:0]` specialize to `[1:0:0]`. -/
theorem specialize_escapeOne {x y : VFU} (h1 : w y < w x) (h2 : cubic x y = tU) :
    ∃ z : residueCurve.Points 𝒪U, (z.baseChange ambientIntegralInclusion).map residueInclusion = twistPoint hs ![x, y] ∧
      reduceLocalPoint z = infinityPointOver 0 ResidueF := by
  obtain ⟨hx, hu⟩ := quotient_lt h1
  obtain ⟨-, hr⟩ := quotient_lt (root_lt hs h1 h2)
  exact reduction_infinity hs hx h2 1 ⟨y / x, (mem_integers _).mpr hu.le⟩ ⟨s / x, (mem_integers _).mpr hr.le⟩ (mul_one x).symm
    (mul_div_cancel₀ _ hx).symm (mul_div_cancel₀ _ hx).symm 0 isUnit_one ((map_one _).trans (map_one _).symm)
    ((residue_eq_zero_of_lt hu).trans (map_zero _).symm) ((residue_eq_zero_of_lt hr).trans (map_zero _).symm)

/-- The points escaping in the direction `[0:1]` specialize to `[0:1:0]`. -/
theorem specialize_escapeTwo {x y : VFU} (h1 : w x < w y) (h2 : cubic x y = tU) :
    ∃ z : residueCurve.Points 𝒪U, (z.baseChange ambientIntegralInclusion).map residueInclusion = twistPoint hs ![x, y] ∧
      reduceLocalPoint z = infinityPointOver 1 ResidueF := by
  obtain ⟨hy, hu⟩ := quotient_lt h1
  obtain ⟨-, hr⟩ := quotient_lt (root_lt hs h1 ((cubic_swap _ _).trans h2))
  exact reduction_infinity hs hy h2 ⟨x / y, (mem_integers _).mpr hu.le⟩ 1 ⟨s / y, (mem_integers _).mpr hr.le⟩
    (mul_div_cancel₀ _ hy).symm (mul_one y).symm (mul_div_cancel₀ _ hy).symm 1 isUnit_one
    ((residue_eq_zero_of_lt hu).trans (map_zero _).symm) ((map_one _).trans (map_one _).symm)
    ((residue_eq_zero_of_lt hr).trans (map_zero _).symm)

/-- The points escaping in the direction `[1:-1]` specialize to `[1:-1:0]`. -/
theorem specialize_escapeThree {x y : VFU} (h1 : w (x + y) < w x) (h2 : cubic x y = tU) :
    ∃ z : residueCurve.Points 𝒪U, (z.baseChange ambientIntegralInclusion).map residueInclusion = twistPoint hs ![x, y] ∧
      reduceLocalPoint z = infinityPointOver 2 ResidueF := by
  obtain ⟨hx, hu⟩ := quotient_lt h1
  have h3 : cubic x (-(x + y)) = tU := by
    rw [← h2]
    simp only [cubic]
    ring
  obtain ⟨-, hr⟩ := quotient_lt (root_lt hs (by rwa [w.map_neg]) h3)
  have h4 : w (y / x) ≤ 1 := by
    rw [map_div₀, ← w_eq_of_add_lt h1, div_self (w.ne_zero_iff.mpr hx)]
  have h5 : IsLocalRing.residue 𝒪U ((⟨y / x, (mem_integers _).mpr h4⟩ : 𝒪U) + 1) = 0 := by
    refine residue_eq_zero_of_lt ?_
    change w (y / x + 1) < 1
    rwa [show y / x + 1 = (x + y) / x by rw [add_div, div_self hx, add_comm]]
  rw [map_add, map_one] at h5
  exact reduction_infinity hs hx h2 1 ⟨y / x, (mem_integers _).mpr h4⟩ ⟨s / x, (mem_integers _).mpr hr.le⟩ (mul_one x).symm
    (mul_div_cancel₀ _ hx).symm (mul_div_cancel₀ _ hx).symm 2 isUnit_one ((map_one _).trans (map_one _).symm)
    ((eq_neg_of_add_eq_zero_left h5).trans ((map_neg _ _).trans (congrArg Neg.neg (map_one _))).symm)
    ((residue_eq_zero_of_lt hr).trans (map_zero _).symm)

/-- The points escaping in the direction `[1:0]`, `[0:1]`, `[1:-1]` specialize to `[1:0:0]`, `[0:1:0]`, `[1:-1:0]`. -/
theorem specialize_escape (k : Fin 3) {p : Fin 2 → VFU} (hp : p ∈ escapeCell k) :
    ∃ z : residueCurve.Points 𝒪U, (z.baseChange ambientIntegralInclusion).map residueInclusion = twistPoint hs p ∧
      reduceLocalPoint z = infinityPointOver k ResidueF := by
  rw [← vec_two p] at hp ⊢
  match k with
  | 0 => exact specialize_escapeOne hs hp.1 hp.2
  | 1 => exact specialize_escapeTwo hs hp.1 hp.2
  | 2 => exact specialize_escapeThree hs hp.1 hp.2

/-- Integral coordinates `x = s X`, `y = s Y` specialize to the point `(X̄, Ȳ)` of `V`. -/
theorem reduction_level {x y : VFU} (hxy : cubic x y = tU) (X Y : 𝒪U) (hX : x = s * X) (hY : y = s * Y) :
    ∃ z : residueCurve.Points 𝒪U, (z.baseChange ambientIntegralInclusion).map residueInclusion = twistPoint hs ![x, y] ∧
      ∃ y : levelCurve.Points ResidueF, reduceLocalPoint z = y.map levelToResidue := by
  have he : X * Y * (X + Y) = 1 := by
    apply Subtype.ext
    change (X : VFU) * Y * (X + Y) = 1
    apply mul_left_cancel₀ (pow_ne_zero 3 (ne_zero_of_pow_eq hs))
    rw [mul_one]
    nth_rewrite 2 [hs]
    rw [← hxy, hX, hY]
    simp only [cubic]
    ring
  obtain ⟨z, h3, h4⟩ := exists_integral_reduction (p := ![x, y, s]) (j := 2) (isUnit_root hs) ![X, Y, 1] 2 isUnit_one
    (he.trans (one_pow 3).symm) (ne_zero_of_pow_eq hs) (Fin.forall_fin_succ.mpr ⟨hX, Fin.forall_fin_two.mpr ⟨hY, (mul_one s).symm⟩⟩)
  have ha : (![IsLocalRing.residue 𝒪U X, IsLocalRing.residue 𝒪U Y] : Fin 2 → ResidueF) ∈ embeddedPoints levelInclusion ResidueF := by
    rw [mem_embeddedPoints_levelCurve]
    change IsLocalRing.residue 𝒪U X * IsLocalRing.residue 𝒪U Y * (IsLocalRing.residue 𝒪U X + IsLocalRing.residue 𝒪U Y) = 1
    rw [← map_mul, ← map_add, ← map_mul, he, map_one]
  obtain ⟨y, hy⟩ := ha
  refine ⟨z, h3, y, residueCurve_points_injective (h4.trans ?_)⟩
  rw [levelToResidue_point]
  refine (planePoint_eq_iff _ _ _ _ _ _).mpr ⟨1, ?_⟩
  simp only [Units.val_one, one_mul]
  exact Fin.forall_fin_succ.mpr ⟨congrFun hy 0, Fin.forall_fin_two.mpr ⟨congrFun hy 1, (map_one (IsLocalRing.residue 𝒪U)).symm⟩⟩

/-- The points of `levelNear` specialize to points of `V`. -/
theorem specialize_near {p : Fin 2 → VFU} (hp : p ∈ levelNear) :
    ∃ z : residueCurve.Points 𝒪U, (z.baseChange ambientIntegralInclusion).map residueInclusion = twistPoint hs p ∧
      ∃ y : levelCurve.Points ResidueF, reduceLocalPoint z = y.map levelToResidue := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have hs0 := ne_zero_of_pow_eq hs
  have h4 : w (p 0) = w s := by
    have h5 : w (p 0) ^ 3 = w s ^ 3 := by rw [← w_central h1 h2, h3, ← map_pow w s, hs]
    exact (pow_left_inj₀ zero_le zero_le three_ne_zero).mp h5
  have hx {x : VFU} (h : w x = w s) : x / s ∈ 𝒪U := by
    rw [mem_integers, map_div₀, h, div_self (w.ne_zero_iff.mpr hs0)]
  rw [← vec_two p]
  exact reduction_level hs h3 ⟨p 0 / s, hx h4⟩ ⟨p 1 / s, hx (h1.symm.trans h4)⟩ (mul_div_cancel₀ _ hs0).symm (mul_div_cancel₀ _ hs0).symm

/-- A point of the twist of `V` extends uniquely to a point of `W` over the valuation ring. -/
theorem existsUnique_specialization {p : Fin 2 → VFU} (hp : p ∈ levelTube) :
    ∃! z : residueCurve.Points 𝒪U, (z.baseChange ambientIntegralInclusion).map residueInclusion = twistPoint hs p := by
  have h : ∃ z : residueCurve.Points 𝒪U, (z.baseChange ambientIntegralInclusion).map residueInclusion = twistPoint hs p := by
    rw [levelTube_eq] at hp
    rcases hp with h | h | h | h
    · exact (specialize_near hs h).imp fun _ h => h.1
    · exact (specialize_escape hs 0 h).imp fun _ h => h.1
    · exact (specialize_escape hs 1 h).imp fun _ h => h.1
    · exact (specialize_escape hs 2 h).imp fun _ h => h.1
  obtain ⟨z, hz⟩ := h
  exact ⟨z, hz, fun z' hz' => Object.Points.baseChange_injective (O := 𝒪U) (K := VFU)
    (residueCurve_points_injective (hz'.trans hz.symm))⟩

omit hs in
theorem closedImage_infinity {z : residueCurve.Points 𝒪U} {k : Fin 3} (h : reduceLocalPoint z = infinityPointOver k ResidueF) :
    z.closedImage ∈ Set.range (infinityPoint k).hom := by
  rw [← reduceLocalPoint_closedImage, h]
  exact ⟨_, rfl⟩

/-- The point `[x : y : s]` reduces to a point of `V` exactly on `levelNear`, and to the point at infinity number `k` exactly on the cell number
`k` of escaping points. -/
theorem specialization_iff {p : Fin 2 → VFU} (hp : p ∈ levelTube) {z : residueCurve.Points 𝒪U}
    (hz : (z.baseChange ambientIntegralInclusion).map residueInclusion = twistPoint hs p) :
    (p ∈ levelNear ↔ ∃ y : levelCurve.Points ResidueF, reduceLocalPoint z = y.map levelToResidue) ∧
      ∀ k, p ∈ escapeCell k ↔ reduceLocalPoint z = infinityPointOver k ResidueF := by
  have hu {z' : residueCurve.Points 𝒪U} (h : (z'.baseChange ambientIntegralInclusion).map residueInclusion = twistPoint hs p) : z' = z :=
    (existsUnique_specialization hs hp).unique h hz
  have h1 (h : p ∈ levelNear) : ∃ y : levelCurve.Points ResidueF, reduceLocalPoint z = y.map levelToResidue := by
    obtain ⟨z', h2, h3⟩ := specialize_near hs h
    rwa [hu h2] at h3
  have h2 (k : Fin 3) (h : p ∈ escapeCell k) : reduceLocalPoint z = infinityPointOver k ResidueF := by
    obtain ⟨z', h2, h3⟩ := specialize_escape hs k h
    rwa [hu h2] at h3
  have h3 (h : ∃ y : levelCurve.Points ResidueF, reduceLocalPoint z = y.map levelToResidue) (k : Fin 3) :
      reduceLocalPoint z ≠ infinityPointOver k ResidueF := by
    intro h4
    obtain ⟨y, hy⟩ := h
    have h5 : z.closedImage ∈ Set.range levelToResidue.hom := by
      rw [← reduceLocalPoint_closedImage, hy]
      exact ⟨_, rfl⟩
    have h6 : z.closedImage ∈ (Set.range levelToResidue.hom)ᶜ := by
      rw [range_levelToResidue_compl]
      exact Set.mem_iUnion.mpr ⟨k, closedImage_infinity h4⟩
    exact h6 h5
  have h4 (k l : Fin 3) (h : reduceLocalPoint z = infinityPointOver k ResidueF) (h' : reduceLocalPoint z = infinityPointOver l ResidueF) :
      k = l := by
    by_contra hkl
    exact Set.disjoint_left.mp (infinityPoint_ranges_disjoint hkl) (closedImage_infinity h) (closedImage_infinity h')
  have h5 : p ∈ levelNear ∨ ∃ k, p ∈ escapeCell k := by
    rw [levelTube_eq] at hp
    rcases hp with h | h | h | h
    exacts [Or.inl h, Or.inr ⟨0, h⟩, Or.inr ⟨1, h⟩, Or.inr ⟨2, h⟩]
  refine ⟨⟨h1, fun h => ?_⟩, fun k => ⟨h2 k, fun h => ?_⟩⟩
  · rcases h5 with h6 | ⟨k, h6⟩
    · exact h6
    · exact absurd (h2 k h6) (h3 h k)
  · rcases h5 with h6 | ⟨l, h6⟩
    · exact absurd h (h3 (h1 h6) k)
    · rwa [h4 k l h (h2 l h6)]

end Points

end MotivicDuality.Section8
