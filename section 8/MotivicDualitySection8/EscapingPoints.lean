import MotivicDualitySection8.LocalClass

/-!
# The refined volume of the twist of the residue curve

The twist of `V = {XY(X + Y) = 1}` is the curve `{xy(x + y) = t}` over the valued field. Its points with `v(x) = v(y) = v(x + y)`
specialize to `V`, and contribute `a [V]`. The other points lie on three arms, along the directions `[1:0]`, `[0:1]` and `[1:-1]`; they
specialize to the three missing points of the completion. On the arm along `[1:0]` the function `t / x = y(x + y)` is a bijection onto the
punctured disc `v > 2/3`, so that `1/x` has the range `v > -1/3`. Each arm contributes `a P`. This computes `F_k [V] = a [V] + 3 a P` on the
tube itself, without the completion of `V`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open Classical AlgebraicGeometry CategoryTheory
open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section7
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Hm (Rloc Lunit)
open DiamondIntegral.Section8.Closed (ambient)
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4
open SpecialTransformations.Milestone0

/-- The coordinates of the generic point of an integral point of an embedded variety. -/
theorem integral_coords {n : ℕ} {q : Fin n → ℚ} {Y : Object} (f : Morphism Y (rationalAffineObject q)) (x : Y.Points 𝒪U) (i : Fin n) :
    affinePointsEquiv q VFU ((x.baseChange ambientIntegralInclusion).map f) i = (affinePointsEquiv q 𝒪U (x.map f) i : VFU) := by
  rw [← Object.Points.map_baseChange, affinePointsEquiv_baseChange]
  rfl

/-- The refined volume of the tube of a smooth embedded affine variety `Y` of dimension `d` is `a ^ d [Y]`. -/
theorem vol_embeddedTube {n : ℕ} {q : Fin n → ℚ} {Y : Object} (f : Morphism Y (rationalAffineObject q)) [IsClosedImmersion f.hom] (d : ℕ)
    [SmoothOfRelativeDimension d Y.toC] (N : ℕ+) (b : Fin n → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) {A : Set (Fin n → VFU)} (hA : Def A)
    (h : ∀ z, z ∈ A ↔ ∃ (s : VFU) (x : Y.Points 𝒪U), s ^ (N : ℕ) = tU ∧ ∀ i, z i = s ^ b i * (affinePointsEquiv q 𝒪U (x.map f) i : VFU)) :
    vol A hA = CoeffAlg.a Lunit ^ d * CoeffAlg.ofR Lunit (rClass Y) := by
  have hC : Topology.IsConstructible (Set.univ : Set Y.scheme) := .univ
  have hCinv : Y.Invariant Set.univ := Object.Invariant.univ _
  let X := smoothTube f N b (Rel.toPt Y).map ResidueChart.point Set.univ hb pt_trivial hC
  have h1 : vfClass (X.piece PUnit.unit).A = cl A hA := by
    refine vfClass_eq_cl (A := (X.piece PUnit.unit).A) rfl _ _ fun u : Tup n => ?_
    refine (smoothTube_piece_mem_iff f (Rel.toPt Y).map ResidueChart.point Set.univ hC PUnit.unit N b hb pt_trivial u).trans
      (Iff.trans ?_ (h u.1).symm)
    refine exists_congr fun s => exists_congr fun x => and_congr Iff.rfl ⟨fun h1 i => ?_, fun h1 => ⟨Set.mem_univ _, ?_, fun i => ?_⟩⟩
    · rw [← integral_coords]
      exact h1.2.2 i
    · have hs : Function.Surjective (ResidueChart.point.pres.inclusion PUnit.unit).hom := fun p => ⟨p, rfl⟩
      exact hs _
    · rw [integral_coords]
      exact h1 i
  rw [vol, ← h1, ← KVF.ptEquiv_cls, ← volLog_point,
    volLog_of_boundedOfDegree (n := d) (smoothTube_bounded f N b (Rel.toPt Y).map ResidueChart.point Set.univ hb pt_trivial hC hCinv),
    smoothTube_volB (n := d) (f := f) (hCinv := hCinv), map_smul, ptRefined_ofK0, constructibleCls_univ, K0.ptRing_cls]
  rfl

/-! ### The twist of `V` and its cells -/

/-- The curve `xy(x + y) = t` over the valued field. -/
def levelTube : Set (Fin 2 → VFU) := {p | cubic (p 0) (p 1) = tU}

/-- The points which specialize to `V`. -/
def levelNear : Set (Fin 2 → VFU) := {p | (w (p 0) = w (p 1) ∧ w (p 0 + p 1) = w (p 0)) ∧ cubic (p 0) (p 1) = tU}

/-- The points which escape in the direction `[1:0]`. -/
def escapeOne : Set (Fin 2 → VFU) := {p | w (p 1) < w (p 0) ∧ cubic (p 0) (p 1) = tU}

/-- The points which escape in the direction `[0:1]`. -/
def escapeTwo : Set (Fin 2 → VFU) := {p | w (p 0) < w (p 1) ∧ cubic (p 0) (p 1) = tU}

/-- The points which escape in the direction `[1:-1]`. -/
def escapeThree : Set (Fin 2 → VFU) := {p | w (p 0 + p 1) < w (p 0) ∧ cubic (p 0) (p 1) = tU}

theorem levelTube_def : Def levelTube :=
  (def_eq (cubicPolyAt 0 1) T).congr fun z => by
    change tval _ z.1 = tval _ z.1 ↔ _
    simp only [tval_mul, tval_add, tval_Z, tval_T]
    rfl

theorem levelNear_def : Def levelNear :=
  ((def_eq' (Z 0) (Z 1) _ (by simp)).and (def_eq' (Z 0 + Z 1) (Z 0) _ (by simp))).inter levelTube_def

theorem escapeOne_def : Def escapeOne := (def_lt' (Z 1) (Z 0) (fun p => w (p 1) < w (p 0)) (by simp)).inter levelTube_def

theorem escapeTwo_def : Def escapeTwo := (def_lt' (Z 0) (Z 1) (fun p => w (p 0) < w (p 1)) (by simp)).inter levelTube_def

theorem escapeThree_def : Def escapeThree :=
  (def_lt' (Z 0 + Z 1) (Z 0) (fun p => w (p 0 + p 1) < w (p 0)) (by simp)).inter levelTube_def

theorem levelTube_eq : levelTube = levelNear ∪ (escapeOne ∪ (escapeTwo ∪ escapeThree)) := by
  ext p
  constructor
  · intro h
    rcases cell_cases (p 0) (p 1) with h1 | h1 | h1 | h1
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr (Or.inl ⟨h1, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.2, h⟩))
  · rintro (h | h | h | h)
    exacts [h.2, h.2, h.2, h.2]

theorem vol_levelTube_cells : vol levelTube levelTube_def = vol levelNear levelNear_def +
    (vol escapeOne escapeOne_def + (vol escapeTwo escapeTwo_def + vol escapeThree escapeThree_def)) := by
  have h1 : Disjoint escapeTwo escapeThree := Set.disjoint_left.mpr fun _ h h' => h.1.ne (w_eq_of_add_lt h'.1)
  have h2 : Disjoint escapeOne (escapeTwo ∪ escapeThree) :=
    Set.disjoint_left.mpr fun _ h h' => h'.elim (fun h1 => lt_asymm h.1 h1.1) fun h1 => h.1.ne (w_eq_of_add_lt h1.1).symm
  have h3 : Disjoint levelNear (escapeOne ∪ (escapeTwo ∪ escapeThree)) :=
    Set.disjoint_left.mpr fun _ h h' => h'.elim (fun h1 => h1.1.ne h.1.1.symm) fun h1 =>
      h1.elim (fun h2 => h2.1.ne h.1.1) fun h2 => h2.1.ne h.1.2
  rw [vol_union levelTube_def levelNear_def (escapeOne_def.union (escapeTwo_def.union escapeThree_def)) levelTube_eq h3,
    vol_union _ escapeOne_def (escapeTwo_def.union escapeThree_def) rfl h2, vol_union _ escapeTwo_def escapeThree_def rfl h1]

/-- The points which specialize to `V` contribute `a [V]`. -/
theorem vol_levelNear : vol levelNear levelNear_def = CoeffAlg.a Lunit * CoeffAlg.ofR Lunit (rClass levelCurve) := by
  rw [vol_embeddedTube levelInclusion 1 3 (fun _ => 1) (fun _ => rfl) levelNear_def ?_, pow_one]
  intro z
  have hcub (s x y : VFU) (hs : s ^ 3 = tU) : cubic (s * x) (s * y) = tU * cubic x y := by
    rw [← hs]
    simp only [cubic]
    ring
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨s, hs⟩ := exists_cubeRoot
    have hs0 := ne_zero_of_pow_eq hs
    have h4 : w (z 0) = w s := by
      have h5 : w (z 0) ^ 3 = w s ^ 3 := by rw [← w_central h1 h2, h3, ← map_pow w s, hs]
      exact (pow_left_inj₀ zero_le zero_le three_ne_zero).mp h5
    have hx (i : Fin 2) : z i / s ∈ 𝒪U := by
      rw [mem_integers, map_div₀]
      have h5 : w (z i) = w s := by
        fin_cases i
        · exact h4
        · exact h1.symm.trans h4
      rw [h5, div_self (w.ne_zero_iff.mpr hs0)]
    have hz (i : Fin 2) : s * (z i / s) = z i := mul_div_cancel₀ _ hs0
    let a : Fin 2 → 𝒪U := fun i => ⟨z i / s, hx i⟩
    have ha : a ∈ embeddedPoints levelInclusion 𝒪U := by
      rw [mem_embeddedPoints_levelCurve]
      apply Subtype.ext
      change cubic (z 0 / s) (z 1 / s) = 1
      apply mul_left_cancel₀ tU_ne_zero
      rw [← hcub s _ _ hs, hz, hz, mul_one]
      exact h3
    obtain ⟨x, hxa⟩ := ha
    refine ⟨s, x, hs, fun i => ?_⟩
    have h5 : affinePointsEquiv scalingWeight 𝒪U (x.map levelInclusion) i = a i := congrFun hxa i
    rw [h5, zpow_one]
    exact (hz i).symm
  · rintro ⟨s, x, hs, h⟩
    let X : VFU := (affinePointsEquiv scalingWeight 𝒪U (x.map levelInclusion) 0 : VFU)
    let Y : VFU := (affinePointsEquiv scalingWeight 𝒪U (x.map levelInclusion) 1 : VFU)
    have hz0 : z 0 = s * X := by rw [h 0, zpow_one]
    have hz1 : z 1 = s * Y := by rw [h 1, zpow_one]
    have hXYZ : cubic X Y = 1 :=
      congrArg Subtype.val ((mem_embeddedPoints_levelCurve (affinePointsEquiv scalingWeight 𝒪U (x.map levelInclusion))).mp ⟨x, rfl⟩)
    have hX : w X ≤ 1 := (mem_integers _).mp (affinePointsEquiv scalingWeight 𝒪U (x.map levelInclusion) 0).2
    have hY : w Y ≤ 1 := (mem_integers _).mp (affinePointsEquiv scalingWeight 𝒪U (x.map levelInclusion) 1).2
    have hXY : w (X + Y) ≤ 1 := (w.map_add X Y).trans (max_le hX hY)
    have h2 : w X * w Y * w (X + Y) = 1 := by
      rw [← map_mul, ← map_mul, ← map_one w]
      exact congrArg w hXYZ
    have hX1 : w X = 1 := le_antisymm hX (by
      rw [← h2, mul_assoc]
      exact mul_le_of_le_one_right' (mul_le_one' hY hXY))
    have hY1 : w Y = 1 := le_antisymm hY (by
      rw [← h2, mul_comm (w X), mul_assoc]
      exact mul_le_of_le_one_right' (mul_le_one' hX hXY))
    have hXY1 : w (X + Y) = 1 := by rwa [hX1, hY1, one_mul, one_mul] at h2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hz0, hz1, map_mul, map_mul, hX1, hY1]
    · rw [hz0, hz1, ← mul_add, map_mul, map_mul, hX1, hXY1]
    · rw [hz0, hz1, hcub s _ _ hs, hXYZ, mul_one]

/-- On the curve `xy(x + y) = t`, the function `y(x + y)` is `t / x`. -/
theorem mul_escape {p : Fin 2 → VFU} (hp : p ∈ levelTube) : p 0 * (p 1 * (p 0 + p 1)) = tU := by
  have h : cubic (p 0) (p 1) = tU := hp
  rw [← h]
  simp only [cubic]
  ring

/-- The map `(x, y) ↦ y(x + y) = t / x` is a bijection from the arm along `[1:0]` onto the punctured disc `v > 2/3`. -/
theorem bijOn_escapeOne : Set.BijOn (fun p : Fin 2 → VFU => p 1 * (p 0 + p 1)) escapeOne {q | q ≠ 0 ∧ w q ^ 3 < w tU ^ 2} := by
  have hv (p : Fin 2 → VFU) (hp : p ∈ escapeOne) : p 0 ≠ 0 ∧ w tU < w (p 0) ^ 3 := by
    have h0 : 0 < w (p 0) := lt_of_le_of_lt zero_le hp.1
    refine ⟨w.ne_zero_iff.mp h0.ne', ?_⟩
    rw [← congrArg w hp.2, w_cubic hp.1, pow_succ (w (p 0)) 2]
    exact mul_lt_mul_of_pos_left hp.1 (pow_pos h0 2)
  have hprod (p : Fin 2 → VFU) (hp : p ∈ escapeOne) : p 0 * (p 1 * (p 0 + p 1)) = tU := mul_escape hp.2
  -- `v(x) < 1/3` if and only if `v(t / x) > 2/3`
  have hval {x q : VFU} (hxq : x * q = tU) : w tU < w x ^ 3 ↔ w q ^ 3 < w tU ^ 2 := by
    have ht := w_tU_pos
    have h1 : w x ^ 3 * w q ^ 3 = w tU ^ 2 * w tU := by rw [← mul_pow, ← map_mul, hxq, ← pow_succ]
    have hx : 0 < w x ^ 3 := pow_pos (zero_lt_iff.mpr (w.ne_zero_iff.mpr fun h => tU_ne_zero (by rw [← hxq, h, zero_mul]))) 3
    constructor
    · intro h2
      by_contra h3
      have h4 : w tU ^ 2 * w tU < w x ^ 3 * w q ^ 3 := by
        rw [mul_comm (w x ^ 3)]
        exact mul_lt_mul_of_le_of_lt_of_pos_of_nonneg (not_lt.mp h3) h2 (pow_pos ht 2) zero_le
      exact h4.ne h1.symm
    · intro h2
      by_contra h3
      have h4 : w x ^ 3 * w q ^ 3 < w tU * w tU ^ 2 := by
        exact mul_lt_mul_of_le_of_lt_of_pos_of_nonneg (not_lt.mp h3) h2 hx zero_le
      rw [h1, mul_comm] at h4
      exact lt_irrefl _ h4
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun u hu => ?_⟩
  · refine ⟨fun h0 => tU_ne_zero ?_, (hval (hprod p hp)).mp (hv p hp).2⟩
    have h0' : p 1 * (p 0 + p 1) = 0 := h0
    rw [← hprod p hp, h0', mul_zero]
  · have h1 : p 1 * (p 0 + p 1) = q 1 * (q 0 + q 1) := hpq
    have h2 : p 1 * (p 0 + p 1) ≠ 0 := fun h0 => tU_ne_zero (by rw [← hprod p hp, h0, mul_zero])
    have h0 : p 0 = q 0 := mul_right_cancel₀ h2 ((hprod p hp).trans (by rw [h1, hprod q hq]))
    have h3 := (existsUnique_arm (z := tU) (hv p hp).1 (hv p hp).2).unique hp ⟨h0 ▸ hq.1, by rw [h0]; exact hq.2⟩
    funext i
    fin_cases i
    · exact h0
    · exact h3
  · have hxu : tU / u * u = tU := div_mul_cancel₀ _ hu.1
    have hx : tU / u ≠ 0 := div_ne_zero tU_ne_zero hu.1
    obtain ⟨y, ⟨hy, hz⟩, _⟩ := existsUnique_arm (z := tU) hx ((hval hxu).mpr hu.2)
    have hp : ![tU / u, y] ∈ escapeOne := ⟨hy, hz⟩
    exact ⟨![tU / u, y], hp, mul_left_cancel₀ hx ((hprod _ hp).trans hxu.symm)⟩

theorem vol_escapeOne : vol escapeOne escapeOne_def = CoeffAlg.a Lunit * CoeffAlg.P Lunit := by
  rw [← vol_puncturedBall 3 2]
  refine vol_bijOn _ _ ![Z 1 * (Z 0 + Z 1)] ?_
  have h (p : Fin 2 → VFU) : polyMap ![Z 1 * (Z 0 + Z 1)] p = fun _ => p 1 * (p 0 + p 1) := by
    funext i
    obtain rfl := Subsingleton.elim i 0
    change tval (Z 1 * (Z 0 + Z 1)) p = _
    simp
  have hmem (x : Fin 1 → VFU) : x ∈ puncturedBall 3 2 ↔ x 0 ≠ 0 ∧ w (x 0) ^ 3 < w tU ^ 2 := by
    change _ ∧ w (x 0) ^ ((3 : ℕ+) : ℕ) < w tU ^ ((2 : ℕ) : ℤ) ↔ _
    rw [zpow_natCast]
    rfl
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun u hu => ?_⟩
  · rw [h, hmem]
    exact bijOn_escapeOne.mapsTo hp
  · rw [h, h] at hpq
    exact bijOn_escapeOne.injOn hp hq (congrFun hpq 0)
  · obtain ⟨p, hp, hpu⟩ := bijOn_escapeOne.surjOn ((hmem u).mp hu)
    refine ⟨p, hp, ?_⟩
    rw [h]
    funext i
    obtain rfl := Subsingleton.elim i 0
    exact hpu

theorem vol_escapeTwo : vol escapeTwo escapeTwo_def = vol escapeOne escapeOne_def := by
  refine vol_bijOn _ _ ![Z 1, Z 0] ?_
  have h (p : Fin 2 → VFU) : polyMap ![Z 1, Z 0] p = ![p 1, p 0] := by simp [polyMap_two]
  have h1 (x y : VFU) : cubic x y = cubic y x := by simp only [cubic]; ring
  refine ⟨fun p hp => ?_, fun p _ q _ hpq => ?_, fun u hu => ⟨![u 1, u 0], ⟨hu.1, (h1 _ _).trans hu.2⟩, ?_⟩⟩
  · rw [h]
    exact ⟨hp.1, (h1 _ _).trans hp.2⟩
  · rw [h, h] at hpq
    funext i
    fin_cases i
    · exact congrFun hpq 1
    · exact congrFun hpq 0
  · rw [h]
    exact vec_two u

theorem vol_escapeThree : vol escapeThree escapeThree_def = vol escapeOne escapeOne_def := by
  refine vol_bijOn _ _ ![Z 0, -(Z 0 + Z 1)] ?_
  have h (p : Fin 2 → VFU) : polyMap ![Z 0, -(Z 0 + Z 1)] p = ![p 0, -(p 0 + p 1)] := by simp [polyMap_two]
  have h1 (x y : VFU) : cubic x (-(x + y)) = cubic x y := by simp only [cubic]; ring
  refine ⟨fun p hp => ?_, fun p _ q _ hpq => ?_, fun u hu => ⟨![u 0, -(u 0 + u 1)], ⟨?_, (h1 _ _).trans hu.2⟩, ?_⟩⟩
  · rw [h]
    refine ⟨?_, (h1 _ _).trans hp.2⟩
    change w (-(p 0 + p 1)) < w (p 0)
    rw [w.map_neg]
    exact hp.1
  · rw [h, h] at hpq
    have h2 : p 0 = q 0 := congrFun hpq 0
    have h3 : -(p 0 + p 1) = -(q 0 + q 1) := congrFun hpq 1
    funext i
    fin_cases i
    · exact h2
    · change p 1 = q 1
      linear_combination -h3 - h2
  · change w (u 0 + -(u 0 + u 1)) < w (u 0)
    rw [show u 0 + -(u 0 + u 1) = -u 1 by ring, w.map_neg]
    exact hu.1
  · rw [h]
    change ![u 0, -(u 0 + -(u 0 + u 1))] = u
    rw [show -(u 0 + -(u 0 + u 1)) = u 1 by ring, vec_two]

/-- The refined volume of `{xy(x + y) = t}` is `a [V] + 3 a P`. -/
theorem vol_levelTube : vol levelTube levelTube_def =
    CoeffAlg.a Lunit * CoeffAlg.ofR Lunit (rClass levelCurve) + 3 * (CoeffAlg.a Lunit * CoeffAlg.P Lunit) := by
  rw [vol_levelTube_cells, vol_levelNear, vol_escapeTwo, vol_escapeThree, vol_escapeOne]
  ring

/-- The twist of `V` is the class of `{xy(x + y) = t}`. -/
theorem twist_levelCurve : twist levelCurve = cl levelTube levelTube_def := by
  rw [twist_eq_twistedSet levelInclusion 3 (fun _ => 1) (fun _ => rfl)]
  refine vfClass_eq_cl rfl _ _ fun z => ?_
  change z.1 ∈ twistedSet levelInclusion 3 (fun _ => 1) ↔ cubic (z.1 0) (z.1 1) = tU
  constructor
  · rintro ⟨s, y, hs, hy, hz⟩
    have h1 := (mem_embeddedPoints_levelCurve y).mp hy
    have hs' : s ^ 3 = tU := hs
    rw [hz 0, hz 1, zpow_one, ← hs', ← mul_one (s ^ 3), ← h1]
    simp only [cubic]
    ring
  · intro h
    obtain ⟨s, hs⟩ := exists_cubeRoot
    have hs0 := ne_zero_of_pow_eq hs
    refine ⟨s, fun i => z.1 i / s, hs, (mem_embeddedPoints_levelCurve _).mpr ?_, fun i => ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 3 hs0)
      have h1 : s ^ 3 * (z.1 0 / s * (z.1 1 / s) * (z.1 0 / s + z.1 1 / s)) = cubic (z.1 0) (z.1 1) := by
        simp only [cubic]
        field_simp
      rw [h1, h, mul_one, hs]
    · rw [zpow_one]
      exact (mul_div_cancel₀ _ hs0).symm

/-- `F_k [V] = a [V] + 3 a P`, computed on the tube `{xy(x + y) = t}`. -/
theorem FS_levelCurve_tube :
    ptRefined (FS pt_trivial (RefinedModule.of Lunit (RS.cls (Rel.toPt levelCurve)))) = vol levelTube levelTube_def := by
  have h : RS.cls (Rel.toPt levelCurve) = RS.ofK0 pt (K0.cls (Rel.toPt levelCurve)) := rfl
  have h1 : K0.ptEquiv (K0.cls (Rel.toPt levelCurve)) = K0.ringClass levelCurve := K0.ptRing_cls _
  rw [h, FS_ofK0 _ ResidueChart.point, ptRefined_volLog_relTwist, h1, FptHom_apply, twistHom_ringClass, twist_levelCurve]
  rfl

end MotivicDuality.Section8
