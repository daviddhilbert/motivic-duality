import MotivicDualitySection8.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# The blowup charts of the ordinary triple point

The reduced total transform has transverse crossings along the exceptional line.
The cubic cover of its open stratum is the affine level curve with its scaling action.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open Classical AlgebraicGeometry CategoryTheory
open MotivicDuality.Section2 MotivicDuality.Section3
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open MvPolynomial

attribute [local instance] Object.reduced

/-- On the chart `x = ξ`, `y = ξ u`, the total transform is `ξ³ u (1 + u)`. -/
theorem triplePoly_blowupChart :
    aeval ![X 0, X 0 * X 1] triplePoly = (X 0 ^ 3 * (X 1 * (1 + X 1)) : MvPolynomial (Fin 2) ℂ) := by
  simp only [aeval_triplePoly, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- On the chart `x = η u`, `y = η`, the total transform is `η³ u (1 + u)`. -/
theorem triplePoly_blowupChart' :
    aeval ![X 1 * X 0, X 1] triplePoly = (X 1 ^ 3 * (X 0 * (1 + X 0)) : MvPolynomial (Fin 2) ℂ) := by
  simp only [aeval_triplePoly, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private abbrev PlaneRing := MvPolynomial (Fin 2) ℂ

private local instance planeRing_ufm : UniqueFactorizationMonoid (MvPolynomial (Fin 2) ℂ) := by
  let complex_ufm : UniqueFactorizationMonoid ℂ := PrincipalIdealRing.to_uniqueFactorizationMonoid
  exact MvPolynomial.uniqueFactorizationMonoid (Fin 2)

private local instance planeRing_decompositionMonoid : DecompositionMonoid (MvPolynomial (Fin 2) ℂ) :=
  @UniqueFactorizationMonoid.instDecompositionMonoid PlaneRing _ planeRing_ufm

private theorem squarefree_of_partial (i : Fin 2) {p a b : PlaneRing}
    (h : a * pderiv i p + b * p = 1) : Squarefree p := by
  intro q hq
  obtain ⟨r, hr⟩ := hq
  have hp : q ∣ p := ⟨q * r, by rw [hr, mul_assoc]⟩
  have hd : q ∣ pderiv i p := by
    rw [hr, pderiv_mul, pderiv_mul]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  exact isUnit_of_dvd_one (h ▸ dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hp _))

private theorem branchPartial (j : Fin 2) :
    pderiv j ((X j : PlaneRing) * (1 + X j)) = 1 + 2 * X j := by
  simp
  ring

private theorem reducedChart_squarefree (i j : Fin 2) (hij : i ≠ j) :
    Squarefree ((X i : PlaneRing) * (X j * (1 + X j))) := by
  have hp : Prime (X i : PlaneRing) := X_prime
  refine squarefree_mul_iff.mpr ⟨hp.irreducible.isRelPrime_iff_not_dvd.mpr ?_, hp.squarefree, ?_⟩
  · intro hd
    let e : PlaneRing →ₐ[ℂ] ℂ := aeval fun k => if k = i then 0 else 1
    have he := map_dvd e hd
    have he0 : e (X i) = 0 := by simp [e]
    have he2 : e (X j * (1 + X j)) = 2 := by norm_num [e, Ne.symm hij]
    rw [he0, he2, zero_dvd_iff] at he
    norm_num at he
  · apply squarefree_of_partial j (a := 1 + 2 * X j) (b := -4)
    rw [branchPartial]
    ring

private theorem reducedChart_radical (i j : Fin 2) (hij : i ≠ j) :
    (Ideal.span ({X i ^ 3 * (X j * (1 + X j))} : Set PlaneRing)).radical =
      Ideal.span {X i * (X j * (1 + X j))} := by
  have hs := reducedChart_squarefree i j hij
  have hr := isRadical_iff_span_singleton.mp (isRadical_iff_squarefree_or_zero.mpr (Or.inl hs))
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, Ideal.radical_mul,
    Ideal.radical_pow _ (by decide : (3 : ℕ) ≠ 0), ← Ideal.radical_mul,
    Ideal.span_singleton_mul_span_singleton, hr.radical]

/-- The reduced total transform on the first chart has equation `ξ u (1 + u) = 0`. -/
theorem triplePoly_blowupChart_radical :
    (Ideal.span {aeval ![X 0, X 0 * X 1] triplePoly}).radical =
      Ideal.span ({X 0 * (X 1 * (1 + X 1))} : Set (MvPolynomial (Fin 2) ℂ)) := by
  rw [triplePoly_blowupChart]
  exact reducedChart_radical 0 1 (by decide)

/-- The reduced total transform on the second chart has equation `η u (1 + u) = 0`. -/
theorem triplePoly_blowupChart_radical' :
    (Ideal.span {aeval ![X 1 * X 0, X 1] triplePoly}).radical =
      Ideal.span ({X 1 * (X 0 * (1 + X 0))} : Set (MvPolynomial (Fin 2) ℂ)) := by
  rw [triplePoly_blowupChart']
  exact reducedChart_radical 1 0 (by decide)

/-- With coordinates ordered as the exceptional parameter and then `u`, the Jacobian determinant of the
exceptional line and the strict transform is `1 + 2u` on either chart. -/
theorem blowupChart_jacobian (i j : Fin 2) (hij : i ≠ j) (a : Fin 2 → ℂ) :
    aeval a (pderiv i (X i : MvPolynomial (Fin 2) ℂ) * pderiv j (X j * (1 + X j)) -
      pderiv j (X i) * pderiv i (X j * (1 + X j))) = 1 + 2 * a j := by
  simp [branchPartial j, pderiv_X_of_ne hij]

/-- The strict transform meets the exceptional line at `u = 0` and `u = -1` in a chart. -/
theorem blowupChart_crossings (u : ℂ) : u * (1 + u) = 0 ↔ u = 0 ∨ u = -1 := by
  rw [mul_eq_zero, add_comm 1 u, add_eq_zero_iff_eq_neg]

private theorem multiplicity_of_eval {p l q : PlaneRing} {n : ℕ} (hp : p = l ^ n * q) (hl : l ≠ 0) (a : Fin 2 → ℂ) (h0 : aeval a l = 0)
    (h1 : aeval a q ≠ 0) : l ^ n ∣ p ∧ ¬ l ^ (n + 1) ∣ p := by
  refine ⟨⟨q, hp⟩, fun h => h1 ?_⟩
  rw [hp, pow_succ] at h
  obtain ⟨r, hr⟩ := (mul_dvd_mul_iff_left (pow_ne_zero n hl)).mp h
  rw [hr, map_mul, h0, zero_mul]

private theorem chart_multiplicities (i j : Fin 2) (hij : i ≠ j) {p : PlaneRing} (hp : p = X i ^ 3 * (X j * (1 + X j))) :
    (X i ^ 3 ∣ p ∧ ¬ X i ^ 4 ∣ p) ∧ (X j ∣ p ∧ ¬ X j ^ 2 ∣ p) ∧ ((1 + X j) ∣ p ∧ ¬ (1 + X j) ^ 2 ∣ p) := by
  have h1 : (1 + X j : PlaneRing) ≠ 0 := fun h => by
    have h2 := congrArg (aeval (fun _ : Fin 2 => (0 : ℂ))) h
    simp at h2
  refine ⟨multiplicity_of_eval (n := 3) hp (X_ne_zero i) (Function.update (fun _ => 1) i 0) (by simp) ?_, ?_, ?_⟩
  · simp [Function.update_of_ne hij.symm]
  · simpa using multiplicity_of_eval (l := X j) (q := X i ^ 3 * (1 + X j)) (n := 1) (by rw [hp]; ring) (X_ne_zero j)
      (Function.update (fun _ => 1) j 0) (by simp) (by simp [Function.update_of_ne hij])
  · simpa using multiplicity_of_eval (l := (1 + X j : PlaneRing)) (q := X i ^ 3 * X j) (n := 1) (by rw [hp]; ring) h1
      (Function.update (fun _ => 1) j (-1)) (by simp) (by simp [Function.update_of_ne hij])

/-- On both charts the total transform vanishes to order three along `E₀`, and to order one along each strict transform. -/
theorem blowupChart_multiplicities :
    (∀ p : MvPolynomial (Fin 2) ℂ, p = aeval ![X 0, X 0 * X 1] triplePoly →
      (X 0 ^ 3 ∣ p ∧ ¬ X 0 ^ 4 ∣ p) ∧ (X 1 ∣ p ∧ ¬ X 1 ^ 2 ∣ p) ∧ ((1 + X 1) ∣ p ∧ ¬ (1 + X 1) ^ 2 ∣ p)) ∧
    (∀ p : MvPolynomial (Fin 2) ℂ, p = aeval ![X 1 * X 0, X 1] triplePoly →
      (X 1 ^ 3 ∣ p ∧ ¬ X 1 ^ 4 ∣ p) ∧ (X 0 ∣ p ∧ ¬ X 0 ^ 2 ∣ p) ∧ ((1 + X 0) ∣ p ∧ ¬ (1 + X 0) ^ 2 ∣ p)) :=
  ⟨fun _ hp => chart_multiplicities 0 1 (by decide) (hp.trans triplePoly_blowupChart),
    fun _ hp => chart_multiplicities 1 0 (by decide) (hp.trans triplePoly_blowupChart')⟩

/-- The points `u` of `E₀` in the two charts are the directions `[1:u]` and `[u:1]`. The equation `ab(a + b) = 0` holds for exactly the three distinct directions `[1:0]`, `[0:1]`, `[1:-1]`. -/
theorem crossing_directions (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) :
    a * b * (a + b) = 0 ↔ ∃! k : Fin 3, ∃ c : ℂ, c ≠ 0 ∧ ![a, b] = c • (![![1, 0], ![0, 1], ![1, -1]] : Fin 3 → Fin 2 → ℂ) k := by
  have h0 (c : ℂ) : ![a, b] = c • (![1, 0] : Fin 2 → ℂ) ↔ a = c ∧ b = 0 := by simp
  have h1 (c : ℂ) : ![a, b] = c • (![0, 1] : Fin 2 → ℂ) ↔ a = 0 ∧ b = c := by simp
  have h2 (c : ℂ) : ![a, b] = c • (![1, -1] : Fin 2 → ℂ) ↔ a = c ∧ b = -c := by simp
  have e0 : (∃ c : ℂ, c ≠ 0 ∧ ![a, b] = c • (![1, 0] : Fin 2 → ℂ)) ↔ a ≠ 0 ∧ b = 0 :=
    ⟨fun ⟨c, hc, he⟩ => by obtain ⟨rfl, h4⟩ := (h0 c).mp he; exact ⟨hc, h4⟩, fun h4 => ⟨a, h4.1, (h0 a).mpr ⟨rfl, h4.2⟩⟩⟩
  have e1 : (∃ c : ℂ, c ≠ 0 ∧ ![a, b] = c • (![0, 1] : Fin 2 → ℂ)) ↔ b ≠ 0 ∧ a = 0 :=
    ⟨fun ⟨c, hc, he⟩ => by obtain ⟨h4, rfl⟩ := (h1 c).mp he; exact ⟨hc, h4⟩, fun h4 => ⟨b, h4.1, (h1 b).mpr ⟨h4.2, rfl⟩⟩⟩
  have e2 : (∃ c : ℂ, c ≠ 0 ∧ ![a, b] = c • (![1, -1] : Fin 2 → ℂ)) ↔ a ≠ 0 ∧ b = -a :=
    ⟨fun ⟨c, hc, he⟩ => by obtain ⟨rfl, h4⟩ := (h2 c).mp he; exact ⟨hc, h4⟩, fun h4 => ⟨a, h4.1, (h2 a).mpr ⟨rfl, h4.2⟩⟩⟩
  constructor
  · intro hz
    rcases mul_eq_zero.mp hz with hz | hz
    · rcases mul_eq_zero.mp hz with ha | hb
      · have hb := h.resolve_left (not_not.mpr ha)
        refine ⟨1, e1.mpr ⟨hb, ha⟩, fun k hk => ?_⟩
        match k with
        | 0 => exact absurd ha (e0.mp hk).1
        | 1 => rfl
        | 2 => exact absurd ha (e2.mp hk).1
      · have ha := h.resolve_right (not_not.mpr hb)
        refine ⟨0, e0.mpr ⟨ha, hb⟩, fun k hk => ?_⟩
        match k with
        | 0 => rfl
        | 1 => exact absurd hb (e1.mp hk).1
        | 2 => exact absurd ((neg_eq_zero.mp ((e2.mp hk).2.symm.trans hb))) ha
    · have hb : b = -a := by linear_combination hz
      have ha : a ≠ 0 := fun ha => h.elim (absurd ha) fun h4 => h4 (by rw [hb, ha, neg_zero])
      refine ⟨2, e2.mpr ⟨ha, hb⟩, fun k hk => ?_⟩
      match k with
      | 0 => exact absurd (neg_eq_zero.mp (hb.symm.trans (e0.mp hk).2)) ha
      | 1 => exact absurd (e1.mp hk).2 ha
      | 2 => rfl
  · rintro ⟨k, hk, -⟩
    match k with
    | 0 => rw [(e0.mp hk).2]; ring
    | 1 => rw [(e1.mp hk).2]; ring
    | 2 => rw [(e2.mp hk).2]; ring

/-- The crossing determinants are `1` and `-1` at `u = 0, -1` on the first chart,
and `1` at the remaining branch direction `u = 0` on the second chart. -/
theorem blowupChart_transverse :
    aeval ![0, 0] (pderiv 0 (X 0 : MvPolynomial (Fin 2) ℂ) * pderiv 1 (X 1 * (1 + X 1)) -
      pderiv 1 (X 0) * pderiv 0 (X 1 * (1 + X 1))) = (1 : ℂ) ∧
    aeval ![0, -1] (pderiv 0 (X 0 : MvPolynomial (Fin 2) ℂ) * pderiv 1 (X 1 * (1 + X 1)) -
      pderiv 1 (X 0) * pderiv 0 (X 1 * (1 + X 1))) = (-1 : ℂ) ∧
    aeval ![0, 0] (pderiv 1 (X 1 : MvPolynomial (Fin 2) ℂ) * pderiv 0 (X 0 * (1 + X 0)) -
      pderiv 0 (X 1) * pderiv 1 (X 0 * (1 + X 0))) = (1 : ℂ) := by
  rw [blowupChart_jacobian 0 1 (by decide), blowupChart_jacobian 0 1 (by decide), blowupChart_jacobian 1 0 (by decide)]
  norm_num

/-- The weights of `ζ (λ, u) = (ζ λ, u)`. -/
def exceptionalWeight : Fin 2 → ℚ := ![1 / 3, 0]

private abbrev exceptionalPlane : Object := rationalAffineObject exceptionalWeight

private def exceptionalPoly : PlaneRing := X 0 ^ 3 * (X 1 * (1 + X 1))

private theorem aeval_exceptionalPoly {R : Type} [CommRing R] [Algebra ℂ R] (a : Fin 2 → R) :
    aeval a exceptionalPoly = a 0 ^ 3 * (a 1 * (1 + a 1)) := by
  simp [exceptionalPoly]

private def exceptionalSet : Set exceptionalPlane.scheme := PrimeSpectrum.zeroLocus {exceptionalPoly - 1}

private theorem exceptionalSet_isClosed : IsClosed exceptionalSet := PrimeSpectrum.isClosed_zeroLocus _

private theorem exceptionalWeight_eq (i : Fin 2) :
    exceptionalWeight i = ((![1, 0] : Fin 2 → ℤ) i : ℚ) / ((3 : ℕ+) : ℕ) := by
  fin_cases i <;> norm_num [exceptionalWeight]

private theorem exceptionalSet_invariant : exceptionalPlane.Invariant exceptionalSet := by
  intro η x
  let φ := rationalPolynomialAction (fun i => -exceptionalWeight i) η⁻¹
  change (PrimeSpectrum.comap φ.toRingEquiv.toRingHom x : exceptionalPlane.scheme) ∈ exceptionalSet ↔
    x ∈ exceptionalSet
  rw [exceptionalSet, PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_zeroLocus,
    Set.singleton_subset_iff, Set.singleton_subset_iff]
  change φ (exceptionalPoly - 1) ∈ x.asIdeal ↔ exceptionalPoly - 1 ∈ x.asIdeal
  have hw : (fun i => -exceptionalWeight i) = fun i =>
      (( ![-1, 0] : Fin 2 → ℤ) i : ℚ) / ((3 : ℕ+) : ℕ) := by
    funext i
    fin_cases i <;> norm_num [exceptionalWeight]
  have hζ : ((η.val (3 : ℕ+) : ℂˣ) : ℂ) ^ 3 = 1 := by
    simpa using congrArg Units.val (η.property.1 3)
  have hC : (C ((η.val (3 : ℕ+) : ℂˣ) : ℂ) : PlaneRing) ^ 3 = 1 := by
    rw [← map_pow, hζ, map_one]
  have he : φ exceptionalPoly = exceptionalPoly := by
    dsimp only [φ]
    rw [hw, rationalPolynomialAction_common_level]
    change polynomialDiagonalAction ![-1, 0] (η⁻¹.val 3) exceptionalPoly = exceptionalPoly
    simp only [exceptionalPoly, map_mul, map_add, map_one, map_pow, polynomialDiagonalAction,
      aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_zero, zpow_neg,
      zpow_one, Units.val_one, map_one, one_mul]
    have hval : (((η⁻¹).val (3 : ℕ+) : ℂˣ)⁻¹) = η.val 3 := by rfl
    rw [hval, mul_pow, hC, one_mul]
  rw [map_sub, map_one, he]

/-- The cover `λ³ u (1 + u) = 1` of the open exceptional line with action `ζ (λ, u) = (ζ λ, u)`. -/
def exceptionalCover : Object :=
  subsetObject exceptionalPlane exceptionalSet exceptionalSet_isClosed.isLocallyClosed exceptionalSet_invariant

/-- Embed the cover in the affine plane with weights `(1/3, 0)`. -/
def exceptionalInclusion : Morphism exceptionalCover (rationalAffineObject exceptionalWeight) :=
  subsetInclusion exceptionalPlane exceptionalSet exceptionalSet_isClosed.isLocallyClosed exceptionalSet_invariant

private theorem exceptionalInclusion_range : Set.range exceptionalInclusion.hom = exceptionalSet :=
  subsetInclusion_range _ _ _ _

instance exceptionalInclusion_isClosedImmersion : IsClosedImmersion exceptionalInclusion.hom := by
  have : IsImmersion exceptionalInclusion.hom := subsetInclusion_immersion _ _ _ _
  exact IsClosedImmersion.of_isPreimmersion _ (exceptionalInclusion_range.symm ▸ exceptionalSet_isClosed)

/-- The action multiplies `λ` by the cube root and fixes `u`. -/
theorem exceptionalCover_action {R : Type} [CommRing R] [Algebra ℂ R]
    (η : CompatibleRoots ℂ) (x : exceptionalCover.Points R) :
    let a := affinePointsEquiv exceptionalWeight R (x.map exceptionalInclusion)
    affinePointsEquiv exceptionalWeight R ((pointAction η x).map exceptionalInclusion) =
      ![algebraMap ℂ R (η.val 3 : ℂˣ) * a 0, a 1] := by
  dsimp only
  rw [pointAction_map]
  funext i
  rw [affinePointsEquiv_action 3 ![1, 0] exceptionalWeight_eq]
  fin_cases i <;> simp

/-! ### Coordinate rings of the two curves -/

private abbrev EquationIdeal (p : PlaneRing) : Ideal PlaneRing := Ideal.span {p - 1}
private abbrev EquationRing (p : PlaneRing) := PlaneRing ⧸ EquationIdeal p

private def equationMk (p : PlaneRing) : PlaneRing →ₐ[ℂ] EquationRing p := Ideal.Quotient.mkₐ ℂ _

private theorem equationMk_relation (p : PlaneRing) : equationMk p p = 1 := by
  apply sub_eq_zero.mp
  rw [← map_one (equationMk p), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private def equationLift {R : Type} [CommRing R] [Algebra ℂ R] (p : PlaneRing) (a : Fin 2 → R)
    (ha : aeval a p = 1) : EquationRing p →ₐ[ℂ] R :=
  Ideal.Quotient.liftₐ _ (aeval a) (by
    have hker : EquationIdeal p ≤ RingHom.ker (aeval a).toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp [ha]
    exact fun _ h => hker h)

private theorem equationLift_comp {R : Type} [CommRing R] [Algebra ℂ R] (p : PlaneRing) (a : Fin 2 → R)
    (ha : aeval a p = 1) : (equationLift p a ha).comp (equationMk p) = aeval a :=
  Ideal.Quotient.liftₐ_comp _ _ _

@[local simp] private theorem equationLift_X {R : Type} [CommRing R] [Algebra ℂ R] (p : PlaneRing)
    (a : Fin 2 → R) (ha : aeval a p = 1) (i : Fin 2) :
    equationLift p a ha (equationMk p (X i)) = a i := by
  rw [← AlgHom.comp_apply, equationLift_comp, aeval_X]

private theorem levelRelation :
    let x := equationMk triplePoly (X 0)
    let y := equationMk triplePoly (X 1)
    x * y * (x + y) = 1 := by
  have h := equationMk_relation triplePoly
  change equationMk triplePoly (X 0 * X 1 * (X 0 + X 1)) = 1 at h
  rwa [map_mul, map_mul, map_add] at h

private theorem exceptionalRelation :
    let l := equationMk exceptionalPoly (X 0)
    let u := equationMk exceptionalPoly (X 1)
    l ^ 3 * (u * (1 + u)) = 1 := by
  have h := equationMk_relation exceptionalPoly
  change equationMk exceptionalPoly (X 0 ^ 3 * (X 1 * (1 + X 1))) = 1 at h
  rwa [map_mul, map_pow, map_mul, map_add, map_one] at h

private theorem inverseSlope {R : Type} [CommRing R] (x y : R) (h : x * y * (x + y) = 1) :
    x * (y ^ 2 * (x + y)) = y := by
  linear_combination y * h

private def exceptionalPullback : EquationRing triplePoly →ₐ[ℂ] EquationRing exceptionalPoly :=
  let l := equationMk exceptionalPoly (X 0)
  let u := equationMk exceptionalPoly (X 1)
  equationLift triplePoly ![l, l * u] (by
    simp only [aeval_triplePoly, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination exceptionalRelation)

private def levelPullback : EquationRing exceptionalPoly →ₐ[ℂ] EquationRing triplePoly :=
  let x := equationMk triplePoly (X 0)
  let y := equationMk triplePoly (X 1)
  equationLift exceptionalPoly ![x, y ^ 2 * (x + y)] (by
    simp only [aeval_exceptionalPoly, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
    _ = x * (x * (y ^ 2 * (x + y))) * (x + x * (y ^ 2 * (x + y))) := by ring
    _ = 1 := by rw [inverseSlope x y levelRelation, levelRelation])

private theorem exceptionalPullback_X (i : Fin 2) :
    exceptionalPullback (equationMk triplePoly (X i)) =
      ![equationMk exceptionalPoly (X 0), equationMk exceptionalPoly (X 0) * equationMk exceptionalPoly (X 1)] i := by
  dsimp only [exceptionalPullback]
  rw [equationLift_X]

private theorem levelPullback_X (i : Fin 2) :
    let x := equationMk triplePoly (X 0)
    let y := equationMk triplePoly (X 1)
    levelPullback (equationMk exceptionalPoly (X i)) = ![x, y ^ 2 * (x + y)] i := by
  dsimp only [levelPullback]
  rw [equationLift_X]

private def exceptionalRingEquiv : EquationRing triplePoly ≃ₐ[ℂ] EquationRing exceptionalPoly :=
  AlgEquiv.ofAlgHom exceptionalPullback levelPullback
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      change exceptionalPullback (levelPullback (equationMk exceptionalPoly (X i))) = equationMk exceptionalPoly (X i)
      fin_cases i
      · change exceptionalPullback (levelPullback (equationMk exceptionalPoly (X 0))) = _
        rw [levelPullback_X, Matrix.cons_val_zero, exceptionalPullback_X]
        rfl
      · change exceptionalPullback (levelPullback (equationMk exceptionalPoly (X 1))) = _
        rw [levelPullback_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_pow, map_add,
          exceptionalPullback_X, exceptionalPullback_X]
        change (equationMk exceptionalPoly (X 0) * equationMk exceptionalPoly (X 1)) ^ 2 *
          (equationMk exceptionalPoly (X 0) + equationMk exceptionalPoly (X 0) * equationMk exceptionalPoly (X 1)) =
          equationMk exceptionalPoly (X 1)
        linear_combination equationMk exceptionalPoly (X 1) * exceptionalRelation)
    (by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro i
      change levelPullback (exceptionalPullback (equationMk triplePoly (X i))) = equationMk triplePoly (X i)
      fin_cases i
      · change levelPullback (exceptionalPullback (equationMk triplePoly (X 0))) = _
        rw [exceptionalPullback_X, Matrix.cons_val_zero, levelPullback_X]
        rfl
      · change levelPullback (exceptionalPullback (equationMk triplePoly (X 1))) = _
        rw [exceptionalPullback_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, levelPullback_X, levelPullback_X]
        exact inverseSlope _ _ levelRelation)

private theorem exceptionalRing_reduced : _root_.IsReduced (EquationRing exceptionalPoly) := by
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  apply isRadical_iff_span_singleton.mp
  apply Squarefree.isRadical
  apply squarefree_of_partial 0 (a := C (1 / 3) * X 0) (b := -1)
  have hd : pderiv (0 : Fin 2) (exceptionalPoly - 1) = 3 * X 0 ^ 2 * (X 1 * (1 + X 1)) := by
    simp [exceptionalPoly, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide), mul_comm]
  have h : (C ((1 : ℂ) / 3) : PlaneRing) * 3 = 1 := by
    rw [show (3 : PlaneRing) = C (3 : ℂ) from (map_ofNat C 3).symm, ← map_mul]
    norm_num
  rw [hd, exceptionalPoly]
  calc
    _ = ((C ((1 : ℂ) / 3) : PlaneRing) * 3 - 1) * (X 0 ^ 3 * (X 1 * (1 + X 1))) + 1 := by ring
    _ = 1 := by rw [h, sub_self, zero_mul, zero_add]

private theorem levelRing_reduced : _root_.IsReduced (EquationRing triplePoly) := by
  let h : _root_.IsReduced (EquationRing exceptionalPoly) := exceptionalRing_reduced
  exact isReduced_of_injective exceptionalRingEquiv.toRingHom exceptionalRingEquiv.injective

private def equationInclusion (p : PlaneRing) : Spec (.of (EquationRing p)) ⟶ Spec (.of PlaneRing) :=
  Spec.map (CommRingCat.ofHom (equationMk p).toRingHom)

private instance equationInclusion_isClosedImmersion (p : PlaneRing) : IsClosedImmersion (equationInclusion p) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

private theorem equationInclusion_range (p : PlaneRing) :
    Set.range (equationInclusion p) = PrimeSpectrum.zeroLocus {p - 1} := by
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (EquationIdeal p))) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, PrimeSpectrum.zeroLocus_span]

private def equationSpecIso {q : Fin 2 → ℚ} {Y : Object} (f : Morphism Y (rationalAffineObject q))
    [hfi : IsImmersion f.hom] (p : PlaneRing) [hp : _root_.IsReduced (EquationRing p)]
    (hr : Set.range f.hom = PrimeSpectrum.zeroLocus {p - 1}) : Y.scheme ≅ Spec (.of (EquationRing p)) :=
  reducedImmersionIso f.hom (equationInclusion p) (hr.trans (equationInclusion_range p).symm)

private theorem equationSpecIso_fac {q : Fin 2 → ℚ} {Y : Object} (f : Morphism Y (rationalAffineObject q))
    [hfi : IsImmersion f.hom] (p : PlaneRing) [hp : _root_.IsReduced (EquationRing p)]
    (hr : Set.range f.hom = PrimeSpectrum.zeroLocus {p - 1}) :
    (equationSpecIso f p hr).hom ≫ equationInclusion p = f.hom :=
  reducedImmersionIso_fac _ _ _

private theorem equationSpecIso_inv_fac {q : Fin 2 → ℚ} {Y : Object} (f : Morphism Y (rationalAffineObject q))
    [hfi : IsImmersion f.hom] (p : PlaneRing) [hp : _root_.IsReduced (EquationRing p)]
    (hr : Set.range f.hom = PrimeSpectrum.zeroLocus {p - 1}) :
    (equationSpecIso f p hr).inv ≫ f.hom = equationInclusion p := by
  rw [← equationSpecIso_fac f p hr, ← Category.assoc, CategoryTheory.Iso.inv_hom_id, Category.id_comp]

private theorem coordinates_spec (q : Fin 2 → ℚ) {R : Type} [CommRing R] [Algebra ℂ R]
    (x : (rationalAffineObject q).Points R) :
    Spec.map (CommRingCat.ofHom (aeval (affinePointsEquiv q R x)).toRingHom) = x.hom :=
  congrArg Object.Points.hom ((affinePointsEquiv q R).symm_apply_apply x)

private theorem mem_equationPoints {q : Fin 2 → ℚ} {Y : Object} (f : Morphism Y (rationalAffineObject q))
    [hfi : IsImmersion f.hom] (p : PlaneRing) [hp : _root_.IsReduced (EquationRing p)]
    (hr : Set.range f.hom = PrimeSpectrum.zeroLocus {p - 1})
    {R : Type} [CommRing R] [Algebra ℂ R] (a : Fin 2 → R) :
    a ∈ embeddedPoints f R ↔ aeval a p = 1 := by
  let e := equationSpecIso f p hr
  constructor
  · rintro ⟨x, rfl⟩
    let g := Spec.preimage (x.hom ≫ e.hom)
    have hg : CommRingCat.ofHom (equationMk p).toRingHom ≫ g =
        CommRingCat.ofHom (aeval (affinePointsEquiv q R (x.map f))).toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, coordinates_spec]
      change (x.hom ≫ e.hom) ≫ equationInclusion p = x.hom ≫ f.hom
      rw [Category.assoc, equationSpecIso_fac]
    have hv := congrArg (fun k : CommRingCat.of PlaneRing ⟶ CommRingCat.of R => k.hom p) hg
    change g.hom (equationMk p p) = aeval (affinePointsEquiv q R (x.map f)) p at hv
    rw [equationMk_relation, map_one] at hv
    exact hv.symm
  · intro ha
    let g := Spec.map (CommRingCat.ofHom (equationLift p a ha).toRingHom)
    let y := (affinePointsEquiv q R).symm a
    have hy : (g ≫ e.inv) ≫ f.hom = y.hom := by
      rw [Category.assoc, equationSpecIso_inv_fac]
      change Spec.map (CommRingCat.ofHom (equationLift p a ha).toRingHom) ≫ equationInclusion p =
        Spec.map (CommRingCat.ofHom (aeval a).toRingHom)
      rw [equationInclusion, ← specMapAlgHom_comp, equationLift_comp]
    let x : Y.Points R := ⟨g ≫ e.inv, by rw [← f.overC, ← Category.assoc, hy, y.overC]⟩
    exact ⟨x, (congrArg (affinePointsEquiv q R) (Object.Points.ext hy)).trans
      ((affinePointsEquiv q R).apply_symm_apply a)⟩

/-- The points of the exceptional cover over a complex algebra are exactly the solutions of its equation. -/
theorem mem_embeddedPoints_exceptionalCover {R : Type} [CommRing R] [Algebra ℂ R] (a : Fin 2 → R) :
    a ∈ embeddedPoints exceptionalInclusion R ↔ a 0 ^ 3 * (a 1 * (1 + a 1)) = 1 := by
  let h : _root_.IsReduced (EquationRing exceptionalPoly) := exceptionalRing_reduced
  rw [mem_equationPoints exceptionalInclusion exceptionalPoly exceptionalInclusion_range, aeval_exceptionalPoly]

private def forwardSubstitution : PlaneRing →ₐ[ℂ] PlaneRing := aeval ![X 0, X 0 * X 1]

private theorem affineActionHom {q : Fin 2 → ℚ} (b : Fin 2 → ℤ)
    (hb : ∀ i, q i = (b i : ℚ) / ((3 : ℕ+) : ℕ)) (η : CompatibleRoots ℂ) :
    ((rationalAffineObject q).action η).asIso.hom =
      Spec.map (CommRingCat.ofHom (polynomialDiagonalAction b (η.val 3)).toRingHom) := by
  rw [show q = fun i => (b i : ℚ) / ((3 : ℕ+) : ℕ) from funext hb, rationalAffineObject_common_level]
  change (algebraSpecAction (finiteDiagonalAlgebraAction 3 (fun i => -b i)) (finiteRootProjection 3 η)).asIso.hom = _
  rw [algebraSpecAction_hom]
  change Spec.map (CommRingCat.ofHom (polynomialDiagonalAction (fun i => -b i) (η.val 3)⁻¹).toRingHom) = _
  rw [polynomialDiagonalAction_neg_inv]

private def exceptionalForward : Morphism exceptionalPlane scalingPlane where
  hom := Spec.map (CommRingCat.ofHom forwardSubstitution.toRingHom)
  overC := by
    change Spec.map (CommRingCat.ofHom forwardSubstitution.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ PlaneRing)) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact forwardSubstitution.commutes c
  equivariant η := by
    let φ : PlaneRing →ₐ[ℂ] PlaneRing := polynomialDiagonalAction ![1, 0] (η.val 3)
    let ψ : PlaneRing →ₐ[ℂ] PlaneRing := polynomialDiagonalAction (fun _ => 1) (η.val 3)
    have h : φ.comp forwardSubstitution = forwardSubstitution.comp ψ := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [φ, ψ, forwardSubstitution, polynomialDiagonalAction]
      ring
    let f := Spec.map (CommRingCat.ofHom forwardSubstitution.toRingHom)
    calc
      _ = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ f :=
        congrArg (fun g : Spec (.of PlaneRing) ⟶ Spec (.of PlaneRing) => g ≫ f)
          (affineActionHom (q := exceptionalWeight) ![1, 0] exceptionalWeight_eq η)
      _ = f ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) := by
        rw [show f = _ from rfl, ← specMapAlgHom_comp, ← specMapAlgHom_comp, h]
      _ = _ :=
        congrArg (fun g : Spec (.of PlaneRing) ⟶ Spec (.of PlaneRing) => f ≫ g)
          (affineActionHom (q := scalingWeight) (fun _ => 1) (fun _ => rfl) η).symm

private theorem exceptionalRingEquiv_comp :
    exceptionalRingEquiv.toAlgHom.comp (equationMk triplePoly) =
      (equationMk exceptionalPoly).comp forwardSubstitution := by
  apply MvPolynomial.algHom_ext
  intro i
  change exceptionalPullback (equationMk triplePoly (X i)) = _
  fin_cases i <;> simp [exceptionalPullback, forwardSubstitution]

private local instance exceptionalRing_isReduced : _root_.IsReduced (EquationRing exceptionalPoly) := exceptionalRing_reduced
private local instance levelRing_isReduced : _root_.IsReduced (EquationRing triplePoly) := levelRing_reduced

private def exceptionalSchemeIso : exceptionalCover.scheme ≅ levelCurve.scheme :=
  equationSpecIso exceptionalInclusion exceptionalPoly exceptionalInclusion_range ≪≫
    Scheme.Spec.mapIso exceptionalRingEquiv.toRingEquiv.toCommRingCatIso.op ≪≫
    (equationSpecIso levelInclusion triplePoly levelInclusion_range).symm

private theorem exceptionalSchemeIso_fac :
    exceptionalSchemeIso.hom ≫ levelInclusion.hom = exceptionalInclusion.hom ≫ exceptionalForward.hom := by
  change (_ ≫ (Spec.map (CommRingCat.ofHom exceptionalRingEquiv.toAlgHom.toRingHom) ≫
    (equationSpecIso levelInclusion triplePoly levelInclusion_range).inv)) ≫ levelInclusion.hom = _
  simp only [Category.assoc, equationSpecIso_inv_fac]
  rw [equationInclusion, ← specMapAlgHom_comp, exceptionalRingEquiv_comp, specMapAlgHom_comp,
    ← Category.assoc]
  change ((_ ≫ equationInclusion exceptionalPoly) ≫ exceptionalForward.hom) = _
  rw [equationSpecIso_fac]

/-- The map `(λ, u) ↦ (λ, λ u)` is an equivariant isomorphism to the level curve. -/
def exceptionalIso : Iso exceptionalCover levelCurve where
  iso := exceptionalSchemeIso
  overC := by
    rw [← levelInclusion.overC, ← Category.assoc, exceptionalSchemeIso_fac, Category.assoc,
      exceptionalForward.overC, exceptionalInclusion.overC]
  equivariant η := by
    apply (cancel_mono levelInclusion.hom).mp
    calc
      _ = ((exceptionalCover.action η).asIso.hom ≫ exceptionalInclusion.hom) ≫ exceptionalForward.hom := by
        rw [Category.assoc, exceptionalSchemeIso_fac, Category.assoc]
      _ = exceptionalInclusion.hom ≫ exceptionalForward.hom ≫ (scalingPlane.action η).asIso.hom := by
        rw [exceptionalInclusion.equivariant, Category.assoc, exceptionalForward.equivariant]
      _ = _ := by
        rw [← Category.assoc, ← exceptionalSchemeIso_fac, Category.assoc, ← levelInclusion.equivariant, ← Category.assoc]

/-- The isomorphism sends the embedded coordinates `(λ, u)` to `(λ, λ u)`. -/
theorem exceptionalIso_coords {R : Type} [CommRing R] [Algebra ℂ R] (x : exceptionalCover.Points R) :
    let a := affinePointsEquiv exceptionalWeight R (x.map exceptionalInclusion)
    affinePointsEquiv scalingWeight R ((x.map exceptionalIso.toMorphism).map levelInclusion) = ![a 0, a 0 * a 1] := by
  let a := affinePointsEquiv exceptionalWeight R (x.map exceptionalInclusion)
  let b := affinePointsEquiv scalingWeight R ((x.map exceptionalIso.toMorphism).map levelInclusion)
  have h : aeval b = (aeval a).comp forwardSubstitution := by
    apply specMapAlgHom_injective
    change Spec.map (CommRingCat.ofHom (aeval b).toRingHom) =
      Spec.map (CommRingCat.ofHom ((aeval a).comp forwardSubstitution).toRingHom)
    rw [specMapAlgHom_comp]
    dsimp only [a, b]
    rw [coordinates_spec, coordinates_spec]
    change (x.hom ≫ exceptionalSchemeIso.hom) ≫ levelInclusion.hom =
      (x.hom ≫ exceptionalInclusion.hom) ≫ exceptionalForward.hom
    rw [Category.assoc, exceptionalSchemeIso_fac, Category.assoc]
  change b = ![a 0, a 0 * a 1]
  funext i
  have hi := AlgHom.congr_fun h (X i)
  fin_cases i <;> simpa [forwardSubstitution] using hi

theorem objectClass_exceptionalCover : objectClass exceptionalCover = objectClass levelCurve :=
  objectClass_iso exceptionalIso

end MotivicDuality.Section8
