import MotivicDualitySection4.RefinedInvolution

/-!
# Normalized boundaries: the formal part (Section 5)

The arguments of Section 5 that use only the formal properties of the refined involutions of an
open-closed pair, bundled in `RefinedInvolution.Pair`: the four operations, the scissors identities and the
compatibility of the involutions with closed pushforward and open restriction.

`Pair` is an interface, not a hypothesis on the literature: the geometric part of the formalization has to
construct it for the Grothendieck groups of varieties. The declarations extend `RefinedInvolution` and
stay in its namespace.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace MotivicDuality.Section4

variable {R : Type*} [CommRing R] {L : Rˣ}

open CoeffAlg

namespace RefinedInvolution

variable (Φ : RefinedInvolution L)

/-- The operations of an open-closed pair `j : U → X`, `i : S → X` on coefficient modules, with
refined involutions on all three modules (Section 5.1). -/
structure Pair (MX MU MS : Type*) [AddCommGroup MX] [Module R MX] [AddCommGroup MU] [Module R MU]
    [AddCommGroup MS] [Module R MS] where
  /-- The refined involution over `X`. -/
  FX : Φ.OnModule MX
  /-- The refined involution over `U`. -/
  FU : Φ.OnModule MU
  /-- The refined involution over `S`. -/
  FS : Φ.OnModule MS
  /-- `j_!`. -/
  jPush : MU →ₗ[R] MX
  /-- `j^*`. -/
  jPull : MX →ₗ[R] MU
  /-- `i_!`. -/
  iPush : MS →ₗ[R] MX
  /-- `i^*`. -/
  iPull : MX →ₗ[R] MS
  jPull_jPush : ∀ x, jPull (jPush x) = x
  iPull_iPush : ∀ x, iPull (iPush x) = x
  iPull_jPush : ∀ x, iPull (jPush x) = 0
  /-- Scissors. -/
  scissors : ∀ x, jPush (jPull x) + iPush (iPull x) = x
  /-- Compatibility with the proper map `i`. -/
  FX_iPush : ∀ z, FX.F (RefinedModule.map iPush z) = RefinedModule.map iPush (FS.F z)
  /-- Compatibility with the open immersion `j`. -/
  jPull_FX : ∀ z, RefinedModule.map jPull (FX.F z) = FU.F (RefinedModule.map jPull z)

namespace Pair

open RefinedModule

variable {Φ} {MX MU MS : Type*} [AddCommGroup MX] [Module R MX] [AddCommGroup MU] [Module R MU]
  [AddCommGroup MS] [Module R MS] (T : Φ.Pair MX MU MS)

theorem map_scissors (z : RefinedModule L MX) :
    map T.jPush (map T.jPull z) + map T.iPush (map T.iPull z) = z := by
  ext <;> simp [T.scissors]

theorem map_iPull_iPush (z : RefinedModule L MS) : map T.iPull (map T.iPush z) = z := by
  ext <;> simp [T.iPull_iPush]

theorem map_iPull_jPush (z : RefinedModule L MU) : map T.iPull (map T.jPush z) = 0 := by
  ext <;> simp [T.iPull_jPush]

theorem map_jPull_jPush (z : RefinedModule L MU) : map T.jPull (map T.jPush z) = z := by
  ext <;> simp [T.jPull_jPush]

/-- (5.1): `j_*^F = F_X j_! F_U`, as a map linear over the coefficient algebra. -/
def jStar : RefinedModule L MU →ₗ[CoeffAlg L] RefinedModule L MX where
  toFun z := T.FX.F (map T.jPush (T.FU.F z))
  map_add' z w := by simp only [map_add]
  map_smul' t z := by
    rw [T.FU.F_smul, map_smul, T.FX.F_smul, Φ.F_F, RingHom.id_apply]

theorem jStar_apply (z : RefinedModule L MU) : T.jStar z = T.FX.F (map T.jPush (T.FU.F z)) := rfl

/-- (5.1): `Λ_F = i^* j_*^F`. -/
def boundaryF : RefinedModule L MU →ₗ[CoeffAlg L] RefinedModule L MS :=
  (map T.iPull).comp T.jStar

theorem boundaryF_apply (z : RefinedModule L MU) : T.boundaryF z = map T.iPull (T.jStar z) := rfl

theorem jPull_jStar (z : RefinedModule L MU) : map T.jPull (T.jStar z) = z := by
  rw [jStar_apply, T.jPull_FX, map_jPull_jPush, T.FU.F_F]

/-- (5.3): the difference of the two extensions is a boundary class. -/
theorem jStar_sub (z : RefinedModule L MU) :
    T.jStar z - map T.jPush z = map T.iPush (T.boundaryF z) := by
  have h := T.map_scissors (T.jStar z)
  rw [jPull_jStar] at h
  rw [boundaryF_apply, sub_eq_iff_eq_add', h]

theorem FX_jStar (z : RefinedModule L MU) : T.FX.F (T.jStar z) = map T.jPush (T.FU.F z) := by
  rw [jStar_apply, T.FX.F_F]

theorem FX_jPush (z : RefinedModule L MU) : T.FX.F (map T.jPush z) = T.jStar (T.FU.F z) := by
  rw [jStar_apply, T.FU.F_F]

/-- **Lemma 5.1**: `F_S Λ_F β = -Λ_F (F_U β)`. -/
theorem lemma_5_1 (z : RefinedModule L MU) :
    T.FS.F (T.boundaryF z) = -T.boundaryF (T.FU.F z) := by
  have h : map T.iPush (T.FS.F (T.boundaryF z)) = -map T.iPush (T.boundaryF (T.FU.F z)) := by
    rw [← T.FX_iPush, ← jStar_sub, ← jStar_sub, map_sub, FX_jStar, FX_jPush]; abel
  have h' := congrArg (map T.iPull) h
  rwa [map_neg, map_iPull_iPush, map_iPull_iPush] at h'

theorem eb_boundaryF (x : MU) : eb L MS (T.boundaryF (of L x)) = 0 := by
  rw [boundaryF_apply, eb_map, jStar_apply, T.FX.eb_F', eb_map, T.FU.eb_F, T.iPull_jPush]

/-- **Theorem 1.2**, construction: the normalized boundary `∂_{X,S}`, the coefficient of `P` in
`Λ_F`. -/
def boundary : MU →ₗ[R] MS where
  toFun x := (T.boundaryF (of L x)).im
  map_add' x y := by simp only [map_add, add_im]
  map_smul' r x := by
    rw [← ofR_smul_of, map_smul, smul_im]; simp

/-- **Theorem 1.2** (5.5): `Λ_F β = P ∂ β`. -/
theorem boundaryF_of (x : MU) : T.boundaryF (of L x) = CoeffAlg.P L • of L (T.boundary x) := by
  rw [P_smul_of]
  exact (eb_eq_zero_iff _).mp (T.eb_boundaryF x)

/-- **Theorem 1.2**, uniqueness of the normalized boundary. -/
theorem boundary_unique (d : MU → MS)
    (h : ∀ x, T.boundaryF (of L x) = CoeffAlg.P L • of L (d x)) : d = T.boundary := by
  funext x
  have hx := h x
  rw [boundaryF_of, P_smul_of, P_smul_of] at hx
  exact (ofP_injective hx).symm

/-- (5.6): `Λ_F z = P ∂ (e_g z)`. -/
theorem boundaryF_eq (z : RefinedModule L MU) :
    T.boundaryF z = CoeffAlg.P L • of L (T.boundary (eg L MU z)) := by
  conv_lhs => rw [eq_of_add_ofP z]
  rw [map_add, ← P_smul_of, map_smul, boundaryF_of, boundaryF_of, RefinedModule.eg_apply, map_add, map_smul,
    P_smul_of, P_smul_of, P_smul, eg_ofP, ← map_add, P_smul_of]

/-- **Theorem 1.2** (1.7): `D_S ∂ = L ∂ D_U`. -/
theorem D_boundary (x : MU) : T.FS.D (T.boundary x) = (L : R) • T.boundary (T.FU.D x) := by
  have h := T.lemma_5_1 (of L x)
  rw [boundaryF_of, T.FS.F_P_smul_of, boundaryF_eq, neg_inj, P_smul_of, P_smul_of] at h
  have h' := ofP_injective h
  rw [← T.FU.D_apply] at h'
  rw [← h', smul_smul, Units.mul_inv, one_smul]

/-- **Theorem 1.2** (1.8), formal version: an eigenclass of index `n` over `U` has a boundary of
index `n - 1`. -/
theorem D_boundary_of_eigen {n : ℤ} {x : MU} (h : T.FU.D x = ((L ^ (-n) : Rˣ) : R) • x) :
    T.FS.D (T.boundary x) = ((L ^ (1 - n) : Rˣ) : R) • T.boundary x := by
  rw [D_boundary, h, map_smul, smul_smul, ← Units.val_mul, ← zpow_one_add, sub_eq_add_neg]

/-- (6.10): the exact condition for a boundary to satisfy the duality equation. -/
theorem D_boundary_iff (n : ℤ) (x : MU) :
    T.FS.D (T.boundary x) = ((L ^ (1 - n) : Rˣ) : R) • T.boundary x ↔
      T.boundary (T.FU.D x - ((L ^ (-n) : Rˣ) : R) • x) = 0 := by
  rw [D_boundary, map_sub, map_smul, sub_eq_zero, sub_eq_add_neg, zpow_one_add, Units.val_mul,
    mul_smul]
  constructor
  · intro h
    have h' := congrArg (fun y => ((L⁻¹ : Rˣ) : R) • y) h
    simpa only [smul_smul, Units.inv_mul, one_smul, ← mul_assoc, one_mul] using h'
  · intro h; rw [h]

/-- The ordinary operation `i^* j_*`, with `j_* = D_X j_! D_U`. -/
def ordinaryBoundary (x : MU) : MS := T.iPull (T.FX.D (T.jPush (T.FU.D x)))

/-- (5.7): `i^* j_* β = (1 - L) ∂ β`. -/
theorem ordinaryBoundary_eq (x : MU) :
    T.ordinaryBoundary x = (1 - (L : R)) • T.boundary x := by
  have h := congrArg (eg L MS) (T.boundaryF_of x)
  rw [P_smul_of, eg_ofP, boundaryF_apply, eg_map, jStar_apply, T.FX.eg_F, eg_map, ← T.FU.D_apply] at h
  exact h

/-- The class of a boundary computed from an eigenclass on `X` (the calculation in the proof of
Theorem 6.1): if `F_X x = a ^ n x` then `Λ_F (j^* x) = i^* x - a ^ (-n) F_S (i^* x)`. -/
theorem boundaryF_jPull {n : ℕ} {x : MX} (h : T.FX.F (of L x) = a L ^ n • of L x) :
    T.boundaryF (of L (T.jPull x)) = of L (T.iPull x) -
      (((aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) ^ n • T.FS.F (of L (T.iPull x)) := by
  have hU : T.FU.F (of L (T.jPull x)) = a L ^ n • of L (T.jPull x) := by
    rw [← map_of, ← T.jPull_FX, h, map_smul]
  have hj : map T.jPush (of L (T.jPull x)) = of L x - map T.iPush (of L (T.iPull x)) := by
    rw [map_of, map_of, ← map_sub]
    exact congrArg _ (eq_sub_of_add_eq (T.scissors x))
  have hu : (((aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) ^ n * a L ^ n = 1 := by
    rw [← mul_pow, ← coe_aUnit, Units.inv_mul, one_pow]
  rw [boundaryF_apply, jStar_apply, hU, map_smul, T.FX.F_smul, Φ.F_a_pow, hj, map_sub, h,
    T.FX_iPush, smul_sub, smul_smul, hu, one_smul, map_sub, map_smul, map_iPull_iPush, map_of]

/-- (6.3), formal version: the boundary of `j^* x` for an eigenclass `x` on `X`, when `i^* x` is a
combination of eigenclasses of index at most `n`. -/
theorem boundary_jPull {ι : Type*} (s : Finset ι) (m : ι → ℤ) (r : ι → ℕ) (z : ι → MS) {n : ℕ}
    {x : MX} (h : T.FX.F (of L x) = a L ^ n • of L x)
    (hz : ∀ ν ∈ s, T.FS.F (of L (z ν)) = a L ^ r ν • of L (z ν)) (hr : ∀ ν ∈ s, r ν ≤ n)
    (hx : T.iPull x = ∑ ν ∈ s, m ν • z ν) :
    T.boundary (T.jPull x) =
      ∑ ν ∈ s, m ν • (∑ q ∈ Finset.range (n - r ν), (L : R) ^ q) • z ν := by
  apply ofP_injective (L := L)
  rw [← P_smul_of, ← boundaryF_of, T.boundaryF_jPull h, hx]
  simp only [map_sum, map_zsmul, Finset.smul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hsplit : (((aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) ^ n * a L ^ r ν =
      (((aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) ^ (n - r ν) := by
    conv_lhs => rw [← Nat.sub_add_cancel (hr ν hν)]
    rw [pow_add, mul_assoc, ← mul_pow, ← coe_aUnit, Units.inv_mul, one_pow, mul_one]
  rw [hz ν hν, smul_comm _ (m ν), smul_smul, hsplit, ← smul_sub]
  congr 1
  rw [← one_smul (CoeffAlg L) (of L (z ν)), smul_smul, mul_one, ← sub_smul, one_sub_aInv_pow,
    mul_smul, ofR_smul_of, P_smul_of]

section Naturality

variable {MX' MU' MS' : Type*} [AddCommGroup MX'] [Module R MX'] [AddCommGroup MU'] [Module R MU']
  [AddCommGroup MS'] [Module R MS'] (T' : Φ.Pair MX' MU' MS')

/-- **Proposition 5.2**, formal version. It covers proper pushforward and open restriction: a
transformation of pairs that commutes with `j_!`, `i^*` and the refined involutions commutes with
the normalized boundary. -/
theorem boundary_natural (fX : MX →ₗ[R] MX') (fU : MU →ₗ[R] MU') (fS : MS →ₗ[R] MS')
    (hj : ∀ x, fX (T.jPush x) = T'.jPush (fU x)) (hi : ∀ x, fS (T.iPull x) = T'.iPull (fX x))
    (hX : ∀ z, T'.FX.F (map fX z) = map fX (T.FX.F z))
    (hU : ∀ z, T'.FU.F (map fU z) = map fU (T.FU.F z)) (x : MU) :
    fS (T.boundary x) = T'.boundary (fU x) := by
  have hj' : ∀ z : RefinedModule L MU, map fX (map T.jPush z) = map T'.jPush (map fU z) := fun z => by
    ext <;> simp [hj]
  have hi' : ∀ z : RefinedModule L MX, map fS (map T.iPull z) = map T'.iPull (map fX z) := fun z => by
    ext <;> simp [hi]
  have h : map fS (T.boundaryF (of L x)) = T'.boundaryF (of L (fU x)) := by
    rw [boundaryF_apply, boundaryF_apply, jStar_apply, jStar_apply, hi', ← hX, hj', ← hU, map_of]
  rw [boundaryF_of, boundaryF_of, P_smul_of, P_smul_of, map_ofP] at h
  exact ofP_injective h

end Naturality

end Pair

end RefinedInvolution

end MotivicDuality.Section4
