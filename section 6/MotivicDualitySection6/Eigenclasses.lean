import MotivicDualitySection5.Formalism

/-!
# Classes satisfying the duality equation: the formal part (Section 6)

Let `D` be the ordinary duality of a refined involution on `M`. This file defines the
eigensubgroups `E_n = {x : D x = L ^ (-n) x}` of (6.1), proves their stability properties that use only
semilinearity, and proves Proposition 6.5 for any family of generators with the formal properties of
smooth proper sources (`SmoothProperGenerators`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace MotivicDuality.Section6

variable {R : Type*} [CommRing R] {L : Rˣ}

/-- The class `1 + L + ⋯ + L ^ s` of projective space of dimension `s`. -/
def projClass (L : Rˣ) (s : ℕ) : R := ∑ q ∈ Finset.range (s + 1), (L : R) ^ q

theorem one_add_pow_eq (s : ℕ) :
    1 + (L : R) ^ (s + 2) = projClass L (s + 2) - (L : R) * projClass L s := by
  rw [projClass, projClass, Finset.sum_range_succ, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ']
  ring

end MotivicDuality.Section6

namespace MotivicDuality.Section4

open MotivicDuality.Section6

variable {R : Type*} [CommRing R] {L : Rˣ}

namespace RefinedInvolution

variable {Φ : RefinedInvolution L} {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

theorem D_L_zpow (Φ : RefinedInvolution L) (n : ℤ) :
    Φ.D ((L ^ n : Rˣ) : R) = ((L ^ (-n) : Rˣ) : R) := by
  have h : Units.map (Φ.D : R →* R) L = L⁻¹ := Units.ext Φ.D_L
  have h' := congrArg (Units.val (α := R)) (map_zpow (Units.map (Φ.D : R →* R)) L n)
  rw [h, inv_zpow, ← zpow_neg] at h'
  exact h'

namespace OnModule

variable (Ψ : Φ.OnModule M)

/-- (6.1): the subgroup of classes of duality exponent `n`. -/
def eigen (n : ℤ) : AddSubgroup M where
  carrier := {x | Ψ.D x = ((L ^ (-n) : Rˣ) : R) • x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, hx, hy, smul_add]
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_neg, hx, smul_neg]

theorem mem_eigen {n : ℤ} {x : M} : x ∈ Ψ.eigen n ↔ Ψ.D x = ((L ^ (-n) : Rˣ) : R) • x := Iff.rfl

/-- The Tate shift raises the index by `2 q`. -/
theorem tate_mem_eigen {n : ℤ} {x : M} (h : x ∈ Ψ.eigen n) (q : ℤ) :
    ((L ^ q : Rˣ) : R) • x ∈ Ψ.eigen (n + 2 * q) := by
  rw [mem_eigen] at *
  rw [D_smul, h, D_L_zpow, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add,
    ← zpow_add]
  congr 3; ring

/-- Maps commuting with duality preserve the index. This covers proper pushforward and open
restriction. -/
theorem map_mem_eigen (Ψ' : Φ.OnModule N) (f : M →ₗ[R] N) (hf : ∀ x, Ψ'.D (f x) = f (Ψ.D x))
    {n : ℤ} {x : M} (h : x ∈ Ψ.eigen n) : f x ∈ Ψ'.eigen n := by
  rw [mem_eigen] at *
  rw [hf, h, map_smul]

/-- Pairings compatible with duality add the indices. This covers external products. -/
theorem pairing_mem_eigen {Q : Type*} [AddCommGroup Q] [Module R Q] (Ψ' : Φ.OnModule N)
    (Ψ'' : Φ.OnModule Q) (b : M →ₗ[R] N →ₗ[R] Q)
    (hb : ∀ x y, Ψ''.D (b x y) = b (Ψ.D x) (Ψ'.D y)) {m n : ℤ} {x : M} {y : N}
    (hx : x ∈ Ψ.eigen m) (hy : y ∈ Ψ'.eigen n) : b x y ∈ Ψ''.eigen (m + n) := by
  rw [mem_eigen] at *
  rw [hb, hx, hy, map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← Units.val_mul, ← zpow_add]
  congr 3; ring

/-- A family of sets of classes, indexed by dimension, with the formal properties of the classes of
smooth pure-dimensional sources proper over the base. -/
structure SmoothProperGenerators where
  /-- The classes of sources of dimension `r`. -/
  gen : ℕ → Set M
  /-- Normalization of the refined involution. -/
  F_gen : ∀ r, ∀ x ∈ gen r, Ψ.F (RefinedModule.of L x) = CoeffAlg.a L ^ r • RefinedModule.of L x
  /-- Products with projective spaces. -/
  proj_gen : ∀ r s, ∀ x ∈ gen r, projClass L s • x ∈ gen (r + s)
  /-- The Tate twists of the classes generate. -/
  span : AddSubgroup.closure {y | ∃ r, ∃ q : ℤ, ∃ x ∈ gen r, y = ((L ^ q : Rˣ) : R) • x} = ⊤

namespace SmoothProperGenerators

variable {Ψ} (G : Ψ.SmoothProperGenerators)

/-- The group `G_n(S)` of Section 6.1: the integer span of the generators of dimension `n`. -/
def geom (n : ℕ) : AddSubgroup M := AddSubgroup.closure (G.gen n)

/-- The group `T_n(S)` of Section 6.5. -/
def tate (n : ℤ) : AddSubgroup M :=
  AddSubgroup.closure {y | ∃ r : ℕ, ∃ q : ℤ, ∃ x ∈ G.gen r, (r : ℤ) + 2 * q = n ∧
    y = ((L ^ q : Rˣ) : R) • x}

theorem D_gen {r : ℕ} {x : M} (h : x ∈ G.gen r) : x ∈ Ψ.eigen r := by
  rw [mem_eigen, Ψ.D_of_F_eq (G.F_gen r x h), zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]

/-- `G_n(S) ⊆ E_n(S)`. -/
theorem geom_le_eigen (n : ℕ) : G.geom n ≤ Ψ.eigen n :=
  (AddSubgroup.closure_le _).mpr fun _ hx => G.D_gen hx

/-- **Proposition 6.5**, second inclusion: `T_n(S) ⊆ E_n(S)`. -/
theorem tate_le_eigen (n : ℤ) : G.tate n ≤ Ψ.eigen n := by
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro _ ⟨r, q, x, hx, rfl, rfl⟩
  exact Ψ.tate_mem_eigen (G.D_gen hx) q

theorem tate_mem {n : ℤ} {r : ℕ} {q : ℤ} {x : M} (hx : x ∈ G.gen r) (h : (r : ℤ) + 2 * q = n) :
    ((L ^ q : Rˣ) : R) • x ∈ G.tate n :=
  AddSubgroup.subset_closure ⟨r, q, x, hx, h, rfl⟩

/-- The case `s ≥ 0` of the calculation in Proposition 6.5. -/
theorem norm_mem_aux {n : ℤ} {r : ℕ} {q : ℤ} {s : ℕ} {x : M} (hx : x ∈ G.gen r)
    (h : (r : ℤ) + 2 * q + s = n) :
    ((L ^ q : Rˣ) : R) • x + ((L ^ (q + s) : Rˣ) : R) • x ∈ G.tate n := by
  have hq : ((L ^ (q + s) : Rˣ) : R) = ((L ^ q : Rˣ) : R) * (L : R) ^ s := by
    rw [zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  match s, h, hq with
  | 0, h, hq =>
    have := G.tate_mem hx (n := n) (q := q) (by simpa using h)
    simpa using add_mem this this
  | 1, h, hq =>
    have hp := G.tate_mem (G.proj_gen r 1 x hx) (n := n) (q := q) (by push_cast at h ⊢; linarith)
    convert hp using 1
    rw [hq, smul_smul, ← add_smul, projClass, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    congr 1; ring
  | s + 2, h, hq =>
    have h1 := G.tate_mem (G.proj_gen r (s + 2) x hx) (n := n) (q := q)
      (by push_cast at h ⊢; linarith)
    have h2 := G.tate_mem (G.proj_gen r s x hx) (n := n) (q := q + 1)
      (by push_cast at h ⊢; linarith)
    convert sub_mem h1 h2 using 1
    rw [hq, smul_smul, smul_smul, ← add_smul, ← sub_smul, zpow_add_one, Units.val_mul]
    congr 1
    linear_combination ((L ^ q : Rˣ) : R) * one_add_pow_eq (L := L) s

/-- `N_n(α) = α + L ^ n D α` lies in `T_n(S)` for every class. -/
theorem norm_mem (n : ℤ) (x : M) : x + ((L ^ n : Rˣ) : R) • Ψ.D x ∈ G.tate n := by
  have hx : x ∈ AddSubgroup.closure
      {y | ∃ r, ∃ q : ℤ, ∃ x ∈ G.gen r, y = ((L ^ q : Rˣ) : R) • x} := by
    rw [G.span]; trivial
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨r, q, x, hx, rfl⟩ := hy
    have hD : ((L ^ n : Rˣ) : R) • Ψ.D (((L ^ q : Rˣ) : R) • x) =
        ((L ^ (n - q - r) : Rˣ) : R) • x := by
      rw [D_smul, D_L_zpow, G.D_gen hx, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
        ← zpow_add, ← zpow_add]
      congr 3
    rw [hD]
    rcases le_total 0 (n - r - 2 * q) with hs | hs
    · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hs
      have h := G.norm_mem_aux hx (n := n) (q := q) (s := s) (by linarith)
      rwa [show q + (s : ℤ) = n - q - r by linarith] at h
    · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hs)
      have h := G.norm_mem_aux hx (n := n) (q := n - q - r) (s := s) (by linarith)
      rw [show n - q - r + (s : ℤ) = q by linarith] at h
      rwa [add_comm]
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add, smul_add, add_add_add_comm]
    exact add_mem hy hz
  | neg y _ hy =>
    rw [map_neg, smul_neg, ← neg_add]
    exact neg_mem hy

/-- **Proposition 6.5**, first inclusion: `2 E_n(S) ⊆ T_n(S)`. -/
theorem two_nsmul_eigen_le (n : ℤ) {x : M} (hx : x ∈ Ψ.eigen n) : 2 • x ∈ G.tate n := by
  have h := G.norm_mem n x
  rw [mem_eigen] at hx
  rwa [hx, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
    one_smul, ← two_nsmul] at h

/-- **Proposition 6.5**, formal version: `2 E_n(S) ⊆ T_n(S) ⊆ E_n(S)`. In particular the quotient
`E_n(S) / T_n(S)` is annihilated by `2`. -/
theorem eigen_description (n : ℤ) :
    (∀ x ∈ Ψ.eigen n, 2 • x ∈ G.tate n) ∧ G.tate n ≤ Ψ.eigen n :=
  ⟨fun _ hx => G.two_nsmul_eigen_le n hx, G.tate_le_eigen n⟩

end SmoothProperGenerators

end OnModule

end RefinedInvolution

end MotivicDuality.Section4
