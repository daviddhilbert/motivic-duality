import MotivicDualitySection6.GeometricBoundary

/-!
# Operations that preserve the equation (Section 6.4)

The subgroups `E_n(S)` are preserved by proper pushforward and by open restriction. External products add the indices, multiplication by `𝕃 ^ q` raises the index by `2q`, and the
normalized boundary lowers it by one. So successive boundaries along a closed flag lower the index by the length of the flag. The first four do not use a hypothesis from the
literature.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section6

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

variable {X U S T : Object}

/-- Proper pushforward maps `E_n(S)` to `E_n(T)`. -/
theorem push_mem_eigen (hS : TrivialAction S) (hT : TrivialAction T) (p : Morphism S T) [IsProper p.hom] {n : ℤ} {x : RS S} (hx : x ∈ eigen hS n) :
    RS.push p x ∈ eigen hT n := by
  rw [mem_eigen] at *
  rw [relDuality_push hS hT, hx, map_smul]

/-- Restriction to an open subvariety maps `E_n(S)` to `E_n(T)`. -/
theorem restrict_mem_eigen (hS : TrivialAction S) (hT : TrivialAction T) (v : Morphism T S) [IsOpenImmersion v.hom] {n : ℤ} {x : RS S} (hx : x ∈ eigen hS n) :
    RS.restrict v x ∈ eigen hT n := by
  rw [mem_eigen] at *
  rw [relDuality_restrict hS hT, hx, map_smul]

/-- External products map `E_n(S) × E_m(T)` to `E_{n+m}(S × T)`. -/
theorem extProd_mem_eigen (hS : TrivialAction S) (hT : TrivialAction T) (hST : TrivialAction (prodObj S T)) {n m : ℤ} {x : RS S} {y : RS T}
    (hx : x ∈ eigen hS n) (hy : y ∈ eigen hT m) : RS.extProd S T x y ∈ eigen hST (n + m) := by
  rw [mem_eigen] at *
  rw [relDuality_extProd hS hT, hx, hy, map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← Units.val_mul, ← zpow_add]
  congr 3; ring

/-! ### Closed flags -/

/-- A closed flag `X ⊃ S₁ ⊃ ⋯ ⊃ S_k = B` of length `k`: each member is the closed part of an open-closed pair on the preceding one. -/
inductive ClosedFlag : Object → Object → ℕ → Type 1
  /-- The flag of length zero. -/
  | nil (B : Object) : ClosedFlag B B 0
  /-- A pair on `X` with closed part `S`, followed by a flag of `S`. -/
  | cons {X V S B : Object} {k : ℕ} (T : OpenClosedPair X V S) (F : ClosedFlag S B k) : ClosedFlag X B (k + 1)

/-- The successive boundaries along a closed flag: restriction to the open complement `X ∖ S₁`, boundary on `S₁`, restriction to `S₁ ∖ S₂`, boundary on `S₂`, and so on. -/
noncomputable def ClosedFlag.boundary : {X B : Object} → {k : ℕ} → ClosedFlag X B k → RS X →+ RS B
  | _, _, _, .nil B => AddMonoidHom.id (RS B)
  | _, _, _, .cons T F => F.boundary.comp (T.boundary.comp (RS.restrict T.j).toAddMonoidHom)

theorem ClosedFlag.trivial_end : {X B : Object} → {k : ℕ} → ClosedFlag X B k → TrivialAction X → TrivialAction B
  | _, _, _, .nil _, h => h
  | _, _, _, .cons T F, _ => F.trivial_end T.trivial_S

/-- The successive boundaries along a closed flag of length `k` map `E_n(X)` to `E_{n-k}(B)`: each boundary lowers the index by one. -/
theorem ClosedFlag.boundary_mem_eigen (hC : EquivariantCompactification) {X B : Object} {k : ℕ} (F : ClosedFlag X B k) (hX : TrivialAction X) (hB : TrivialAction B)
    {n : ℤ} {x : RS X} (hx : x ∈ eigen hX n) : F.boundary x ∈ eigen hB (n - k) := by
  induction F generalizing n with
  | nil B => simpa [ClosedFlag.boundary] using hx
  | cons T F ih =>
    have h := ih T.trivial_S hB (Section6.boundary_mem_eigen hC T (restrict_mem_eigen hX T.trivial_U T.j hx))
    rw [Nat.cast_add, Nat.cast_one, ← sub_sub, sub_right_comm]
    exact h

/-- A first boundary for a class on the open part, followed by the successive boundaries along a flag of length `k` of the closed part, maps `E_n(U)` to `E_{n-1-k}(B)`. -/
theorem ClosedFlag.boundary_boundary_mem_eigen (hC : EquivariantCompactification) (T : OpenClosedPair X U S) {B : Object} {k : ℕ} (F : ClosedFlag S B k)
    (hB : TrivialAction B) {n : ℤ} {x : RS U} (hx : x ∈ eigen T.trivial_U n) : F.boundary (T.boundary x) ∈ eigen hB (n - 1 - k) :=
  F.boundary_mem_eigen hC T.trivial_S hB (Section6.boundary_mem_eigen hC T hx)

end MotivicDuality.Section6
