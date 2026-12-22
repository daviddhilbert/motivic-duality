import MotivicDualitySection6.Eigenclasses

/-!
# Naturality, refined compatibility and explicit boundaries: the formal part

The formal content of Proposition 5.2, Corollary 6.2, Propositions 6.3 and 6.4 and Corollary 7.7, for the
interfaces of `MotivicDualitySection5.Formalism`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace MotivicDuality.Section4

open MotivicDuality.Section6

variable {R : Type*} [CommRing R] {L : Rˣ}

namespace RefinedInvolution

open RefinedModule

variable {Φ : RefinedInvolution L}

namespace OnModule

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A map commuting with the refined involutions commutes with ordinary duality. -/
theorem D_map (Ψ : Φ.OnModule M) (Ψ' : Φ.OnModule N) (f : M →ₗ[R] N)
    (h : ∀ z, Ψ'.F (map f z) = map f (Ψ.F z)) (x : M) : Ψ'.D (f x) = f (Ψ.D x) := by
  rw [D_apply, ← map_of, h, eg_map, ← D_apply]

/-- Two semilinear maps on refined modules agree if they agree on the constant coefficients. -/
theorem semilinear_ext {f g : RefinedModule L M →+ RefinedModule L N}
    (hf : ∀ (t : CoeffAlg L) z, f (t • z) = Φ.F t • f z)
    (hg : ∀ (t : CoeffAlg L) z, g (t • z) = Φ.F t • g z)
    (h : ∀ x : M, f (of L x) = g (of L x)) (z : RefinedModule L M) : f z = g z := by
  rw [eq_of_add_ofP z, ← P_smul_of, map_add, map_add, hf, hg, h, h]

/-- The costalk `i_x^! = D_k i_x^* D_S` of Corollary 7.7. -/
def costalk (Ψ : Φ.OnModule M) (Ψ' : Φ.OnModule N) (f : M →ₗ[R] N) : M →ₗ[R] N where
  toFun x := Ψ'.D (f (Ψ.D x))
  map_add' x y := by simp only [map_add]
  map_smul' r x := by rw [D_smul, map_smul, D_smul, Φ.D_D, RingHom.id_apply]

theorem costalk_apply (Ψ : Φ.OnModule M) (Ψ' : Φ.OnModule N) (f : M →ₗ[R] N) (x : M) :
    costalk Ψ Ψ' f x = Ψ'.D (f (Ψ.D x)) := rfl

/-- **Corollary 7.7** (7.13), formal version: for a class of exponent `n` over `S`, the dual of
the stalk is `L ^ (-n)` times the costalk. -/
theorem D_stalk_of_eigen (Ψ : Φ.OnModule M) (Ψ' : Φ.OnModule N) (f : M →ₗ[R] N) {n : ℤ} {x : M}
    (hx : x ∈ Ψ.eigen n) :
    Ψ'.D (f x) = ((L ^ (-n) : Rˣ) : R) • costalk Ψ Ψ' f x := by
  rw [mem_eigen] at hx
  rw [costalk_apply, hx, map_smul, D_smul, D_L_zpow, smul_smul, ← Units.val_mul, ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one, one_smul]

end OnModule

namespace Pair

variable {MX MU MS : Type*} [AddCommGroup MX] [Module R MX] [AddCommGroup MU] [Module R MU]
  [AddCommGroup MS] [Module R MS] (T : Φ.Pair MX MU MS)
  {MX' MU' MS' : Type*} [AddCommGroup MX'] [Module R MX'] [AddCommGroup MU'] [Module R MU']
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

/-- An eigenclass on `X` of index `0` has zero boundary. -/
theorem boundary_jPull_zero {x : MX} (h : T.FX.F (of L x) = of L x)
    (h' : T.iPull x = 0) : T.boundary (T.jPull x) = 0 := by
  have := T.boundary_jPull (∅ : Finset Unit) (fun _ => 0) (fun _ => 0) (fun _ => 0) (n := 0)
    (x := x) (by simpa using h) (by simp) (by simp) (by simpa using h')
  simpa using this

/-- **Proposition 6.3**, formal version. Let `x` be the class of the identity of a smooth `X` of
dimension `d`, and suppose that `i^* x` has index `d - r` for a center of codimension `r`. Then the
boundary is the class of the projective bundle of rank `r - 1`. -/
theorem boundary_smooth_center {d r : ℕ} (hr : r ≤ d) {x : MX}
    (hx : T.FX.F (of L x) = CoeffAlg.a L ^ d • of L x)
    (hs : T.FS.F (of L (T.iPull x)) = CoeffAlg.a L ^ (d - r) • of L (T.iPull x)) :
    T.boundary (T.jPull x) = (∑ q ∈ Finset.range r, (L : R) ^ q) • T.iPull x := by
  have h := T.boundary_jPull ({()} : Finset Unit) (fun _ => 1) (fun _ => d - r)
    (fun _ => T.iPull x) hx (by simpa using hs) (by simp) (by simp)
  simpa [Nat.sub_sub_self hr] using h

/-- **Proposition 6.4**, formal version: an inclusion-exclusion formula for `i^* x` with terms of
codimension `r I` gives the corresponding formula for the boundary. -/
theorem boundary_arrangement {ι : Type*} (s : Finset ι) (m : ι → ℤ) {d : ℕ} (r : ι → ℕ)
    (hr : ∀ I ∈ s, r I ≤ d) (z : ι → MS) {x : MX}
    (hx : T.FX.F (of L x) = CoeffAlg.a L ^ d • of L x)
    (hz : ∀ I ∈ s, T.FS.F (of L (z I)) = CoeffAlg.a L ^ (d - r I) • of L (z I))
    (hs : T.iPull x = ∑ I ∈ s, m I • z I) :
    T.boundary (T.jPull x) =
      ∑ I ∈ s, m I • (∑ q ∈ Finset.range (r I), (L : R) ^ q) • z I := by
  rw [T.boundary_jPull s m (fun I => d - r I) z hx hz (fun I _ => Nat.sub_le _ _) hs]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [Nat.sub_sub_self (hr I hI)]

/-- **Corollary 6.2** (6.4), formal version: if the boundary lowers the refined index of the generators
by one, then `F_S ∂ = a⁻¹ ∂ F_U` on the whole refined module. -/
theorem refined_compatibility (G : T.FU.SmoothProperGenerators)
    (h0 : ∀ x ∈ G.gen 0, T.boundary x = 0)
    (h1 : ∀ r, ∀ x ∈ G.gen (r + 1),
      T.FS.F (of L (T.boundary x)) = CoeffAlg.a L ^ r • of L (T.boundary x))
    (z : RefinedModule L MU) :
    T.FS.F (map T.boundary z) =
      (((CoeffAlg.aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) • map T.boundary (T.FU.F z) := by
  let f : RefinedModule L MU →+ RefinedModule L MS :=
    T.FS.F.comp (map (L := L) T.boundary).toAddMonoidHom
  let g : RefinedModule L MU →+ RefinedModule L MS :=
    (DistribSMul.toAddMonoidHom _ (((CoeffAlg.aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L)).comp
      ((map (L := L) T.boundary).toAddMonoidHom.comp T.FU.F)
  have hf : ∀ (t : CoeffAlg L) z, f (t • z) = Φ.F t • f z := fun t z => by
    change T.FS.F (map T.boundary (t • z)) = _
    rw [map_smul, T.FS.F_smul]; rfl
  have hg : ∀ (t : CoeffAlg L) z, g (t • z) = Φ.F t • g z := fun t z => by
    change (((CoeffAlg.aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) • map T.boundary (T.FU.F (t • z)) = _
    rw [T.FU.F_smul, map_smul, smul_comm]; rfl
  refine OnModule.semilinear_ext hf hg (fun x => ?_) z
  have hgen : ∀ r, ∀ x ∈ G.gen r, f (of L x) = g (of L x) := fun r x hx => by
    change T.FS.F (map T.boundary (of L x)) =
      (((CoeffAlg.aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) •
        map T.boundary (T.FU.F (of L x))
    rw [G.F_gen r x hx, map_smul, map_of]
    cases r with
    | zero => rw [h0 x hx]; simp
    | succ r =>
      rw [h1 r x hx, smul_smul, pow_succ', ← mul_assoc, ← CoeffAlg.coe_aUnit, Units.inv_mul,
        one_mul]
  have hx : x ∈ AddSubgroup.closure
      {y | ∃ r, ∃ q : ℤ, ∃ x ∈ G.gen r, y = ((L ^ q : Rˣ) : R) • x} := by
    rw [G.span]; trivial
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨r, q, x, hx, rfl⟩ := hy
    rw [← ofR_smul_of, hf, hg, hgen r x hx]
  | zero => rw [map_zero, map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, map_add, hy, hz]
  | neg y _ hy => rw [map_neg, map_neg, map_neg, hy]

end Pair

end RefinedInvolution

end MotivicDuality.Section4
