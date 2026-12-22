import MotivicDualitySection6.Classes
import MotivicDualitySection6.Compactifications

/-!
# Boundaries of smooth proper sources: Theorem 6.1 and Corollary 6.2

For an open-closed pair `(X, U, S)` the normalized boundary maps `G_n(U)` to `G_{n-1}(S)`. The class of a generator `Y → U` is computed on a compactification
`W → X`: if the class of the part of `W` over `S` is `∑ m_ν [Z_ν → S]`, with `Z_ν` smooth of pure dimension `r_ν < n` and proper over `S`, then the boundary is
`∑ m_ν [ℙ ^ (n - r_ν - 1) × Z_ν → S]`, (6.3). This formula is proved without a hypothesis from the literature; the existence of `W` and of the `Z_ν` uses
equivariant smooth compactifications.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section6

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

variable {X U S : Object}

/-- An element of the span of the smooth proper sources of dimension at most `m` is an integer combination of their classes. -/
theorem exists_combination {B : Object} {m : ℕ} {x : K0 B} (hx : x ∈ smoothProperSpan B m) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℤ) (r : ι → ℕ) (Z : ι → Rel B),
      (∀ ν, r ν ≤ m) ∧ (∀ ν, (Z ν).IsSmoothProper (r ν)) ∧ x = ∑ ν, c ν • K0.cls (Z ν) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨r, hr, Y, hY, rfl⟩ := hx
    exact ⟨Unit, inferInstance, fun _ => 1, fun _ => r, fun _ => Y, fun _ => hr, fun _ => hY, by simp⟩
  | zero => exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun ν => ν.elim, fun ν => ν.elim, fun ν => ν.elim, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ι, _, c, r, Z, h1, h2, rfl⟩ := hx
    obtain ⟨κ, _, c', r', Z', h1', h2', rfl⟩ := hy
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim c c', Sum.elim r r', Sum.elim Z Z', ?_, ?_, by simp⟩
    · rintro (ν | ν)
      exacts [h1 ν, h1' ν]
    · rintro (ν | ν)
      exacts [h2 ν, h2' ν]
  | neg x _ hx =>
    obtain ⟨ι, _, c, r, Z, h1, h2, rfl⟩ := hx
    exact ⟨ι, inferInstance, fun ν => -c ν, r, Z, h1, h2, by simp⟩

theorem geometric_sum_eq_projClass {k : ℕ} (hk : 0 < k) : ∑ q ∈ Finset.range k, (Lunit : Rloc) ^ q = projClass Lunit (k - 1) := by
  rw [projClass, Nat.sub_add_cancel hk]

/-- (6.3), for a given proper model: let `W → X` be proper with `W` smooth of pure dimension `n`. If the class of the part of `W` over `S` is `∑ m_ν [Z_ν → S]`, with `Z_ν` smooth
of pure dimension `r_ν < n` and proper over `S`, then the boundary of the class of the part over `U` is `∑ m_ν [ℙ ^ (n - r_ν - 1) × Z_ν → S]`. -/
theorem boundary_of_model (T : OpenClosedPair X U S) {n : ℕ} {W : Rel X} (hW : W.IsSmoothProper n) {ι : Type*} (s : Finset ι) (m : ι → ℤ) (r : ι → ℕ)
    (Z : ι → Rel S) (hZ : ∀ ν ∈ s, (Z ν).IsSmoothProper (r ν)) (hr : ∀ ν ∈ s, r ν < n)
    (hx : RS.restrict T.i (RS.cls W) = ∑ ν ∈ s, m ν • RS.cls (Z ν)) :
    T.boundary (RS.restrict T.j (RS.cls W)) = ∑ ν ∈ s, m ν • RS.cls ((Z ν).ext (projSpace (n - r ν - 1))) := by
  rw [T.boundary_restrict s m r (fun ν => RS.cls (Z ν)) (FS_normalized T.trivial n W hW)
    (fun ν hν => FS_normalized T.trivial_S (r ν) (Z ν) (hZ ν hν)) (fun ν hν => (hr ν hν).le) hx]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [geometric_sum_eq_projClass (Nat.sub_pos_of_lt (hr ν hν)), projClass_smul_cls]

/-- Theorem 6.1 with (6.3): let `Y` be smooth of pure dimension `n` and proper over `U`. It has a proper model `W → X`, smooth of pure dimension `n`, in which `Y` is a dense open
subvariety and the whole part over `U`. The part `Z` of `W` over `S` has dimension less than `n`. There are smooth proper sources `Z_ν → S` of pure dimensions `r_ν < n` with
`[Z → S] = ∑ m_ν [Z_ν → S]`, and then `∂ [Y → U] = ∑ m_ν [ℙ ^ (n - r_ν - 1) × Z_ν → S]`. -/
theorem exists_boundary_formula (hC : EquivariantCompactification) (T : OpenClosedPair X U S) {n : ℕ} {Y : Rel U} (hY : Y.IsSmoothProper n) :
    ∃ (W : Rel X) (k : Morphism Y.source W.source) (ι : Type) (_ : Fintype ι) (m : ι → ℤ) (r : ι → ℕ) (Z : ι → Rel S),
      IsProperModel T n Y W k ∧ topologicalKrullDim (W.restrict T.i).source.scheme < n ∧
      (∀ ν, r ν < n) ∧ (∀ ν, (Z ν).IsSmoothProper (r ν)) ∧ RS.cls (W.restrict T.i) = ∑ ν, m ν • RS.cls (Z ν) ∧
      T.boundary (RS.cls Y) = ∑ ν, m ν • RS.cls ((Z ν).ext (projSpace (n - r ν - 1))) := by
  obtain ⟨W, k, hW⟩ := exists_proper_model hC T hY
  have hdim := hW.dimension_lt
  have hYR : RS.restrict T.j (RS.cls W) = RS.cls Y := by rw [RS.cls, RS.restrict_ofK0, hW.restrict_cls]; rfl
  have key : ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℤ) (r : ι → ℕ) (Z : ι → Rel S), (∀ ν, r ν < n) ∧ (∀ ν, (Z ν).IsSmoothProper (r ν)) ∧
      K0.cls (W.restrict T.i) = ∑ ν, m ν • K0.cls (Z ν) := by
    cases n with
    | zero =>
      have he : IsEmpty (W.restrict T.i).source.scheme := ⟨fun x => hdim.not_ge (Order.krullDim_nonneg_iff.mpr
        ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩)⟩
      exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun ν => ν.elim, fun ν => ν.elim, fun ν => ν.elim, by simp [K0.cls_empty _ he]⟩
    | succ n =>
      have hle : topologicalKrullDim (W.restrict T.i).source.scheme ≤ n := ENat.WithBot.lt_add_one_iff.mp (by simpa only [Nat.cast_add, Nat.cast_one] using hdim)
      obtain ⟨ι, h, m, r, Z, h1, h2, h3⟩ := exists_combination (cls_mem_smoothProperSpan hC T.trivial_S n (W.restrict T.i) hle)
      exact ⟨ι, h, m, r, Z, fun ν => Nat.lt_succ_of_le (h1 ν), h2, h3⟩
  obtain ⟨ι, _, m, r, Z, h1, h2, h3⟩ := key
  have h4 : RS.cls (W.restrict T.i) = ∑ ν, m ν • RS.cls (Z ν) := by
    rw [RS.cls, h3, map_sum]
    exact Finset.sum_congr rfl fun ν _ => map_zsmul _ _ _
  refine ⟨W, k, ι, inferInstance, m, r, Z, hW, hdim, h1, h2, h4, ?_⟩
  rw [← hYR]
  exact boundary_of_model T hW.isSmoothProper Finset.univ m r Z (fun ν _ => h2 ν) (fun ν _ => h1 ν) (by rw [RS.restrict_cls, h4])

/-- **Theorem 6.1**, first inclusion of (6.2): `∂ G_n(U) ⊆ G_{n-1}(S)`, for every integer `n`. -/
theorem boundary_mem_geom (hC : EquivariantCompactification) (T : OpenClosedPair X U S) {n : ℤ} {x : RS U} (hx : x ∈ geom U n) :
    T.boundary x ∈ geom S (n - 1) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, rfl, Y, hY, rfl⟩ := hx
    obtain ⟨W, k, ι, _, m, r, Z, -, -, h1, h2, -, h⟩ := exists_boundary_formula hC T hY
    rw [h]
    refine sum_mem fun ν _ => zsmul_mem (cls_mem_geom_of_eq ?_ (ext_projSpace_isSmoothProper _ (h2 ν))) _
    have := h1 ν
    omega
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx

/-- The boundary of the class of a source finite over the ground field and proper over `U` is zero. -/
theorem boundary_dimension_zero (hC : EquivariantCompactification) (T : OpenClosedPair X U S) {Y : Rel U} (hY : Y.IsSmoothProper 0) :
    T.boundary (RS.cls Y) = 0 := by
  have h := boundary_mem_geom hC T (cls_mem_geom hY)
  rwa [geom_of_neg S (by simp), AddSubgroup.mem_bot] at h

/-- For such a source the two extensions agree: `j_*^F [Y → U] = j_! [Y → U]`. -/
theorem jStarF_dimension_zero (hC : EquivariantCompactification) (T : OpenClosedPair X U S) {Y : Rel U} (hY : Y.IsSmoothProper 0) :
    T.jStarF (RefinedModule.of Lunit (RS.cls Y)) = RefinedModule.of Lunit (RS.push T.j (RS.cls Y)) := by
  have h := T.jStarF_sub hC (RefinedModule.of Lunit (RS.cls Y))
  rw [T.boundaryF_of hC, boundary_dimension_zero hC T hY, map_zero, smul_zero, map_zero, sub_eq_zero, RefinedModule.map_of] at h
  exact h

/-! ### Refined compatibility -/

/-- Normalization on `G_n(S)`: `F_S x = a ^ n x`. -/
theorem FS_of_mem_geom (hS : TrivialAction S) {n : ℕ} {x : RS S} (hx : x ∈ geom S n) :
    FS hS (RefinedModule.of Lunit x) = CoeffAlg.a Lunit ^ n • RefinedModule.of Lunit x := by
  rw [geom_natCast] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    exact FS_normalized hS n Y hY
  | zero => rw [map_zero, map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | neg x _ hx => rw [map_neg, map_neg, hx, smul_neg]

/-- The extension `∂̃` of the normalized boundary to `𝓜_U → 𝓜_S`, linear for the coefficients `𝓡`. -/
noncomputable def refinedBoundary (hC : EquivariantCompactification) (T : OpenClosedPair X U S) : MS U →ₗ[CoeffAlg Lunit] MS S :=
  RefinedModule.map (T.boundaryLinear hC)

theorem refinedBoundary_of (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (x : RS U) :
    refinedBoundary hC T (RefinedModule.of Lunit x) = RefinedModule.of Lunit (T.boundary x) := RefinedModule.map_of _ _

/-- **Corollary 6.2** (6.4): `F_S ∂̃ = a⁻¹ ∂̃ F_U` on `𝓜_U`. -/
theorem FS_refinedBoundary (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (z : MS U) :
    FS T.trivial_S (refinedBoundary hC T z) =
      (((CoeffAlg.aUnit Lunit)⁻¹ : (CoeffAlg Lunit)ˣ) : CoeffAlg Lunit) • refinedBoundary hC T (FS T.trivial_U z) := by
  refine (T.toPair hC).refined_compatibility (generators hC T.trivial_U) ?_ ?_ z
  · rintro x ⟨Y, hY, rfl⟩
    exact boundary_dimension_zero hC T hY
  · rintro r x ⟨Y, hY, rfl⟩
    refine FS_of_mem_geom T.trivial_S ?_
    have h := boundary_mem_geom hC T (cls_mem_geom hY)
    rwa [show ((r + 1 : ℕ) : ℤ) - 1 = r by push_cast; ring] at h

/-- After (6.4): `F_U z = a ^ n z` implies `F_S ∂̃ z = a ^ (n - 1) ∂̃ z`, for every integer `n`. -/
theorem FS_refinedBoundary_of_eigen (hC : EquivariantCompactification) (T : OpenClosedPair X U S) {n : ℤ} {z : MS U}
    (hz : FS T.trivial_U z = ((CoeffAlg.aUnit Lunit ^ n : (CoeffAlg Lunit)ˣ) : CoeffAlg Lunit) • z) :
    FS T.trivial_S (refinedBoundary hC T z) =
      ((CoeffAlg.aUnit Lunit ^ (n - 1) : (CoeffAlg Lunit)ˣ) : CoeffAlg Lunit) • refinedBoundary hC T z := by
  rw [FS_refinedBoundary, hz, map_smul, smul_smul, ← Units.val_mul, zpow_sub_one, mul_comm]

/-- The normalized boundary lowers the index by one: `∂ E_n(U) ⊆ E_{n-1}(S)`. -/
theorem boundary_mem_eigen (hC : EquivariantCompactification) (T : OpenClosedPair X U S) {n : ℤ} {x : RS U} (hx : x ∈ eigen T.trivial_U n) :
    T.boundary x ∈ eigen T.trivial_S (n - 1) := by
  rw [mem_eigen] at *
  rw [T.relDuality_boundary hC, hx, T.boundary_smul hC, smul_smul, ← Units.val_mul, ← zpow_one_add]
  congr 3; ring

end MotivicDuality.Section6
