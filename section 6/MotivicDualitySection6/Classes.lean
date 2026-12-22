import MotivicDualitySection6.FormalBoundaries
import MotivicDualitySection5.Boundaries
import MotivicDualitySection3.Generation
import MotivicDualitySection3.Products
import MotivicDualitySection3.ProjectiveSpace

/-!
# The subgroups `E_n(S)`, `G_n(S)` and `T_n(S)` of `R_S`

For a variety `S` with trivial action and an integer `n`:

* `eigen hS n` is `E_n(S)`, the classes `α` with `D_S α = 𝕃 ^ (-n) α`, (6.1);
* `geom S n` is `G_n(S)`, the integer span of the classes `[Y → S]` with `Y` smooth of pure dimension `n` and proper over `S`; it is zero for `n < 0`;
* `tate S n` is `T_n(S)`, the integer span of the classes `𝕃 ^ q [Y → S]` with `Y` smooth of pure dimension `r`, proper over `S`, and `r + 2 q = n`.

The file proves `G_n(S) ⊆ T_n(S) ⊆ E_n(S)`, without a hypothesis from the literature, and shows that the classes of smooth proper sources are a family of
generators in the sense of `SmoothProperGenerators`, which uses equivariant smooth compactifications.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section6

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

variable {S : Object}

/-! ### Projective spaces -/

open private projectiveObject projectiveObject_trivial projectiveObject_smooth projectiveObject_proper projectiveCell projectiveCellInclusion cellEmbedding_immersion cells_partition
  affineSpace_ringClass from MotivicDualitySection3.ProjectiveSpace

/-- Projective space of dimension `r` over the ground field, with trivial action: the projective spectrum of the polynomial ring in `r + 1` variables. -/
noncomputable def projSpace (r : ℕ) : Object := projectiveObject (r + 1)

theorem projSpace_trivial (r : ℕ) : TrivialAction (projSpace r) := projectiveObject_trivial _

instance projSpace_smooth (r : ℕ) : SmoothOfRelativeDimension r (projSpace r).toC := projectiveObject_smooth r

instance projSpace_proper (r : ℕ) : IsProper (projSpace r).toC := projectiveObject_proper _

/-- `[ℙ ^ r] = 1 + 𝕃 + ⋯ + 𝕃 ^ r`. -/
theorem rClass_projSpace (r : ℕ) : rClass (projSpace r) = projClass Lunit r := by
  have hc : K0.ringClass (projSpace r) = ∑ q ∈ Finset.range (r + 1), modifiedAffineLineClass ^ q := by
    let (i : Fin (r + 1)) : IsImmersion (projectiveCellInclusion i).hom := cellEmbedding_immersion i
    have h := objectClass_finite_immersed_partition (projectiveObject (r + 1)) projectiveCell projectiveCellInclusion cells_partition
    change Ideal.Quotient.mk linearActionIdeal (objectClass (projectiveObject (r + 1))) = _
    rw [h, map_sum]
    change (∑ i : Fin (r + 1), K0.ringClass (projectiveCell i)) = _
    simp_rw [projectiveCell, affineSpace_ringClass]
    exact Fin.sum_univ_eq_sum_range (fun q => modifiedAffineLineClass ^ q) (r + 1)
  rw [rClass, hc, projClass, map_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [map_pow, Lunit_val]

/-- The product of projective space of dimension `s` with a source over `S` is smooth and proper over `S` if the source is. -/
theorem ext_projSpace_isSmoothProper {r : ℕ} (s : ℕ) {Y : Rel S} (hY : Y.IsSmoothProper r) : (Y.ext (projSpace s)).IsSmoothProper (r + s) := by
  rw [add_comm]
  exact Rel.IsSmoothProper.ext (projSpace_smooth s) (projSpace_proper s) hY

/-- `[ℙ ^ s] [Y → S] = [ℙ ^ s × Y → S]`. -/
theorem projClass_smul_cls (s : ℕ) (Y : Rel S) : projClass Lunit s • RS.cls Y = RS.cls (Y.ext (projSpace s)) := by
  rw [← rClass_projSpace, RS.rClass_smul_cls]

/-! ### The three subgroups -/

theorem duality_Lunit_zpow (n : ℤ) : duality (↑(Lunit ^ n) : Rloc) = ↑(Lunit ^ (-n)) := by
  have h : Units.map (duality : Rloc →* Rloc) Lunit = Lunit⁻¹ := Units.ext duality_Lunit
  have h' := congrArg (Units.val (α := Rloc)) (map_zpow (Units.map (duality : Rloc →* Rloc)) Lunit n)
  rw [h, inv_zpow, ← zpow_neg] at h'
  exact h'

/-- (6.1): the subgroup `E_n(S)` of the classes `α` with `D_S α = 𝕃 ^ (-n) α`. -/
noncomputable def eigen (hS : TrivialAction S) (n : ℤ) : AddSubgroup (RS S) where
  carrier := {x | relDuality hS x = (↑(Lunit ^ (-n)) : Rloc) • x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, hx, hy, smul_add]
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_neg, hx, smul_neg]

theorem mem_eigen {hS : TrivialAction S} {n : ℤ} {x : RS S} : x ∈ eigen hS n ↔ relDuality hS x = (↑(Lunit ^ (-n)) : Rloc) • x := Iff.rfl

/-- `G_n(S)`: the integer span of the classes of sources smooth of pure dimension `n` and proper over `S`. -/
noncomputable def geom (S : Object) (n : ℤ) : AddSubgroup (RS S) :=
  AddSubgroup.closure {x | ∃ r : ℕ, (r : ℤ) = n ∧ ∃ Y : Rel S, Y.IsSmoothProper r ∧ x = RS.cls Y}

theorem cls_mem_geom {r : ℕ} {Y : Rel S} (hY : Y.IsSmoothProper r) : RS.cls Y ∈ geom S r :=
  AddSubgroup.subset_closure ⟨r, rfl, Y, hY, rfl⟩

theorem cls_mem_geom_of_eq {r : ℕ} {n : ℤ} (h : (r : ℤ) = n) {Y : Rel S} (hY : Y.IsSmoothProper r) : RS.cls Y ∈ geom S n :=
  AddSubgroup.subset_closure ⟨r, h, Y, hY, rfl⟩

/-- For a natural number `n`, `G_n(S)` is generated by the classes of smooth proper sources of dimension `n`. -/
theorem geom_natCast (S : Object) (n : ℕ) : geom S n = AddSubgroup.closure {x | ∃ Y : Rel S, Y.IsSmoothProper n ∧ x = RS.cls Y} := by
  refine congrArg AddSubgroup.closure (Set.ext fun x => ⟨?_, fun ⟨Y, hY, hx⟩ => ⟨n, rfl, Y, hY, hx⟩⟩)
  rintro ⟨r, hr, Y, hY, hx⟩
  obtain rfl : r = n := by exact_mod_cast hr
  exact ⟨Y, hY, hx⟩

/-- `G_n(S) = 0` for `n < 0`. -/
theorem geom_of_neg (S : Object) {n : ℤ} (hn : n < 0) : geom S n = ⊥ := by
  refine AddSubgroup.closure_eq_bot_iff.mpr ?_
  rintro x ⟨r, hr, -⟩
  omega

/-- `T_n(S)`: the integer span of the classes `𝕃 ^ q [Y → S]` with `Y` smooth of pure dimension `r`, proper over `S`, and `r + 2 q = n`. -/
noncomputable def tate (S : Object) (n : ℤ) : AddSubgroup (RS S) :=
  AddSubgroup.closure {x | ∃ (r : ℕ) (q : ℤ) (Y : Rel S), Y.IsSmoothProper r ∧ (r : ℤ) + 2 * q = n ∧ x = (↑(Lunit ^ q) : Rloc) • RS.cls Y}

/-- `G_n(S) ⊆ T_n(S)`. -/
theorem geom_le_tate (S : Object) (n : ℤ) : geom S n ≤ tate S n := by
  refine AddSubgroup.closure_mono ?_
  rintro x ⟨r, hr, Y, hY, rfl⟩
  exact ⟨r, 0, Y, hY, by omega, by simp⟩

/-- The Tate shift: `𝕃 ^ q E_n(S) ⊆ E_{n + 2 q}(S)`. -/
theorem zpow_smul_mem_eigen {hS : TrivialAction S} {n : ℤ} {x : RS S} (hx : x ∈ eigen hS n) (q : ℤ) :
    (↑(Lunit ^ q) : Rloc) • x ∈ eigen hS (n + 2 * q) := by
  rw [mem_eigen] at *
  rw [relDuality_smul, hx, duality_Lunit_zpow, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
  congr 3; ring

/-- A smooth source of pure dimension `r`, proper over `S`, has its class in `E_r(S)`. -/
theorem cls_mem_eigen (hS : TrivialAction S) {r : ℕ} {Y : Rel S} (hY : Y.IsSmoothProper r) : RS.cls Y ∈ eigen hS r := by
  rw [mem_eigen, relDuality_normalized hS r Y hY, zpow_neg, zpow_natCast, inv_pow]

/-- `T_n(S) ⊆ E_n(S)`. -/
theorem tate_le_eigen (hS : TrivialAction S) (n : ℤ) : tate S n ≤ eigen hS n := by
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro _ ⟨r, q, Y, hY, rfl, rfl⟩
  exact zpow_smul_mem_eigen (cls_mem_eigen hS hY) q

/-- `G_n(S) ⊆ E_n(S)`. -/
theorem geom_le_eigen (hS : TrivialAction S) (n : ℤ) : geom S n ≤ eigen hS n := (geom_le_tate S n).trans (tate_le_eigen hS n)

/-- The product of a class of `G_n(S)` with projective space of dimension `s` lies in `G_{n+s}(S)`. -/
theorem projClass_smul_mem_geom {n : ℤ} {x : RS S} (hx : x ∈ geom S n) (s : ℕ) : projClass Lunit s • x ∈ geom S (n + s) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨r, rfl, Y, hY, rfl⟩ := hx
    rw [projClass_smul_cls]
    exact cls_mem_geom_of_eq (by push_cast; rfl) (ext_projSpace_isSmoothProper s hY)
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx

/-! ### Smooth proper sources generate -/

/-- The classes `𝕃 ^ q [Y → S]` with `Y` smooth of pure dimension and proper over `S` generate `R_S` as a group. -/
theorem closure_zpow_smul_cls (hC : EquivariantCompactification) (hS : TrivialAction S) :
    AddSubgroup.closure {y : RS S | ∃ r : ℕ, ∃ q : ℤ, ∃ x ∈ {x | ∃ Y : Rel S, Y.IsSmoothProper r ∧ x = RS.cls Y},
      y = (↑(Lunit ^ q) : Rloc) • x} = ⊤ := by
  refine top_unique fun x _ => ?_
  obtain ⟨n, y, h⟩ := RS.exists_pow_smul x
  have hx : x = (↑(Lunit ^ (-(n : ℤ))) : Rloc) • RS.ofK0 S y := by
    rw [← h, smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast, inv_mul_cancel, Units.val_one, one_smul]
  rw [hx]
  have hy : y ∈ AddSubgroup.closure {x | ∃ r, ∃ Y : Rel S, Y.IsSmoothProper r ∧ x = K0.cls Y} := by
    rw [closure_smoothProper hC hS]; trivial
  clear hx h
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨r, Y, hY, rfl⟩ := hy
    exact AddSubgroup.subset_closure ⟨r, -(n : ℤ), _, ⟨Y, hY, rfl⟩, rfl⟩
  | zero => rw [map_zero, smul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add, smul_add]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg, smul_neg]; exact neg_mem hy

/-- The classes of the sources smooth of pure dimension and proper over `S`, as a family of generators for the formal arguments. -/
noncomputable def generators (hC : EquivariantCompactification) (hS : TrivialAction S) : (refinedOnModule hC hS).SmoothProperGenerators where
  gen r := {x | ∃ Y : Rel S, Y.IsSmoothProper r ∧ x = RS.cls Y}
  F_gen := by
    rintro r x ⟨Y, hY, rfl⟩
    exact FS_normalized hS r Y hY
  proj_gen := by
    rintro r s x ⟨Y, hY, rfl⟩
    exact ⟨_, ext_projSpace_isSmoothProper s hY, projClass_smul_cls s Y⟩
  span := closure_zpow_smul_cls hC hS

theorem generators_eigen (hC : EquivariantCompactification) (hS : TrivialAction S) (n : ℤ) :
    (refinedOnModule hC hS).eigen n = eigen hS n := by
  ext x
  rw [RefinedInvolution.OnModule.mem_eigen, mem_eigen, refinedOnModule_D]

theorem generators_tate (hC : EquivariantCompactification) (hS : TrivialAction S) (n : ℤ) : (generators hC hS).tate n = tate S n := by
  refine congrArg AddSubgroup.closure (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨r, q, _, ⟨Y, hY, rfl⟩, h, rfl⟩
    exact ⟨r, q, Y, hY, h, rfl⟩
  · rintro ⟨r, q, Y, hY, h, rfl⟩
    exact ⟨r, q, _, ⟨Y, hY, rfl⟩, h, rfl⟩

theorem generators_geom (hC : EquivariantCompactification) (hS : TrivialAction S) (n : ℕ) : (generators hC hS).geom n = geom S n :=
  (geom_natCast S n).symm

/-- Proposition 6.5 (6.11): `2 E_n(S) ⊆ T_n(S)`. -/
theorem two_nsmul_eigen_mem_tate (hC : EquivariantCompactification) (hS : TrivialAction S) (n : ℤ) {x : RS S} (hx : x ∈ eigen hS n) :
    2 • x ∈ tate S n := by
  rw [← generators_tate hC hS]
  exact (generators hC hS).two_nsmul_eigen_le n (by rwa [generators_eigen])

/-- The proof of Proposition 6.5: `α + 𝕃 ^ n D_S α` lies in `T_n(S)` for every class `α`. -/
theorem norm_mem_tate (hC : EquivariantCompactification) (hS : TrivialAction S) (n : ℤ) (x : RS S) :
    x + (↑(Lunit ^ n) : Rloc) • relDuality hS x ∈ tate S n := by
  have h := (generators hC hS).norm_mem n x
  rwa [generators_tate, refinedOnModule_D] at h

end MotivicDuality.Section6
