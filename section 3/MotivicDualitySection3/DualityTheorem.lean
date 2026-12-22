import MotivicDualitySection3.Duality
import MotivicDualitySection3.Generation

/-!
# The duality theorem (Theorem 3.3)

Granting equivariant smooth compactifications, the classes of smooth sources proper over the base generate the relative group, and
the duality map is determined by its values on them. This gives involutivity, uniqueness, and the identity (3.8) for the bounded
volume.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

variable {S : Object}

/-- Additive maps on the relative group are determined by smooth sources proper over the base. -/
theorem smoothProper_hom_ext (hC : EquivariantCompactification) (hS : TrivialAction S) {G : Type*} [AddCommGroup G]
    {f g : K0 S →+ G} (h : ∀ n (Y : Rel S), Y.IsSmoothProper n → f (K0.cls Y) = g (K0.cls Y)) : f = g := by
  refine AddMonoidHom.eq_of_eqOn_dense (closure_smoothProper hC hS) ?_
  rintro _ ⟨n, Y, hY, rfl⟩
  exact h n Y hY

/-- The normalization (3.6) of the relative duality map. -/
theorem relDuality_normalized (hS : TrivialAction S) (n : ℕ) (Y : Rel S) (hY : Y.IsSmoothProper n) :
    relDuality hS (RS.cls Y) = (↑(Lunit⁻¹ ^ n) : Rloc) • RS.cls Y := by
  have := hY.smooth
  have := hY.proper
  exact relDuality_smoothProper hS Y.map n

theorem duality_Lunit_inv_pow (n : ℕ) : duality (↑(Lunit⁻¹ ^ n) : Rloc) = ↑(Lunit ^ n) := by
  rw [Units.val_pow_eq_pow_val, map_pow, duality_Lunit_inv, Units.val_pow_eq_pow_val]

private theorem relDuality_relDuality_ofK0 (hC : EquivariantCompactification) (hS : TrivialAction S) (x : K0 S) :
    relDuality hS (relDuality hS (RS.ofK0 S x)) = RS.ofK0 S x := by
  let D : K0 S →+ RS S := (relDuality hS).toAddMonoidHom.comp
    ((relDuality hS).toAddMonoidHom.comp (RS.ofK0 S).toAddMonoidHom)
  have h : D = (RS.ofK0 S).toAddMonoidHom := by
    refine smoothProper_hom_ext hC hS fun n Y hY => ?_
    change relDuality hS (relDuality hS (RS.cls Y)) = RS.cls Y
    rw [relDuality_normalized hS n Y hY, relDuality_smul, relDuality_normalized hS n Y hY, duality_Lunit_inv_pow, smul_smul,
      ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one, one_smul]
  exact DFunLike.congr_fun h x

/-- The duality map of the localized ring is an involution (Theorem 3.3). -/
theorem duality_duality (hC : EquivariantCompactification) (r : Rloc) : duality (duality r) = r := by
  have h (x : K0 pt) : duality (duality (RS.ptEquiv (RS.ofK0 pt x))) = RS.ptEquiv (RS.ofK0 pt x) := by
    rw [← ptEquiv_relDuality, ← ptEquiv_relDuality, relDuality_relDuality_ofK0 hC pt_trivial]
  have h' : (duality.comp duality).comp (algebraMap ModifiedRing Rloc) = (RingHom.id Rloc).comp (algebraMap ModifiedRing Rloc) := by
    ext1 r
    have he : RS.ptEquiv (RS.ofK0 pt (K0.ptEquiv.symm r)) = algebraMap ModifiedRing Rloc r := by
      rw [RS.ptEquiv_ofK0]
      exact congrArg (algebraMap ModifiedRing Rloc) (K0.ptEquiv.apply_symm_apply r)
    exact (congrArg (fun z => duality (duality z)) he).symm.trans ((h (K0.ptEquiv.symm r)).trans he)
  exact DFunLike.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers modifiedAffineLineClass) h') r

/-- The uniqueness in Theorem 3.3 over a point: a ring endomorphism with the normalization on smooth proper varieties is the duality
map. -/
theorem duality_unique (hC : EquivariantCompactification) (δ : Rloc →+* Rloc)
    (hδ : ∀ (n : ℕ) (W : Object), SmoothOfRelativeDimension n W.toC → IsProper W.toC →
      δ (rClass W) = (↑(Lunit⁻¹ ^ n) : Rloc) * rClass W) : δ = duality := by
  have h : (δ.toAddMonoidHom.comp (algebraMap ModifiedRing Rloc).toAddMonoidHom).comp K0.ptEquiv.toLinearMap.toAddMonoidHom =
      dualityHom.toAddMonoidHom.comp K0.ptEquiv.toLinearMap.toAddMonoidHom := by
    refine smoothProper_hom_ext hC pt_trivial fun n Y hY => ?_
    have := hY.smooth
    have := hY.proper
    have hp : IsProper Y.source.toC := by
      rw [← Y.map.overC]
      infer_instance
    have hr : K0.ptEquiv (K0.cls Y) = K0.ringClass Y.source := K0.ptRing_cls _
    change δ (algebraMap ModifiedRing Rloc (K0.ptEquiv (K0.cls Y))) = dualityHom (K0.ptEquiv (K0.cls Y))
    rw [hr]
    exact (hδ n Y.source inferInstance hp).trans (dualityHom_smoothProper Y.source n).symm
  refine IsLocalization.ringHom_ext (Submonoid.powers modifiedAffineLineClass) (RingHom.ext fun r => ?_)
  have hr := DFunLike.congr_fun h (K0.ptEquiv.symm r)
  change δ (algebraMap ModifiedRing Rloc (K0.ptEquiv (K0.ptEquiv.symm r))) = dualityHom (K0.ptEquiv (K0.ptEquiv.symm r)) at hr
  rw [LinearEquiv.apply_symm_apply] at hr
  exact hr.trans (duality_algebraMap r).symm

/-- The relative duality map is an involution (Theorem 3.3). -/
theorem relDuality_relDuality (hC : EquivariantCompactification) (hS : TrivialAction S) (x : RS S) :
    relDuality hS (relDuality hS x) = x := by
  induction x using RS.induction_on with
  | hc X => exact relDuality_relDuality_ofK0 hC hS _
  | hz => rw [map_zero, map_zero]
  | ha x y hx hy => rw [map_add, map_add, hx, hy]
  | hs r x hx => rw [relDuality_smul, relDuality_smul, duality_duality hC, hx]

/-- The uniqueness in Theorem 3.3: an additive map which inverts the Lefschetz class and has the normalization (3.6) is the
relative duality map. -/
theorem relDuality_unique (hC : EquivariantCompactification) (hS : TrivialAction S) (F : RS S →+ RS S)
    (hL : ∀ x, F ((Lunit : Rloc) • x) = (↑(Lunit⁻¹) : Rloc) • F x)
    (hF : ∀ n (Y : Rel S), Y.IsSmoothProper n → F (RS.cls Y) = (↑(Lunit⁻¹ ^ n) : Rloc) • RS.cls Y) (x : RS S) :
    F x = relDuality hS x := by
  have h0 : F.comp (RS.ofK0 S).toAddMonoidHom = (relDuality hS).toAddMonoidHom.comp (RS.ofK0 S).toAddMonoidHom :=
    smoothProper_hom_ext hC hS fun n Y hY => (hF n Y hY).trans (relDuality_normalized hS n Y hY).symm
  have hpow (n : ℕ) (y : RS S) : F ((Lunit : Rloc) ^ n • y) = (↑(Lunit⁻¹) : Rloc) ^ n • F y := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
    | succ n ih => rw [pow_succ', mul_smul, hL, ih, smul_smul, ← pow_succ']
  obtain ⟨n, y, hy⟩ := RS.exists_pow_smul x
  have h1 : F (RS.ofK0 S y) = relDuality hS (RS.ofK0 S y) := DFunLike.congr_fun h0 y
  rw [← hy, hpow, relDuality_smul, map_pow, duality_Lunit, ← Units.val_pow_eq_pow_val] at h1
  have h2 := congrArg (fun z => (↑((Lunit⁻¹ ^ n)⁻¹ : Rlocˣ) : Rloc) • z) h1
  simpa only [smul_smul, Units.inv_mul, one_smul] using h2

/-- (3.8): the bounded volume of the relative twist is the identity of the unlocalized group. -/
theorem volB_relTwist (hC : EquivariantCompactification) (hS : TrivialAction S) (c : ResidueChart S) (x : K0 S) :
    volB c (relTwist hS c x) = x := by
  have h : (volB c).comp (relTwist hS c) = AddMonoidHom.id (K0 S) :=
    smoothProper_hom_ext hC hS fun n Y hY => by
      have := hY.smooth
      have := hY.proper
      exact volB_relTwist_proper Y.map c hS n
  exact DFunLike.congr_fun h x

/-- (3.8) over the point: the bounded volume of the twist is the identity of the equivariant Grothendieck ring. -/
theorem vol_b_twistHom (hC : EquivariantCompactification) (r : ModifiedRing) : vol_b (twistHom r) = r := by
  rw [twistHom_apply, ← volB_point, volB_relTwist hC, LinearEquiv.apply_symm_apply]

/-- (3.8) on the localized group: the bounded volume of the relative twist extends to `RS S`, in exactly one way as a linear map, and the
extension is the identity. -/
theorem volB_relTwist_localized (hC : EquivariantCompactification) (hS : TrivialAction S) (c : ResidueChart S) :
    ∃ E : RS S →ₗ[Rloc] RS S, E = LinearMap.id ∧ (∀ x : K0 S, E (RS.ofK0 S x) = RS.ofK0 S (volB c (relTwist hS c x))) ∧
      ∀ E' : RS S →ₗ[Rloc] RS S, (∀ x : K0 S, E' (RS.ofK0 S x) = RS.ofK0 S (volB c (relTwist hS c x))) → E' = E := by
  have h (x : K0 S) : RS.ofK0 S (volB c (relTwist hS c x)) = RS.ofK0 S x := congrArg (RS.ofK0 S) (volB_relTwist hC hS c x)
  exact ⟨LinearMap.id, rfl, fun x => (h x).symm, fun E' hE => RS.hom_ext fun _ => (hE _).trans (h _)⟩

/-- The localized group is generated, as an additive group, by the products of powers of `𝕃` and `𝕃⁻¹` with the classes of smooth varieties
proper over the base. -/
theorem closure_smoothProper_localized (hC : EquivariantCompactification) (hS : TrivialAction S) (x : RS S) :
    x ∈ AddSubgroup.closure {z | ∃ (k : ℤ) (n : ℕ) (Y : Rel S), Y.IsSmoothProper n ∧ z = (↑(Lunit ^ k) : Rloc) • RS.cls Y} := by
  obtain ⟨m, y, hy⟩ := RS.exists_pow_smul x
  let G := AddSubgroup.closure {z | ∃ (k : ℤ) (n : ℕ) (Y : Rel S), Y.IsSmoothProper n ∧ z = (↑(Lunit ^ k) : Rloc) • RS.cls Y}
  have hx : x = (↑(Lunit ^ (-(m : ℤ))) : Rloc) • RS.ofK0 S y := by
    rw [← hy, ← Units.val_pow_eq_pow_val, smul_smul, ← Units.val_mul, zpow_neg, zpow_natCast, inv_mul_cancel, Units.val_one, one_smul]
  have hy' : y ∈ AddSubgroup.closure {x | ∃ r, ∃ Y : Rel S, Y.IsSmoothProper r ∧ x = K0.cls Y} :=
    closure_smoothProper hC hS ▸ AddSubgroup.mem_top y
  rw [hx]
  refine AddSubgroup.closure_induction (p := fun y _ => (↑(Lunit ^ (-(m : ℤ))) : Rloc) • RS.ofK0 S y ∈ G) ?_ ?_ ?_ ?_ hy'
  · rintro _ ⟨n, Y, hY, rfl⟩
    exact AddSubgroup.subset_closure ⟨-(m : ℤ), n, Y, hY, rfl⟩
  · rw [map_zero, smul_zero]
    exact G.zero_mem
  · intro a b _ _ ha hb
    rw [map_add, smul_add]
    exact G.add_mem ha hb
  · intro a _ ha
    rw [map_neg, smul_neg]
    exact G.neg_mem ha

end MotivicDuality.Section3
