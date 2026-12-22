import MotivicDualitySection3.ProperTube
import MotivicDualitySection3.ExternalTwists
import MotivicDualitySection3.ProjectiveSpace

/-!
# The duality map (3.5) and its functorialities

The duality map is the geometric volume of the twist. Its value on the Lefschetz class is the inverse of that class (3.7), read off from
the projective line, so it extends to the localized groups, as a semilinear map over the extension to the localized ring. It
commutes with proper pushforward, open restriction and external products.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.Closed (ambient)

variable {S T V Y : Object}

/-! ### The absolute duality map -/

/-- (3.5), on the unlocalized equivariant Grothendieck ring: the geometric volume of the twist. -/
def dualityHom : ModifiedRing →+* Rloc := vol_g.comp twistHom

theorem dualityHom_apply (r : ModifiedRing) : dualityHom r = vol_g (twistHom r) := rfl

/-- Over the point, the geometric volume of the relative twist is the absolute duality map. -/
theorem ptEquiv_volG_relTwist (x : K0 pt) :
    RS.ptEquiv (volG ResidueChart.point (relTwist pt_trivial ResidueChart.point x)) = dualityHom (K0.ptEquiv x) := by
  rw [volG_point, dualityHom_apply, twistHom_apply, LinearEquiv.symm_apply_apply]

/-- The duality map on a smooth proper variety of pure dimension `n`. -/
theorem dualityHom_smoothProper (W : Object) (n : ℕ) [SmoothOfRelativeDimension n W.toC] [IsProper W.toC] :
    dualityHom (K0.ringClass W) = (↑(Lunit⁻¹ ^ n) : Rloc) * algebraMap ModifiedRing Rloc (K0.ringClass W) := by
  let π : Morphism W pt := (Rel.toPt W).map
  have hp : IsProper π.hom := by
    have h : π.hom = W.toC ≫ inv pt.toC := by
      rw [← π.overC, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [h]
    infer_instance
  have hr : K0.ptEquiv (K0.cls (Rel.toPt W)) = K0.ringClass W := K0.ptRing_cls _
  have h := congrArg RS.ptEquiv (volG_relTwist_proper π ResidueChart.point pt_trivial n)
  change RS.ptEquiv (volG ResidueChart.point (relTwist pt_trivial ResidueChart.point (K0.cls (Rel.toPt W)))) =
    RS.ptEquiv ((↑(Lunit⁻¹ ^ n) : Rloc) • RS.ofK0 pt (K0.cls (Rel.toPt W))) at h
  rw [ptEquiv_volG_relTwist, hr, map_smul, RS.ptEquiv_ofK0, smul_eq_mul] at h
  exact h.trans (congrArg (fun r => (↑(Lunit⁻¹ ^ n) : Rloc) * algebraMap ModifiedRing Rloc r) hr)

/-- (3.7): the duality map inverts the Lefschetz class. -/
theorem dualityHom_affineLine : dualityHom modifiedAffineLineClass = ↑(Lunit⁻¹) := by
  obtain ⟨W, _, h1, h2, hW⟩ := exists_projectiveSpace 1
  have h := dualityHom_smoothProper W 1
  rw [hW, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one, map_add, map_one, map_add, map_one, ← Lunit_val,
    mul_add, mul_one, Units.inv_mul, add_comm] at h
  exact add_right_cancel h

theorem dualityHom_affineLine_isUnit : IsUnit (dualityHom modifiedAffineLineClass) :=
  dualityHom_affineLine ▸ Units.isUnit _

/-- The duality map on the localized ring. -/
def duality : Rloc →+* Rloc := IsLocalization.Away.lift modifiedAffineLineClass dualityHom_affineLine_isUnit

@[simp] theorem duality_algebraMap (r : ModifiedRing) : duality (algebraMap ModifiedRing Rloc r) = dualityHom r :=
  IsLocalization.Away.lift_eq _ _ r

/-- (3.7) for the localized duality map. -/
theorem duality_Lunit : duality (Lunit : Rloc) = ↑(Lunit⁻¹) := by
  rw [Lunit_val, duality_algebraMap, dualityHom_affineLine]

theorem duality_Lunit_inv : duality (↑(Lunit⁻¹) : Rloc) = (Lunit : Rloc) := by
  have h : duality (Lunit : Rloc) * duality (↑(Lunit⁻¹) : Rloc) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  rw [duality_Lunit] at h
  calc duality (↑(Lunit⁻¹) : Rloc) = (Lunit : Rloc) * (↑(Lunit⁻¹) * duality (↑(Lunit⁻¹) : Rloc)) := by
        rw [← mul_assoc, Units.mul_inv, one_mul]
    _ = Lunit := by rw [h, mul_one]

/-! ### The relative duality map on the unlocalized group -/

/-- A residue chart of a base with trivial action. -/
def someChart (hS : TrivialAction S) : ResidueChart S :=
  (exists_residueChart S hS (Classical.choice (exists_affineCoordinates S))).choose

/-- The relative twist and its volumes do not depend on the residue chart. -/
theorem relTwist_chart (hS : TrivialAction S) (c d : ResidueChart S) (x : K0 S) :
    relTwist hS d x = KVF.relabel (Morphism.id S) c d (relTwist hS c x) := by
  have : IsProper (Morphism.id S).hom := inferInstanceAs (IsProper (𝟙 S.scheme))
  rw [← relTwist_push hS hS, K0.push_id]

/-- (3.5), on the unlocalized relative group. -/
def relDualityK0 (hS : TrivialAction S) : K0 S →+ RS S := (volG (someChart hS)).comp (relTwist hS (someChart hS))

theorem relDualityK0_eq (hS : TrivialAction S) (c : ResidueChart S) (x : K0 S) :
    relDualityK0 hS x = volG c (relTwist hS c x) := by
  have h := DFunLike.congr_fun (volG_relabel (Morphism.id S) c (someChart hS)) (relTwist hS c x)
  change volG _ (KVF.relabel _ _ _ _) = RS.push _ _ at h
  rw [← relTwist_chart, RS.push_id] at h
  exact h

theorem relDualityK0_smul (hS : TrivialAction S) (r : ModifiedRing) (x : K0 S) :
    relDualityK0 hS (r • x) = dualityHom r • relDualityK0 hS x := by
  change volG _ (relTwist hS _ (r • x)) = _
  rw [relTwist_smul, volG_smul]
  rfl

/-! ### The relative duality map on the localized group -/

/-- The duality of the inverse of a power of the Lefschetz class. -/
private def dualityInv (s : Submonoid.powers modifiedAffineLineClass) : Rloc :=
  duality (IsLocalization.mk' Rloc (1 : ModifiedRing) s)

private theorem duality_mk' (r : ModifiedRing) (s : Submonoid.powers modifiedAffineLineClass) :
    duality (IsLocalization.mk' Rloc r s) = dualityInv s * dualityHom r := by
  rw [dualityInv, ← duality_algebraMap, ← map_mul]
  congr 1
  rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one]

private theorem dualityInv_mul (s : Submonoid.powers modifiedAffineLineClass) : dualityInv s * dualityHom s = 1 := by
  rw [← duality_mk', IsLocalization.mk'_self', map_one]

private theorem dualityInv_mul_mul (s t : Submonoid.powers modifiedAffineLineClass) :
    dualityInv (s * t) = dualityInv s * dualityInv t := by
  calc dualityInv (s * t) = dualityInv (s * t) * ((dualityInv s * dualityHom s) * (dualityInv t * dualityHom t)) := by
        rw [dualityInv_mul, dualityInv_mul, mul_one, mul_one]
    _ = (dualityInv (s * t) * dualityHom ↑(s * t)) * (dualityInv s * dualityInv t) := by
        rw [Submonoid.coe_mul, map_mul]; ring
    _ = _ := by rw [dualityInv_mul, one_mul]

private theorem dualityInv_congr (hS : TrivialAction S) (a b : K0 S × Submonoid.powers modifiedAffineLineClass)
    (h : a ≈ b) : dualityInv a.2 • relDualityK0 hS a.1 = dualityInv b.2 • relDualityK0 hS b.1 := by
  obtain ⟨u, hu⟩ := h
  change (u : ModifiedRing) • (b.2 : ModifiedRing) • a.1 = (u : ModifiedRing) • (a.2 : ModifiedRing) • b.1 at hu
  have h := congrArg (fun z => dualityInv u • relDualityK0 hS z) hu
  simp only [relDualityK0_smul, smul_smul (dualityInv u), dualityInv_mul, one_smul] at h
  calc dualityInv a.2 • relDualityK0 hS a.1 = (dualityInv a.2 * dualityInv b.2) • dualityHom b.2 • relDualityK0 hS a.1 := by
        rw [smul_smul, mul_assoc, dualityInv_mul, mul_one]
    _ = dualityInv b.2 • relDualityK0 hS b.1 := by
        rw [h, smul_smul, mul_comm (dualityInv a.2), mul_assoc, dualityInv_mul, mul_one]

private def relDualityFun (hS : TrivialAction S) (x : RS S) : RS S :=
  LocalizedModule.liftOn x (fun m => dualityInv m.2 • relDualityK0 hS m.1) (dualityInv_congr hS)

private theorem relDualityFun_mk (hS : TrivialAction S) (x : K0 S) (s : Submonoid.powers modifiedAffineLineClass) :
    relDualityFun hS (LocalizedModule.mk x s) = dualityInv s • relDualityK0 hS x := LocalizedModule.liftOn_mk _ _ _

/-- (3.5): the relative duality map, semilinear over the duality map of the localized ring. -/
def relDuality (hS : TrivialAction S) : RS S →ₛₗ[duality] RS S where
  toFun := relDualityFun hS
  map_add' x y := by
    induction x, y using LocalizedModule.induction_on₂ with
    | h x y s t =>
      rw [LocalizedModule.mk_add_mk, relDualityFun_mk, relDualityFun_mk, relDualityFun_mk]
      change dualityInv (s * t) • relDualityK0 hS ((t : ModifiedRing) • x + (s : ModifiedRing) • y) = _
      rw [map_add, relDualityK0_smul, relDualityK0_smul, dualityInv_mul_mul, smul_add, smul_smul, smul_smul, mul_assoc,
        dualityInv_mul, mul_one, mul_comm (dualityInv s), mul_assoc, dualityInv_mul, mul_one]
  map_smul' r x := by
    obtain ⟨a, t, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers modifiedAffineLineClass) r
    induction x using LocalizedModule.induction_on with
    | h x s =>
      have h : IsLocalization.mk' Rloc a t • (LocalizedModule.mk x s : RS S) = LocalizedModule.mk (a • x) (t * s) := by
        rw [← Localization.mk_eq_mk']
        exact LocalizedModule.mk_smul_mk a x t s
      rw [h, relDualityFun_mk, relDualityFun_mk, relDualityK0_smul, dualityInv_mul_mul, duality_mk',
        smul_smul, smul_smul]
      congr 1
      ring

/-- On unlocalized classes the relative duality map is the geometric volume of the relative twist, for every residue chart. -/
theorem relDuality_ofK0 (hS : TrivialAction S) (c : ResidueChart S) (x : K0 S) :
    relDuality hS (RS.ofK0 S x) = volG c (relTwist hS c x) := by
  change dualityInv 1 • relDualityK0 hS x = _
  have h : dualityInv 1 = 1 := by
    have := dualityInv_mul 1
    rwa [Submonoid.coe_one, map_one, mul_one] at this
  rw [h, one_smul, relDualityK0_eq hS c]

/-- Semilinearity, as in Theorem 3.3. -/
theorem relDuality_smul (hS : TrivialAction S) (r : Rloc) (x : RS S) :
    relDuality hS (r • x) = duality r • relDuality hS x := map_smulₛₗ _ _ _

/-! ### Functoriality -/

/-- Two semilinear maps from the localized group which agree on the unlocalized classes are equal. -/
theorem RS_semilinear_ext {M : Type*} [AddCommGroup M] [Module Rloc M] {σ : Rloc →+* Rloc} {f g : RS S →ₛₗ[σ] M}
    (h : ∀ x : K0 S, f (RS.ofK0 S x) = g (RS.ofK0 S x)) (x : RS S) : f x = g x := by
  induction x using RS.induction_on with
  | hc X => exact h _
  | hz => rw [map_zero, map_zero]
  | ha x y hx hy => rw [map_add, map_add, hx, hy]
  | hs r x hx => rw [map_smulₛₗ, map_smulₛₗ, hx]

/-- The relative duality map commutes with proper pushforward. -/
theorem relDuality_push (hS : TrivialAction S) (hT : TrivialAction T) (g : Morphism S T) [IsProper g.hom] (x : RS S) :
    relDuality hT (RS.push g x) = RS.push g (relDuality hS x) := by
  refine RS_semilinear_ext (f := (relDuality hT).comp (RS.push g)) (g := (RS.push g).comp (relDuality hS)) (fun y => ?_) x
  change relDuality hT (RS.push g (RS.ofK0 S y)) = RS.push g (relDuality hS (RS.ofK0 S y))
  rw [RS.push_ofK0, relDuality_ofK0 hT (someChart hT), relDuality_ofK0 hS (someChart hS), relTwist_push hS hT g (someChart hS)]
  exact DFunLike.congr_fun (volG_relabel g (someChart hS) (someChart hT)) _

/-- The relative duality map commutes with restriction to an open subvariety. -/
theorem relDuality_restrict (hS : TrivialAction S) (hV : TrivialAction V) (i : Morphism V S) [IsOpenImmersion i.hom]
    (x : RS S) : relDuality hV (RS.restrict i x) = RS.restrict i (relDuality hS x) := by
  refine RS_semilinear_ext (f := (relDuality hV).comp (RS.restrict i)) (g := (RS.restrict i).comp (relDuality hS))
    (fun y => ?_) x
  change relDuality hV (RS.restrict i (RS.ofK0 S y)) = RS.restrict i (relDuality hS (RS.ofK0 S y))
  rw [RS.restrict_ofK0, relDuality_ofK0 hV ((someChart hS).restrict i hV), relDuality_ofK0 hS (someChart hS), relTwist_restrict hS]
  exact DFunLike.congr_fun (volG_restrictLabel i (someChart hS) hV) _

/-- The relative duality map is compatible with external products. -/
theorem relDuality_extProd (hS : TrivialAction S) (hT : TrivialAction T) (hST : TrivialAction (prodObj S T))
    (x : RS S) (y : RS T) :
    relDuality hST (RS.extProd S T x y) = RS.extProd S T (relDuality hS x) (relDuality hT y) := by
  refine RS_semilinear_ext (f := (relDuality hST).comp ((RS.extProd S T).flip y))
    (g := ((RS.extProd S T).flip (relDuality hT y)).comp (relDuality hS)) (fun x' => ?_) x
  refine RS_semilinear_ext (f := (relDuality hST).comp (RS.extProd S T (RS.ofK0 S x')))
    (g := (RS.extProd S T (relDuality hS (RS.ofK0 S x'))).comp (relDuality hT)) (fun y' => ?_) y
  change relDuality hST (RS.extProd S T (RS.ofK0 S x') (RS.ofK0 T y')) =
    RS.extProd S T (relDuality hS (RS.ofK0 S x')) (relDuality hT (RS.ofK0 T y'))
  rw [RS.extProd_ofK0, relDuality_ofK0 hST ((someChart hS).prod (someChart hT)), relTwist_extProd hS hT hST,
    relDuality_ofK0 hS (someChart hS), relDuality_ofK0 hT (someChart hT), volG_prod]

/-- Over the point the relative duality map is the absolute one. -/
theorem ptEquiv_relDuality (x : RS pt) : RS.ptEquiv (relDuality pt_trivial x) = duality (RS.ptEquiv x) := by
  refine RS_semilinear_ext (f := (RS.ptEquiv.toLinearMap).comp (relDuality pt_trivial))
    (g := duality.toSemilinearMap.comp RS.ptEquiv.toLinearMap) (fun y => ?_) x
  change RS.ptEquiv (relDuality pt_trivial (RS.ofK0 pt y)) = duality (RS.ptEquiv (RS.ofK0 pt y))
  rw [relDuality_ofK0 _ ResidueChart.point, ptEquiv_volG_relTwist, RS.ptEquiv_ofK0, duality_algebraMap]

/-- The normalization (3.6): the relative duality map on a smooth source of pure dimension `n`, proper over the base. -/
theorem relDuality_smoothProper (hS : TrivialAction S) (p : Morphism Y S) [IsProper p.hom] (n : ℕ)
    [SmoothOfRelativeDimension n Y.toC] :
    relDuality hS (RS.cls ⟨Y, p⟩) = (↑(Lunit⁻¹ ^ n) : Rloc) • RS.cls ⟨Y, p⟩ :=
  (relDuality_ofK0 hS (someChart hS) _).trans (volG_relTwist_proper p (someChart hS) hS n)

end MotivicDuality.Section3
