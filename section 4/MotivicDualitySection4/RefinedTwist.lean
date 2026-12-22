import MotivicDualitySection4.LogVolume
import MotivicDualitySection4.Extension
import MotivicDualitySection3.Duality

/-!
# The refined volume of the twist (4.12)–(4.16)

`F_S` is the refined volume of the twist `T_S`, as in (4.12). On a smooth source of pure dimension `n`, proper over the base, its value is
`a ^ n` times the class of the source (4.13), since the class of the twist is bounded of degree `n`. The projective line gives
`F(𝕃) = 𝕃 a ^ 2` (4.14), which is a unit, so `F_S` extends to the localized group, semilinearly over the extension of `F` to the
localized ring. With `F(P) = -𝕃⁻¹ P` (4.15) the maps extend to the coefficient algebra (`Fpt`) and to `𝓜_S` (`FS`). They commute with proper
pushforward, open restriction and external products, and the geometric evaluation carries them to the duality maps of Section 3.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section4

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section3
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.Closed (ambient)

variable {S T V Y : Object}

/-! ### The refined map over a point -/

/-- (4.12) over a point, on the unlocalized equivariant Grothendieck ring: the refined volume of the twist. -/
def FptHom : ModifiedRing →+* CoeffAlg Lunit := volLogAbs.comp twistHom

theorem FptHom_apply (r : ModifiedRing) : FptHom r = volLogAbs (twistHom r) := rfl

/-- Over the point, the refined volume of the relative twist is the absolute map. -/
theorem ptRefined_volLog_relTwist (x : K0 pt) :
    ptRefined (volLog ResidueChart.point (relTwist pt_trivial ResidueChart.point x)) = FptHom (K0.ptEquiv x) := by
  rw [volLog_point, FptHom_apply, twistHom_apply, LinearEquiv.symm_apply_apply]

/-- (4.13) for every residue chart, before localization. -/
theorem volLog_relTwist_proper (p : Morphism Y S) [IsProper p.hom] (c : ResidueChart S) (hS : TrivialAction S) (n : ℕ)
    [SmoothOfRelativeDimension n Y.toC] :
    volLog c (relTwist hS c (K0.cls ⟨Y, p⟩)) = CoeffAlg.a Lunit ^ n • RefinedModule.of Lunit (RS.cls ⟨Y, p⟩) := by
  rw [volLog_of_boundedOfDegree (relTwist_mem_boundedOfDegree p c hS n), volB_relTwist_proper p c hS n]
  rfl

/-- (4.13) over a point: the value on a smooth proper variety of pure dimension `n`. -/
theorem FptHom_smoothProper (W : Object) (n : ℕ) [SmoothOfRelativeDimension n W.toC] [IsProper W.toC] :
    FptHom (K0.ringClass W) = CoeffAlg.a Lunit ^ n * CoeffAlg.ofR Lunit (algebraMap ModifiedRing Rloc (K0.ringClass W)) := by
  let π : Morphism W pt := (Rel.toPt W).map
  have hp : IsProper π.hom := by
    have h : π.hom = W.toC ≫ inv pt.toC := by
      rw [← π.overC, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [h]
    infer_instance
  have hr : K0.ptEquiv (K0.cls (Rel.toPt W)) = K0.ringClass W := K0.ptRing_cls _
  have h := congrArg ptRefined (volLog_relTwist_proper π ResidueChart.point pt_trivial n)
  change ptRefined (volLog ResidueChart.point (relTwist pt_trivial ResidueChart.point (K0.cls (Rel.toPt W)))) =
    ptRefined (CoeffAlg.a Lunit ^ n • RefinedModule.of Lunit (RS.ofK0 pt (K0.cls (Rel.toPt W)))) at h
  rw [ptRefined_volLog_relTwist, hr, map_smul, ptRefined_of, RS.ptEquiv_ofK0, smul_eq_mul] at h
  exact h.trans (congrArg (fun r => CoeffAlg.a Lunit ^ n * CoeffAlg.ofR Lunit (algebraMap ModifiedRing Rloc r)) hr)

/-- (4.14): `F(𝕃) = a (𝕃 + 1) - 1`, from the projective line. -/
theorem FptHom_affineLine_eq :
    FptHom modifiedAffineLineClass = CoeffAlg.a Lunit * (CoeffAlg.ofR Lunit (Lunit : Rloc) + 1) - 1 := by
  obtain ⟨W, _, h1, h2, hW⟩ := exists_projectiveSpace 1
  have h := FptHom_smoothProper W 1
  rw [hW, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, pow_one, map_add, map_one, map_add, map_one, ← Lunit_val,
    map_add, map_one] at h
  linear_combination h

/-- (4.14): `F(𝕃) = 𝕃 a ^ 2`. -/
theorem FptHom_affineLine : FptHom modifiedAffineLineClass = CoeffAlg.ofR Lunit (Lunit : Rloc) * CoeffAlg.a Lunit ^ 2 :=
  FptHom_affineLine_eq.trans CoeffAlg.a_mul_L_add_one

theorem FptHom_affineLine_isUnit : IsUnit (FptHom modifiedAffineLineClass) := by
  rw [FptHom_affineLine]
  exact ((Units.isUnit Lunit).map (CoeffAlg.ofR Lunit)).mul ((Units.isUnit (CoeffAlg.aUnit Lunit)).pow 2)

/-- The extension of `F` to the localized ring. -/
def FptLoc : Rloc →+* CoeffAlg Lunit := IsLocalization.Away.lift modifiedAffineLineClass FptHom_affineLine_isUnit

@[simp] theorem FptLoc_algebraMap (r : ModifiedRing) : FptLoc (algebraMap ModifiedRing Rloc r) = FptHom r :=
  IsLocalization.Away.lift_eq _ _ r

/-- (4.14) for the localized map. -/
theorem FptLoc_Lunit : FptLoc (Lunit : Rloc) = CoeffAlg.ofR Lunit (Lunit : Rloc) * CoeffAlg.a Lunit ^ 2 := by
  exact (congrArg FptLoc Lunit_val).trans ((FptLoc_algebraMap _).trans FptHom_affineLine)

/-- The extension of `F` to the coefficient algebra, with `F(P) = -𝕃⁻¹ P`. -/
def Fpt : CoeffAlg Lunit →+* CoeffAlg Lunit := extendF FptLoc FptLoc_Lunit

theorem Fpt_ofR (r : Rloc) : Fpt (CoeffAlg.ofR Lunit r) = FptLoc r := extendF_ofR _ _ r

/-- (4.15). -/
theorem Fpt_P : Fpt (CoeffAlg.P Lunit) = -(CoeffAlg.ofR Lunit (↑(Lunit⁻¹) : Rloc) * CoeffAlg.P Lunit) := extendF_P _ _

theorem Fpt_L : Fpt (CoeffAlg.ofR Lunit (Lunit : Rloc)) = CoeffAlg.ofR Lunit (Lunit : Rloc) * CoeffAlg.a Lunit ^ 2 :=
  (Fpt_ofR _).trans FptLoc_Lunit

/-- `F(a⁻¹) = a`. -/
theorem Fpt_aInv : Fpt (((CoeffAlg.aUnit Lunit)⁻¹ : (CoeffAlg Lunit)ˣ) : CoeffAlg Lunit) = CoeffAlg.a Lunit := by
  rw [CoeffAlg.coe_aUnit_inv, map_sub, map_one, Fpt_P, CoeffAlg.a_eq, sub_neg_eq_add]

/-- `F(a) = a⁻¹`. -/
theorem Fpt_a : Fpt (CoeffAlg.a Lunit) = (((CoeffAlg.aUnit Lunit)⁻¹ : (CoeffAlg Lunit)ˣ) : CoeffAlg Lunit) := by
  have h : Fpt (CoeffAlg.a Lunit) * CoeffAlg.a Lunit = 1 := by
    have h := congrArg Fpt (CoeffAlg.aUnit Lunit).mul_inv
    rwa [map_mul, Fpt_aInv, map_one] at h
  exact (Units.mul_eq_one_iff_eq_inv (u := CoeffAlg.aUnit Lunit)).mp h

theorem Fpt_a_pow (n : ℕ) :
    Fpt (CoeffAlg.a Lunit ^ n) = (((CoeffAlg.aUnit Lunit)⁻¹ : (CoeffAlg Lunit)ˣ) : CoeffAlg Lunit) ^ n := by rw [map_pow, Fpt_a]

/-! ### The refined map over a base, on the unlocalized group -/

/-- (4.12): `F_S = Vol_{log,S} T_S`, on the unlocalized relative group. -/
def FK0 (hS : TrivialAction S) : K0 S →+ MS S := (volLog (someChart hS)).comp (relTwist hS (someChart hS))

/-- (4.12), for every residue chart. -/
theorem FK0_eq (hS : TrivialAction S) (c : ResidueChart S) (x : K0 S) : FK0 hS x = volLog c (relTwist hS c x) := by
  change volLog _ (relTwist hS _ x) = _
  rw [relTwist_chart hS c (someChart hS), volLog_chart]

theorem FK0_smul (hS : TrivialAction S) (r : ModifiedRing) (x : K0 S) : FK0 hS (r • x) = FptHom r • FK0 hS x := by
  change volLog _ (relTwist hS _ (r • x)) = _
  rw [relTwist_smul, volLog_smul]
  rfl

/-- (4.13): the value on a smooth source of pure dimension `n`, proper over the base. -/
theorem FK0_smoothProper (hS : TrivialAction S) (p : Morphism Y S) [IsProper p.hom] (n : ℕ) [SmoothOfRelativeDimension n Y.toC] :
    FK0 hS (K0.cls ⟨Y, p⟩) = CoeffAlg.a Lunit ^ n • RefinedModule.of Lunit (RS.cls ⟨Y, p⟩) :=
  volLog_relTwist_proper p (someChart hS) hS n

/-! ### Extension to the localized group -/

private def FInv (s : Submonoid.powers modifiedAffineLineClass) : CoeffAlg Lunit :=
  FptLoc (IsLocalization.mk' Rloc (1 : ModifiedRing) s)

private theorem F_mk' (r : ModifiedRing) (s : Submonoid.powers modifiedAffineLineClass) :
    FptLoc (IsLocalization.mk' Rloc r s) = FInv s * FptHom r := by
  rw [FInv, ← FptLoc_algebraMap, ← map_mul]
  congr 1
  rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one]

private theorem FInv_mul (s : Submonoid.powers modifiedAffineLineClass) : FInv s * FptHom s = 1 := by
  rw [← F_mk', IsLocalization.mk'_self', map_one]

private theorem FInv_mul_mul (s t : Submonoid.powers modifiedAffineLineClass) : FInv (s * t) = FInv s * FInv t := by
  calc FInv (s * t) = FInv (s * t) * ((FInv s * FptHom s) * (FInv t * FptHom t)) := by
        rw [FInv_mul, FInv_mul, mul_one, mul_one]
    _ = (FInv (s * t) * FptHom ↑(s * t)) * (FInv s * FInv t) := by
        rw [Submonoid.coe_mul, map_mul]; ring
    _ = _ := by rw [FInv_mul, one_mul]

private theorem FInv_congr (hS : TrivialAction S) (x y : K0 S × Submonoid.powers modifiedAffineLineClass)
    (h : x ≈ y) : FInv x.2 • FK0 hS x.1 = FInv y.2 • FK0 hS y.1 := by
  obtain ⟨u, hu⟩ := h
  change (u : ModifiedRing) • (y.2 : ModifiedRing) • x.1 = (u : ModifiedRing) • (x.2 : ModifiedRing) • y.1 at hu
  have h := congrArg (fun z => FInv u • FK0 hS z) hu
  simp only [FK0_smul, smul_smul (FInv u), FInv_mul, one_smul] at h
  calc FInv x.2 • FK0 hS x.1 = (FInv x.2 * FInv y.2) • FptHom y.2 • FK0 hS x.1 := by
        rw [smul_smul, mul_assoc, FInv_mul, mul_one]
    _ = FInv y.2 • FK0 hS y.1 := by
        rw [h, smul_smul, mul_comm (FInv x.2), mul_assoc, FInv_mul, mul_one]

private def FLocFun (hS : TrivialAction S) (x : RS S) : MS S :=
  LocalizedModule.liftOn x (fun m => FInv m.2 • FK0 hS m.1) (FInv_congr hS)

private theorem FLocFun_mk (hS : TrivialAction S) (x : K0 S) (s : Submonoid.powers modifiedAffineLineClass) :
    FLocFun hS (LocalizedModule.mk x s) = FInv s • FK0 hS x := LocalizedModule.liftOn_mk _ _ _

/-- The map `F_S` on `R_S`, semilinear over the map `F` of the localized ring. -/
def FLoc (hS : TrivialAction S) : RS S →ₛₗ[FptLoc] MS S where
  toFun := FLocFun hS
  map_add' x y := by
    induction x, y using LocalizedModule.induction_on₂ with
    | h x y s t =>
      rw [LocalizedModule.mk_add_mk, FLocFun_mk, FLocFun_mk, FLocFun_mk]
      change FInv (s * t) • FK0 hS ((t : ModifiedRing) • x + (s : ModifiedRing) • y) = _
      rw [map_add, FK0_smul, FK0_smul, FInv_mul_mul, smul_add, smul_smul, smul_smul, mul_assoc,
        FInv_mul, mul_one, mul_comm (FInv s), mul_assoc, FInv_mul, mul_one]
  map_smul' r x := by
    obtain ⟨b, t, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers modifiedAffineLineClass) r
    induction x using LocalizedModule.induction_on with
    | h x s =>
      have h : IsLocalization.mk' Rloc b t • (LocalizedModule.mk x s : RS S) = LocalizedModule.mk (b • x) (t * s) := by
        rw [← Localization.mk_eq_mk']
        exact LocalizedModule.mk_smul_mk b x t s
      rw [h, FLocFun_mk, FLocFun_mk, FK0_smul, FInv_mul_mul, F_mk', smul_smul, smul_smul]
      congr 1
      ring

theorem FLoc_ofK0' (hS : TrivialAction S) (x : K0 S) : FLoc hS (RS.ofK0 S x) = FK0 hS x := by
  change FInv 1 • FK0 hS x = _
  have h : FInv 1 = 1 := by
    have := FInv_mul 1
    rwa [Submonoid.coe_one, map_one, mul_one] at this
  rw [h, one_smul]

/-- (4.12): on unlocalized classes `F_S` is the refined volume of the relative twist, for every residue chart. -/
theorem FLoc_ofK0 (hS : TrivialAction S) (c : ResidueChart S) (x : K0 S) :
    FLoc hS (RS.ofK0 S x) = volLog c (relTwist hS c x) := by rw [FLoc_ofK0', FK0_eq hS c]

/-- Semilinearity on `R_S`. -/
theorem FLoc_smul (hS : TrivialAction S) (r : Rloc) (x : RS S) : FLoc hS (r • x) = FptLoc r • FLoc hS x := map_smulₛₗ _ _ _

/-- Two semilinear maps from the localized group to a module over the coefficient algebra agree if they agree on unlocalized classes. -/
theorem RS_refined_ext {M : Type*} [AddCommGroup M] [Module (CoeffAlg Lunit) M] {f g : RS S →ₛₗ[FptLoc] M}
    (h : ∀ x : K0 S, f (RS.ofK0 S x) = g (RS.ofK0 S x)) (x : RS S) : f x = g x := by
  induction x using RS.induction_on with
  | hc X => exact h _
  | hz => rw [map_zero, map_zero]
  | ha x y hx hy => rw [map_add, map_add, hx, hy]
  | hs r x hx => rw [map_smulₛₗ, map_smulₛₗ, hx]

/-! ### Extension to `𝓜_S` -/

/-- The map `F_S` on `𝓜_S`, semilinear over the map `F` of the coefficient algebra, with `F(P) = -𝕃⁻¹ P`. -/
def FS (hS : TrivialAction S) : MS S →ₛₗ[Fpt] MS S where
  toFun := extendModule (L := Lunit) (FLoc hS).toAddMonoidHom
  map_add' := map_add _
  map_smul' := extendModule_smul FptLoc FptLoc_Lunit (FLoc_smul hS)

theorem FS_of' (hS : TrivialAction S) (x : RS S) : FS hS (RefinedModule.of Lunit x) = FLoc hS x :=
  extendModule_of (L := Lunit) (FLoc hS).toAddMonoidHom x

/-- (4.12) for the map on `𝓜_S`. -/
theorem FS_ofK0 (hS : TrivialAction S) (c : ResidueChart S) (x : K0 S) :
    FS hS (RefinedModule.of Lunit (RS.ofK0 S x)) = volLog c (relTwist hS c x) := by rw [FS_of', FLoc_ofK0 hS c]

/-- External semilinearity over the coefficient algebra. -/
theorem FS_smul (hS : TrivialAction S) (t : CoeffAlg Lunit) (z : MS S) : FS hS (t • z) = Fpt t • FS hS z := map_smulₛₗ _ _ _

/-- (4.13): the normalization on a smooth source of pure dimension `n`, proper over the base. -/
theorem FS_smoothProper (hS : TrivialAction S) (p : Morphism Y S) [IsProper p.hom] (n : ℕ) [SmoothOfRelativeDimension n Y.toC] :
    FS hS (RefinedModule.of Lunit (RS.cls ⟨Y, p⟩)) = CoeffAlg.a Lunit ^ n • RefinedModule.of Lunit (RS.cls ⟨Y, p⟩) :=
  (FS_of' hS _).trans ((FLoc_ofK0' hS _).trans (FK0_smoothProper hS p n))

/-- Two semilinear maps on `𝓜_S` agree if they agree on unlocalized classes. -/
theorem MS_semilinear_ext {M : Type*} [AddCommGroup M] [Module (CoeffAlg Lunit) M] {f g : MS S →ₛₗ[Fpt] M}
    (h : ∀ x : K0 S, f (RefinedModule.of Lunit (RS.ofK0 S x)) = g (RefinedModule.of Lunit (RS.ofK0 S x))) (z : MS S) :
    f z = g z := by
  have h' (x : RS S) : f (RefinedModule.of Lunit x) = g (RefinedModule.of Lunit x) := by
    induction x using RS.induction_on with
    | hc X => exact h _
    | hz => rw [map_zero, map_zero, map_zero]
    | ha x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | hs r x hx => rw [← RefinedModule.ofR_smul_of, map_smulₛₗ, map_smulₛₗ, hx]
  rw [RefinedModule.eq_of_add_ofP z, ← RefinedModule.P_smul_of, map_add, map_add, map_smulₛₗ, map_smulₛₗ, h', h']

/-! ### Functoriality -/

/-- Proposition 4.2: `F_S` commutes with proper pushforward. -/
theorem FS_push (hS : TrivialAction S) (hT : TrivialAction T) (g : Morphism S T) [IsProper g.hom] (z : MS S) :
    FS hT (RefinedModule.map (RS.push g) z) = RefinedModule.map (RS.push g) (FS hS z) := by
  refine MS_semilinear_ext (f := (FS hT).comp (RefinedModule.map (L := Lunit) (RS.push g)))
    (g := (RefinedModule.map (L := Lunit) (RS.push g)).comp (FS hS)) (fun y => ?_) z
  change FS hT (RefinedModule.map (RS.push g) (RefinedModule.of Lunit (RS.ofK0 S y))) =
    RefinedModule.map (RS.push g) (FS hS (RefinedModule.of Lunit (RS.ofK0 S y)))
  rw [RefinedModule.map_of, RS.push_ofK0, FS_ofK0 hT (someChart hT), FS_ofK0 hS (someChart hS),
    relTwist_push hS hT g (someChart hS), volLog_relabel]

/-- Proposition 4.2: `F_S` commutes with restriction to an open subvariety. -/
theorem FS_restrict (hS : TrivialAction S) (hV : TrivialAction V) (i : Morphism V S) [IsOpenImmersion i.hom] (z : MS S) :
    FS hV (RefinedModule.map (RS.restrict i) z) = RefinedModule.map (RS.restrict i) (FS hS z) := by
  refine MS_semilinear_ext (f := (FS hV).comp (RefinedModule.map (L := Lunit) (RS.restrict i)))
    (g := (RefinedModule.map (L := Lunit) (RS.restrict i)).comp (FS hS)) (fun y => ?_) z
  change FS hV (RefinedModule.map (RS.restrict i) (RefinedModule.of Lunit (RS.ofK0 S y))) =
    RefinedModule.map (RS.restrict i) (FS hS (RefinedModule.of Lunit (RS.ofK0 S y)))
  rw [RefinedModule.map_of, RS.restrict_ofK0, FS_ofK0 hV ((someChart hS).restrict i hV), FS_ofK0 hS (someChart hS),
    relTwist_restrict hS, volLog_restrictLabel]

/-- `F_S` is compatible with external products. -/
theorem FS_extProd (hS : TrivialAction S) (hT : TrivialAction T) (hST : TrivialAction (prodObj S T)) (z : MS S) (w : MS T) :
    FS hST (MS.extProd S T z w) = MS.extProd S T (FS hS z) (FS hT w) := by
  refine MS_semilinear_ext (f := (FS hST).comp ((MS.extProd S T).flip w))
    (g := ((MS.extProd S T).flip (FS hT w)).comp (FS hS)) (fun x => ?_) z
  refine MS_semilinear_ext (f := (FS hST).comp (MS.extProd S T (RefinedModule.of Lunit (RS.ofK0 S x))))
    (g := (MS.extProd S T (FS hS (RefinedModule.of Lunit (RS.ofK0 S x)))).comp (FS hT)) (fun y => ?_) w
  change FS hST (MS.extProd S T (RefinedModule.of Lunit (RS.ofK0 S x)) (RefinedModule.of Lunit (RS.ofK0 T y))) =
    MS.extProd S T (FS hS (RefinedModule.of Lunit (RS.ofK0 S x))) (FS hT (RefinedModule.of Lunit (RS.ofK0 T y)))
  rw [MS.extProd_of, RS.extProd_ofK0, FS_ofK0 hST ((someChart hS).prod (someChart hT)), relTwist_extProd hS hT hST,
    FS_ofK0 hS (someChart hS), FS_ofK0 hT (someChart hT), volLog_prod]

/-- Over a point `F_S` is the map `F` of the coefficient algebra. -/
theorem ptRefined_FS (z : MS pt) : ptRefined (FS pt_trivial z) = Fpt (ptRefined z) := by
  refine MS_semilinear_ext (f := ptRefined.toLinearMap.comp (FS pt_trivial))
    (g := Fpt.toSemilinearMap.comp ptRefined.toLinearMap) (fun y => ?_) z
  change ptRefined (FS pt_trivial (RefinedModule.of Lunit (RS.ofK0 pt y))) =
    Fpt (ptRefined (RefinedModule.of Lunit (RS.ofK0 pt y)))
  rw [FS_ofK0 _ ResidueChart.point, ptRefined_volLog_relTwist, ptRefined_of, RS.ptEquiv_ofK0, Fpt_ofR, FptLoc_algebraMap]

/-! ### The geometric evaluation -/

/-- (4.16) over a point, on the unlocalized ring: the geometric evaluation of `F` is the duality map. -/
theorem eg_FptHom (r : ModifiedRing) : CoeffAlg.eg Lunit (FptHom r) = dualityHom r := by
  have h1 := congrArg RS.ptEquiv (eg_volLog ResidueChart.point (relTwist pt_trivial ResidueChart.point (K0.ptEquiv.symm r)))
  have h2 := ptRefined_volLog_relTwist (K0.ptEquiv.symm r)
  rw [ptEquiv_volG_relTwist, LinearEquiv.apply_symm_apply] at h1
  rw [LinearEquiv.apply_symm_apply] at h2
  rw [← h1, ← h2]
  generalize volLog ResidueChart.point (relTwist pt_trivial ResidueChart.point (K0.ptEquiv.symm r)) = y
  rw [RefinedModule.eg_apply, map_add, map_smul]
  rfl

/-- (4.16) over a point: `e_g (F r) = D r` for `r` in the localized ring. -/
theorem eg_FptLoc (r : Rloc) : CoeffAlg.eg Lunit (FptLoc r) = duality r := by
  have h : (CoeffAlg.eg Lunit).comp FptLoc = duality := by
    refine IsLocalization.ringHom_ext (Submonoid.powers modifiedAffineLineClass) (RingHom.ext fun r => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, FptLoc_algebraMap, eg_FptHom, RingHom.comp_apply, duality_algebraMap]
  exact DFunLike.congr_fun h r

/-- (4.16), the second identity: `e_g (F_S α) = D_S α` for `α` in `R_S`. -/
theorem eg_FS_of (hS : TrivialAction S) (x : RS S) :
    RefinedModule.eg Lunit (RS S) (FS hS (RefinedModule.of Lunit x)) = relDuality hS x := by
  induction x using RS.induction_on with
  | hc X =>
    change RefinedModule.eg Lunit (RS S) (FS hS (RefinedModule.of Lunit (RS.ofK0 S (K0.cls X)))) = relDuality hS (RS.ofK0 S (K0.cls X))
    rw [FS_ofK0 hS (someChart hS), eg_volLog, relDuality_ofK0 hS (someChart hS)]
  | hz => rw [map_zero, map_zero, map_zero, map_zero]
  | ha x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hs r x hx => rw [← RefinedModule.ofR_smul_of, FS_smul, RefinedModule.eg_smul, hx, Fpt_ofR, eg_FptLoc, relDuality_smul]

/-- `e_g F = D e_g` on the coefficient algebra. -/
theorem eg_Fpt (t : CoeffAlg Lunit) : CoeffAlg.eg Lunit (Fpt t) = duality (CoeffAlg.eg Lunit t) := by
  conv_lhs => rw [CoeffAlg.eq_ofR_add t]
  rw [map_add, map_mul, Fpt_P, Fpt_ofR, Fpt_ofR, map_add, map_mul, map_neg, map_mul, CoeffAlg.eg_ofR, CoeffAlg.eg_P, eg_FptLoc,
    eg_FptLoc, CoeffAlg.eg_apply, map_add, map_mul, map_sub, map_one, duality_Lunit]
  linear_combination duality t.im * Lunit.inv_mul

/-- `e_g F_S = D_S e_g` on all of `𝓜_S`. -/
theorem eg_FS (hS : TrivialAction S) (z : MS S) :
    RefinedModule.eg Lunit (RS S) (FS hS z) = relDuality hS (RefinedModule.eg Lunit (RS S) z) := by
  conv_lhs => rw [RefinedModule.eq_of_add_ofP z, ← RefinedModule.P_smul_of]
  rw [map_add, FS_smul, map_add, RefinedModule.eg_smul, eg_FS_of, eg_FS_of, eg_Fpt, CoeffAlg.eg_P, RefinedModule.eg_apply, map_add,
    relDuality_smul]

end MotivicDuality.Section4
