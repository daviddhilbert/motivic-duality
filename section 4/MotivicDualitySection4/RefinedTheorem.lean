import MotivicDualitySection4.RefinedTwist
import MotivicDualitySection3.DualityTheorem

/-!
# The refined involution (Proposition 4.2)

Granting equivariant smooth compactifications, the classes of smooth sources proper over the base generate the relative group. So the
normalization (4.13) determines `F_S`, the map `F_S` is an involution, and its bounded evaluation is the identity on `R_S`. The maps `F` and
`F_S` are therefore refined involutions in the sense of `RefinedInvolution` and `RefinedInvolution.OnModule`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section4

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section3
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

variable {S : Object}

/-- The normalization (4.13) in terms of the generators. -/
theorem FS_normalized (hS : TrivialAction S) (n : ℕ) (Y : Rel S) (hY : Y.IsSmoothProper n) :
    FS hS (RefinedModule.of Lunit (RS.cls Y)) = CoeffAlg.a Lunit ^ n • RefinedModule.of Lunit (RS.cls Y) := by
  have := hY.smooth
  have := hY.proper
  exact FS_smoothProper hS Y.map n

private theorem FS_FS_ofK0 (hC : EquivariantCompactification) (hS : TrivialAction S) (x : K0 S) :
    FS hS (FS hS (RefinedModule.of Lunit (RS.ofK0 S x))) = RefinedModule.of Lunit (RS.ofK0 S x) := by
  let ι : K0 S →+ MS S := (RefinedModule.of Lunit).comp (RS.ofK0 S).toAddMonoidHom
  have h : (FS hS).toAddMonoidHom.comp ((FS hS).toAddMonoidHom.comp ι) = ι := by
    refine smoothProper_hom_ext hC hS fun n Y hY => ?_
    change FS hS (FS hS (RefinedModule.of Lunit (RS.cls Y))) = RefinedModule.of Lunit (RS.cls Y)
    rw [FS_normalized hS n Y hY, FS_smul, FS_normalized hS n Y hY, Fpt_a_pow, smul_smul, ← mul_pow, ← CoeffAlg.coe_aUnit,
      Units.inv_mul, one_pow, one_smul]
  exact DFunLike.congr_fun h x

/-- Proposition 4.2: `F` is an involution of the localized ring in the coefficient algebra. -/
theorem Fpt_FptLoc (hC : EquivariantCompactification) (r : Rloc) : Fpt (FptLoc r) = CoeffAlg.ofR Lunit r := by
  have h (x : K0 pt) :
      Fpt (Fpt (ptRefined (RefinedModule.of Lunit (RS.ofK0 pt x)))) = ptRefined (RefinedModule.of Lunit (RS.ofK0 pt x)) := by
    rw [← ptRefined_FS, ← ptRefined_FS, FS_FS_ofK0 hC pt_trivial]
  have h' : (Fpt.comp FptLoc).comp (algebraMap ModifiedRing Rloc) = (CoeffAlg.ofR Lunit).comp (algebraMap ModifiedRing Rloc) := by
    ext1 r
    have he : ptRefined (RefinedModule.of Lunit (RS.ofK0 pt (K0.ptEquiv.symm r))) =
        CoeffAlg.ofR Lunit (algebraMap ModifiedRing Rloc r) := by
      rw [ptRefined_of, RS.ptEquiv_ofK0]
      exact congrArg (fun s => CoeffAlg.ofR Lunit (algebraMap ModifiedRing Rloc s)) (K0.ptEquiv.apply_symm_apply r)
    have hr := h (K0.ptEquiv.symm r)
    rw [he, Fpt_ofR] at hr
    exact hr
  exact DFunLike.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers modifiedAffineLineClass) h') r

/-- (4.16), the first identity, on unlocalized classes: the bounded evaluation of `F_S` is the identity. -/
theorem eb_FK0 (hC : EquivariantCompactification) (hS : TrivialAction S) (x : K0 S) :
    RefinedModule.eb Lunit (RS S) (FK0 hS x) = RS.ofK0 S x := by
  rw [FK0_eq hS (someChart hS), eb_volLog, volB_relTwist hC]

/-- (4.16) over a point, the first identity. -/
theorem eb_FptLoc (hC : EquivariantCompactification) (r : Rloc) : CoeffAlg.eb Lunit (FptLoc r) = r := by
  have h : (CoeffAlg.eb Lunit).comp FptLoc = RingHom.id Rloc := by
    refine IsLocalization.ringHom_ext (Submonoid.powers modifiedAffineLineClass) (RingHom.ext fun s => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, FptLoc_algebraMap]
    have h1 := congrArg RS.ptEquiv (eb_FK0 hC pt_trivial (K0.ptEquiv.symm s))
    have h2 := ptRefined_volLog_relTwist (K0.ptEquiv.symm s)
    rw [RS.ptEquiv_ofK0, FK0_eq pt_trivial ResidueChart.point] at h1
    rw [LinearEquiv.apply_symm_apply] at h2
    rw [← h2]
    exact h1.trans (congrArg (algebraMap ModifiedRing Rloc) (K0.ptEquiv.apply_symm_apply s))
  exact DFunLike.congr_fun h r

/-! ### The refined involutions of the interfaces -/

/-- Proposition 4.2 over a point: the refined involution of the coefficient algebra. -/
def refinedInvolution (hC : EquivariantCompactification) : RefinedInvolution Lunit :=
  refinedOfHom FptLoc FptLoc_Lunit (eb_FptLoc hC) (Fpt_FptLoc hC)

theorem refinedInvolution_F (hC : EquivariantCompactification) : (refinedInvolution hC).F = Fpt := rfl

/-- The duality of the refined involution is the duality map of Section 3. -/
theorem refinedInvolution_D (hC : EquivariantCompactification) : (refinedInvolution hC).D = duality :=
  RingHom.ext fun r => (congrArg (CoeffAlg.eg Lunit) (Fpt_ofR r)).trans (eg_FptLoc r)

/-- `F` is an involution of the coefficient algebra. -/
theorem Fpt_Fpt (hC : EquivariantCompactification) (t : CoeffAlg Lunit) : Fpt (Fpt t) = t := (refinedInvolution hC).F_F t

private theorem FS_FLoc (hC : EquivariantCompactification) (hS : TrivialAction S) (x : RS S) :
    FS hS (FLoc hS x) = RefinedModule.of Lunit x := by
  rw [← FS_of']
  induction x using RS.induction_on with
  | hc X => exact FS_FS_ofK0 hC hS _
  | hz => rw [map_zero, map_zero, map_zero]
  | ha x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | hs r x hx => rw [← RefinedModule.ofR_smul_of, FS_smul, FS_smul, Fpt_Fpt hC, hx]

/-- (4.16), the first identity, on `R_S`. -/
theorem eb_FLoc (hC : EquivariantCompactification) (hS : TrivialAction S) (x : RS S) :
    RefinedModule.eb Lunit (RS S) (FLoc hS x) = x := by
  induction x using RS.induction_on with
  | hc X => exact (congrArg _ (FLoc_ofK0' hS _)).trans (eb_FK0 hC hS _)
  | hz => rw [map_zero, map_zero]
  | ha x y hx hy => rw [map_add, map_add, hx, hy]
  | hs r x hx => rw [FLoc_smul, RefinedModule.eb_smul, eb_FptLoc hC, hx]

/-- Proposition 4.2 over a base: the refined involution of `𝓜_S`. -/
def refinedOnModule (hC : EquivariantCompactification) (hS : TrivialAction S) : (refinedInvolution hC).OnModule (RS S) :=
  onModuleOfHom FptLoc FptLoc_Lunit (eb_FptLoc hC) (Fpt_FptLoc hC) (FLoc hS).toAddMonoidHom (FLoc_smul hS) (eb_FLoc hC hS) (FS_FLoc hC hS)

theorem refinedOnModule_F (hC : EquivariantCompactification) (hS : TrivialAction S) (z : MS S) :
    (refinedOnModule hC hS).F z = FS hS z := rfl

/-- The duality of the refined involution over a base is the relative duality map of Section 3. -/
theorem refinedOnModule_D (hC : EquivariantCompactification) (hS : TrivialAction S) (x : RS S) :
    (refinedOnModule hC hS).D x = relDuality hS x := eg_FS_of hS x

/-- `F_S` is an involution of `𝓜_S`. -/
theorem FS_FS (hC : EquivariantCompactification) (hS : TrivialAction S) (z : MS S) : FS hS (FS hS z) = z :=
  (refinedOnModule hC hS).F_F z

/-- (4.16), the first identity: `e_b (F_S α) = α` for `α` in `R_S`. -/
theorem eb_FS_of (hC : EquivariantCompactification) (hS : TrivialAction S) (x : RS S) :
    RefinedModule.eb Lunit (RS S) (FS hS (RefinedModule.of Lunit x)) = x := (refinedOnModule hC hS).eb_F x

/-- The bounded evaluation of `F_S` on all of `𝓜_S` is the bounded evaluation. -/
theorem eb_FS (hC : EquivariantCompactification) (hS : TrivialAction S) (z : MS S) :
    RefinedModule.eb Lunit (RS S) (FS hS z) = RefinedModule.eb Lunit (RS S) z := (refinedOnModule hC hS).eb_F' z

/-- An `F`-semilinear map on `𝓜_S` with the normalization (4.13) is `F_S`. -/
theorem FS_unique (hC : EquivariantCompactification) (hS : TrivialAction S) (G : MS S →ₛₗ[Fpt] MS S)
    (hG : ∀ n (Y : Rel S), Y.IsSmoothProper n →
      G (RefinedModule.of Lunit (RS.cls Y)) = CoeffAlg.a Lunit ^ n • RefinedModule.of Lunit (RS.cls Y)) : G = FS hS := by
  let ι : K0 S →+ MS S := (RefinedModule.of Lunit).comp (RS.ofK0 S).toAddMonoidHom
  have h : G.toAddMonoidHom.comp ι = (FS hS).toAddMonoidHom.comp ι :=
    smoothProper_hom_ext hC hS fun n Y hY => (hG n Y hY).trans (FS_normalized hS n Y hY).symm
  exact LinearMap.ext fun z => MS_semilinear_ext (fun x => DFunLike.congr_fun h x) z

end MotivicDuality.Section4
