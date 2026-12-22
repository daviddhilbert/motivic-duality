import MotivicDualitySection4.LogWeight
import MotivicDualitySection4.RefinedPairing

/-!
# The refined volume over a base (Proposition 4.1)

`volLog c : KVF S c →+ RefinedModule Lunit (RS S)` is the evaluation `Vol_{log,S}` of Proposition 4.1, with values in
`𝓜_S = R_S ⊕ P R_S`: the evaluation of Section 2 for the weight `G_ℓ` and the value `a`. It commutes with composition of the
label and with restriction, respects external products and absolute classes, specializes to the bounded and the geometric volume
(4.9), and is `a ^ n` times the bounded volume on bounded classes of degree `n` (4.10).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section4

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.Closed (ambient)
open scoped TensorProduct

variable {S T : Object}

/-- The refined module `𝓜_S = R_S ⊕ P R_S` of a base. -/
abbrev MS (S : Object) : Type _ := RefinedModule Lunit (RS S)

/-- `Vol_{log,S}`, the evaluation of Proposition 4.1. -/
def volLog (c : ResidueChart S) : KVF S c →+ MS S :=
  (RefinedModule.tensorEquiv (L := Lunit) (M := RS S)).toLinearMap.toAddMonoidHom.comp (volW logWeight c)

theorem volLog_apply (c : ResidueChart S) (x : KVF S c) :
    volLog c x = RefinedModule.tensorEquiv (volW logWeight c x) := rfl

/-! ### Labels, restriction, products -/

/-- (2.9) for the refined volume, along a piecewise morphism of the labels. -/
theorem volLog_relabelPiecewise (g : PiecewiseMorphism S T Set.univ) (c : ResidueChart S) (d : ResidueChart T)
    (x : KVF S c) : volLog d (KVF.relabelPiecewise g c d x) = RefinedModule.map g.pushLocalized (volLog c x) := by
  rw [volLog_apply, volLog_apply, ← RefinedModule.tensorEquiv_lTensor]
  exact congrArg _ (DFunLike.congr_fun (volW_relabelPiecewise g c d logWeight) x)

/-- (2.9) for the refined volume: composition of the label with a morphism is the direct image. -/
theorem volLog_relabel (f : Morphism S T) (c : ResidueChart S) (d : ResidueChart T) (x : KVF S c) :
    volLog d (KVF.relabel f c d x) = RefinedModule.map (RS.push f) (volLog c x) := by
  rw [volLog_apply, volLog_apply, ← RefinedModule.tensorEquiv_lTensor]
  exact congrArg _ (DFunLike.congr_fun (volW_relabel logWeight f c d) x)

/-- The refined volume does not depend on the residue chart. -/
theorem volLog_chart (c d : ResidueChart S) (x : KVF S c) :
    volLog d (KVF.relabel (Morphism.id S) c d x) = volLog c x := by
  rw [volLog_relabel]
  ext
  · exact RS.push_id _
  · exact RS.push_id _

/-- (2.10) for the refined volume: restriction of the label to a locally closed subvariety. -/
theorem volLog_restrictLabel (i : Morphism T S) [IsImmersion i.hom] (c : ResidueChart S) (hT : TrivialAction T)
    (x : KVF S c) :
    volLog (c.restrict i hT) (KVF.restrictLabel i c hT x) = RefinedModule.map (RS.restrict i) (volLog c x) := by
  rw [volLog_apply, volLog_apply, ← RefinedModule.tensorEquiv_lTensor]
  exact congrArg _ (DFunLike.congr_fun (volW_restrictLabel i c hT logWeight) x)

/-- The external product `𝓜_S × 𝓜_T → 𝓜_{S × T}`, bilinear over the coefficient algebra. -/
def MS.extProd (S T : Object) : MS S →ₗ[CoeffAlg Lunit] MS T →ₗ[CoeffAlg Lunit] MS (prodObj S T) :=
  RefinedModule.map₂ (RS.extProd S T)

theorem MS.extProd_of (x : RS S) (y : RS T) : MS.extProd S T (RefinedModule.of Lunit x) (RefinedModule.of Lunit y) =
    RefinedModule.of Lunit (RS.extProd S T x y) := RefinedModule.map₂_of_of _ _ _

theorem tensorEquiv_weightedExtProd (x : CoeffAlg Lunit ⊗[Rloc] RS S) (y : CoeffAlg Lunit ⊗[Rloc] RS T) :
    RefinedModule.tensorEquiv (RS.weightedExtProd S T x y) =
      MS.extProd S T (RefinedModule.tensorEquiv x) (RefinedModule.tensorEquiv y) := by
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | tmul t y =>
      rw [RS.weightedExtProd_tmul, RefinedModule.tensorEquiv_tmul, RefinedModule.tensorEquiv_tmul,
        RefinedModule.tensorEquiv_tmul, map_smul, LinearMap.map_smul₂, MS.extProd_of, smul_smul, mul_comm]
    | add y y' hy hy' => simp only [map_add, hy, hy']
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']

/-- The refined volume respects external products. -/
theorem volLog_prod (c : ResidueChart S) (d : ResidueChart T) (x : KVF S c) (y : KVF T d) :
    volLog (c.prod d) (KVF.prod c d x y) = MS.extProd S T (volLog c x) (volLog d y) := by
  rw [volLog_apply, volW_prod, tensorEquiv_weightedExtProd]
  rfl

/-- The absolute refined volume, a ring homomorphism to the coefficient algebra. -/
def volLogAbs : KVFStar S_base →+* CoeffAlg Lunit := absoluteVolW logWeight

/-- Absolute classes act through their refined volume. -/
theorem volLog_smul (c : ResidueChart S) (r : KVFStar S_base) (x : KVF S c) :
    volLog c (KVF.smul c r x) = volLogAbs r • volLog c x := by
  rw [volLog_apply, volW_smul, RefinedModule.tensorEquiv_smul]
  rfl

/-- The refined module of a point is the coefficient algebra. -/
def ptRefined : MS pt ≃ₗ[CoeffAlg Lunit] CoeffAlg Lunit :=
  (RefinedModule.mapEquiv RS.ptEquiv).trans (RefinedModule.selfEquiv Lunit)

theorem ptRefined_of (x : RS pt) : ptRefined (RefinedModule.of Lunit x) = CoeffAlg.ofR Lunit (RS.ptEquiv x) := by
  ext
  · rfl
  · exact map_zero RS.ptEquiv

theorem ptRefined_tensorEquiv (z : CoeffAlg Lunit ⊗[Rloc] RS pt) :
    ptRefined (RefinedModule.tensorEquiv z) =
      TensorProduct.rid Rloc (CoeffAlg Lunit) (LinearMap.lTensor (CoeffAlg Lunit) RS.ptEquiv.toLinearMap z) := by
  induction z using TensorProduct.inductionOn with
  | tmul t x =>
    rw [RefinedModule.tensorEquiv_tmul, map_smul, ptRefined_of, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      smul_eq_mul, mul_comm, Algebra.smul_def]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Over a point the refined volume is the absolute one. -/
theorem volLog_point (x : KVF pt ResidueChart.point) :
    ptRefined (volLog ResidueChart.point x) = volLogAbs (KVF.ptEquiv x) := by
  rw [volLog_apply, ptRefined_tensorEquiv]
  exact volW_point logWeight x

/-! ### The two specializations -/

private theorem lid_rTensor_eb (z : CoeffAlg Lunit ⊗[Rloc] RS S) :
    RefinedModule.eb Lunit (RS S) (RefinedModule.tensorEquiv z) =
      TensorProduct.lid Rloc (RS S) (ebAlg.toLinearMap.rTensor (RS S) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul t x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem lid_rTensor_eg (z : CoeffAlg Lunit ⊗[Rloc] RS S) :
    RefinedModule.eg Lunit (RS S) (RefinedModule.tensorEquiv z) =
      TensorProduct.lid Rloc (RS S) (egAlg.toLinearMap.rTensor (RS S) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul t x =>
    rw [RefinedModule.tensorEquiv_tmul, RefinedModule.eg_smul, RefinedModule.eg_of]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- (4.9): at `P = 0` the refined volume is the bounded volume. -/
theorem eb_volLog (c : ResidueChart S) (x : KVF S c) :
    RefinedModule.eb Lunit (RS S) (volLog c x) = RS.ofK0 S (volB c x) := by
  rw [volLog_apply, lid_rTensor_eb, ← volW_map ebAlg logWeight GammaWeight.bounded bounded_w_eq bounded_u_eq,
    volW_bounded, TensorProduct.lid_tmul, one_smul]

/-- (4.9): at `P = 1 - 𝕃` the refined volume is the geometric volume. -/
theorem eg_volLog (c : ResidueChart S) (x : KVF S c) :
    RefinedModule.eg Lunit (RS S) (volLog c x) = volG c x := by
  rw [volLog_apply, lid_rTensor_eg, ← volW_map egAlg logWeight GammaWeight.geometric geometric_w_eq geometric_u_eq,
    volW_geometric, TensorProduct.lid_tmul, one_smul]

/-- (4.10): on a bounded class of degree `n` the refined volume is `a ^ n` times the bounded volume. -/
theorem volLog_of_boundedOfDegree {c : ResidueChart S} {n : ℕ} {x : KVF S c} (hx : x ∈ KVF.boundedOfDegree c n) :
    volLog c x = CoeffAlg.a Lunit ^ n • RefinedModule.of Lunit (RS.ofK0 S (volB c x)) := by
  rw [volLog_apply, volW_of_boundedOfDegree logWeight logWeight_agreesOnBounded hx, RefinedModule.tensorEquiv_smul,
    RefinedModule.tensorEquiv_tmul, one_smul]
  rfl

end MotivicDuality.Section4
