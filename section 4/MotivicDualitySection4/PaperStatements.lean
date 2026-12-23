import MotivicDualitySection4.Presentations
import MotivicDualitySection4.ScissorsPlane
import MotivicDualitySection4.RadialBoundary
import MotivicDualitySection4.UnitBall
import MotivicDualitySection4.FiniteUnions
import MotivicDualitySection4.RefinedTheorem
import MotivicDualitySection4.Literature

/-!
# Paper statements for Section 4 (retaining the punctured direction)

The statements of Section 4 of *Motivic duality and punctured neighborhoods*, in the numbering of the paper, under the paper's
names, proved from the modules of `MotivicDualitySection4`.

## How the objects are represented

* **(4.1).** `R` is `Rloc` and `𝕃` is the unit `Lunit`; `c` is `𝕃 - 1`. The coefficient algebra `𝓡` is `CoeffAlg Lunit`, the free
  `R`-module on `1, P` with `P ^ 2 = -c P`; `eq_4_1` identifies it with the quotient of the polynomial ring. The module
  `𝓜_S = R_S ⊕ P R_S` is `MS S`, whose elements are pairs `(re, im)`, for `re + P im`; `eq_4_1_module` identifies it with the tensor
  product. The algebra of Section 4.1 is proved for every commutative ring with a unit `L`.
* **The two evaluations** `e_b, e_g` are `CoeffAlg.eb`, `CoeffAlg.eg` on `𝓡` and `RefinedModule.eb`, `RefinedModule.eg` on `𝓜_S`.
* **(4.6).** `gammaWeight L ℓ b g` is `G_ℓ` for the Euler characteristics `b = χ_b(C)`, `g = χ_g(C)`; in degree zero it is the
  integer class. The value group is written multiplicatively. The formulas are stated for one definable subset `C` of `Γ ^ ℓ`, and, under
  the names ending in `_union`, for a finite disjoint union of such sets, which is an object of `Γ[ℓ]`.
* **(4.8), Proposition 4.1.** `S` has trivial action, and VF objects over `S` are labelled through a residue chart `c` of `S`;
  `KVF S c` is their Grothendieck group. On each piece of the chart the labels lie in a definable set `Λ` of residue points, and
  `logEval Λ` is the refined evaluation of the group of `RV` objects labelled by `Λ` modulo the special relation. The refined volume
  `volLog c` is assembled from the pieces, and does not depend on `c`.
  The conventions are those of the text. In a labelled `RV` object the structural map is finite-to-one on each fibre of the label. Besides
  the balancing and the special relation, the evaluation respects the coefficient translations (2.1′), which identify `[X] ⊗ [C]` with
  `[X] ⊗ [C + δ]` when the residue object `X` has a function with values of valuation `δ`: the two Euler characteristics, hence `G_ℓ`,
  are invariant under translation.
* **(4.12).** `Fpt` is `F` on `𝓡`, and `FS hS` is `F_S` on `𝓜_S`.

## Proved from the literature input

`eq_4_16_b`, `proposition_4_2`, `proposition_4_2_unique`, `refined_involution_point` and `refined_involution_base` assume
`EquivariantCompactification` (`MotivicDualitySection3.Literature`). Everything else is unconditional.

## Differences from the text

* **(4.13), the proof.** The statement is that of the text. The text derives it from the decomposition (2.16′) of the class of the twist
  into lifts of residue pieces times fractional balls `𝔪_q`, with `Vol_log(𝔪_q) = a`. Here it is derived from (4.10), since the class
  of the twist is bounded of degree `n`. The value `Vol_log(𝔪_q) = a` is contained in `unit_ball`, which allows any definable radius.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section4

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section3
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.Closed (ambient)
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open scoped TensorProduct

attribute [local instance] ImmersedPresentation.finite

local instance s4PaperEmbImmersion {S : Object} (c : ResidueChart S) (j : c.pres.index) :
    IsImmersion (c.emb j).hom := c.emb_immersion j

local instance s4PaperPresentationImmersion {B : Object} {P : Set B.scheme}
    (p : ImmersedPresentation B P) (j : p.index) : IsImmersion (p.inclusion j).hom :=
  p.immersion j

variable {S : Object}

/-! ### The coefficient algebra -/

/-- The scissors relation before (4.1): `[Q] = 2 [Q] + [Δ]` for the open quadrant `Q` and its diagonal `Δ`. -/
alias scissors_quadrant := class_quadrant

/-- The scissors relation before (4.1): `[Q] = -[Δ]`. -/
alias scissors_quadrant_neg := class_quadrant_eq_neg

/-- Before (4.1): the component `x < y` of the complement of `Δ` in `Q` is isomorphic to `Q`, by the shear `(x, y) ↦ (x, x + y)`. -/
alias scissors_upper := upperSector_iso

/-- Before (4.1): the two components of the complement of `Δ` in `Q` are isomorphic, by the exchange of the coordinates. -/
alias scissors_lower := lowerSector_iso

/-- Before (4.1): the shear `(x, y) ↦ (x, x + y)` is an isomorphism from the product of the positive ray and the origin to `Δ`. -/
alias scissors_shear := diagonal_iso

/-- Before (4.1), in the Grothendieck ring: `[Δ]` is the product of the classes of the positive ray and of the origin, in degree two. -/
alias scissors_diagonal := class_diagonal

/-- The relation before (4.1): `p ^ 2 = -c p` for the value `p` of the positive ray and the value `c` of the origin in degree one, for
every multiplicative evaluation. -/
alias scissors_relation := ray_relation

/-- The relation before (4.1) for the evaluation given by a weight, with `c = 𝕃 - 1`. -/
alias scissors_weight := weight_ray_relation

/-- (4.1): the coefficient algebra is `R[P] / (P (P + c))`. -/
alias eq_4_1 := CoeffAlg.adjoinRootEquiv

/-- (4.1): every element of `𝓡` is `r + P h`, with `r` and `h` its two coordinates. -/
alias eq_4_1_sum := CoeffAlg.eq_ofR_add

/-- (4.1): `𝓜_S = 𝓡 ⊗ R_S`. -/
def eq_4_1_module (S : Object) : CoeffAlg Lunit ⊗[Rloc] RS S ≃ₗ[Rloc] MS S := RefinedModule.tensorEquiv

/-- (4.1): every element of `𝓜_S` is `x + P y`, with `x` and `y` its two coordinates. -/
theorem eq_4_1_module_sum (z : MS S) :
    z = RefinedModule.of Lunit z.re + CoeffAlg.P Lunit • RefinedModule.of Lunit z.im := by
  rw [RefinedModule.P_smul_of]
  exact RefinedModule.eq_of_add_ofP z

/-- (4.2): the map `R_S → 𝓜_S`, `r ↦ P r`, is injective. -/
theorem eq_4_2 (S : Object) : Function.Injective fun r : RS S => CoeffAlg.P Lunit • RefinedModule.of Lunit r := by
  intro r s h
  simp only [RefinedModule.P_smul_of] at h
  exact RefinedModule.ofP_injective h

/-- The evaluation `e_b`: `P ↦ 0`, and the identity on constant coefficients. -/
theorem evaluation_b (x y : RS S) :
    RefinedModule.eb Lunit (RS S) (RefinedModule.of Lunit x + CoeffAlg.P Lunit • RefinedModule.of Lunit y) = x := by
  rw [RefinedModule.P_smul_of, map_add]
  simp

/-- The evaluation `e_g`: `P ↦ -c`, and the identity on constant coefficients. -/
theorem evaluation_g (x y : RS S) :
    RefinedModule.eg Lunit (RS S) (RefinedModule.of Lunit x + CoeffAlg.P Lunit • RefinedModule.of Lunit y) =
      x - ((Lunit : Rloc) - 1) • y := by
  have h : 1 - (Lunit : Rloc) = -((Lunit : Rloc) - 1) := by ring
  rw [RefinedModule.P_smul_of, map_add, RefinedModule.eg_of, RefinedModule.eg_ofP, h, neg_smul, ← sub_eq_add_neg]

/-- After (4.2): when `c` is inverted, the two evaluations identify `𝓡` with the product `R[c⁻¹] × R[c⁻¹]`. -/
alias product_description := CoeffAlg.isLocalization_evalPair

/-- After (4.2): `1 + P / c` is the idempotent `(1, 0)` of the product, in the form `c + P = c (1, 0)`. -/
alias product_idempotent := CoeffAlg.evalPair_idempotent

/-- (4.3): `a = 1 + 𝕃⁻¹ P`, `a⁻¹ = 1 - P`, `a P = 𝕃⁻¹ P`, and the scissors identity `a = 1 + a P` of a disc. -/
theorem eq_4_3 {R : Type*} [CommRing R] (L : Rˣ) :
    CoeffAlg.a L = 1 + CoeffAlg.ofR L (↑(L⁻¹) : R) * CoeffAlg.P L ∧
      CoeffAlg.a L * (1 - CoeffAlg.P L) = 1 ∧
      CoeffAlg.a L * CoeffAlg.P L = CoeffAlg.ofR L (↑(L⁻¹) : R) * CoeffAlg.P L ∧
      CoeffAlg.a L = 1 + CoeffAlg.a L * CoeffAlg.P L :=
  ⟨CoeffAlg.a_eq, CoeffAlg.a_mul_one_sub_P, CoeffAlg.a_mul_P, CoeffAlg.a_eq_one_add_a_mul_P⟩

/-- (4.4): `P z = P e_g(z)` for `z` in `𝓜_S`. -/
theorem eq_4_4 (z : MS S) :
    CoeffAlg.P Lunit • z = CoeffAlg.P Lunit • RefinedModule.of Lunit (RefinedModule.eg Lunit (RS S) z) := by
  rw [RefinedModule.P_smul_of, RefinedModule.P_smul]

/-- (4.5): `𝓡 = R[a] / ((a - 1) (𝕃 a - 1))`. -/
alias eq_4_5 := CoeffAlg.discEquiv

/-- (4.5): the generator of the presentation is `a`, and `P = 1 - a⁻¹ = 𝕃 (a - 1)`, `a⁻¹ = 𝕃 + 1 - 𝕃 a`. -/
theorem eq_4_5_generator {R : Type*} [CommRing R] (L : Rˣ) :
    CoeffAlg.discEquiv L (AdjoinRoot.root _) = CoeffAlg.a L ∧
      CoeffAlg.P L = 1 - (((CoeffAlg.aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) ∧
      CoeffAlg.P L = CoeffAlg.ofR L (L : R) * (CoeffAlg.a L - 1) ∧
      (((CoeffAlg.aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) = CoeffAlg.ofR L (L : R) + 1 - CoeffAlg.ofR L (L : R) * CoeffAlg.a L :=
  ⟨CoeffAlg.discEquiv_root L, CoeffAlg.P_eq_one_sub, CoeffAlg.P_eq, CoeffAlg.aInv_eq L⟩

/-! ### The refinement of the two evaluations -/

/-- (4.6): the weight of a definable subset `C` of `Γ ^ ℓ`, `ℓ > 0`. -/
theorem eq_4_6 {l : ℕ} (hl : 0 < l) (I : GammaGroundGammaPiece ambient.hc S_base l) :
    logWeight.w l I = (gammaEuler small_S .bounded I : CoeffAlg Lunit) * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) ^ l +
      ((gammaEuler small_S .bounded I - gammaEuler small_S .geometric I : ℤ) : CoeffAlg Lunit) *
        CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) ^ (l - 1) * CoeffAlg.P Lunit := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  exact logWeight_w I

/-- (4.6) in degree zero: the ordinary integer class. -/
theorem eq_4_6_zero (I : GammaGroundGammaPiece ambient.hc S_base 0) :
    logWeight.w 0 I = (gammaEuler small_S .bounded I : CoeffAlg Lunit) ∧
      gammaEuler small_S .bounded I = gammaEuler small_S .geometric I :=
  ⟨logWeight_w I, gammaEuler_degreeZero I⟩

/-- (4.6) for a finite disjoint union of definable subsets of `Γ ^ ℓ`: the weights of the pieces add up to `G_ℓ` of the union. -/
alias eq_4_6_union := sum_logWeight

/-- (4.7): for all large `R`, `χ_g(∂_R C) = χ_b(C) - χ_g(C)` and `χ_g(C ∩ (-R, R) ^ ℓ) = χ_g(C)`. -/
alias eq_4_7 := radialBoundary_euler

/-- (4.7) for a finite disjoint union, with one radius for all pieces. -/
alias eq_4_7_union := radialBoundary_euler_object

/-- (4.8): the refined evaluation of the tensor of a residue object of degree `k`, with its map to the labels, and a definable subset
of `Γ ^ ℓ`. -/
alias eq_4_8 := logEval_tensor

/-- (4.8) for a finite disjoint union of definable subsets of `Γ ^ ℓ`. -/
alias eq_4_8_union := logEval_tensor_object

/-- (4.8) for an arbitrary totally finite labelled object: the sum of the values of the tensors of any decomposition. -/
alias eq_4_8_sum := logEval_decomposition

/-- Proof of Proposition 4.1: `G_ℓ(C) G_ℓ'(C') = G_{ℓ+ℓ'}(C × C')`. -/
alias proposition_4_1_weights := gammaWeight_mul

/-- Proof of Proposition 4.1: the special relation, `a - a P - 1 = 0`. -/
alias proposition_4_1_special := special_relation

/-- Proof of Proposition 4.1: a finite definable subset of `Γ ^ ℓ` has the value `a ^ ℓ` times its cardinality times
`c ^ ℓ`, for the lift of the set. -/
theorem proposition_4_1_finite {l : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base l) (hI : I.carrier.Finite) :
    absoluteWeighted logWeight (rvClass (GammaGroundGammaObject.single I).rvLift) =
      (I.carrier.ncard : CoeffAlg Lunit) * CoeffAlg.a Lunit ^ l * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) ^ l := by
  rw [absoluteWeighted_gamma]
  have h := logWeight.points I hI
  change logWeight.w l I = _ at h
  rw [h, mul_comm (I.carrier.ncard : CoeffAlg Lunit) (CoeffAlg.a Lunit ^ l), mul_assoc, map_sub, map_one]
  rfl

/-- Proof of Proposition 4.1: the value of the lift of the positive ray is `a P`. -/
theorem proposition_4_1_ray :
    absoluteWeighted logWeight (rvClass (GammaGroundGammaObject.single
      (gammaGroundGammaPositiveTail (hc := ambient.hc) (B := S_base))).rvLift) = CoeffAlg.a Lunit * CoeffAlg.P Lunit := by
  have h (kind : EulerKind) : gammaEuler small_S kind (gammaGroundGammaPositiveTail (hc := ambient.hc) (B := S_base)) = kind.rayValue :=
    (chiHom_class kind _).symm.trans (chiHom_ray kind)
  rw [absoluteWeighted_gamma, logWeight_w, h, h, pow_one]
  exact congrArg _ gammaWeight_ray

/-- Proof of Proposition 4.1: at `P = 0`, `a = 1` and `G_ℓ = χ_b c ^ ℓ`; at `P = -c`, `a = 𝕃⁻¹` and `G_ℓ = χ_g c ^ ℓ`. -/
theorem proposition_4_1_specialize {l : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base l) :
    CoeffAlg.eb Lunit (CoeffAlg.a Lunit) = 1 ∧
      CoeffAlg.eb Lunit (logWeight.w l I) = (gammaEuler small_S .bounded I : Rloc) * ((Lunit : Rloc) - 1) ^ l ∧
      CoeffAlg.eg Lunit (CoeffAlg.a Lunit) = ↑(Lunit⁻¹) ∧
      CoeffAlg.eg Lunit (logWeight.w l I) = (gammaEuler small_S .geometric I : Rloc) * ((Lunit : Rloc) - 1) ^ l := by
  refine ⟨CoeffAlg.eb_a, ?_, CoeffAlg.eg_a, ?_⟩
  · rw [logWeight_w, eb_gammaWeight]
  · rw [logWeight_w, eg_gammaWeight _ _ _ (by rintro rfl; exact gammaEuler_degreeZero I)]

/-- Proposition 4.1: the additive map `Vol_{log,S}` induced by the refined evaluation of the labelled integral on the pieces of the
chart, with (4.9) and (4.10). -/
theorem proposition_4_1 (c : ResidueChart S) : ∃ V : KVF S c →+ MS S,
    (∀ X : SVF S c, V (KVF.cls X) = ∑ j, RefinedModule.map (RS.push (c.pres.inclusion j) ∘ₗ RS.restrict (c.emb j))
      (logEval (c.labels j) (integral (X.piece j)))) ∧
    (∀ x, RefinedModule.eb Lunit (RS S) (V x) = RS.ofK0 S (volB c x)) ∧
    (∀ x, RefinedModule.eg Lunit (RS S) (V x) = volG c x) ∧
    ∀ (n : ℕ) (x), x ∈ KVF.boundedOfDegree c n → V x = CoeffAlg.a Lunit ^ n • RefinedModule.of Lunit (RS.ofK0 S (volB c x)) :=
  ⟨volLog c, volLog_cls c, eb_volLog c, eg_volLog c, fun _ _ => volLog_of_boundedOfDegree⟩

/-- Proposition 4.1: the refined volume respects external products. -/
alias proposition_4_1_product := volLog_prod

/-- Proposition 4.1: absolute classes act through the refined volume over a point, which is a ring homomorphism. -/
alias proposition_4_1_smul := volLog_smul

/-- Proposition 4.1: over a point, the refined volume is the absolute one. -/
alias proposition_4_1_point := volLog_point

/-- Proposition 4.1: the refined volume does not depend on the residue chart. -/
alias proposition_4_1_chart := volLog_chart

/-- Proposition 4.1 with (2.9): composition of the label with a morphism of bases. -/
alias proposition_4_1_relabel := volLog_relabel

/-- Proposition 4.1 with (2.10): restriction of the label. -/
alias proposition_4_1_restrict := volLog_restrictLabel

/-- (4.9), the first identity. -/
alias eq_4_9_b := eb_volLog

/-- (4.9), the second identity. -/
alias eq_4_9_g := eg_volLog

/-- (4.10): on a bounded class of degree `n`. -/
alias eq_4_10 := volLog_of_boundedOfDegree

/-- (4.11): the kernel of the pair of evaluations is `P {h : c h = 0}`. -/
theorem eq_4_11 (z : MS S) :
    RefinedModule.eb Lunit (RS S) z = 0 ∧ RefinedModule.eg Lunit (RS S) z = 0 ↔
      ∃ h : RS S, ((Lunit : Rloc) - 1) • h = 0 ∧ z = CoeffAlg.P Lunit • RefinedModule.of Lunit h := by
  simp only [RefinedModule.P_smul_of]
  exact RefinedModule.eb_eg_eq_zero_iff z

/-- After (4.11): along `c = 0` the coefficient algebra specializes to `(R / c R)[P] / (P ^ 2)`. -/
alias reduction_mod_c := CoeffAlg.quotientEquiv

/-- After (4.11): the two evaluations coincide modulo `c`; their common value is the constant coordinate. -/
theorem reduction_mod_c_eval {R : Type*} [CommRing R] (L : Rˣ) (z : CoeffAlg L) :
    (CoeffAlg.quotientEquiv L (Ideal.Quotient.mk _ z)).fst = Ideal.Quotient.mk _ (CoeffAlg.eb L z) ∧
      (CoeffAlg.quotientEquiv L (Ideal.Quotient.mk _ z)).fst = Ideal.Quotient.mk _ (CoeffAlg.eg L z) :=
  ⟨CoeffAlg.modC_fst_eb L z, CoeffAlg.modC_fst_eg L z⟩

/-- End of Section 4.2: the refined volume of the open unit ball is `a`; so is that of the open ball around `0` of any definable
radius. -/
alias unit_ball := volLogAbs_openBall

/-- End of Section 4.2: the refined volume of the punctured open unit ball is `a P`; the same holds for any definable radius. -/
alias unit_ball_punctured := volLogAbs_puncturedOpenBall

/-! ### The refined involution -/

/-- (4.12): `F_S` is the refined volume of the relative twist, for every residue chart. -/
alias eq_4_12 := FS_ofK0

/-- (4.12) over a point: `F` is the refined volume of the twist. -/
theorem eq_4_12_point (r : ModifiedRing) :
    Fpt (CoeffAlg.ofR Lunit (algebraMap ModifiedRing Rloc r)) = volLogAbs (twistHom r) :=
  (Fpt_ofR _).trans (FptLoc_algebraMap r)

/-- (4.12): over a point, `F_S` is `F`. -/
alias eq_4_12_compatible := ptRefined_FS

/-- (4.13): the value on a smooth source of pure dimension `n`, proper over `S`, for every good action. -/
alias eq_4_13 := FS_smoothProper

/-- (4.14): `F(𝕃) = a (𝕃 + 1) - 1 = 𝕃 a ^ 2`. -/
theorem eq_4_14 :
    Fpt (CoeffAlg.ofR Lunit (Lunit : Rloc)) = CoeffAlg.a Lunit * (CoeffAlg.ofR Lunit (Lunit : Rloc) + 1) - 1 ∧
      Fpt (CoeffAlg.ofR Lunit (Lunit : Rloc)) = CoeffAlg.ofR Lunit (Lunit : Rloc) * CoeffAlg.a Lunit ^ 2 :=
  ⟨Fpt_L.trans CoeffAlg.a_mul_L_add_one.symm, Fpt_L⟩

/-- (4.15): `F(P) = -𝕃⁻¹ P`. -/
alias eq_4_15 := Fpt_P

/-- Proof of Proposition 4.2: `F(a) = a⁻¹`. -/
alias proposition_4_2_a := Fpt_a

/-- Proposition 4.2: `F` is an involution of the ring `𝓡`, and `F_S` is an externally `F`-semilinear involution of `𝓜_S`. (`Fpt` is a ring
homomorphism and `FS` is additive by construction.) -/
theorem proposition_4_2 (hC : EquivariantCompactification) :
    (∀ t, Fpt (Fpt t) = t) ∧ Fpt (CoeffAlg.P Lunit) = -(CoeffAlg.ofR Lunit (↑(Lunit⁻¹) : Rloc) * CoeffAlg.P Lunit) ∧
      ∀ (S : Object) (hS : TrivialAction S),
        (∀ z, FS hS (FS hS z) = z) ∧ ∀ (t : CoeffAlg Lunit) (z : MS S), FS hS (t • z) = Fpt t • FS hS z :=
  ⟨Fpt_Fpt hC, Fpt_P, fun _ hS => ⟨FS_FS hC hS, FS_smul hS⟩⟩

/-- Proposition 4.2: `F_S` commutes with proper pushforward. -/
alias proposition_4_2_push := FS_push

/-- Proposition 4.2: `F_S` commutes with open restriction. -/
alias proposition_4_2_restrict := FS_restrict

/-- `F_S` is compatible with external products. -/
alias proposition_4_2_product := FS_extProd

/-- (4.16), the first identity: `e_b (F_S α) = α`. -/
alias eq_4_16_b := eb_FS_of

/-- (4.16), the second identity: `e_g (F_S α) = D_S α`. -/
alias eq_4_16_g := eg_FS_of

/-- After Proposition 4.2: `e_g F_S = D_S e_g` on all of `𝓜_S`. -/
alias proposition_4_2_eg := eg_FS

/-- After Proposition 4.2: `e_g F(P) = 𝕃⁻¹ c = D(-c)`. -/
theorem proposition_4_2_eg_P :
    CoeffAlg.eg Lunit (Fpt (CoeffAlg.P Lunit)) = ↑(Lunit⁻¹) * ((Lunit : Rloc) - 1) ∧
      duality (-((Lunit : Rloc) - 1)) = ↑(Lunit⁻¹) * ((Lunit : Rloc) - 1) := by
  constructor
  · rw [Fpt_P, map_neg, map_mul, CoeffAlg.eg_ofR, CoeffAlg.eg_P]
    ring
  · rw [map_neg, map_sub, map_one, duality_Lunit, mul_sub, mul_one, Units.inv_mul]
    ring

/-- Uniqueness of `F_S`: a map on `𝓜_S` which is semilinear over the involution `F` of the coefficient algebra `𝓡` and has the
normalization (4.13) is `F_S`. The semilinearity is part of the hypothesis. -/
alias proposition_4_2_unique := FS_unique

/-- Proposition 4.2 over a point, as a refined involution of the coefficient algebra whose duality is `D`. -/
theorem refined_involution_point (hC : EquivariantCompactification) : ∃ Φ : RefinedInvolution Lunit, Φ.F = Fpt ∧ Φ.D = duality :=
  ⟨refinedInvolution hC, refinedInvolution_F hC, refinedInvolution_D hC⟩

/-- Proposition 4.2 over a base, as a refined involution of `𝓜_S` whose duality is `D_S`. -/
theorem refined_involution_base (hC : EquivariantCompactification) (hS : TrivialAction S) :
    ∃ Ψ : (refinedInvolution hC).OnModule (RS S), (∀ z, Ψ.F z = FS hS z) ∧ ∀ x, Ψ.D x = relDuality hS x :=
  ⟨refinedOnModule hC hS, refinedOnModule_F hC hS, refinedOnModule_D hC hS⟩

end MotivicDuality.Section4
