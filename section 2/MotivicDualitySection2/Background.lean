import «section 8».ClosedStatements
import «section 7».Corollary727Rings
import «section 8».Lemma86
import «section 2».CMinimality
import «section 4».GammaBoxStabilization
import «section 4».Section4GammaAffineDischarged
import FubiniTheorems.Fubini.NativeMonomialEvaluation
import FubiniTheorems.Prerequisites.Grothendieck.ResidueGammaTupleRectangles
import FubiniTheorems.Prerequisites.Grothendieck.TensorRingDescent
import FubiniTheorems.Comparison.PuiseuxModels.PuiseuxInducedRV
import FubiniTheorems.Decomposition.ElementaryRESExtension
import FubiniTheorems.Decomposition.RationalDiagonalActions

/-! # Integration and residue-field coefficients

Background for Sections 2.1–2.3 in the closed Puiseux ambient over the Laurent series base.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Algebra.GrothendieckAddGroup
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5 DiamondIntegral.Section8
open scoped TensorProduct

/-! ## Definable sets and their leading terms -/

section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open IntegrationInACVF.Section3 IntegrationInACVF.Section3ACVF

/-- Section 2.1. `c_minimal_parameter_base` decomposes a definable unary VF set as a Boolean
combination of balls. The balls may use additional parameters. -/
theorem c_minimality (A : Set Closed.ambient.N)
    (hA : DefinableAtBase Closed.ambient.G.base .vf A) : IsBoolComb {C | IsBall C} A :=
  DiamondIntegral.Section2.c_minimal_parameter_base Closed.ambient.G.base A hA

/-- Section 2.1. `residue_gamma_tuple_finite_rectangles` gives a finite disjoint rectangle
decomposition of a definable family on a finite-value RV domain over the original base.
Residue tuples are represented by RV tuples in the residue fiber. -/
theorem residue_gamma_orthogonality {n m : ℕ}
    (R : (Fin n → Closed.ambient.N) → (Fin m → Values.Gamma (M := Closed.ambient.N)) → Prop)
    (hR : mixedGammaTupleDefinable Closed.ambient.G.base R)
    (hsort : ∀ a γ, R a γ → ∀ i, iRV (a i))
    (A : Set (Fin n → Closed.ambient.N))
    (hA : DefinableOverBase Closed.ambient.G.base (fun _ => .rv) A)
    (D : Fin n → Set Closed.ambient.N)
    (hD : ∀ i, DefinableAtBase Closed.ambient.G.base .rv (D i))
    (hvalues : ∀ i, (Values.vrv '' {t : CanonicalRV.RVSort Closed.ambient.N | t.val ∈ D i}).Finite)
    (hsub : ∀ a ∈ A, ∀ i, a i ∈ D i) :
    ∃ P : Finset (Set (Fin n → Closed.ambient.N)),
      (∀ W ∈ P, W.Nonempty ∧ W ⊆ A ∧
        DefinableOverBase Closed.ambient.G.base (fun _ => .rv) W ∧
        FullGammaSyntax.Definable (integrationGammaBase Closed.ambient.G.base)
          (fun γ => γ ∈ gammaTupleFamilyValues R W)) ∧
      (P : Set (Set (Fin n → Closed.ambient.N))).Pairwise Disjoint ∧
      ∀ a ∈ A, ∀ γ, R a γ ↔ ∃ W ∈ P, a ∈ W ∧ γ ∈ gammaTupleFamilyValues R W :=
  residue_gamma_tuple_finite_rectangles Closed.ambient.G.uncountable.le Closed.ambient.G.saturated
    Closed.ambient.G.model00 Closed.ambient.G.base Closed.ambient.G.small_real
    Closed.ambient.G.small_gamma Closed.ambient.G.nontrivial_definable_gamma R hR hsort
    A hA D hD hvalues hsub

end

/-- Section 2.1, FY Definition 3.1. The positive scissor monoid of a presentation is `KPlus`. -/
abbrev grothendieckMonoid {Obj : Type*} (P : ScissorPresentation Obj) := KPlus P

/-- Section 2.1, FY Definition 3.1. The Grothendieck ring of a commutative semiring is its
additive group completion `RingCompletion`. -/
abbrev grothendieckRing (R : Type*) [CommSemiring R] := RingCompletion R

/-- Section 2.1, FY Definition 3.4. The closed-base VF objects of dimension at most `n` with
finite RV fibers are `GammaGroundVFObject`. -/
abbrev VFObject (n : ℕ) := GammaGroundVFObject Closed.ambient.hc Closed.ambient.G.base n

/-- Section 2.1, FY Definition 3.8. The closed-base RV objects with finite-to-one target in
degree `n` are `GammaGroundRVObject`. -/
abbrev RVObject (n : ℕ) := GammaGroundRVObject Closed.ambient.hc Closed.ambient.G.base n

/-- Section 2.1, FY Definition 3.10. The closed-base RV objects with finite valuation image
are `GammaGroundRESObject`, with the structural degree `n`. -/
abbrev RESObject (n : ℕ) := GammaGroundRESObject Closed.ambient.hc Closed.ambient.G.base n

/-- Section 2.1, FY Definition 3.13. The closed-base value-group objects of degree `n` are
`GammaGroundGammaObject`. -/
abbrev GammaObject (n : ℕ) := GammaGroundGammaObject Closed.ambient.hc Closed.ambient.G.base n

/-- Section 2.1, FY Definition 3.13. The morphisms witnessed by RV bijections between full
valuation preimages are `GammaGroundGammaHom`. -/
abbrev GammaHom {n : ℕ} (A B : GammaObject n) := GammaGroundGammaHom A B

/-- Section 2.1, FY Definition 3.13. The finite value-group objects of degree `n` are
`GammaGroundFiniteGammaObject`. -/
abbrev FiniteGammaObject (n : ℕ) :=
  GammaGroundFiniteGammaObject Closed.ambient.hc Closed.ambient.G.base n

/-- Equation (2.1), FY Proposition 3.18. `proposition_3_18_unmeasured` gives the positive
tensor presentation of RV with coefficient translations. -/
def eq_2_1 :
    GammaGroundUnmeasuredCoefficientQuotient Closed.ambient.hc Closed.ambient.G.base ≃+*
      GammaGroundRVPositiveSemiring Closed.ambient.hc Closed.ambient.G.base :=
  proposition_3_18_unmeasured Closed.ambient.G

/-- Equation (2.1), FY Proposition 3.18. `proposition_3_18_unmeasured_graded` identifies the
tensor presentation with coefficient translations with the direct sum of the RV pieces. -/
def eq_2_1_graded :
    GammaGroundUnmeasuredCoefficientQuotient Closed.ambient.hc Closed.ambient.G.base ≃+*
      GammaGroundRVDirectSum Closed.ambient.hc Closed.ambient.G.base :=
  proposition_3_18_unmeasured_graded Closed.ambient.G

/-- Equation (2.1), FY Proposition 3.18. `proposition_3_18_unmeasured_kernel` identifies the
kernel of the positive tensor map with the coefficient-translation congruence. -/
theorem eq_2_1_kernel :
    gammaGroundUnmeasuredCoefficientCongruence (hc := Closed.ambient.hc)
        (B := Closed.ambient.G.base) =
      RingCon.ker (gammaGroundUnmeasuredTensorMap (hc := Closed.ambient.hc)
        (ground := Closed.ambient.G.base)) :=
  proposition_3_18_unmeasured_kernel Closed.ambient.G

/-- Equation (2.1), FY Proposition 3.18. `gammaGroundUnmeasuredTensorMap_objects` sends a
RES and value-group tensor to the product with the full valuation preimage. -/
theorem eq_2_1_product {k l : ℕ} (A : RESObject k) (C : GammaObject l) :
    eq_2_1 ((gammaGroundUnmeasuredCoefficientCongruence (hc := Closed.ambient.hc)
      (B := Closed.ambient.G.base)).mk'
        (gammaGroundRESDirectSumClass A ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring
          Closed.ambient.hc Closed.ambient.G.base] gammaGroundGammaSemiringClass C)) =
      gammaGroundRVSemiringClass (A.obj.product C.rvLift) :=
  gammaGroundUnmeasuredTensorMap_objects A C

/-- Equation (2.1) after groupification. `proposition_3_18_unmeasured_ring` presents the RV ring
by the tensor product modulo the coefficient-translation ideal. -/
def eq_2_1_ring :
    GammaGroundUnmeasuredGroupTensor Closed.ambient.hc Closed.ambient.G.base ⧸
        gammaGroundUnmeasuredTensorRelationIdeal (hc := Closed.ambient.hc)
          (B := Closed.ambient.G.base) ≃+*
      GammaGroundRVGrothendieckRing Closed.ambient.hc Closed.ambient.G.base :=
  proposition_3_18_unmeasured_ring Closed.ambient.G

/-- Equation (2.2). `gammaGroundObjectLift` replaces the target of each RV point with
its valued-field fiber and keeps the original RV coordinates. -/
def rvLift {n : ℕ} (U : RVObject n) := gammaGroundObjectLift U

/-- Equation (2.2). `gammaGroundRVSpecialCongruence` identifies the degree-one RV point with
the sum of the positive-valuation RV class and the degree-zero unit. -/
def specialCongruence : RingCon (GammaGroundRVPositiveSemiring
    Closed.ambient.hc Closed.ambient.G.base) :=
  gammaGroundRVSpecialCongruence Closed.ambient.hc Closed.ambient.G.base

/-- Equation (2.2). The special relation is the degree-one point minus the positive-valuation
RV class, given by `gammaGroundRVPrincipalElement`, minus the degree-zero unit. -/
def sigma : GammaGroundRVGrothendieckRing Closed.ambient.hc Closed.ambient.G.base :=
  gammaGroundRVPrincipalElement Closed.ambient.hc Closed.ambient.G.base - 1

private abbrev liftInput := completed18GroundLiftInput Closed.ambient.G Closed.ambient.hc

/-- Equations (2.2)–(2.3), FY Theorem 3.22. `completed18GroundLiftInput` gives the special
congruence as the kernel of positive lifting. -/
theorem specialCongruence_eq_ker : specialCongruence = RingCon.ker liftInput.lift :=
  liftInput.kernel

/-- Equation (2.3), FY Theorem 3.22. `gammaGroundUnmeasuredRingIntegral` with
`completed18GroundLiftInput` identifies the VF ring with the RV ring modulo `sigma`. -/
def eq_2_3 :
    GammaGroundVFGrothendieckRing Closed.ambient.hc Closed.ambient.G.base ≃+*
      GammaGroundRVGrothendieckRing Closed.ambient.hc Closed.ambient.G.base ⧸
        Ideal.span ({sigma} : Set _) :=
  gammaGroundUnmeasuredRingIntegral liftInput

/-- Equation (2.3), FY Theorem 3.22. `gammaGroundUnmeasuredPositiveIntegral_characterization`
characterizes a representative of the positive integral by equality to its lift. -/
theorem eq_2_3_positive_characterization {n : ℕ}
    (A : GammaGroundFiniteVFObject Closed.ambient.hc Closed.ambient.G.base) (U : RVObject n) :
    gammaGroundUnmeasuredPositiveIntegral liftInput (gammaGroundVFSemiringClass A) =
      specialCongruence.mk' (gammaGroundRVSemiringClass U) ↔
    gammaGroundVFSemiringClass A = gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite U) :=
  gammaGroundUnmeasuredPositiveIntegral_characterization liftInput A U

private theorem groupifiedUnmeasuredRelation_class {R : Type*} [CommSemiring R] (p b u : R) :
    groupifiedUnmeasuredRelation p b (of ((ringConGen
      (fun x y => x = p ∧ y = b + 1)).mk' u)) =
      Ideal.Quotient.mk (Ideal.span ({of p - of b - 1} : Set (RingCompletion R))) (of u) := by
  let J := relationIdeal (fun x y => x = p ∧ y = b + 1)
  let I := Ideal.span ({of p - of b - 1} : Set (RingCompletion R))
  let S := RingCompletion (ringConGen (fun x y => x = p ∧ y = b + 1)).Quotient
  have transport (J I : Ideal (RingCompletion R)) (h : I = J)
      (e : S ≃+* RingCompletion R ⧸ J) (v : S)
      (hv : e v = Ideal.Quotient.mk J (of u)) :
      (congrArg (fun K => S ≃+* RingCompletion R ⧸ K) h).mpr e v =
        Ideal.Quotient.mk I (of u) := by
    cases h
    exact hv
  change (congrArg (fun K => S ≃+* RingCompletion R ⧸ K)
    (unmeasured_relationIdeal p b).symm).mpr (completedCongruenceEquiv _) _ = _
  exact transport J I (unmeasured_relationIdeal p b).symm _ _
    (completedCongruenceEquiv_generator _ _)

/-- Equation (2.3), FY Theorem 3.22. The ring integral of a lift is the class of the original
RV object modulo `sigma`, by `gammaGroundUnmeasuredPositiveIntegral_lift_class` and completion. -/
theorem eq_2_3_lift_class {n : ℕ} (U : RVObject n) :
    eq_2_3 (of (gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite U))) =
      Ideal.Quotient.mk (Ideal.span ({sigma} : Set _)) (of (gammaGroundRVSemiringClass U)) := by
  change gammaGroundRVSpecialCompletionEquiv Closed.ambient.hc Closed.ambient.G.base
    (ringCompletionCongr (gammaGroundUnmeasuredPositiveIntegral liftInput)
      (of (gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite U)))) = _
  rw [ringCompletionCongr_of, gammaGroundUnmeasuredPositiveIntegral_lift_class]
  exact groupifiedUnmeasuredRelation_class _ _ _

/-- Equation (2.3), FY Theorem 3.22. `gammaGroundUnmeasuredRingIntegral` sends a VF class
to an RV representative exactly when the VF class equals the class of its lift. -/
theorem eq_2_3_characterization {n : ℕ}
    (x : GammaGroundVFGrothendieckRing Closed.ambient.hc Closed.ambient.G.base) (U : RVObject n) :
    eq_2_3 x = Ideal.Quotient.mk (Ideal.span ({sigma} : Set _)) (of (gammaGroundRVSemiringClass U)) ↔
      x = of (gammaGroundVFSemiringClass (gammaGroundObjectLiftFinite U)) := by
  rw [← eq_2_3_lift_class]
  exact eq_2_3.injective.eq_iff

/-! ## Two Euler characteristics -/

section

open DiamondIntegral.Section8.Closed (ambient)
open SpecialTransformations.Section3

/-- Section 2.2. `GammaContinuousDecomposition.euler_characteristic_discharged` gives the
geometric Euler characteristic as the signed cell count and proves its independence of
the continuous cell decomposition. -/
theorem chi_geometric_cells (n : ℕ) (X : Set (Fin n → Values.Gamma (M := ambient.N)))
    (hX : GammaOrderLogic.GammaDefinable ambient.G.base X) :
    ∃ D : GammaContinuousCells.Decomposition ambient.G.base n X,
      GammaIteratedIntegral.integrateAll ambient.G.model00 ambient.G.uncountable.le
        ambient.G.saturated ambient.G.base ambient.G.small_real ambient.G.small_gamma
        .geometric n (GammaIndicators.indicatorFamily ambient.G.base X hX) =
        ∑ i : Fin D.size, (-1 : ℤ) ^ D.dimension i ∧
      ∀ E : GammaContinuousCells.Decomposition ambient.G.base n X,
        (∑ j : Fin E.size, (-1 : ℤ) ^ E.dimension j) = ∑ i : Fin D.size, (-1 : ℤ) ^ D.dimension i :=
  GammaContinuousDecomposition.euler_characteristic_discharged ambient.G.model00
    ambient.G.uncountable.le ambient.G.saturated ambient.G.base ambient.G.small_real
    ambient.G.small_gamma n X hX

/-- Section 2.2. `GammaBoxStabilization.box_stabilization` gives the bounded Euler
characteristic as the eventual geometric value of symmetric box truncations, with the
radius of each box named in a finite extension of the base. -/
theorem chi_bounded_stabilizes (n : ℕ) (f : GammaIntegerFamilies.familySubgroup ambient.G.base n) :
    ∃ R : Values.Gamma (M := ambient.N), 1 < R ∧ ∀ r, R ≤ r →
      GammaIteratedIntegral.integrateAll ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated
        (GammaBoxStabilization.radiusBase ambient.G.base r) ambient.G.small_real
        (GammaParameterExtension.finite_gamma_extension_small ambient.G.uncountable.le
          ambient.G.base ambient.G.small_gamma ![r]) .geometric n
        (GammaBoxStabilization.boxTruncation ambient.G.base f r) =
      GammaIteratedIntegral.integrateAll ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated
        ambient.G.base ambient.G.small_real ambient.G.small_gamma .bounded n f :=
  GammaBoxStabilization.box_stabilization ambient.G.model00 GammaQE.gamma_piecewise_rational_affine
    ambient.G.uncountable.le ambient.G.saturated ambient.G.base ambient.G.small_real
    ambient.G.small_gamma ambient.G.nontrivial_definable_gamma n f

/-- Section 2.2. `GammaBoundedFamilies.integrateAll_bounded_comparison` proves that the two
Euler characteristics agree on integer-valued families supported in a box. -/
theorem chi_agree_on_bounded_support (n : ℕ) (f : GammaIntegerFamilies.familySubgroup ambient.G.base n)
    (a b : Values.Gamma (M := ambient.N)) (hb : GammaBoundedFamilies.BoxSupported a b f.val) :
    GammaIteratedIntegral.integrateAll ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated
      ambient.G.base ambient.G.small_real ambient.G.small_gamma .bounded n f =
    GammaIteratedIntegral.integrateAll ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated
      ambient.G.base ambient.G.small_real ambient.G.small_gamma .geometric n f :=
  GammaBoundedFamilies.integrateAll_bounded_comparison ambient.G.model00 ambient.G.uncountable.le
    ambient.G.saturated ambient.G.base ambient.G.small_real ambient.G.small_gamma .bounded .geometric n f a b hb

end

private abbrev BackgroundGamma := GammaDefinableEuler.PaperGamma (M := Closed.ambient.N)

/-- Section 2.2. `EulerFunction.totalEuler` gives the bounded Euler characteristic on unary
value-group functions with `EulerKind.bounded`. -/
def chi_b : EulerFunction .bounded BackgroundGamma →+* ℤ :=
  EulerFunction.totalEuler .bounded

/-- Section 2.2. `EulerFunction.totalEuler` gives the geometric Euler characteristic on unary
value-group functions with `EulerKind.geometric`. -/
def chi_g : EulerFunction .geometric BackgroundGamma →+* ℤ :=
  EulerFunction.totalEuler .geometric

/-- Section 2.2, point column. Both characteristics of the origin are one by
`EulerFunction.totalEuler_point`. -/
theorem chiTable_point :
    chi_b (EulerFunction.point .bounded 0) = 1 ∧
    chi_g (EulerFunction.point .geometric 0) = 1 :=
  ⟨EulerFunction.totalEuler_point .bounded 0, EulerFunction.totalEuler_point .geometric 0⟩

/-- Section 2.2, bounded open interval column. Both characteristics are minus one by
`EulerFunction.totalEuler_boundedInterval`, the positive-endpoint case of
`EulerFunction.totalEuler_openInterval`. -/
theorem chiTable_openInterval (b : BackgroundGamma) (hb : 0 < b) :
    chi_b (EulerFunction.openInterval .bounded 0 b) = -1 ∧
    chi_g (EulerFunction.openInterval .geometric 0 b) = -1 := by
  constructor
  · rw [← EulerFunction.boundedInterval_positive .bounded b hb]
    exact EulerFunction.totalEuler_boundedInterval .bounded b
  · rw [← EulerFunction.boundedInterval_positive .geometric b hb]
    exact EulerFunction.totalEuler_boundedInterval .geometric b

/-- Section 2.2, open ray column. `EulerFunction.totalEuler_ray` gives bounded value zero
and geometric value minus one. -/
theorem chiTable_openRay :
    chi_b (EulerFunction.ray .bounded 0) = 0 ∧
    chi_g (EulerFunction.ray .geometric 0) = -1 :=
  ⟨EulerFunction.totalEuler_ray .bounded 0, EulerFunction.totalEuler_ray .geometric 0⟩

/-- Section 2.2, closed ray column. Its indicator is the sum of the point and open ray
indicators. `EulerFunction.totalEuler_point` and `EulerFunction.totalEuler_ray` give bounded
value one and geometric value zero. -/
theorem chiTable_closedRay :
    chi_b (EulerFunction.point .bounded 0 + EulerFunction.ray .bounded 0) = 1 ∧
    chi_g (EulerFunction.point .geometric 0 + EulerFunction.ray .geometric 0) = 0 := by
  constructor
  · rw [map_add, chiTable_point.1, chiTable_openRay.1, add_zero]
  · rw [map_add, chiTable_point.2, chiTable_openRay.2, add_neg_cancel]

/-- Section 2.2, whole line column. `EulerFunction.totalEuler_line` gives bounded value one
and geometric value minus one. -/
theorem chiTable_line :
    chi_b (EulerFunction.line .bounded) = 1 ∧ chi_g (EulerFunction.line .geometric) = -1 :=
  ⟨EulerFunction.totalEuler_line .bounded, EulerFunction.totalEuler_line .geometric⟩

/-- Section 2.2, FY Notation 4.5. `EulerFunction.point_ray` gives convolution of a point
with an open ray as translation of that ray. -/
theorem chi_point_ray (kind : EulerKind) (a b : BackgroundGamma) :
    EulerFunction.point kind a * EulerFunction.ray kind b = EulerFunction.ray kind (a + b) :=
  EulerFunction.point_ray kind a b

/-- Section 2.2, FY Notation 4.5. `EulerFunction.line_ray` gives convolution of the line with
an open ray as the ray's Euler value times the line. -/
theorem chi_line_ray (kind : EulerKind) (a : BackgroundGamma) :
    EulerFunction.line kind * EulerFunction.ray kind a = kind.rayValue • EulerFunction.line kind :=
  EulerFunction.line_ray kind a

open DiamondIntegral.Section5.PuiseuxOriginal in
/-- Equation (2.4), FY Remark 5.13. `finiteFrame_action` transports the Puiseux Galois action
to normalized coordinates, multiplying coordinate `i` by the root at level `N` to the power
`a i`, where the rational valuation in that coordinate is `a i / N`. -/
theorem eq_2_4 {n : ℕ} (N : ℕ+) (a : Fin n → ℤ) (η : CompatibleRoots ℂ) (y : Fin n → ℂ) :
    (fun i => rvAction η (finiteFrame N a y i)) =
      finiteFrame N a (fun i => (((η.val N) ^ a i : ℂˣ) : ℂ) * y i) :=
  finiteFrame_action N a η y

open DiamondIntegral.Section5.PuiseuxOriginal in
/-- Equation (2.4). `frameAtRoot_change` keeps the original RV tuple fixed. Replacing the
normalizing root `s` with `r` multiplies the coordinates by powers of the ratio `s / r`. -/
theorem eq_2_4_root_change {n : ℕ} (N : ℕ+) (a : Fin n → ℤ)
    (r s : KummerRVRoot N) (y : Fin n → ℂ) :
    frameAtRoot N a s y = frameAtRoot N a r
      (weightedAction a ((rootPhase N s / rootPhase N r).val) y) :=
  frameAtRoot_change N a r s y

/-- Equation (2.4), FY Remark 5.13. `PuiseuxOriginal.remark_5_13` identifies the Galois group
with compatible roots of unity and with the full induced RV automorphism group over the
Laurent base. This identification is made on concrete Puiseux series. -/
def eq_2_4_galois := PuiseuxOriginal.remark_5_13

section

open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8

private abbrev evalG := Closed.ambient.G
private abbrev evalBase := evalG.base

/-- The dimension-free reduced RES coefficients of (2.5) and (2.6), from
`RESDimensionFreeReduction.fromOrdinary`. -/
def resCoefficient := RESDimensionFreeReduction.fromOrdinary evalBase

/-- The RES affine line inverted in (2.6), from `RESAffineLocalization.dimensionFreeAffine`. -/
abbrev resAffine := RESAffineLocalization.dimensionFreeAffine evalBase

/-- The bounded evaluation of (2.5) on the ordinary RV quotient, from `VolComparison.Eb`. -/
def evalBounded := VolComparison.Eb Closed.ambient

/-- The geometric evaluation of (2.6) on the ordinary RV quotient, from
`Remark728.geometric`, with values in the affine-localized reduced RES ring. -/
def evalGeometric := DiamondIntegral.Section7.Remark728.geometric Closed.ambient.hc evalG

/-- Equation (2.5) on a product of a RES chart and a sharp Gamma chart, from
`nativeRVEvaluation_monomial` with the bounded Euler characteristic. -/
theorem eq_2_5 {k r l : ℕ} (X : RVMeasuredCharts.Chart evalBase k)
    (V : RVMeasuredCharts.RESChart evalBase r) (I : GammaOrdinaryCharts.Chart evalBase l)
    (F : RVUnderlyingIsomorphisms.Iso X
      (RVMeasuredProduct.product V.toChart (GammaOrdinaryCharts.sharpChart I))) :
    evalBounded (RVOrdinaryPNormalization.quotient evalBase (RVOrdinaryRing.objectClass X)) =
      resCoefficient (RESOrdinaryRing.objectClass V) * nativeTorusClass evalBase ^ l *
        (GammaIteratedIntegral.integrateAll evalG.model00 evalG.uncountable.le evalG.saturated
          evalBase evalG.small_real evalG.small_gamma EulerKind.bounded l
          (GammaIndicators.indicatorFamily evalBase I.support I.support_definable) :
            RESDimensionFreeReduction.Ring evalBase) := by
  rw [evalBounded, VolComparison.Eb_quotient]
  exact nativeRVEvaluation_monomial evalG.model00 GammaQE.gamma_piecewise_rational_affine
    evalG.uncountable.le evalG.saturated Closed.ambient.hc evalBase evalG.small_real
    evalG.small_gamma evalG.nontrivial_definable_gamma .bounded X V I F

/-- Equation (2.6) on a product of a RES chart and a sharp Gamma chart.
`nativeRVEvaluation_monomial` gives the numerator, and
`nativeGeometricRetraction_class` divides it by the affine class to the degree
of the input chart. The product chart itself has degree `r + l`. -/
theorem eq_2_6 {k r l : ℕ} (X : RVMeasuredCharts.Chart evalBase k)
    (V : RVMeasuredCharts.RESChart evalBase r) (I : GammaOrdinaryCharts.Chart evalBase l)
    (F : RVUnderlyingIsomorphisms.Iso X
      (RVMeasuredProduct.product V.toChart (GammaOrdinaryCharts.sharpChart I))) :
    evalGeometric (RVOrdinaryPNormalization.quotient evalBase (RVOrdinaryRing.objectClass X)) =
      geometricDegreeValue resAffine
        (resCoefficient (RESOrdinaryRing.objectClass V) * nativeTorusClass evalBase ^ l *
          (GammaIteratedIntegral.integrateAll evalG.model00 evalG.uncountable.le evalG.saturated
            evalBase evalG.small_real evalG.small_gamma EulerKind.geometric l
            (GammaIndicators.indicatorFamily evalBase I.support I.support_definable) :
              RESDimensionFreeReduction.Ring evalBase)) k := by
  change nativeGeometricRetraction evalG.model00 GammaQE.gamma_piecewise_rational_affine
    evalG.uncountable.le evalG.saturated Closed.ambient.hc evalBase evalG.small_real
    evalG.small_gamma evalG.nontrivial_definable_gamma _ = _
  rw [nativeGeometricRetraction_class]
  rw [nativeRVEvaluation_monomial evalG.model00 GammaQE.gamma_piecewise_rational_affine
    evalG.uncountable.le evalG.saturated Closed.ambient.hc evalBase evalG.small_real
    evalG.small_gamma evalG.nontrivial_definable_gamma .geometric X V I F]
  rfl

private theorem sigma_normalized :
    nativeRVChartNormalized Closed.ambient.hc evalBase sigma = 0 := by
  rw [sigma, map_sub, nativeRVChartNormalized_principal, map_one, sub_self]

/-- The bounded evaluation (2.5) kills the special element (2.2) by
`nativeRVChartNormalized_principal`. -/
theorem sigma_bounded :
    evalBounded (nativeRVChartNormalized Closed.ambient.hc evalBase sigma) = 0 := by
  rw [sigma_normalized, map_zero]

/-- The geometric evaluation (2.6) kills the special element (2.2) by
`nativeRVChartNormalized_principal`. -/
theorem sigma_geometric :
    evalGeometric (nativeRVChartNormalized Closed.ambient.hc evalBase sigma) = 0 := by
  rw [sigma_normalized, map_zero]

/-- Section 2.2, FY Notation 5.14. `ambientPuiseuxComparisonEquiv` identifies the closed-base
dimension-free reduced RES ring with the modified equivariant variety ring. -/
def resToVariety : RESDimensionFreeReduction.Ring evalBase ≃+* EquivariantVariety.ModifiedRing :=
  ambientPuiseuxComparisonEquiv Closed.ambient.hc Closed.ambient.e evalBase
    Closed.ambient.hB Closed.ambient.hγ

/-- The affine line in (2.6) maps to the equivariant affine-line class, by
`ambientPuiseuxComparison_nativeTorusClass` and the dimension-free point identity. -/
theorem resToVariety_affine :
    resToVariety resAffine = modifiedAffineLineClass := by
  unfold resAffine RESAffineLocalization.dimensionFreeAffine RESAffineLocalization.affineClass
  rw [map_add, RVOrdinaryDimensionFreeEvaluation.point_value_one, map_add, map_one]
  change VolComparison.thetaG Closed.ambient (nativeTorusClass evalBase) + 1 = _
  rw [ambientPuiseuxComparison_nativeTorusClass, modifiedTorusClass, sub_add_cancel]

private theorem resToVariety_affine_isUnit :
    IsUnit (((algebraMap EquivariantVariety.ModifiedRing Hm.Rloc).comp
      resToVariety.toRingHom) resAffine) := by
  change IsUnit (algebraMap EquivariantVariety.ModifiedRing Hm.Rloc (resToVariety resAffine))
  rw [resToVariety_affine]
  exact IsLocalization.Away.algebraMap_isUnit modifiedAffineLineClass

/-- The equivariant coefficient comparison for (2.6), extending
`ambientPuiseuxComparisonEquiv` to the affine localization by `IsLocalization.Away.lift`. -/
def resToVarietyLocalized : RESAffineLocalization.Target evalBase →+* Hm.Rloc :=
  IsLocalization.Away.lift resAffine resToVariety_affine_isUnit

/-- In (2.6), the localized coefficient comparison extends `VolComparison.thetaG`,
by `IsLocalization.Away.lift_eq`. -/
theorem resToVarietyLocalized_algebraMap (x : RESDimensionFreeReduction.Ring evalBase) :
    resToVarietyLocalized
        (algebraMap _ (RESAffineLocalization.Target evalBase) x) =
      algebraMap _ Hm.Rloc (resToVariety x) :=
  IsLocalization.Away.lift_eq resAffine resToVariety_affine_isUnit x

/-- The inverse affine class in (2.6) maps to the inverse equivariant affine-line class,
by `IsLocalization.Away.mul_invSelf`. -/
theorem resToVarietyLocalized_invSelf :
    resToVarietyLocalized (IsLocalization.Away.invSelf resAffine) =
      (IsLocalization.Away.invSelf modifiedAffineLineClass : Hm.Rloc) := by
  have h := congrArg resToVarietyLocalized
    (IsLocalization.Away.mul_invSelf (S := RESAffineLocalization.Target evalBase) resAffine)
  rw [map_mul, map_one, resToVarietyLocalized_algebraMap, resToVariety_affine] at h
  calc
    _ = (IsLocalization.Away.invSelf modifiedAffineLineClass : Hm.Rloc) *
        (algebraMap _ Hm.Rloc modifiedAffineLineClass *
          resToVarietyLocalized (IsLocalization.Away.invSelf resAffine)) := by
      rw [← mul_assoc, mul_comm (IsLocalization.Away.invSelf modifiedAffineLineClass),
        IsLocalization.Away.mul_invSelf, one_mul]
    _ = _ := by rw [h, mul_one]

/-- The bounded VF volume of Section 2.2, from `puiseuxBoundedVFVolume`. -/
def vol_b := puiseuxBoundedVFVolume Closed.ambient

/-- The geometric VF volume of Section 2.2 in the equivariant variety ring. The library's
`nativeVFGeometricValue` lands in the RES localization, and the coefficient comparison
transports it to the equivariant variety localization. -/
def vol_g : GammaGroundVFGrothendieckRing Closed.ambient.hc evalBase →+* Hm.Rloc :=
  resToVarietyLocalized.comp
    (nativeVFGeometricValue GammaQE.gamma_piecewise_rational_affine
      (completed18GroundLiftInput evalG Closed.ambient.hc))

/-- The bounded VF volume of Section 2.2 in the common localized target,
using `VolComparison.vol_eq` and `Remark728.bounded`. -/
theorem vol_b_apply (x : GammaGroundVFGrothendieckRing Closed.ambient.hc evalBase) :
    algebraMap _ Hm.Rloc (vol_b x) =
      resToVarietyLocalized (DiamondIntegral.Section7.Remark728.bounded Closed.ambient.hc evalG
        (nativeVFChartIntegral (completed18GroundLiftInput evalG Closed.ambient.hc) x)) := by
  rw [vol_b, VolComparison.vol_eq]
  change _ = resToVarietyLocalized (algebraMap _ _
    (evalBounded (nativeVFChartIntegral (completed18GroundLiftInput evalG Closed.ambient.hc) x)))
  rw [resToVarietyLocalized_algebraMap]
  rfl

/-- The geometric VF volume of Section 2.2 in the common localized target,
using `nativeVFGeometricValue` and `Remark728.geometric`. -/
theorem vol_g_apply (x : GammaGroundVFGrothendieckRing Closed.ambient.hc evalBase) :
    vol_g x =
      resToVarietyLocalized (DiamondIntegral.Section7.Remark728.geometric Closed.ambient.hc evalG
        (nativeVFChartIntegral (completed18GroundLiftInput evalG Closed.ambient.hc) x)) :=
  rfl
end

/-! ## The bounded integral -/

section

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section6 DiamondIntegral.Section7
open DiamondIntegral.Section8

private abbrev boundedBase := (Closed.ambient.G.real : Set Closed.ambient.N)

/-- Equation (2.7). The bounded integral is the ring equivalence from the diamond VF
Grothendieck ring to the doubly bounded RV ring modulo the bounded disc ideal,
given by `Closed.theorem_7_26`. -/
abbrev eq_2_7 := Closed.theorem_7_26

/-- Equation (2.7) in the graded quotient, from `Closed.theorem_7_26_graded`. -/
abbrev eq_2_7_graded := Closed.theorem_7_26_graded

/-- Equation (2.7) preserves the degree of object classes. The library expresses gradedness
by membership in the graded target, as in `Theorem726.theorem_7_26_graded_mem`. -/
theorem eq_2_7_graded_mem {n : ℕ} (A : DiamondCategory.VFObject boundedBase n) :
    eq_2_7_graded
        (DiamondRing.ringClass Closed.ValueGroup Closed.ambient.hc
          (Corollary727Rings.one Closed.ValueGroup Closed.ambient.G Closed.ambient.hc
            Closed.compatible (DiamondIntegral.Section8.Hm.base_nontrivial Closed.ambient)) A) ∈
      RelativeAnnularQuotient.piece (LiftClasses.BT Closed.ambient.G.real) n :=
  Theorem726.theorem_7_26_graded_mem Closed.ValueGroup Closed.ambient.G.model00 Closed.ambient.hc
    Closed.ambient.G.uncountable Closed.ambient.G.saturated Closed.compatible Closed.ambient.G.real
    Closed.ambient.G.small_real (DiamondIntegral.Section8.Hm.base_nontrivial Closed.ambient)
    Closed.ambient.G.fieldBase Closed.base_nontrivial_value A

/-- The two ordinary and measured integral comparisons used in Proposition 2.1
are equalities of ring maps by `Corollary727Rings.corollary_7_27_rings`. -/
theorem proposition_2_1_integrals :
    letI := vf_charZero_of_model00 Closed.ambient.G.model00
    let hΓ := DiamondIntegral.Section8.Hm.base_nontrivial Closed.ambient
    let G := Closed.ValueGroup
    let C := Closed.ambient.G
    let hc := Closed.ambient.hc
    let hv := Closed.compatible
    let B := C.fieldBase
    let hnt := Closed.base_nontrivial_value
    (nativeVFChartIntegral liftInput).comp (Corollary727Rings.topLeft G C hc hv hΓ) =
      (Corollary727.bottomLeft C).comp eq_2_7.toRingHom ∧
    (letI := Corollary727Rings.mvfSemiring G C hc hv
     (theorem_3_22_measured_graded C hc hv).toRingHom.comp
         (Corollary727Rings.topRight G C hc hv hΓ B hnt) =
       (Corollary727.bottomRight C hc).comp eq_2_7.toRingHom) :=
  letI := vf_charZero_of_model00 Closed.ambient.G.model00
  Corollary727Rings.corollary_7_27_rings Closed.ValueGroup Closed.ambient.G Closed.ambient.hc
    Closed.compatible (DiamondIntegral.Section8.Hm.base_nontrivial Closed.ambient)
    Closed.ambient.G.fieldBase Closed.base_nontrivial_value

/-- The preparation for Proposition 2.1 from `lemma_6_21_vfGenerated`, which
specializes `lemma_6_21` to a VF-generated field base. One special covariant
preparation lifts each finite-RV-fiber piece and transports the form. -/
theorem proposition_2_1_preparation {n r k : ℕ}
    (A : DefSet (rawMixedSpace (M := Closed.ambient.N) (n + 1) r) boundedBase)
    (C : Fin k → DefSet (rawMixedSpace (M := Closed.ambient.N) (n + 1) r) boundedBase)
    (hCA : ∀ i, (C i).carrier ⊆ A.carrier)
    (hC : ∀ i, ProperInvariant boundedBase (C i).carrier)
    (hCover : ∀ p ∈ A.carrier, ∃ i, p ∈ (C i).carrier)
    (ω : Mixed Closed.ambient.N (n + 1) r → Gamma Closed.ambient.N)
    (hGraph : boundedBase.Definable LRV (mixedGammaGraph A.carrier ω))
    (hLevels : ∀ i γ, ProperInvariantGeometry {p | p ∈ (C i).carrier ∧ ω p = γ}) :
    ∃ T : MeasuredCoordinatePreparation (G := Closed.ValueGroup) A C hCA
        (gammaFormMap A ω hGraph),
      ∀ i, (∀ a : Fin (n + 1) → VF Closed.ambient.N,
        {u : Fin r → RVInfinity Closed.ambient.N | (a, u) ∈ (C i).carrier}.Finite) →
      ∃ L : MeasuredRVLiftData (G := Closed.ValueGroup) (C i)
          ((gammaFormMap A ω hGraph).comp (Map.inclusion (hCA i))),
        L.object.arity = T.arity ∧
          ∀ p : C i, HEq (L.map p).val (T.map ⟨p.val, hCA i p.property⟩).val :=
  lemma_6_21_vfGenerated Closed.ambient.G.model00 Closed.ambient.hc
    GammaQE.gamma_piecewise_rational_affine Closed.ambient.G.uncountable Closed.ambient.G.saturated
    Closed.compatible Closed.ambient.G.real Closed.ambient.G.fieldBase Closed.ambient.G.small_real
    (DiamondIntegral.Section8.Hm.base_nontrivial Closed.ambient) Closed.base_nontrivial_value
    A C hCA hC hCover ω hGraph hLevels

private theorem closedLiftData {n : ℕ} (A : DiamondCategory.VFObject boundedBase n) :
    ∃ ω : Map A.carrier (DefSet.univ rawGammaPresentation boundedBase),
      (∀ p, (ω p).val = (A.form p).val) ∧
      Nonempty (MeasuredRVLiftData (G := Closed.ValueGroup) A.carrier ω) := by
  cases n with
  | zero => exact ⟨A.form, fun _ => rfl, ⟨Proposition724Zero.zeroData Closed.ValueGroup A⟩⟩
  | succ n =>
    exact DiamondIntegral.Section8.Truncation.exists_liftData Closed.ambient Closed.ValueGroup
      Closed.compatible Closed.base_nontrivial_value A

/-- Proposition 2.1 gives a definable bijection onto the lift of a doubly bounded RV
object of the same degree. The original RV coordinates are a suffix of the target labels
by `SpecialCovariantChain.retainsRV`, applied to the lift data of
`lemma_6_21_vfGenerated` and `Proposition724Zero.zeroData`. The underlying RV class
represents the ordinary integral by `Corollary727.integral_forgetVF_lift`. -/
theorem proposition_2_1 {n : ℕ} (A : DiamondCategory.VFObject boundedBase n) :
    ∃ U : DiamondIntegral.Section6.MeasuredRVObject boundedBase n, U.doublyBounded ∧
      (∃ f : Map A.carrier (SpecialTransformations.Section4.rvLift U.object), Function.Bijective f ∧
        ∃ h : A.labels ≤ U.object.arity,
          ∀ p : A.carrier, ∀ i : Fin A.labels,
            (f p).val.2 (rvTailIndex h i) = p.val.2 i) ∧
      nativeVFChartIntegral liftInput
          (Algebra.GrothendieckAddGroup.of
            (gammaGroundVFSemiringClass (Remark728.forgetVF Closed.ambient.hc Closed.ambient.G A))) =
        RVOrdinaryPNormalization.quotient Closed.ambient.G.base
          (RVOrdinaryRing.objectClass
            (BaseExtension.chartExt (Corollary727.transfer Closed.ambient.G)
              (ChartOfMeasured.chartOf Closed.ambient.hc U))) := by
  obtain ⟨ω, hω, ⟨data⟩⟩ := closedLiftData A
  let U := DiamondSurjectivity.liftDataObject data
  have hU := DiamondSurjectivity.liftDataObject_doublyBounded data
  have hP := measuredRVLift_properInvariant Closed.ambient.G.model00 Closed.ambient.hc
    Closed.ambient.G.uncountable Closed.ambient.G.saturated Closed.compatible U hU
  have hiso : DiamondCategory.Isomorphic Closed.ValueGroup A (DiamondLift.liftObject U hP) :=
    DiamondSurjectivity.isomorphic_of_liftData Closed.ambient.G.model00 Closed.ambient.hc
      GammaQE.gamma_piecewise_rational_affine Closed.ambient.G.uncountable Closed.ambient.G.saturated
      Closed.compatible Closed.ambient.G.small_real (DiamondIntegral.Section8.Hm.base_nontrivial Closed.ambient)
      A hω data hP
  exact ⟨U, hU, ⟨data.map, data.special.bijective Closed.ambient.G.model00, data.special.retainsRV⟩,
    Corollary727.integral_forgetVF_lift Closed.ambient.G Closed.ambient.hc liftInput A U hP hiso⟩

/-- Equation (2.8). For a diamond object of degree `n`, after forgetting the
volume form, its geometric volume is its bounded volume times the inverse
affine class to the power `n`. This is `Remark728.remark_7_28` in positive degree
and `Remark728.remark_7_28_zero` in degree zero, in the affine localization of
the dimension-free reduced RES ring. -/
theorem eq_2_8 {n : ℕ} (A : DiamondCategory.VFObject boundedBase n) :
    let integral := nativeVFChartIntegral liftInput (Algebra.GrothendieckAddGroup.of
      (gammaGroundVFSemiringClass (Remark728.forgetVF Closed.ambient.hc Closed.ambient.G A)))
    Remark728.geometric Closed.ambient.hc Closed.ambient.G integral =
      Remark728.bounded Closed.ambient.hc Closed.ambient.G integral *
        IsLocalization.Away.invSelf (RESAffineLocalization.dimensionFreeAffine Closed.ambient.G.base) ^ n := by
  cases n with
  | zero => exact Remark728.remark_7_28_zero Closed.ambient.hc Closed.ambient.G liftInput A
  | succ n =>
    exact Remark728.remark_7_28 Closed.ambient.hc Closed.ambient.G Closed.compatible
      Closed.base_nontrivial_value (DiamondIntegral.Section8.Hm.base_nontrivial Closed.ambient)
      liftInput A

/-- Equation (2.8) after equivariant coefficient comparison. The same degree
factor relates the geometric and bounded VF volumes in the common affine
localization, by `Remark728.remark_7_28` and `Remark728.remark_7_28_zero`. -/
theorem eq_2_8_volume {n : ℕ} (A : DiamondCategory.VFObject boundedBase n) :
    let x := Algebra.GrothendieckAddGroup.of
      (gammaGroundVFSemiringClass (Remark728.forgetVF Closed.ambient.hc Closed.ambient.G A))
    vol_g x = algebraMap _ Hm.Rloc (vol_b x) *
      (IsLocalization.Away.invSelf PuiseuxOriginal.modifiedAffineLineClass : Hm.Rloc) ^ n := by
  dsimp only
  rw [vol_g_apply, vol_b_apply]
  have h := eq_2_8 A
  dsimp only at h
  rw [h, map_mul, map_pow, resToVarietyLocalized_invSelf]

end

end MotivicDuality.Section2
