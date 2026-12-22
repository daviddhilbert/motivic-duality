import MotivicDualitySection2.RESSpreading
import MotivicDualitySection2.RelativeDecomposition
import MotivicDualitySection2.Background
import FubiniTheorems.Fubini.NativeMonomialEvaluation
import FubiniTheorems.Fubini.NativeGeometricPadding
import FubiniTheorems.Fubini.NativeRVRetractionGroundNaturality
import FubiniTheorems.Prerequisites.Euler.GammaIntegralCongruence

/-! # Relative evaluations on totally finite labelled RV objects -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace MotivicDuality.Section2.Labelled

open Classical FirstOrder FirstOrder.Language
open Algebra.GrothendieckAddGroup
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section7
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section4.Section3RVClassCuts DiamondIntegral.Section4.Section3RVCodeBridge
open DiamondIntegral.Section8.Closed (ambient)

variable {e k l : ℕ} {Λ : ResidueLabels e}
variable {X Y : LabelledRVObject Λ.toGammaGroundDefSet k}

namespace RelativeProductPiece

/-- The labelled RES family underlying the residue factor of a piece. -/
def residueFamily (P : RelativeProductPiece X) : LabelledRESSet Λ where
  arity := P.residue.obj.arity
  domain := P.residue.obj.domain
  label := P.label
  finite_values i := ((P.residue.property).image (fun v => v i)).subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun j => Values.vrv (x j), ⟨x, hx, rfl⟩, rfl⟩)

/-- Spreading the residue factor of a row recovers the germ of the labelled residue factor. -/
theorem theta_residueRow (P : RelativeProductPiece X) (r : Λ) :
    Theta r (RESDimensionFreeReduction.fromOrdinary (Br r.val)
      (RESOrdinaryRing.objectClass (Section3RVChartBridge.chartRES (P.residueRow r)))) =
      RelRES.germ r (RelRES.classOf P.residueFamily) :=
  Theta_class r _ P.residueFamily
    ((Section3RVRoundtripBridge.native_chart (P.residueRow r).obj).symm.comp
      (GammaGroundBijection.ofCarrierEq rfl))

end RelativeProductPiece

private theorem row_class_partition (D : RelativeDecomposition X) (r : Λ) :
    ordinaryClass (row r X) = ∑ i : Fin D.size,
      ordinaryClass (row r (X.restrict (D.pieces i).source (D.pieces i).source_subset)) := by
  let U := row r X
  let V (i : Fin D.size) := row r (X.restrict (D.pieces i).source (D.pieces i).source_subset)
  obtain ⟨hd, hc⟩ := D.row_partition r
  have hp := congrArg (of : GammaGroundRVPositiveSemiring ambient.hc (Br r.val) →
      GammaGroundRVGrothendieckRing ambient.hc (Br r.val))
    (gammaGroundRVSemiringClass_finite_partition U (fun i => (V i).domain) hd hc)
  simp only [map_sum] at hp
  refine hp.trans (Finset.sum_congr rfl (fun i _ => ?_))
  exact ordinary_iso (GammaGroundBijection.id (V i).domain)

private theorem row_class_scissor (r : Λ) (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (A : Labels X.arity) (hA : A.carrier ⊆ X.domain.carrier) :
    ordinaryClass (row r X) = ordinaryClass (row r (X.restrict A hA)) +
      ordinaryClass (row r (X.restrict (X.domain.sdiff A) (fun _ h => h.1))) := by
  let U := row r X
  let V := row r (X.restrict A hA)
  let W := row r (X.restrict (X.domain.sdiff A) (fun _ h => h.1))
  have hV : V.domain.carrier ⊆ U.domain.carrier := by
    rintro _ ⟨u, rfl, hu⟩
    exact ⟨⟨u.val, hA u.property⟩, rfl, hu⟩
  have hW : (U.domain.sdiff V.domain).carrier = W.domain.carrier := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨⟨u, rfl, hu⟩, hn⟩
      exact ⟨⟨u.val, u.property, fun ha => hn ⟨⟨u.val, ha⟩, rfl, hu⟩⟩, rfl, hu⟩
    · rintro ⟨u, rfl, hu⟩
      refine ⟨⟨⟨u.val, u.property.1⟩, rfl, hu⟩, ?_⟩
      rintro ⟨v, hv, _⟩
      exact u.property.2 (hv ▸ v.property)
  exact (ordinary_cut U V.domain hV).symm.trans
    (congrArg₂ (· + ·) (ordinary_iso (GammaGroundBijection.id V.domain))
      (ordinary_iso (GammaGroundBijection.ofCarrierEq hW)))

private theorem row_class_empty (r : Λ) (hX : X.domain.carrier = ∅) :
    ordinaryClass (row r X) = 0 := by
  let U := row r X
  let V := GammaGroundRVObject.empty ambient.hc (Br r.val) k
  have f : GammaGroundBijection U.domain V.domain :=
    Section3RVBasicClasses.emptyBijection _ _
      (by rintro ⟨_, u, _, _⟩; exact Set.eq_empty_iff_forall_notMem.mp hX _ u.property)
      (fun x => x.property)
  exact (ordinary_iso f).trans (ordinary_empty k)

private def rowIso (r : Λ) (f : LabelledRVIso X Y) :
    GammaGroundBijection (row r X).domain (row r Y).domain := by
  let F : GammaGroundBijection
      (X.domain.monoReal (T := (Br r.val).real) Set.subset_union_left)
      (Y.domain.monoReal Set.subset_union_left) :=
    ⟨f.bij.map.monoReal _, f.bij.bijective⟩
  have hY : (row r Y).domain.carrier ⊆ (Y.domain.monoReal
      (T := (Br r.val).real) Set.subset_union_left).carrier := by
    rintro _ ⟨u, rfl, _⟩
    exact u.property
  have hpre : (row r X).domain.carrier = (F.inverseImage (row r Y).domain).carrier := by
    ext x
    change (∃ u : X.domain, u.val = x ∧ X.label u = r) ↔
      ∃ u : X.domain, u.val = x ∧ (f.bij.map u).val ∈ (row r Y).domain.carrier
    constructor
    · rintro ⟨u, hu, hr⟩
      exact ⟨u, hu, f.bij.map u, rfl, (f.map_label u).trans hr⟩
    · rintro ⟨u, hu, v, hv, hr⟩
      exact ⟨u, hu, (f.map_label u).symm.trans (Subtype.ext hv ▸ hr)⟩
  exact (F.restrictTarget _ hY).comp (GammaGroundBijection.ofCarrierEq hpre)

/-- Sum the product of each Gamma weight and the class of its labelled RES factor. -/
def weightedSum {C : Type*} [CommRing C] (coeff : RelRES Λ →+* C)
    (weight : ∀ n, GammaGroundGammaPiece ambient.hc S_base n → C)
    (D : RelativeDecomposition X) : C :=
  ∑ i : Fin D.size, weight _ (D.pieces i).gamma * coeff (RelRES.classOf (D.pieces i).residueFamily)

/-- A weighted evaluation is determined by additive row evaluations and jointly detecting germ maps.
The product law compares the relative weight with the absolute product value after spreading. -/
structure WeightedEvaluationData (Λ : ResidueLabels e) (C : Type*) [CommRing C]
    (G : Λ → Type*) [∀ r, CommRing (G r)] where
  coeff : RelRES Λ →+* C
  weight : ∀ n, GammaGroundGammaPiece ambient.hc S_base n → C
  germ : ∀ r : Λ, C →+* G r
  detects : ∀ x : C, (∀ r, germ r x = 0) → x = 0
  rowEval : ∀ r : Λ, GammaGroundRVGrothendieckRing ambient.hc (Br r.val) →+ G r
  product_value : ∀ {k : ℕ} {X : LabelledRVObject Λ.toGammaGroundDefSet k}
    (P : RelativeProductPiece X) (r : Λ),
    germ r (weight _ P.gamma * coeff (RelRES.classOf P.residueFamily)) =
      rowEval r (ordinaryClass (row r (X.restrict P.source P.source_subset)))

namespace WeightedEvaluationData

/-- Construct a weighted evaluation from absolute product values and compatible coefficient maps. -/
def ofAbsolute {C : Type*} [CommRing C] {G : Λ → Type*} [∀ r, CommRing (G r)]
    (coeff : RelRES Λ →+* C)
    (weight : ∀ n, GammaGroundGammaPiece ambient.hc S_base n → C)
    (germ : ∀ r : Λ, C →+* G r)
    (detects : ∀ x : C, (∀ r, germ r x = 0) → x = 0)
    (spreadCoeff : ∀ r : Λ, RelRES.Germ r →+* G r)
    (coeff_germ : ∀ r : Λ, (germ r).comp coeff = (spreadCoeff r).comp (RelRES.germ r))
    (rowWeight : ∀ (r : Λ) n, GammaGroundGammaPiece ambient.hc (Br r.val) n → G r)
    (weight_germ : ∀ (r : Λ) n (I : GammaGroundGammaPiece ambient.hc S_base n),
      germ r (weight n I) = rowWeight r n (I.monoReal Set.subset_union_left))
    (rowEval : ∀ r : Λ, GammaGroundRVGrothendieckRing ambient.hc (Br r.val) →+ G r)
    (absolute_product : ∀ (r : Λ) {k d n : ℕ} (U : RVObjectOver (Br r.val) k)
      (V : GammaGroundRESObject ambient.hc (Br r.val) d)
      (I : GammaGroundGammaPiece ambient.hc (Br r.val) n),
      RVUnderlyingIsomorphisms.Iso (Section3RVChartBridge.chart U)
        (RVMeasuredProduct.product (Section3RVChartBridge.chartRES V).toChart
          (GammaOrdinaryCharts.sharpChart (Section3GammaChartBridge.chart I))) →
      rowEval r (ordinaryClass U) = rowWeight r n I *
        spreadCoeff r (Theta r (RESDimensionFreeReduction.fromOrdinary (Br r.val)
          (RESOrdinaryRing.objectClass (Section3RVChartBridge.chartRES V))))) :
    WeightedEvaluationData Λ C G where
  coeff := coeff
  weight := weight
  germ := germ
  detects := detects
  rowEval := rowEval
  product_value := by
    intro k X P r
    have hc := DFunLike.congr_fun (coeff_germ r) (RelRES.classOf P.residueFamily)
    rw [RingHom.comp_apply, RingHom.comp_apply] at hc
    rw [map_mul, hc, weight_germ, absolute_product r _ _ _ (P.rowChartIso r), P.theta_residueRow r]
    rfl

variable {C : Type*} [CommRing C] {G : Λ → Type*} [∀ r, CommRing (G r)]
variable (E : WeightedEvaluationData Λ C G)

private theorem eq_of_germs {x y : C} (h : ∀ r, E.germ r x = E.germ r y) : x = y :=
  sub_eq_zero.mp (E.detects (x - y) (fun r => by rw [map_sub, h r, sub_self]))

/-- The germ of the sum over a decomposition is the absolute evaluation of the whole row. -/
theorem germ_weightedSum (D : RelativeDecomposition X) (r : Λ) :
    E.germ r (weightedSum E.coeff E.weight D) = E.rowEval r (ordinaryClass (row r X)) := by
  rw [weightedSum, map_sum, row_class_partition D r, map_sum]
  exact Finset.sum_congr rfl (fun i _ => E.product_value (D.pieces i) r)

/-- The weighted sums of any two relative decompositions agree. -/
theorem weightedSum_eq (D D' : RelativeDecomposition X) :
    weightedSum E.coeff E.weight D = weightedSum E.coeff E.weight D' :=
  E.eq_of_germs (fun r => (E.germ_weightedSum D r).trans (E.germ_weightedSum D' r).symm)

/-- Evaluate a totally finite object by summing the weights of its product pieces. -/
def eval (X : LabelledRVObject Λ.toGammaGroundDefSet k) (hX : IsTotallyFinite X) : C :=
  weightedSum E.coeff E.weight (Classical.choice (exists_relativeDecomposition Λ X hX))

/-- The evaluation can be computed using any relative product decomposition. -/
theorem eval_eq (hX : IsTotallyFinite X) (D : RelativeDecomposition X) :
    E.eval X hX = weightedSum E.coeff E.weight D :=
  E.weightedSum_eq _ D

/-- The germ of the evaluation is the absolute evaluation of the row. -/
theorem germ_eval (hX : IsTotallyFinite X) (r : Λ) :
    E.germ r (E.eval X hX) = E.rowEval r (ordinaryClass (row r X)) :=
  E.germ_weightedSum _ r

/-- A label-preserving bijection of the same degree preserves the evaluation. -/
theorem eval_iso (hX : IsTotallyFinite X) (hY : IsTotallyFinite Y) (f : LabelledRVIso X Y) :
    E.eval X hX = E.eval Y hY := by
  apply E.eq_of_germs
  intro r
  rw [E.germ_eval, E.germ_eval, ordinary_iso (rowIso r f)]

/-- Evaluation is additive under restriction to a definable subset and its complement. -/
theorem eval_scissor (hX : IsTotallyFinite X) (A : Labels X.arity)
    (hA : A.carrier ⊆ X.domain.carrier) :
    E.eval X hX = E.eval (X.restrict A hA) (hX.restrict A hA) +
      E.eval (X.restrict (X.domain.sdiff A) (fun _ h => h.1))
        (hX.restrict (X.domain.sdiff A) (fun _ h => h.1)) := by
  apply E.eq_of_germs
  intro r
  rw [map_add, E.germ_eval, E.germ_eval, E.germ_eval, row_class_scissor r X A hA, map_add]

/-- An object with empty domain evaluates to zero. -/
theorem eval_empty (hX : IsTotallyFinite X) (h : X.domain.carrier = ∅) : E.eval X hX = 0 := by
  apply E.detects
  intro r
  rw [E.germ_eval, row_class_empty r h, map_zero]

end WeightedEvaluationData

private theorem nontrivial_Br (r : Λ) : DiamondIntegral.Section2.NontrivialDefinableGamma (Br r.val) :=
  ambient.G.nontrivial_definable_gamma.mono Set.subset_union_left (Set.Subset.refl _)

/-- The unnormalized absolute Euler evaluation over a small base. -/
def absoluteEuler (B : Base (M := 𝕌)) (hB : SmallBase B)
    (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B) (kind : EulerKind) :
    GammaGroundRVGrothendieckRing ambient.hc B →+* RESDimensionFreeReduction.Ring B :=
  nativeGroundRVEvaluation ambient.G.model00 GammaQE.gamma_piecewise_rational_affine
    ambient.G.uncountable.le ambient.G.saturated ambient.hc B hB.1 hB.2 hΓ kind

/-- Euler characteristic of the support of a Gamma piece. -/
def gammaEuler {n : ℕ} {B : Base (M := 𝕌)} (hB : SmallBase B) (kind : EulerKind)
    (I : GammaGroundGammaPiece ambient.hc B n) : ℤ :=
  let a := Section3GammaChartBridge.chart I
  GammaIteratedIntegral.integrateAll ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated
    B hB.1 hB.2 kind n (GammaIndicators.indicatorFamily B a.support a.support_definable)

/-- The torus class of the ground, as a constant relative RES family. -/
def relativeTorus (Λ : ResidueLabels e) : RelRES Λ :=
  RelRES.ofAbsolute Λ (nativeTorusClass S_base)

/-- The relative Euler weight of a Gamma piece, including one torus factor per coordinate. -/
def eulerWeight (Λ : ResidueLabels e) (kind : EulerKind) (n : ℕ)
    (I : GammaGroundGammaPiece ambient.hc S_base n) : RelRES Λ :=
  (gammaEuler small_S kind I : RelRES Λ) * relativeTorus Λ ^ n

private theorem definableAtRow (r : Λ) {n : ℕ} (s : Fin n → SortTag)
    (A : Set (Fin n → 𝕌)) (hA : DefinableOverBase S_base s A) :
    DefinableOverBase (Br r.val) s A :=
  hA.mono Set.subset_union_left (fun _ h => h)

private abbrev absoluteEulerS := absoluteEuler S_base small_S ambient.G.nontrivial_definable_gamma

/-- The unnormalized absolute Euler evaluation over the base with a label adjoined. -/
abbrev absoluteEulerAtRow (r : Λ) :=
  absoluteEuler (Br r.val) (small_Br r.val) (nontrivial_Br r)

/-- The normalized absolute geometric evaluation over the base with a label adjoined. -/
abbrev absoluteGeometricAtRow (r : Λ) :=
  nativeGroundGeometricRetraction (hc := ambient.hc) ambient.G.model00
    GammaQE.gamma_piecewise_rational_affine ambient.G.uncountable.le ambient.G.saturated
    (small_Br r.val).1 (small_Br r.val).2 (nontrivial_Br r)

private theorem extendRES_torus (r : Λ) :
    extendRES r (nativeTorusClass S_base) = nativeTorusClass (Br r.val) :=
  resGroundTransferReduced_torus (B := S_base) (C := Br r.val) (definableAtRow r)

/-- The Euler characteristic of a Gamma set is preserved when adjoining a label. -/
theorem gammaEuler_extend (kind : EulerKind) {n : ℕ}
    (I : GammaGroundGammaPiece ambient.hc S_base n) (r : Λ) :
    gammaEuler small_S kind I =
      gammaEuler (small_Br r.val) kind (I.monoReal Set.subset_union_left) := by
  unfold gammaEuler
  exact GammaIntegralCongruence.integrateAll_congr ambient.G.model00 ambient.G.uncountable.le
    ambient.G.saturated S_base (Br r.val) small_S.1 small_S.2 (small_Br r.val).1 (small_Br r.val).2
    kind _ _ _ (fun _ => rfl)

private def eulerData (Λ : ResidueLabels e) (kind : EulerKind) :
    WeightedEvaluationData Λ (RelRES Λ) (fun r => RelRES.Germ r) :=
  WeightedEvaluationData.ofAbsolute (RingHom.id _) (eulerWeight Λ kind) RelRES.germ
    RelRES.germ_detects_zero (fun _ => RingHom.id _) (fun _ => rfl)
    (fun r n I => (gammaEuler (small_Br r.val) kind I : RelRES.Germ r) *
      (Theta r (nativeTorusClass (Br r.val))) ^ n)
    (by
      intro r n I
      simp only [eulerWeight, relativeTorus, map_mul, map_intCast, map_pow,
        ← Theta_ofAbsolute, extendRES_torus, gammaEuler_extend kind I r])
    (fun r => (Theta r).toAddMonoidHom.comp (absoluteEulerAtRow r kind).toAddMonoidHom)
    (by
      intro r k d n U V I F
      change Theta r (absoluteEulerAtRow r kind (ordinaryClass U)) = _
      simp only [absoluteEulerAtRow, absoluteEuler, nativeGroundRVEvaluation_class]
      rw [nativeRVEvaluation_monomial _ _ _ _ _ _ _ _ _ kind _ _ _ F]
      change Theta r (_ * _ * (gammaEuler (small_Br r.val) kind I :
        RESDimensionFreeReduction.Ring (Br r.val))) = _
      simp only [map_mul, map_pow, map_intCast, RingHom.id_apply]
      ring)

/-- The bounded evaluation of a totally finite labelled RV object. -/
def evalB (X : LabelledRVObject Λ.toGammaGroundDefSet k) (hX : IsTotallyFinite X) : RelRES Λ :=
  (eulerData Λ .bounded).eval X hX

/-- The geometric evaluation of a totally finite labelled RV object, normalized by its degree. -/
def evalG (X : LabelledRVObject Λ.toGammaGroundDefSet k) (hX : IsTotallyFinite X) : RelRES.Localized Λ :=
  geometricDegreeValue (RelRES.affine Λ) ((eulerData Λ .geometric).eval X hX) k

/-- The bounded evaluation is the weighted sum for any relative decomposition. -/
theorem evalB_eq (hX : IsTotallyFinite X) (D : RelativeDecomposition X) :
    evalB X hX = ∑ i : Fin D.size,
      eulerWeight Λ .bounded _ (D.pieces i).gamma * RelRES.classOf (D.pieces i).residueFamily :=
  (eulerData Λ .bounded).eval_eq hX D

private theorem geometricDegreeValue_inv {R : Type*} [CommRing R] (L x : R) (n : ℕ) :
    geometricDegreeValue L x n =
      (IsLocalization.Away.invSelf L : Localization.Away L) ^ n *
        algebraMap R (Localization.Away L) x := by
  unfold geometricDegreeValue
  symm
  apply (IsLocalization.eq_mk'_iff_mul_eq).2
  change _ * algebraMap R (Localization.Away L) (L ^ n) = _
  rw [map_pow, mul_right_comm, ← mul_pow, mul_comm (IsLocalization.Away.invSelf L),
    IsLocalization.Away.mul_invSelf, one_pow, one_mul]

/-- The geometric evaluation is the weighted sum divided by the affine class to the object degree. -/
theorem evalG_eq (hX : IsTotallyFinite X) (D : RelativeDecomposition X) :
    evalG X hX =
      (IsLocalization.Away.invSelf (RelRES.affine Λ) : RelRES.Localized Λ) ^ k *
        algebraMap (RelRES Λ) (RelRES.Localized Λ) (∑ i : Fin D.size,
          eulerWeight Λ .geometric _ (D.pieces i).gamma * RelRES.classOf (D.pieces i).residueFamily) := by
  rw [evalG, geometricDegreeValue_inv, (eulerData Λ .geometric).eval_eq hX D]
  rfl

/-- The bounded germ is computed by applying spreading to the absolute bounded row evaluation. -/
theorem germ_evalB (hX : IsTotallyFinite X) (r : Λ) :
    RelRES.germ r (evalB X hX) = Theta r (absoluteEulerAtRow r .bounded (ordinaryClass (row r X))) :=
  (eulerData Λ .bounded).germ_eval hX r

/-- Label-preserving bijections of the same degree preserve the bounded evaluation. -/
theorem evalB_iso (hX : IsTotallyFinite X) (hY : IsTotallyFinite Y) (f : LabelledRVIso X Y) :
    evalB X hX = evalB Y hY :=
  (eulerData Λ .bounded).eval_iso hX hY f

/-- Label-preserving bijections of the same degree preserve the geometric evaluation. -/
theorem evalG_iso (hX : IsTotallyFinite X) (hY : IsTotallyFinite Y) (f : LabelledRVIso X Y) :
    evalG X hX = evalG Y hY := by
  rw [evalG, evalG, (eulerData Λ .geometric).eval_iso hX hY f]

/-- The bounded evaluation is additive under restriction and its complement. -/
theorem evalB_scissor (hX : IsTotallyFinite X) (A : Labels X.arity)
    (hA : A.carrier ⊆ X.domain.carrier) :
    evalB X hX = evalB (X.restrict A hA) (hX.restrict A hA) +
      evalB (X.restrict (X.domain.sdiff A) (fun _ h => h.1))
        (hX.restrict (X.domain.sdiff A) (fun _ h => h.1)) :=
  (eulerData Λ .bounded).eval_scissor hX A hA

/-- The geometric evaluation is additive under restriction and its complement. -/
theorem evalG_scissor (hX : IsTotallyFinite X) (A : Labels X.arity)
    (hA : A.carrier ⊆ X.domain.carrier) :
    evalG X hX = evalG (X.restrict A hA) (hX.restrict A hA) +
      evalG (X.restrict (X.domain.sdiff A) (fun _ h => h.1))
        (hX.restrict (X.domain.sdiff A) (fun _ h => h.1)) := by
  simp only [evalG, geometricDegreeValue_inv]
  rw [(eulerData Λ .geometric).eval_scissor hX A hA, map_add, mul_add]

/-- The bounded evaluation of an empty object is zero. -/
theorem evalB_empty (hX : IsTotallyFinite X) (h : X.domain.carrier = ∅) : evalB X hX = 0 :=
  (eulerData Λ .bounded).eval_empty hX h

/-- The geometric evaluation of an empty object is zero. -/
theorem evalG_empty (hX : IsTotallyFinite X) (h : X.domain.carrier = ∅) : evalG X hX = 0 := by
  rw [evalG, (eulerData Λ .geometric).eval_empty hX h, geometricDegreeValue_inv, map_zero, mul_zero]

private theorem absoluteEuler_extension (kind : EulerKind) (r : Λ) (V : RVObjectOver S_base l) :
    extendRES r (absoluteEulerS kind (ordinaryClass V)) =
      absoluteEulerAtRow r kind (ordinaryClass (extendRV r V)) := by
  simp only [absoluteEulerS, absoluteEulerAtRow, absoluteEuler]
  refine (nativeGroundRVEvaluation_parameter_naturality (definableAtRow r)
    ambient.G.model00 GammaQE.gamma_piecewise_rational_affine ambient.G.uncountable.le
    ambient.G.saturated small_S.1 small_S.2 ambient.G.nontrivial_definable_gamma
    (small_Br r.val).1 (small_Br r.val).2 (nontrivial_Br r) kind V).trans ?_
  apply nativeGroundRVEvaluation_bijection
  exact GammaGroundBijection.ofCarrierEq rfl

private theorem row_class_scale (r : Λ) (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (V : RVObjectOver S_base l) :
    ordinaryClass (row r (X.scale V)) = ordinaryClass (extendRV r V) * ordinaryClass (row r X) := by
  rw [ordinary_iso (row_scale r X V)]
  simp only [ordinaryClass, gammaGroundRVSemiringClass_product]
  exact (of_mul_of _ _).symm

private theorem evalEuler_scale (kind : EulerKind) (V : RVObjectOver S_base l) (hX : IsTotallyFinite X) :
    (eulerData Λ kind).eval (X.scale V) (hX.scale V) =
      RelRES.ofAbsolute Λ (absoluteEulerS kind (ordinaryClass V)) * (eulerData Λ kind).eval X hX := by
  apply (eulerData Λ kind).eq_of_germs
  intro r
  change RelRES.germ r _ = RelRES.germ r _
  have hg {n : ℕ} (Z : LabelledRVObject Λ.toGammaGroundDefSet n) (hZ : IsTotallyFinite Z) :
      RelRES.germ r ((eulerData Λ kind).eval Z hZ) =
        Theta r (absoluteEulerAtRow r kind (ordinaryClass (row r Z))) :=
    (eulerData Λ kind).germ_eval hZ r
  rw [map_mul, hg, hg, ← Theta_ofAbsolute, absoluteEuler_extension, row_class_scale, map_mul, map_mul]

private def ofAbsoluteLoc (Λ : ResidueLabels e) :
    RESAffineLocalization.Target S_base →+* RelRES.Localized Λ :=
  IsLocalization.Away.lift (RESAffineLocalization.dimensionFreeAffine S_base)
    (g := (algebraMap (RelRES Λ) (RelRES.Localized Λ)).comp (RelRES.ofAbsolute Λ))
    (IsLocalization.Away.algebraMap_isUnit (RelRES.affine Λ))

private theorem map_geometricDegreeValue {R S : Type*} [CommRing R] [CommRing S]
    {L : R} {L' : S} (f : Localization.Away L →+* Localization.Away L') (g : R →+* S)
    (hL : g L = L') (hf : ∀ x, f (algebraMap R _ x) = algebraMap S _ (g x))
    (x : R) (k : ℕ) :
    f (geometricDegreeValue L x k) = geometricDegreeValue L' (g x) k := by
  unfold geometricDegreeValue
  apply (IsLocalization.eq_mk'_iff_mul_eq).2
  have hden : f (algebraMap R (Localization.Away L) (L ^ k)) =
      algebraMap S (Localization.Away L') (L' ^ k) := by
    rw [hf, map_pow, hL]
  change _ * algebraMap S (Localization.Away L') (L' ^ k) = _
  rw [← hden, ← map_mul]
  exact (congrArg f (IsLocalization.mk'_spec (Localization.Away L) x _)).trans (hf _)

private theorem geometricDegreeValue_mul {R : Type*} [CommRing R]
    (L x y : R) (m n : ℕ) :
    geometricDegreeValue L (x * y) (m + n) =
      geometricDegreeValue L x m * geometricDegreeValue L y n := by
  unfold geometricDegreeValue
  rw [← IsLocalization.mk'_mul]
  congr 1
  exact Subtype.ext (pow_add _ _ _)

/-- The geometric germ is the spread of the normalized absolute geometric evaluation of the row. -/
theorem localizedGerm_evalG (hX : IsTotallyFinite X) (r : Λ) :
    RelRES.localizedGerm r (evalG X hX) =
      ThetaLoc r (absoluteGeometricAtRow r (ordinaryClass (row r X))) := by
  simp only [absoluteGeometricAtRow, nativeGroundGeometricRetraction_class]
  rw [evalG, map_geometricDegreeValue (RelRES.localizedGerm r) (RelRES.germ r) rfl (by
    intro y
    simp [RelRES.localizedGerm, IsLocalization.Away.map])]
  rw [map_geometricDegreeValue (ThetaLoc r) (Theta r) (Theta_affine r) (ThetaLoc_algebraMap r)]
  exact congrArg (fun y => geometricDegreeValue (RelRES.germ r (RelRES.affine Λ)) y k)
    ((eulerData Λ .geometric).germ_eval hX r)

/-- The bounded scalar action is the absolute bounded evaluation viewed in the relative ring. -/
def absoluteBounded (Λ : ResidueLabels e) : KRVStar S_base →+* RelRES Λ :=
  (RelRES.ofAbsolute Λ).comp (evalBounded.comp (toModP S_base))

/-- The geometric scalar action is the absolute geometric evaluation viewed in the relative localization. -/
def absoluteGeometric (Λ : ResidueLabels e) : KRVStar S_base →+* RelRES.Localized Λ :=
  (ofAbsoluteLoc Λ).comp (evalGeometric.comp (toModP S_base))

private theorem absoluteBounded_class (V : RVObjectOver S_base l) :
    absoluteBounded Λ (ordinaryClass V) = RelRES.ofAbsolute Λ (absoluteEulerS .bounded (ordinaryClass V)) := by
  simp only [absoluteBounded, absoluteEulerS, absoluteEuler]
  change RelRES.ofAbsolute Λ (evalBounded (RVOrdinaryPNormalization.quotient S_base
    (Section3RVChartRingMaps.ordinary ambient.hc S_base (ordinaryClass V)))) = _
  rw [Section3RVChartRingMaps.ordinary_class, nativeGroundRVEvaluation_class]
  rfl

private theorem absoluteGeometric_class (V : RVObjectOver S_base l) :
    absoluteGeometric Λ (ordinaryClass V) =
      geometricDegreeValue (RelRES.affine Λ)
        (RelRES.ofAbsolute Λ (absoluteEulerS .geometric (ordinaryClass V))) l := by
  change ofAbsoluteLoc Λ (nativeGroundGeometricRetraction (hc := ambient.hc) ambient.G.model00
    GammaQE.gamma_piecewise_rational_affine ambient.G.uncountable.le ambient.G.saturated
    small_S.1 small_S.2 ambient.G.nontrivial_definable_gamma (ordinaryClass V)) = _
  rw [nativeGroundGeometricRetraction_class]
  apply map_geometricDegreeValue (ofAbsoluteLoc Λ) (RelRES.ofAbsolute Λ) rfl
  intro x
  exact IsLocalization.Away.lift_eq (RESAffineLocalization.dimensionFreeAffine S_base) _ x

/-- Bounded evaluation carries external products to the absolute scalar action. -/
theorem evalB_scale (V : RVObjectOver S_base l) (hX : IsTotallyFinite X) :
    evalB (X.scale V) (hX.scale V) = absoluteBounded Λ (rvClass V) * evalB X hX := by
  change (eulerData Λ .bounded).eval (X.scale V) (hX.scale V) =
    absoluteBounded Λ (ordinaryClass V) * (eulerData Λ .bounded).eval X hX
  rw [evalEuler_scale, absoluteBounded_class]

/-- Geometric evaluation carries external products to the absolute scalar action. -/
theorem evalG_scale (V : RVObjectOver S_base l) (hX : IsTotallyFinite X) :
    evalG (X.scale V) (hX.scale V) = absoluteGeometric Λ (rvClass V) * evalG X hX := by
  change geometricDegreeValue (RelRES.affine Λ)
    ((eulerData Λ .geometric).eval (X.scale V) (hX.scale V)) (l + k) =
    absoluteGeometric Λ (ordinaryClass V) *
      geometricDegreeValue (RelRES.affine Λ) ((eulerData Λ .geometric).eval X hX) k
  rw [evalEuler_scale, absoluteGeometric_class, geometricDegreeValue_mul]

/-- The bounded scalar action vanishes on the special relation. -/
theorem absoluteBounded_sigma (Λ : ResidueLabels e) : absoluteBounded Λ sigma = 0 := by
  change RelRES.ofAbsolute Λ (evalBounded (nativeRVChartNormalized ambient.hc S_base sigma)) = 0
  rw [sigma_bounded, map_zero]

/-- The geometric scalar action vanishes on the special relation. -/
theorem absoluteGeometric_sigma (Λ : ResidueLabels e) : absoluteGeometric Λ sigma = 0 := by
  change ofAbsoluteLoc Λ (evalGeometric (nativeRVChartNormalized ambient.hc S_base sigma)) = 0
  rw [sigma_geometric, map_zero]

/-- Every scalar multiple of the special relation acts by zero on bounded values. -/
theorem evalB_sigma_mul (x : KRVStar S_base) (z : RelRES Λ) :
    absoluteBounded Λ (sigma * x) * z = 0 := by
  rw [map_mul, absoluteBounded_sigma, zero_mul, zero_mul]

/-- Every scalar multiple of the special relation acts by zero on geometric values. -/
theorem evalG_sigma_mul (x : KRVStar S_base) (z : RelRES.Localized Λ) :
    absoluteGeometric Λ (sigma * x) * z = 0 := by
  rw [map_mul, absoluteGeometric_sigma, zero_mul, zero_mul]

end MotivicDuality.Section2.Labelled
