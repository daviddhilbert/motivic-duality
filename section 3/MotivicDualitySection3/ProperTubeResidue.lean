import MotivicDualitySection3.ProperTube
import MotivicDualitySection3.TubeLift

/-!
# The residue-field representative of the tube of a proper map (Lemma 3.2, before evaluation)

For a variety with trivial action, smooth of pure dimension `n` and proper over the base, `T_S(Y)` with its labels is, before evaluation,
the lift of the object of residue points of `Y` placed in degree `n`, or in a larger degree after multiplication by open unit balls. For
a general good action a coordinate with a nontrivial character and residue zero lifts to an open ball of fractional radius, which has the
evaluations of the maximal ideal but need not have its class. The class of `T_S(Y)` is then given by (2.16′); see `lemma_3_2_strata` in
`PaperStatements`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2
open AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open private smoothTubeGlobal_stratum_degree from MotivicDualitySection2.SmoothTubeGlobal
open private openBallProduct_class_zero from MotivicDualitySection2.SmoothTubeEvaluation

local instance properTubeResiduePieceImmersion {S : Object} (c : ResidueChart S) (j : c.pres.index) :
    IsImmersion (c.pres.inclusion j).hom :=
  c.pres.immersion j

variable {S Y : Object} (P : TubePresentation Y) (p : Morphism Y S) [IsProper p.hom] (c : ResidueChart S) (hS : TrivialAction S)
  (j : c.pres.index) {n r : ℕ} [SmoothOfRelativeDimension n Y.toC] (hr : n ≤ r)

/-- Lemma 3.2 before evaluation, for trivial action: on the piece `j` of the residue chart, `T_S(Y)` times `r - n` open unit balls is
the class, with labels, of the lift of the residue object of `Y` in degree `r`. This is an equality of labelled VF classes. For a
trivial action a presentation with zero weights exists (`exists_tubePresentation_zero_weights`). -/
theorem relTwist_eq_lift (hzero : ∀ α i, P.b α i = 0) :
    KVF.smul c (Labelled.vfClass (smoothTubeUnitBalls (r - n))) (relTwist hS c (K0.cls ⟨Y, p⟩)) j =
      KLabelledVF.cls ((smoothTubeResidueObjectOfDegree P p c hS j hr).liftObject
        (smoothTubeResidueObjectOfDegree_finite P p c hS j hr)) := by
  rw [relTwist_eq_smoothTubeClass P p c hS]
  exact smoothTubeClass_eq_lift P p c hS j hr hzero

/-- Lemma 3.2 before evaluation, for trivial action, in the degree of the dimension: `T_S(Y)` is the lift of the residue object of `Y`
in degree `n`. -/
theorem relTwist_eq_lift_dimension (hzero : ∀ α i, P.b α i = 0) :
    relTwist hS c (K0.cls ⟨Y, p⟩) j =
      KLabelledVF.cls ((smoothTubeResidueObjectOfDegree P p c hS j (le_refl n)).liftObject
        (smoothTubeResidueObjectOfDegree_finite P p c hS j (le_refl n))) := by
  have h := relTwist_eq_lift (n := n) P p c hS j (le_refl n) hzero
  have h1 : Labelled.vfClass (smoothTubeUnitBalls (n - n)) = 1 := by
    rw [Nat.sub_self, smoothTubeUnitBalls, openBallProduct_class_zero]
  rwa [h1, KVF.smul_apply, one_smul_KLabelledVF] at h

/-- On the piece `j` of the residue chart, the integral of `T_S(Y)` times `r - n` open unit balls is the class of the residue object of `Y`
in degree `r`. -/
theorem relTwist_integral (hzero : ∀ α i, P.b α i = 0) :
    (KLabelledVF.lift Labelled.integral (fun g => Labelled.integral_iso g) Labelled.integral_scissors (Labelled.integral_empty _))
      (KVF.smul c (Labelled.vfClass (smoothTubeUnitBalls (r - n))) (relTwist hS c (K0.cls ⟨Y, p⟩)) j) =
        Labelled.labelledClass (smoothTubeResidueObjectOfDegree P p c hS j hr) := by
  rw [relTwist_eq_smoothTubeClass P p c hS]
  exact lemma_2_4_labelled_integral P p c hS j hr hzero

omit [IsProper p.hom] in
/-- The residue object represents `[Y → S]` in degree `r`: its structural map is finite-to-one and its coordinates have finitely many
valuations; `encode` is a bijection from the residue points of `Y` over the piece; the label of a point is the label of its image in
`S`; the structural map consists of points of degree one and leading terms of nonvanishing étale coordinates; and the value of the
object, as a relative variety, is the class of `Y` over the piece. -/
theorem residueObject_represents (hzero : ∀ α i, P.b α i = 0) :
    let X := smoothTubeResidueObjectOfDegree P p c hS j hr
    let encode := smoothTubeResiduePoint P p c hS j hr hzero
    Labelled.IsTotallyFinite X ∧ HasFiniteValues X ∧ Function.Bijective encode ∧
      (∀ (u : SmoothTubeResiduePoints (n := n) P p c j) (x : (P.U u.1).Points 𝒪U)
        (hp : (x.map (p.comp (P.incl u.1))).closedImage ∈ Set.range (c.pres.inclusion j).hom)
        (_he : reduceLocalPoint x = u.2.2.val),
        X.label (encode u) = c.labelOf j (smoothTubeImageTuple (p.comp (P.incl u.1)) c j x hp)) ∧
      (∀ (u : SmoothTubeResiduePoints (n := n) P p c j) (x : (P.U u.1).Points 𝒪U)
        (_hp : (x.map (p.comp (P.incl u.1))).closedImage ∈ Set.range (c.pres.inclusion j).hom)
        (_he : reduceLocalPoint x = u.2.2.val),
        let β := u.2.1.1
        let Z := u.2.1.2
        let d := (r - n) + Fintype.card {i : Fin n // β i ∈ Z}
        let projected := Fintype.equivFin {i : Fin n // β i ∉ Z}
        (fun k => ((X.p (encode u)).val k).val) =
          Fin.append (fun _ : Fin d => (iRVOne : Labelled.𝕌))
            (fun k => (DiamondIntegral.Section2.rv Labelled.𝕌 (affinePointsEquiv (P.q u.1) Labelled.VFU
              ((x.baseChange ambientIntegralInclusion).map (P.emb u.1)) (β (projected.symm k).val))).val) ∘
            Fin.cast (smoothTubeGlobal_stratum_degree β Z hr).symm) ∧
      Labelled.RelRES.realize (c.labels j) (Labelled.evalB X (smoothTubeResidueObjectOfDegree_finite P p c hS j hr)) =
        K0.push (c.emb j) (K0.restrict (c.pres.inclusion j) (K0.cls ⟨Y, p⟩)) :=
  ⟨smoothTubeResidueObjectOfDegree_finite P p c hS j hr, smoothTubeResidueObjectOfDegree_finiteValues P p c hS j hr,
    smoothTubeResiduePoint_bijective P p c hS j hr hzero,
    fun u x hp he => smoothTubeResidueObjectOfDegree_label_apply P p c hS j hr hzero u x hp he,
    fun u x hp he => smoothTubeResidueObjectOfDegree_p_apply P p c hS j hr hzero u x hp he,
    smoothTubeResidueObjectOfDegree_realize_evalB P p c hS j hr hzero⟩

/-- Lemma 3.2 before evaluation, for trivial action: on each piece of the residue chart, `T_S(Y)` with its labels is the lift of a
labelled object `X` over the residue field, in degree `n`, which represents `[Y → S]`: the value of `X` as a relative variety is the class
of `Y` over the piece. For the points, labels and structural map of `X` see `residueObject_represents`. -/
theorem relTwist_residue_representative (hY : TrivialAction Y) :
    ∃ (X : Labelled.LabelledRVObject (c.labels j).toGammaGroundDefSet n) (hX : Labelled.IsTotallyFinite X),
      HasFiniteValues X ∧ relTwist hS c (K0.cls ⟨Y, p⟩) j = KLabelledVF.cls (X.liftObject hX) ∧
      Labelled.RelRES.realize (c.labels j) (Labelled.evalB X hX) =
        K0.push (c.emb j) (K0.restrict (c.pres.inclusion j) (K0.cls ⟨Y, p⟩)) := by
  obtain ⟨P, hzero⟩ := exists_tubePresentation_zero_weights Y hY
  exact ⟨smoothTubeResidueObjectOfDegree P p c hS j (le_refl n), smoothTubeResidueObjectOfDegree_finite P p c hS j (le_refl n),
    smoothTubeResidueObjectOfDegree_finiteValues P p c hS j (le_refl n), relTwist_eq_lift_dimension P p c hS j hzero,
    smoothTubeResidueObjectOfDegree_realize_evalB P p c hS j (le_refl n) hzero⟩

end MotivicDuality.Section3
