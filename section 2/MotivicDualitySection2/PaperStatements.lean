import MotivicDualitySection2.AffineBundles
import MotivicDualitySection2.BoundedContraction
import MotivicDualitySection2.LabelledIndependence
import MotivicDualitySection2.BaseWeighted
import MotivicDualitySection2.BaseCut
import MotivicDualitySection2.SmoothTubeGlobal
import MotivicDualitySection2.SmoothTubeResidue
import MotivicDualitySection2.NearbyTube
import MotivicDualitySection2.NearbyTubeIndependence
import MotivicDualitySection2.LabelledLatticeDecomposition
import MotivicDualitySection2.NearbyArcsIndependence
import MotivicDualitySection2.NearbyTruncClass
import MotivicDualitySection2.NearbyJetTrace
import MotivicDualitySection2.NearbyComparison

/-!
# Paper statements for Section 2 (integration and residue-field coefficients)

The statements of Section 2 of *Motivic duality and punctured neighborhoods*, in the numbering of the paper, under the
paper's names, proved from the modules of `MotivicDualitySection2`.

## Recorded by reference

* **Opening: the relative groups.** `Rel`, `K0`, `K0.cls`, `RS`, `K0.push`, `K0.restrict`, `K0.pullback`, `K0.extProd`,
  `K0.restrictTo`, `PiecewiseMorphism.push` (`RelativeClasses`, `Localized`, `Pullback`, `ExternalProducts`,
  `ConstructibleBases`). The affine-bundle relation for every equivariant affine bundle with affine-linear action:
  `opening_affine_bundle`.
* **§2.1–§2.2, (2.1)–(2.8).** `Background`: `eq_2_1` (in its corrected form, with coefficient translations: the literal form is
  not injective), `eq_2_3`, `eq_2_4`, `eq_2_5`, `eq_2_6`, `eq_2_7`, `eq_2_8_volume`, `chi_b`, `chi_g`, `vol_b`, `vol_g`.
* **Theorem 2.2, the objects.** VF objects labelled by a base variety `S` through a residue chart: `SVF`, `KVF`, `ResidueChart`,
  `exists_residueChart` (`BaseClasses`, `ResidueCharts`); the operations `KVF.relabel`, `KVF.relabelPiecewise`,
  `KVF.restrictLabel`, `KVF.prod`, `KVF.smul`; the evaluations `volB`, `volG` (`BaseVolumes`) and a general evaluation `volW`
  with coefficients in a free `Rloc`-algebra (`BaseWeighted`).
* **Lemma 2.4, the objects.** `TubePresentation`, `smoothTubeClass` (`SmoothTubeGlobal`).
* **Proposition 2.3, the tube.** `nearbyZero`, `nearbyTube` (`NearbyTube`).
* **(2.11), the arcs.** `𝒳_n(f)` is defined through a presentation of `X` by invariant affine charts with closed embeddings and
  centres (`TubePresentation` with zero weights) and a polynomial representative of `f` on each chart, as the reduced closed
  subvariety of coefficient tuples of `n`-jets with `f(φ) = t^n mod t^(n+1)`, `n ≥ 1`, with the centre map to `S` and the
  reparametrization action of `μ_n`; the independence of the presentation and of the representatives is part of the statement
  (`NearbyArcs`: `arcObject`, `arcCentre`, `arcClass`, `zetaCoeff`, `HasLimitM`, `psi`; the statement `Prop23FirstFormula`).

## Proved in a corrected or weaker form

* **(2.1)**: the literal map from the bare tensor product is not injective; `eq_2_1` is the presentation with the
  coefficient translations added (the kernel `eq_2_1_kernel`).
* **(2.16)**: false before evaluation for nontrivial actions (the sign action on `ℙ¹`). Proved for trivial action as
  `eq_2_16`; the evaluated (2.17) holds for every good action (`lemma_2_4_b`, `lemma_2_4_g`), through the fractional balls
  `{v > b_i / N}`, which have the evaluations of `𝔪`.
* **Theorem 2.2, the integral**: constructed into the coarser group in which the structural map is finite-to-one on each
  label fibre, modulo `P - 1` (`Labelled.integral`, `theorem_2_2_integral_eq`), not into the paper's quotient where it is
  finite-to-one on the whole object. All the evaluations of the paper are constructed from it.
* **Theorem 2.2, the clause on every evaluation that respects the relations**: proved for the evaluations given by a weight
  on value-group sets with values in a free `Rloc`-algebra, with the image `u` of the degree-one point invertible (`volW`,
  `theorem_2_2_bounded_w`); this covers the three evaluations of the paper (`u = 1`, `𝕃⁻¹`, `a`). Without the invertibility of
  `u` it is open, not known to be false.

## Open

* **Theorem 2.2, the paper's literal target.**
* **Theorem 2.2, composition of the label before evaluation**: the theorem says that all its maps, the integral included,
  commute with composing the label with a map of bases. In the coarser group this is not available, since relabelling along a
  map with infinite fibres is not defined there. It is proved after evaluation (`eq_2_9`, `eq_2_9_piecewise` and their `g` and
  `volW` forms) and, before evaluation, for cuts and products (`theorem_2_2_cut`, `theorem_2_2_integral_product`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open private smoothTubeGlobal_stratum_degree from MotivicDualitySection2.SmoothTubeGlobal

/-- The inclusions of the pieces of a residue chart are immersions. -/
local instance paperStatementsPieceImmersion {B : Object} (c : ResidueChart B) (j : c.pres.index) :
    IsImmersion (c.pres.inclusion j).hom :=
  c.pres.immersion j

/-- Opening of Section 2: `[E → S] = 𝕃^r [Y → S]` for every equivariant affine bundle `E → Y` of rank `r` with affine-linear
action. -/
alias opening_affine_bundle := K0.cls_affineBundle

/-- Proposition 2.1: the bounded contraction keeps the retained RV coordinates and has degree `n`. -/
alias prop_2_1 := proposition_2_1_paper

/-- Theorem 2.2 (into the coarser group): every totally finite labelled presentation computes the integral. -/
alias theorem_2_2_integral_eq := Labelled.integral_eq

/-- Theorem 2.2 (into the coarser group): the integral is invariant under labelled VF isomorphisms. -/
alias theorem_2_2_integral_iso := Labelled.integral_iso

/-- Theorem 2.2 (into the coarser group): the integral is additive. -/
alias theorem_2_2_integral_scissors := Labelled.integral_scissors

/-- Theorem 2.2 before evaluation: the integral of an object of VF dimension at most `n` lies in the `n`-th step of the filtration by
degree. -/
alias theorem_2_2_filtration := Labelled.integral_mem_filtration

/-- Theorem 2.2 before evaluation: a presentation that carries the label is kept in its degree (the integral of the lift of a
totally finite labelled RV object of degree `k` is its class in degree `k`). -/
alias theorem_2_2_integral_liftObject := Labelled.integral_liftObject

/-- Theorem 2.2 before evaluation: the integral is compatible with external products of labelled objects. -/
alias theorem_2_2_integral_product := Labelled.integral_product

/-- Theorem 2.2 before evaluation: restricting the label to a definable subset cuts the integral. -/
alias theorem_2_2_cut := Labelled.integral_cutObject

/-- Theorem 2.2 before evaluation: absolute VF classes act through (2.3). -/
alias theorem_2_2_integral_scale := Labelled.integral_scale

/-- (2.9) for the bounded evaluation: composing the label with a morphism of bases pushes the volume forward. -/
alias eq_2_9 := volB_relabel

/-- (2.9) for the geometric evaluation. -/
alias eq_2_9_g := volG_relabel

/-- (2.9) for a definable (piecewise) map of bases. -/
alias eq_2_9_piecewise := volB_relabelPiecewise

/-- (2.9) for a definable map of bases, geometric evaluation. -/
alias eq_2_9_piecewise_g := volG_relabelPiecewise

/-- (2.10) for the bounded evaluation: restricting the label to an immersed subvariety restricts the volume. -/
alias eq_2_10 := volB_restrictLabel

/-- (2.10) for the geometric evaluation. -/
alias eq_2_10_g := volG_restrictLabel

/-- (2.10) for any constructible subset `C` of the base: cutting the label by `C` restricts the bounded volume to `C`. -/
alias eq_2_10_constructible := volB_cutLabel

/-- (2.10) for any constructible subset, geometric evaluation. -/
alias eq_2_10_constructible_g := volG_cutLabel

/-- (2.10) for any constructible subset, general evaluation. -/
alias eq_2_10_constructible_w := volW_cutLabel

/-- Theorem 2.2: the bounded evaluation is compatible with external products. -/
alias theorem_2_2_prod := volB_prod

/-- Theorem 2.2: the geometric evaluation is compatible with external products. -/
alias theorem_2_2_prod_g := volG_prod

/-- Theorem 2.2: absolute classes act through the absolute bounded volume. -/
alias theorem_2_2_smul := volB_smul

/-- Theorem 2.2: absolute classes act through the absolute geometric volume. -/
alias theorem_2_2_smul_g := volG_smul

/-- Theorem 2.2 over a point: the absolute bounded volume. -/
alias theorem_2_2_point := volB_point

/-- Theorem 2.2 over a point: the absolute geometric volume. -/
alias theorem_2_2_point_g := volG_point

/-- Theorem 2.2, the bounded form: on classes bounded of degree `n`, `Vol_g = 𝕃^{-n} Vol_b`. -/
alias theorem_2_2_bounded := volG_of_boundedOfDegree

/-- Theorem 2.2 for a general evaluation: on classes bounded of degree `n`, `Vol_w = u^n Vol_b`. -/
alias theorem_2_2_bounded_w := volW_of_boundedOfDegree

/-- Lemma 2.4, (2.17) for the bounded evaluation: the smooth tube of `Y → B` has volume `[Y → B]`, for every good action. -/
alias lemma_2_4_b := lemma_2_4_volB

/-- Lemma 2.4, (2.17) for the geometric evaluation: the smooth tube of `Y → B` has volume `𝕃^{-n} [Y → B]`. -/
alias lemma_2_4_g := lemma_2_4_volG

/-- Lemma 2.4: the smooth tube is bounded of degree `n`. -/
alias lemma_2_4_bounded := smoothTubeClass_bounded

/-- (2.16) for trivial action, with label: the integral of the tube times `𝔪^(r-n)` (here `r - n` open unit balls) on the piece `j`
of the chart is the class of a labelled RV object `X` of degree `r` that is `[Y]_r` over the piece: its points are the residue
points of `Y` over the piece (`encode` is a bijection), the label of the point of `u` is the label of `p(u)`, its structural map
is the padding by degree-one points followed by the nonvanishing projected leading terms, and it realizes to `[Y → B]`. -/
theorem eq_2_16 {Y B : Object} (P : TubePresentation Y) (p : Morphism Y B) (c : ResidueChart B)
    (hB : TrivialAction B) (j : c.pres.index) {n r : ℕ} [SmoothOfRelativeDimension n Y.toC] (hr : n ≤ r)
    (hzero : ∀ α i, P.b α i = 0) :
    ∃ (X : Labelled.LabelledRVObject (c.labels j).toGammaGroundDefSet r) (hX : Labelled.IsTotallyFinite X)
      (encode : SmoothTubeResiduePoints (n := n) P p c j → X.domain),
      Function.Bijective encode ∧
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
      (KLabelledVF.lift Labelled.integral (fun g => Labelled.integral_iso g) Labelled.integral_scissors
          (Labelled.integral_empty _))
        (KVF.smul c (Labelled.vfClass (smoothTubeUnitBalls (r - n))) (smoothTubeClass P p c hB) j) =
          Labelled.labelledClass X ∧
      Labelled.RelRES.realize (c.labels j) (Labelled.evalB X hX) =
        K0.push (c.emb j) (K0.restrict (c.pres.inclusion j) (K0.cls ⟨Y, p⟩)) := by
  refine ⟨smoothTubeResidueObjectOfDegree P p c hB j hr,
    smoothTubeResidueObjectOfDegree_finite P p c hB j hr,
    smoothTubeResiduePoint P p c hB j hr hzero,
    smoothTubeResiduePoint_bijective P p c hB j hr hzero,
    fun u x hp he => smoothTubeResidueObjectOfDegree_label_apply P p c hB j hr hzero u x hp he,
    fun u x hp he => smoothTubeResidueObjectOfDegree_p_apply P p c hB j hr hzero u x hp he,
    lemma_2_4_labelled_integral P p c hB j hr hzero,
    smoothTubeResidueObjectOfDegree_realize_evalB P p c hB j hr hzero⟩

/-- Proposition 2.3: `Vol_{b,S}(A_f)` does not depend on the adapted coordinates and chart. -/
alias prop_2_3_volB_indep := nearbyTube_volB_indep

/-- Proposition 2.3, the rationality step ("with the graph of the label retained"): a doubly bounded, totally finite labelled RV
object with its label as tail coordinates has a finite labelled lattice decomposition, keeping the label, the form-one weight and
the original valuations as definable functions of the free value-group coordinates. -/
alias prop_2_3_lattice_decomposition := exists_labelledLatticeDecomposition

/-- (2.11): the class `[𝒳_n(f) → S]` does not depend on the presentation of `X` nor on the polynomial representatives of `f`. -/
alias eq_2_11_arcClass_independent := arcClass_independent

/-- (2.13): increasing the cutoff of a truncation adds free affine coordinates and keeps the label, so the normalized relative
truncation class is independent of the cutoff. -/
alias eq_2_13 := fullClassOver_cutoff

/-- (2.14), with `form_one_coeff_over`: at the initial cutoff through order `m`, the relative truncation classes of the strata of
`A_f`, transported from the label spaces of the chart to `S`, add up to `𝕃^{-md} [𝒳_m(f) → S]`. -/
alias eq_2_14 := nearbyTube_jetTrace

/-- (2.14), the coefficient side: the transported truncation class of a stratum is the relative `H_m` of a form-one measured lift. -/
alias eq_2_14_lift := nearbyJetTraceStratumClass_measuredLift

/-- Proposition 2.3, the first formula of (2.12): the zeta series `Z_f(T) = Σ_{n ≥ 1} [𝒳_n(f) → S] 𝕃^{-nd} T^n` has a limit at infinity
on the rational-series module, and the limit is `− Vol_{b,S}(A_f)`, for every presentation of `X` and every adapted chart. -/
alias prop_2_3_b := prop23FirstFormula

/-- Proposition 2.3, the first formula of (2.12): `ψ_f = − lim_{T → ∞} Z_f(T) = Vol_{b,S}(A_f)`. -/
alias prop_2_3_psi := prop23_psi

/-- Proposition 2.3: the tube `A_f` is bounded of degree `d` (its bounded RV contraction has degree `d`). -/
alias prop_2_3_bounded := nearbyTube_bounded

/-- Proposition 2.3, the second formula of (2.12): `Vol_{g,S}(A_f) = 𝕃^{-d} Vol_{b,S}(A_f)`. -/
alias prop_2_3_g := nearbyTube_volG

end MotivicDuality.Section2
