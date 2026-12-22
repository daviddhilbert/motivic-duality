import MotivicDualitySection2.NearbyLimit

/-!
# The coefficient formula for the relative zeta series of a form-one object

For a doubly bounded measured RV object `U` with form one and residue labels in its last coordinates, and
any labelled lattice decomposition `D` of its labelled object, the relative `η h_m` of the chart of `U` is
the sum over the pieces of `D` of the coefficients of their graph series times their realized residue
factors (`relZetaGraphFormula_of_formOne`). Hence the relative zeta series has a limit at infinity, equal
to `-Vol_b` (`relZeta_hasLimitM_labelledVolB`, `relZeta_hasLimitM_labelledVolB_of_integral`,
`relZeta_hasLimitM_evalB`).

* `hmOverTerm_eq_zero_of_not_inLattice`: with form one, a weight outside the lattice contributes nothing.
* `graphFormula_of_partition`: the algebraic assembly of the formula from a partition of the lattice
  fibres.
* `LabelledLatticePiece.freeVal`, `fibreAt`, `fibreFamily`: the free values of a point of a piece, the
  points of a piece with prescribed free values, and their labelled family.
* `forwardLabelValue_fibreAt`: the concrete realization of such a fibre is the realization of its family.
* `LabelledLatticePiece.classOf_fibreFamily`, `classOf_scale_valueTupleSet`, `torusClassFormula`: the
  class of the fibre at `δ` is the `ℓ`-th power of the relative torus class times the residue class.
* `LabelledLatticePiece.freeVal_inLattice`: the free values of a concrete lattice point are lattice
  points (the action of the roots of unity of level `m`).
* `forwardLabelValue_latticeFibre`: the concrete trace of a lattice fibre is partitioned by the fibres of
  the pieces at their lattice points.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4 RVMeasuredCharts
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Hm DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section6 (rvTailIndex)
open DiamondIntegral.Section8 (InLattice ratValue)
open DiamondIntegral.Section8.GammaCells (qpow eq_qpow_of_inLattice inLattice_qpow)
open DiamondIntegral.Section7.ChartOfMeasured (chartOf chartOf_bounded)
open Labelled

open private puiseuxTrace mem_puiseuxTrace puiseuxTrace_finite puiseuxTraceBijection
  puiseuxTraceBijection_commutes puiseuxTracePoint labelGraph labelGraphBijection labelGraphBijection_apply
  labelIndex labelGraph_finite puiseuxTrace_label_value dropGamma dropGammaMap restrictRV restrictRV_commutes
  from MotivicDualitySection2.RelativeRealization
open private packedFst packedSnd packedPair packedFst_pair packedSnd_pair packed_ext
  from MotivicDualitySection2.RelativeRES
open private nativeObject nativeObject_domain nativeObject_volume from MotivicDualitySection2.LabelledBounded
open private nearbyLift_forwardLabelValue_partition from MotivicDualitySection2.NearbyLiftTrunc

local instance nearbyLimitFormulaStructure : LRV.Structure Carrier := canonicalInterpret
local instance nearbyLimitFormulaModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

/-! ### The terms of weight outside the lattice -/

section Assembly

variable {e n : ℕ} {Λ : ResidueLabels e}
  (U : DiamondIntegral.Section6.MeasuredRVObject (M := 𝕌) (ambient.G.real : Set 𝕌) n)

/-- For an object with form one, the term of a weight outside the lattice at level `m` vanishes: the
weights of the concrete points are rational powers of the uniformizer value. -/
theorem hmOverTerm_eq_zero_of_not_inLattice (hU : U.doublyBounded)
    (hform : ∀ u, DiamondIntegral.Section6.gammaMapValue U.form u = 1) (m : ℕ+)
    (label : Fin e → Fin U.object.arity) (w : GammaU)
    (hw : ¬ InLattice (uniformizerValue ambient) m w) :
    hmOverTerm ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU) m label w = 0 := by
  by_cases hT : (resChartTrace ambient (fibreChart ambient (chartOf ambient.hc U)
      (chartOf_bounded ambient.hc U hU) m w)).carrier = ∅
  · rw [hmOverTerm, forwardLabelValue_empty _ _ _ hT, map_zero, smul_zero]
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hT
    have hx' : (fun i => ambient.e (x i).val) ∈ latticeFibre ambient (chartOf ambient.hc U) m w := hx
    obtain ⟨ht, hwt, -⟩ := DiamondIntegral.Section8.Truncation.chart_weight ambient U hform hx'.1.1
    have hw' : w = qpow (uniformizerValue ambient)
        (∑ i, DiamondIntegral.Section8.Truncation.rvq
          (DiamondIntegral.Section8.Truncation.fcv ambient U _ ht i)) := hx'.2.symm.trans hwt
    rw [hmOverTerm, DiamondIntegral.Section8.Hm.etaTerm]
    split_ifs with h
    · exfalso
      obtain ⟨z, hz⟩ := h
      apply hw
      rw [hw', DiamondIntegral.Section8.GammaCells.ratValue_qpow (one_lt_uniformizerValue ambient)] at hz
      have hm : ((m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
      have hq : (∑ i, DiamondIntegral.Section8.Truncation.rvq
          (DiamondIntegral.Section8.Truncation.fcv ambient U _ ht i)) = ((-z : ℤ) : ℚ) / (m : ℕ) := by
        rw [eq_div_iff hm]
        push_cast
        rw [hz]
        ring
      rw [hw', hq]
      exact inLattice_qpow _ _ m.ne_zero
    · rw [zero_smul]

/-- The coefficient of positive degree of a graph series is the finite sum over its lattice points. -/
theorem graphSeries_coeff_pnat {ℓ k : ℕ} (I : Set (Fin ℓ → GammaU)) (E : (Fin ℓ → GammaU) → Fin (k + 1) → GammaU)
    (m : ℕ+) (hfin : (latPts ambient m I E).Finite) :
    PowerSeries.coeff (m : ℕ) (graphSeries ambient Lunit I E) =
      ∑ δ ∈ hfin.toFinset, ((Lunit ^ (-latExp ambient m (E δ 0)) : Rlocˣ) : Rloc) := by
  simp only [graphSeries, PowerSeries.coeff_mk, m.ne_zero, ↓reduceIte]
  exact finsum_mem_eq_finite_toFinset_sum _ hfin

variable {he : e ≤ U.object.arity}
  {hTail : ∀ t ∈ U.object.domain.carrier, t ∘ rvTailIndex he ∈ Λ.carrier}

/-- **Assembly of the coefficient formula.** If the lattice points of the pieces are finite, the terms of
weights outside the lattice vanish, and the concrete trace of each lattice fibre of weight `w` has the
class of the sum, over the pieces and their lattice points `δ` with weight `w`, of the realized residue
factors, then the coefficient formula holds at `m`. -/
theorem graphFormula_of_partition (hU : U.doublyBounded)
    (D : LabelledLatticeDecomposition (measuredLabelled U he hTail)) (m : ℕ+)
    (hfin : ∀ ν, (latPts ambient m (D.pieces ν).support (D.pieces ν).graphData).Finite)
    (hoff : ∀ w, ¬ InLattice (uniformizerValue ambient) m w →
      hmOverTerm ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU) m (rvTailIndex he) w = 0)
    (hpart : ∀ w, InLattice (uniformizerValue ambient) m w →
      forwardLabelValue (resChartTrace ambient (fibreChart ambient (chartOf ambient.hc U)
          (chartOf_bounded ambient.hc U hU) m w))
        (resChartTrace_finite ambient _) (rvTailIndex he) =
      ∑ ν : Fin D.size, ∑ _δ ∈ (hfin ν).toFinset.filter (fun δ => (D.pieces ν).graphData δ 0 = w),
        RelRES.realize Λ (relativeTorus Λ ^ (D.pieces ν).freeArity *
          RelRES.classOf (D.pieces ν).residueFamily)) :
    hmOver ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU) m (rvTailIndex he) =
      ∑ ν : Fin D.size, PowerSeries.coeff (m : ℕ)
        (graphSeries ambient Lunit (D.pieces ν).support (D.pieces ν).graphData) •
          (D.pieces ν).realizedFactor := by
  classical
  let L := fun ν => (hfin ν).toFinset
  let g := fun (ν : Fin D.size) (δ : Fin (D.pieces ν).freeArity → GammaU) => (D.pieces ν).graphData δ 0
  let c := fun (ν : Fin D.size) (δ : Fin (D.pieces ν).freeArity → GammaU) =>
    ((Lunit ^ (-latExp ambient m (g ν δ)) : Rlocˣ) : Rloc) • (D.pieces ν).realizedFactor
  let W := weights ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU) m ∪
    Finset.univ.biUnion (fun ν => (L ν).image (g ν))
  have hLat : ∀ ν, ∀ δ ∈ L ν, InLattice (uniformizerValue ambient) m (g ν δ) := by
    intro ν δ hδ
    exact ((hfin ν).mem_toFinset.mp hδ).2.2 0
  have hterm : ∀ w ∈ W, hmOverTerm ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU) m
      (rvTailIndex he) w = ∑ ν : Fin D.size, ∑ δ ∈ (L ν).filter (fun δ => g ν δ = w), c ν δ := by
    intro w _
    by_cases hw : InLattice (uniformizerValue ambient) m w
    · rw [hmOverTerm, etaTerm_one_of_inLattice ambient m hw, hpart w hw, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun δ hδ => ?_
      have hδw : g ν δ = w := (Finset.mem_filter.mp hδ).2
      simp only [c, hδw]
      rfl
    · rw [hoff w hw]
      symm
      refine Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun δ hδ => ?_
      obtain ⟨hδL, hδw⟩ := Finset.mem_filter.mp hδ
      exact absurd (hδw ▸ hLat ν δ hδL) hw
  rw [hmOver_eq_sum_of_superset ambient _ _ m _ W Finset.subset_union_left,
    Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_fiberwise_of_maps_to (g := g ν) (fun δ hδ => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨ν, Finset.mem_univ _, Finset.mem_image_of_mem _ hδ⟩)),
    graphSeries_coeff_pnat _ _ m (hfin ν), Finset.sum_smul]

end Assembly

/-! ### Points of a piece with prescribed free values -/

section PieceFibres

variable {e k : ℕ} {Λ : ResidueLabels e} {X : LabelledRVObject Λ.toGammaGroundDefSet k}

namespace LabelledLatticePiece

/-- The free RV coordinates of a point of a piece. -/
def rhoMap (Q : LabelledLatticePiece X) :
    GammaGroundMap Q.source (gammaGroundGammaRVCodeLift Q.gamma).domain :=
  (GammaGroundMap.prodSnd _ _).comp Q.bij.map

/-- The free coordinates of a point are the second component of its image under the piece bijection. -/
theorem rhoMap_apply (Q : LabelledLatticePiece X) (s : Q.source) :
    (Q.rhoMap s).val = (Q.bij.map s).val.2 := rfl

/-- The values of the free coordinates of a point of a piece. -/
def freeVal (Q : LabelledLatticePiece X) (s : Q.source) : Fin Q.freeArity → GammaU :=
  Classical.choose ((gammaGroundGammaRVCodeLift_mem Q.gamma _).mp (Q.rhoMap s).property)

/-- The free values of a point lie in the support of the piece. -/
theorem freeVal_mem (Q : LabelledLatticePiece X) (s : Q.source) : Q.freeVal s ∈ Q.support :=
  (Classical.choose_spec ((gammaGroundGammaRVCodeLift_mem Q.gamma _).mp (Q.rhoMap s).property)).1

/-- The free values are the values of the free coordinates. -/
theorem freeVal_vrv (Q : LabelledLatticePiece X) (s : Q.source) (i : Fin Q.freeArity) :
    Values.vrv ((Q.bij.map s).val.2 i) = (Q.freeVal s i).val :=
  ((Classical.choose_spec ((gammaGroundGammaRVCodeLift_mem Q.gamma _).mp
    (Q.rhoMap s).property)).2 i).symm

/-- The free values are determined by the values of the free coordinates. -/
theorem freeVal_eq_iff (Q : LabelledLatticePiece X) (s : Q.source) (δ : Fin Q.freeArity → GammaU) :
    Q.freeVal s = δ ↔ ∀ i, Values.vrv ((Q.rhoMap s).val i) = (δ i).val := by
  constructor
  · rintro rfl i
    exact Q.freeVal_vrv s i
  · intro h
    funext i
    exact Subtype.ext ((Q.freeVal_vrv s i).symm.trans (h i))

/-- The graph map at the free values of a point is its form-one weight followed by its domain values. -/
theorem graphData_freeVal (Q : LabelledLatticePiece X) (s : Q.source) :
    Q.graphData (Q.freeVal s) =
      Fin.cons (labelledFormOneData X ⟨s.val, Q.source_subset s.property⟩ 0)
        (fun i => codeValue (s.val i).val) := by
  have hd := Q.map_data s (Q.freeVal s) (Q.freeVal_mem s) (Q.freeVal_vrv s)
  have hv := Q.map_domainValues s (Q.freeVal s) (Q.freeVal_mem s) (Q.freeVal_vrv s)
  rw [graphData, hd, hv]

end LabelledLatticePiece

/-- The RV tuples whose coordinates have prescribed values, definable over the ground. -/
def valueTupleSet {ℓ : ℕ} (δ : Fin ℓ → GammaU) (hδ : ∀ i, GammaDefinableClosureAtBase S_base (δ i)) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) ℓ) :=
  Section3RVCodeBridge.ofRaw _ (gamma_fibre_tuple_definable_base S_base δ hδ)

/-- A tuple lies in the set of prescribed values exactly when its coordinates have these values. -/
theorem mem_valueTupleSet {ℓ : ℕ} (δ : Fin ℓ → GammaU)
    (hδ : ∀ i, GammaDefinableClosureAtBase S_base (δ i)) (ρ : Fin ℓ → RV0U) :
    ρ ∈ (valueTupleSet δ hδ).carrier ↔ ∀ i, Values.vrv (ρ i) = (δ i).val := by
  change (∀ i, rvValues ρ i ∈ Values.gammaPullback {δ i}) ↔ _
  exact forall_congr' fun i => rv_mem_value_fibre_iff (δ i) (ρ i)

namespace LabelledLatticePiece

/-- The points of a piece whose free coordinates have the values `δ`. -/
def fibreAt (Q : LabelledLatticePiece X) (δ : Fin Q.freeArity → GammaU)
    (hδ : ∀ i, GammaDefinableClosureAtBase S_base (δ i)) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity) :=
  Q.rhoMap.preimage (valueTupleSet δ hδ)

/-- The points of the fibre at `δ` are the points of the piece whose free values are `δ`. -/
theorem mem_fibreAt (Q : LabelledLatticePiece X) (δ : Fin Q.freeArity → GammaU)
    (hδ : ∀ i, GammaDefinableClosureAtBase S_base (δ i)) (y : Fin X.arity → RV0U) :
    y ∈ (Q.fibreAt δ hδ).carrier ↔ ∃ s : Q.source, s.val = y ∧ Q.freeVal s = δ := by
  change (∃ s : Q.source, s.val = y ∧ (Q.rhoMap s).val ∈ (valueTupleSet δ hδ).carrier) ↔ _
  exact exists_congr fun s => and_congr_right fun _ =>
    (mem_valueTupleSet δ hδ (Q.rhoMap s).val).trans (Q.freeVal_eq_iff s δ).symm

/-- The fibre of a piece lies in the domain of the object. -/
theorem fibreAt_subset (Q : LabelledLatticePiece X) (δ : Fin Q.freeArity → GammaU)
    (hδ : ∀ i, GammaDefinableClosureAtBase S_base (δ i)) :
    (Q.fibreAt δ hδ).carrier ⊆ X.domain.carrier := fun _ hy =>
  Q.source_subset ((Q.rhoMap.preimage_subset _) hy)

end LabelledLatticePiece

end PieceFibres

/-! ### The realization of a fibre of a piece -/

section PieceFamily

variable {e k : ℕ} {Λ : ResidueLabels e} {X : LabelledRVObject Λ.toGammaGroundDefSet k}

namespace LabelledLatticePiece

/-- The domain values of a point of the fibre of a piece at `δ` are the values `domainValues δ`. -/
theorem fibreAt_codeValue (Q : LabelledLatticePiece X) (δ : Fin Q.freeArity → GammaU)
    (hδ : ∀ i, GammaDefinableClosureAtBase S_base (δ i)) (y : Fin X.arity → RV0U)
    (hy : y ∈ (Q.fibreAt δ hδ).carrier) (i : Fin X.arity) :
    codeValue (y i).val = Q.domainValues δ i := by
  obtain ⟨s, rfl, hs⟩ := (Q.mem_fibreAt δ hδ y).mp hy
  have hv := Q.map_domainValues s (Q.freeVal s) (Q.freeVal_mem s) (Q.freeVal_vrv s)
  rw [hs] at hv
  exact congrFun hv i

/-- The fibre of a piece at `δ`, labelled by the labels of the object. -/
def fibreFamily (Q : LabelledLatticePiece X) (δ : Fin Q.freeArity → GammaU)
    (hδ : ∀ i, GammaDefinableClosureAtBase S_base (δ i)) : LabelledRESSet Λ where
  arity := X.arity
  domain := Q.fibreAt δ hδ
  label := X.label.restrict (Q.fibreAt_subset δ hδ)
  finite_values i := by
    apply (Set.toFinite ({Values.infinity, (Q.domainValues δ i).val} : Set _)).subset
    rintro _ ⟨y, hy, rfl⟩
    by_cases h0 : (y i).val = iRVZero
    · exact Or.inl ((Values.vrv_eq_infinity_iff (y i)).mpr h0)
    · right
      have hne : y i ≠ DiamondIntegral.Section2.rvZero 𝕌 := fun h => h0 (congrArg Subtype.val h)
      show Values.vrv (y i) = (Q.domainValues δ i).val
      rw [← DiamondIntegral.Section2.nonzero_rv_codeValue_val _ hne,
        Q.fibreAt_codeValue δ hδ y hy i]

end LabelledLatticePiece

/-- The concrete label coordinates of a point whose image has labels in the last coordinates have value
zero. -/
theorem puiseuxTrace_tail_value {he : e ≤ X.arity}
    (hTail : ∀ u : X.domain, (X.label u).val = u.val ∘ rvTailIndex he)
    (A : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity))
    (hA : A.carrier ⊆ X.domain.carrier) (x : puiseuxTrace A) (l : Fin e) :
    valuePattern x.val (rvTailIndex he l) = 0 := by
  let u : X.domain := ⟨elementaryRVMap ambient.e ∘ x.val, hA ((mem_puiseuxTrace A _).mp x.property)⟩
  have hv : elementaryRVMap ambient.e (x.val (rvTailIndex he l)) = (X.label u).val l := by
    rw [hTail u]
    rfl
  have hval : Values.vrv (x.val (rvTailIndex he l)) = (1 : Values.Gamma (M := Carrier)).val := by
    apply elementaryGammaTopMap_injective ambient.e
    rw [elementaryGammaTopMap_vrv, elementaryGammaTopMap_one, hv]
    exact Λ.value_one _ (X.label u).property l
  change value (taggedRVEquiv (x.val (rvTailIndex he l))) = 0
  simpa only [gammaRational_one, WithTop.coe_zero] using (gammaRational_vrv_iff 1 _).mp hval

/-- **The realization of a fibre of a piece**: the concrete realization of the fibre at `δ`, with the
labels in the last coordinates, is the realization of its labelled family. -/
theorem forwardLabelValue_fibreAt {he : e ≤ X.arity}
    (hTail : ∀ u : X.domain, (X.label u).val = u.val ∘ rvTailIndex he)
    (Q : LabelledLatticePiece X) (δ : Fin Q.freeArity → GammaU)
    (hδ : ∀ i, GammaDefinableClosureAtBase S_base (δ i))
    (hfin : (Set.range (fun u : puiseuxTrace (Q.fibreAt δ hδ) => fun i => Values.vrv (u.val i))).Finite) :
    forwardLabelValue (puiseuxTrace (Q.fibreAt δ hδ)) hfin (rvTailIndex he) =
      realizeFamily (Q.fibreFamily δ hδ) := by
  let Y := Q.fibreFamily δ hδ
  let f := labelGraphBijection Y
  change _ = forwardLabelValue (puiseuxTrace (labelGraph Y))
    (puiseuxTrace_finite (labelGraph Y) (labelGraph_finite Y)) (labelIndex Y)
  refine forwardLabelValue_bijection _ _ _ _ _ _
    (puiseuxTrace_tail_value hTail _ (Q.fibreAt_subset δ hδ))
    (puiseuxTrace_label_value Y) (puiseuxTraceBijection f) ?_
  intro x l
  apply elementaryRVMap_injective ambient.e
  have hc := congrFun (congrArg Subtype.val (puiseuxTraceBijection_commutes f x)) (labelIndex Y l)
  refine Eq.trans ?_ hc.symm
  change _ = ((labelGraphBijection Y).map (puiseuxTracePoint x)).val (labelIndex Y l)
  rw [labelGraphBijection_apply]
  simp only [labelIndex, Fin.append_right]
  change _ = (X.label ⟨(puiseuxTracePoint x).val, Q.fibreAt_subset δ hδ (puiseuxTracePoint x).property⟩).val l
  rw [hTail]
  rfl

end PieceFamily

/-! ### The class of a fibre of a piece -/

section PieceClass

variable {e k : ℕ} {Λ : ResidueLabels e} {X : LabelledRVObject Λ.toGammaGroundDefSet k}

/-- A tuple of prescribed values has finite value support. -/
theorem valueTupleSet_finite {ℓ : ℕ} (δ : Fin ℓ → GammaU)
    (hδ : ∀ i, GammaDefinableClosureAtBase S_base (δ i)) (i : Fin ℓ) :
    ((fun x : Fin ℓ → RV0U => Values.vrv (x i)) '' (valueTupleSet δ hδ).carrier).Finite := by
  apply (Set.finite_singleton (δ i).val).subset
  rintro _ ⟨x, hx, rfl⟩
  exact (mem_valueTupleSet δ hδ x).mp hx i

namespace LabelledLatticePiece

/-- The fibre of a piece at a point `δ` of its support is the residue family times the tuples of value
`δ`, with the labels of the residue family. -/
def fibreFamilyIso (Q : LabelledLatticePiece X) (δ : Fin Q.freeArity → GammaU)
    (hδ : ∀ i, GammaDefinableClosureAtBase S_base (δ i)) (hδI : δ ∈ Q.support) :
    LabelledRESIso (Q.fibreFamily δ hδ)
      (Q.residueFamily.scale (valueTupleSet δ hδ) (valueTupleSet_finite δ hδ)) := by
  let C := Q.fibreAt δ hδ
  have hCs : C.carrier ⊆ Q.source.carrier := Q.rhoMap.preimage_subset _
  let b := Q.bij.map.restrict hCs
  let v : GammaGroundMap C Q.residue.obj.domain := (GammaGroundMap.prodFst _ _).comp b
  have hr : ∀ a : C, (((GammaGroundMap.prodSnd _ _).comp b) a).val ∈ (valueTupleSet δ hδ).carrier := by
    intro a
    obtain ⟨s, hsa, hs⟩ := (Q.mem_fibreAt δ hδ a.val).mp a.property
    have hsa' : (⟨a.val, hCs a.property⟩ : Q.source) = s := Subtype.ext hsa.symm
    apply (mem_valueTupleSet δ hδ _).mpr
    intro i
    change Values.vrv ((Q.bij.map ⟨a.val, hCs a.property⟩).val.2 i) = (δ i).val
    rw [hsa', ← hs]
    exact Q.freeVal_vrv s i
  let r : GammaGroundMap C (valueTupleSet δ hδ) := ((GammaGroundMap.prodSnd _ _).comp b).corestrict hr
  let F : GammaGroundMap C (gammaGroundRVProductDomain (valueTupleSet δ hδ) Q.residue.obj.domain) :=
    packedPair r v
  refine ⟨⟨F, ?_, ?_⟩, ?_⟩
  · intro a a' h
    have h1 := (packedFst_pair r v a).symm.trans ((congrArg (packedFst _ _) h).trans (packedFst_pair r v a'))
    have h2 := (packedSnd_pair r v a).symm.trans ((congrArg (packedSnd _ _) h).trans (packedSnd_pair r v a'))
    have hb : b a = b a' := Subtype.ext (Prod.ext (congrArg Subtype.val h2) (congrArg Subtype.val h1))
    have hs : (⟨a.val, hCs a.property⟩ : Q.source) = ⟨a'.val, hCs a'.property⟩ :=
      Q.bij.bijective.injective hb
    have hv : a.val = a'.val := congrArg (fun z : Q.source => z.val) hs
    exact Subtype.ext hv
  · intro z
    let p := packedFst _ _ z
    let q := packedSnd _ _ z
    have hp : p.val ∈ (gammaGroundGammaRVCodeLift Q.gamma).domain.carrier :=
      (gammaGroundGammaRVCodeLift_mem Q.gamma p.val).mpr
        ⟨δ, hδI, fun i => ((mem_valueTupleSet δ hδ p.val).mp p.property i).symm⟩
    obtain ⟨s, hs⟩ := Q.bij.bijective.surjective ⟨(q.val, p.val), q.property, hp⟩
    have hsC : s.val ∈ C.carrier := by
      refine (Q.mem_fibreAt δ hδ s.val).mpr ⟨s, rfl, (Q.freeVal_eq_iff s δ).mpr fun i => ?_⟩
      rw [rhoMap_apply, hs]
      exact (mem_valueTupleSet δ hδ p.val).mp p.property i
    have hbs : b ⟨s.val, hsC⟩ = Q.bij.map s := rfl
    refine ⟨⟨s.val, hsC⟩, packed_ext _ _ ?_ ?_⟩
    · refine (packedFst_pair r v _).trans (Subtype.ext ?_)
      change (b ⟨s.val, hsC⟩).val.2 = p.val
      rw [hbs, hs]
    · refine (packedSnd_pair r v _).trans (Subtype.ext ?_)
      change (b ⟨s.val, hsC⟩).val.1 = q.val
      rw [hbs, hs]
  · intro a
    change Q.label (packedSnd _ _ (F a)) = X.label ⟨a.val, Q.fibreAt_subset δ hδ a.property⟩
    rw [packedSnd_pair]
    exact Q.map_label ⟨a.val, hCs a.property⟩

/-- **The class of a fibre of a piece** is the class of the constant tuples of value `δ` times the class
of the residue family. -/
theorem classOf_fibreFamily (Q : LabelledLatticePiece X) (δ : Fin Q.freeArity → GammaU)
    (hδ : ∀ i, GammaDefinableClosureAtBase S_base (δ i)) (hδI : δ ∈ Q.support) :
    RelRES.classOf (Q.fibreFamily δ hδ) =
      RelRES.classOf (LabelledRESSet.constant Λ (valueTupleSet δ hδ) (valueTupleSet_finite δ hδ)) *
        RelRES.classOf Q.residueFamily := by
  rw [RelRES.class_iso (Q.fibreFamilyIso δ hδ hδI), RelRES.class_scale]

end LabelledLatticePiece

end PieceClass

/-! ### The lattice condition on the free values -/

section Galois

open FiniteTupleBlocks

variable {e k : ℕ} {Λ : ResidueLabels e} {X : LabelledRVObject Λ.toGammaGroundDefSet k}

/-- **The free values of a concrete lattice point are lattice points.** If a point of a piece is the
image of a concrete RV tuple whose coordinates have values in the lattice at level `m`, then its free
values are in the lattice at level `m`: the free coordinates are a definable function of the domain
coordinates. -/
theorem LabelledLatticePiece.freeVal_inLattice (Q : LabelledLatticePiece X) (m : ℕ+)
    (x : Fin X.arity → CanonicalRV.RVSort Carrier) (s : Q.source)
    (hs : s.val = elementaryRVMap ambient.e ∘ x)
    (hl : ∀ i, InLattice (uniformizerValue ambient) m (codeValue (s.val i).val)) (j : Fin Q.freeArity) :
    InLattice (uniformizerValue ambient) m (Q.freeVal s j) := by
  let f := Q.rhoMap
  let G := Section3RVCodeBridge.joinedGraph f
  have hG : DefinableOverBase (base ambient) (fun _ => .rv) G :=
    (realGammaGround_definable_iff S_base ambient.hγ _ G).mp (Section3RVCodeBridge.joinedGraph_definable f)
  have hfun : ∀ w ∈ G, ∀ w' ∈ G,
      w ∘ headIndex (gammaGroundGammaRVCodeLift Q.gamma).arity X.arity =
        w' ∘ headIndex (gammaGroundGammaRVCodeLift Q.gamma).arity X.arity → w = w' := by
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ h
    have ha : rvValues a.val = rvValues a'.val := funext fun i => by
      have h1 := congrFun h i
      simp only [Function.comp_apply, join_head] at h1
      exact h1
    have haa : a = a' := Subtype.ext (rvValues_injective ha)
    rw [haa]
  have hx : x ∈ (restrictRV (dropGamma Q.source)).carrier :=
    (elementaryNativeRVRestriction_mem canonicalInterpret_isCanonical ambient.hc ambient.e
      laurentCoefficientEnumeration (dropGamma Q.source) x).mpr (hs ▸ s.property)
  let x' := (elementaryNativeRVMap canonicalInterpret_isCanonical ambient.hc ambient.e
    laurentCoefficientEnumeration (dropGammaMap f) ⟨x, hx⟩).val
  have hcomm := restrictRV_commutes (dropGammaMap f) ⟨x, hx⟩
  have hsx : (⟨elementaryRVMap ambient.e ∘ x, hs ▸ s.property⟩ : Q.source) = s := Subtype.ext hs.symm
  have hx' : elementaryRVMap ambient.e ∘ x' = (f s).val := by
    refine hcomm.trans ?_
    change (f ⟨elementaryRVMap ambient.e ∘ x, _⟩).val = (f s).val
    rw [hsx]
  let w₀ : Fin ((gammaGroundGammaRVCodeLift Q.gamma).arity + X.arity) → Carrier :=
    join (gammaGroundGammaRVCodeLift Q.gamma).arity X.arity (rvValues x) (rvValues x')
  have hw₀ : ambient.e ∘ w₀ ∈ G := by
    refine ⟨s, ?_⟩
    rw [DiamondIntegral.Section8.PuiseuxValues.comp_join]
    congr 1
    · funext i
      change ambient.e (x i).val = (s.val i).val
      rw [hs]
      rfl
    · funext i
      change ambient.e (x' i).val = ((f s).val i).val
      rw [← hx']
      rfl
  have hhead : ∀ i, InLattice (uniformizerValue ambient) m
      (codeValue (ambient.e (w₀ (headIndex (gammaGroundGammaRVCodeLift Q.gamma).arity X.arity i)))) := by
    intro i
    simp only [w₀, join_head]
    change InLattice _ _ (codeValue (elementaryRVMap ambient.e (x i)).val)
    have h1 := congrFun hs i
    simp only [Function.comp_apply] at h1
    rw [← h1]
    exact hl i
  have ht := lattice_of_functional_concrete ambient m hG hfun w₀ hw₀ hhead j
  simp only [w₀, join_tail] at ht
  change InLattice _ _ (codeValue (elementaryRVMap ambient.e (x' j)).val) at ht
  have h2 := congrFun hx' j
  simp only [Function.comp_apply] at h2
  rw [h2] at ht
  have hne : (f s).val j ≠ DiamondIntegral.Section2.rvZero 𝕌 := by
    intro h0
    have hv := Q.freeVal_vrv s j
    rw [← rhoMap_apply, show (Q.rhoMap s).val j = (f s).val j from rfl, h0] at hv
    exact (Q.freeVal s j).property (hv.symm.trans ((Values.vrv_eq_infinity_iff _).mpr rfl))
  have hc : codeValue ((f s).val j).val = Q.freeVal s j := by
    apply Subtype.ext
    rw [DiamondIntegral.Section2.nonzero_rv_codeValue_val _ hne]
    exact Q.freeVal_vrv s j
  rwa [hc] at ht

end Galois

/-! ### The partition of the lattice fibres by the pieces -/

section Partition

variable {e n : ℕ} {Λ : ResidueLabels e}
  (U : DiamondIntegral.Section6.MeasuredRVObject (M := 𝕌) (ambient.G.real : Set 𝕌) n)
  {he : e ≤ U.object.arity}
  {hTail : ∀ t ∈ U.object.domain.carrier, t ∘ rvTailIndex he ∈ Λ.carrier}

/-- A lattice value is definable over the ground. -/
theorem definable_of_inLattice (m : ℕ+) {γ : GammaU} (hγ : InLattice (uniformizerValue ambient) m γ) :
    GammaDefinableClosureAtBase S_base γ := by
  obtain ⟨z, rfl⟩ := eq_qpow_of_inLattice m.ne_zero hγ
  exact GammaDefinableOverBase.mono (qpow_definable ambient _) (fun _ h => h) (fun _ h => h.elim)

/-- A point of the chart of `U` is a point of its domain. -/
theorem mem_chartOf_domain (y : Fin U.object.arity → RV0U) :
    rvValues y ∈ (chartOf ambient.hc U).domain ↔ y ∈ U.object.domain.carrier :=
  ⟨fun ⟨_, ht, he⟩ => rvValues_injective he ▸ ht, fun h => ⟨y, h, rfl⟩⟩

/-- With form one, the corrected weight of a point of the chart of `U` is its form-one weight. -/
theorem correctedWeight_chartOf (hform : ∀ u, DiamondIntegral.Section6.gammaMapValue U.form u = 1)
    (y : Fin U.object.arity → RV0U) (hy : y ∈ U.object.domain.carrier) :
    (chartOf ambient.hc U).correctedWeight (rvValues y) =
      labelledFormOneData (measuredLabelled U he hTail)
        ⟨y, (measuredLabelled_domain U he hTail).symm ▸ hy⟩ 0 := by
  unfold Chart.correctedWeight
  change DiamondIntegral.Section7.ChartOfMeasured.rawVol U (rvValues (⟨y, hy⟩ : U.object.domain).val) *
    ∏ i, codeValue (DiamondIntegral.Section7.ChartOfMeasured.rawCoord U
      (rvValues (⟨y, hy⟩ : U.object.domain).val) i) = _
  rw [DiamondIntegral.Section7.ChartOfMeasured.rawVol_of, DiamondIntegral.Section7.ChartOfMeasured.rawCoord_of,
    hform, one_mul]
  change _ = ∏ i, codeValue ((((nativeObject U).volume ⟨y, _⟩).val) i).val
  rw [nativeObject_volume U ⟨y, (measuredLabelled_domain U he hTail).symm ▸ hy⟩ hy]
  rfl

/-- **The partition of a lattice fibre.** For a weight `w` in the lattice at level `m`, the concrete trace
of the lattice part of weight `w` of the chart of `U` has the class of the sum, over the pieces of `D`
and their lattice points `δ` of weight `w`, of the realizations of the fibres of the pieces at `δ`. -/
theorem forwardLabelValue_latticeFibre (hU : U.doublyBounded)
    (hform : ∀ u, DiamondIntegral.Section6.gammaMapValue U.form u = 1)
    (D : LabelledLatticeDecomposition (measuredLabelled U he hTail)) (m : ℕ+)
    (hfin : ∀ ν, (latPts ambient m (D.pieces ν).support (D.pieces ν).graphData).Finite)
    (w : GammaU) (hw : InLattice (uniformizerValue ambient) m w) :
    forwardLabelValue (resChartTrace ambient (fibreChart ambient (chartOf ambient.hc U)
        (chartOf_bounded ambient.hc U hU) m w)) (resChartTrace_finite ambient _) (rvTailIndex he) =
      ∑ ν : Fin D.size, ∑ δ : ↥((hfin ν).toFinset.filter (fun δ => (D.pieces ν).graphData δ 0 = w)),
        RelRES.realize Λ (RelRES.classOf ((D.pieces ν).fibreFamily δ.val
          (fun i => definable_of_inLattice m
            (((hfin ν).mem_toFinset.mp (Finset.mem_filter.mp δ.property).1).2.1 i)))) := by
  let X := measuredLabelled U he hTail
  let S := fun ν : Fin D.size => (hfin ν).toFinset.filter (fun δ => (D.pieces ν).graphData δ 0 = w)
  have hdef : ∀ (ν : Fin D.size) (δ : ↥(S ν)), ∀ i, GammaDefinableClosureAtBase S_base (δ.val i) :=
    fun ν δ i => definable_of_inLattice m
      (((hfin ν).mem_toFinset.mp (Finset.mem_filter.mp δ.property).1).2.1 i)
  let I := Σ ν : Fin D.size, ↥(S ν)
  let A : I → GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity) :=
    fun i => (D.pieces i.1).fibreAt i.2.val (hdef i.1 i.2)
  have hAfin : ∀ i, ((fun x i => Values.vrv (x i)) '' (A i).carrier).Finite := fun i =>
    (Set.Finite.pi' ((D.pieces i.1).fibreFamily i.2.val (hdef i.1 i.2)).finite_values).subset
      fun _ ⟨x, hx, he⟩ j => ⟨x, hx, congrFun he j⟩
  have hpart := nearbyLift_forwardLabelValue_partition
    (resChartTrace ambient (fibreChart ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU) m w))
    (resChartTrace_finite ambient _) (fun i => puiseuxTrace (A i))
    (fun i => puiseuxTrace_finite (A i) (hAfin i)) (rvTailIndex he) ?_ ?_
  · rw [hpart, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [forwardLabelValue_fibreAt (measuredLabelled_label U he hTail), RelRES.realize_classOf]
  · rintro ⟨ν, δ, hδ⟩ ⟨ν', δ', hδ'⟩ hij
    refine Set.disjoint_left.mpr fun x hx hx' => hij ?_
    have hy := (mem_puiseuxTrace _ x).mp hx
    have hy' := (mem_puiseuxTrace _ x).mp hx'
    obtain ⟨s, hs, hsδ⟩ := ((D.pieces ν).mem_fibreAt δ _ _).mp hy
    obtain ⟨s', hs', hsδ'⟩ := ((D.pieces ν').mem_fibreAt δ' _ _).mp hy'
    have hνν : ν = ν' := by
      by_contra hne
      exact Set.disjoint_left.mp (D.disjoint ν ν' hne) (hs ▸ s.property) (hs' ▸ s'.property)
    subst hνν
    have hss : s = s' := Subtype.ext (hs.trans hs'.symm)
    subst hss
    have hδδ : δ = δ' := hsδ.symm.trans hsδ'
    subst hδδ
    rfl
  · intro x
    let y := elementaryRVMap ambient.e ∘ x
    change (rvValues y ∈ latticeFibre ambient (chartOf ambient.hc U) m w) ↔
      ∃ i : I, x ∈ (puiseuxTrace (A i)).carrier
    constructor
    · rintro ⟨⟨hdom, hlat⟩, hwt⟩
      have hyU := (mem_chartOf_domain U y).mp hdom
      have hyX : y ∈ X.domain.carrier := (measuredLabelled_domain U he hTail).symm ▸ hyU
      obtain ⟨ν, hν⟩ := (D.cover y).mp hyX
      let Q := D.pieces ν
      let s : Q.source := ⟨y, hν⟩
      have hlat' : ∀ i, InLattice (uniformizerValue ambient) m (codeValue (s.val i).val) := hlat
      have hgd := Q.graphData_freeVal s
      have hw0 : labelledFormOneData X ⟨s.val, Q.source_subset s.property⟩ 0 = w :=
        (correctedWeight_chartOf U hform y hyU).symm.trans hwt
      have hmem : Q.freeVal s ∈ S ν := by
        refine Finset.mem_filter.mpr ⟨(hfin ν).mem_toFinset.mpr ⟨Q.freeVal_mem s,
          fun i => Q.freeVal_inLattice m x s rfl hlat' i, fun j => ?_⟩, ?_⟩
        · rw [hgd]
          refine Fin.cases ?_ (fun i => ?_) j
          · rw [Fin.cons_zero, hw0]
            exact hw
          · rw [Fin.cons_succ]
            exact hlat' i
        · rw [hgd, Fin.cons_zero, hw0]
      refine ⟨⟨ν, ⟨Q.freeVal s, hmem⟩⟩, (mem_puiseuxTrace _ x).mpr ?_⟩
      exact (Q.mem_fibreAt _ _ y).mpr ⟨s, rfl, rfl⟩
    · rintro ⟨⟨ν, δ, hδ⟩, hx⟩
      have hy := (mem_puiseuxTrace _ x).mp hx
      let Q := D.pieces ν
      obtain ⟨s, hs, hsδ⟩ := (Q.mem_fibreAt δ _ y).mp hy
      have hyX : y ∈ X.domain.carrier := Q.fibreAt_subset δ _ hy
      have hyU : y ∈ U.object.domain.carrier := (measuredLabelled_domain U he hTail) ▸ hyX
      have hδL := (hfin ν).mem_toFinset.mp (Finset.mem_filter.mp hδ).1
      have hδw := (Finset.mem_filter.mp hδ).2
      have hgd := Q.graphData_freeVal s
      rw [hsδ] at hgd
      refine ⟨⟨(mem_chartOf_domain U y).mpr hyU, fun i => ?_⟩, ?_⟩
      · have h1 := hδL.2.2 i.succ
        rw [hgd, Fin.cons_succ] at h1
        change InLattice _ _ (codeValue (y i).val)
        rw [← hs]
        exact h1
      · rw [correctedWeight_chartOf (he := he) (hTail := hTail) U hform y hyU, ← hδw, hgd, Fin.cons_zero]
        exact congrArg (fun u : X.domain => labelledFormOneData X u 0) (Subtype.ext hs.symm)

end Partition

/-! ### The coefficient formula and the limit -/

section Formula

variable {e n : ℕ} {Λ : ResidueLabels e}

/-- The lattice points of a piece at level `m` form a finite set. -/
theorem LabelledLatticePiece.latPts_finite {k : ℕ} {X : LabelledRVObject Λ.toGammaGroundDefSet k}
    (Q : LabelledLatticePiece X) (m : ℕ+) : (latPts ambient m Q.support Q.graphData).Finite := by
  obtain ⟨β, hβ⟩ := Q.gamma_bounded
  obtain ⟨N, hN⟩ := exists_pow_bound ambient Q.support Q.support_definable β hβ
  refine (Set.Finite.pi' (fun _ => latticeBox_finite ambient m.ne_zero N)).subset ?_
  intro δ hδ i
  exact ⟨hδ.2.1 i, (hN δ hδ.1 i).1, (hN δ hδ.1 i).2⟩

/-- The class of the constant family of the RV tuples with prescribed values over the ground is the
power of the relative torus class. -/
def TorusClassFormula (Λ : ResidueLabels e) : Prop :=
  ∀ (ℓ : ℕ) (δ : Fin ℓ → GammaU) (hδ : ∀ i, GammaDefinableClosureAtBase S_base (δ i)),
    RelRES.classOf (LabelledRESSet.constant Λ (valueTupleSet δ hδ) (valueTupleSet_finite δ hδ)) =
      relativeTorus Λ ^ ℓ

variable (U : DiamondIntegral.Section6.MeasuredRVObject (M := 𝕌) (ambient.G.real : Set 𝕌) n)
  (he : e ≤ U.object.arity)
  (hTail : ∀ t ∈ U.object.domain.carrier, t ∘ rvTailIndex he ∈ Λ.carrier)

/-- **The coefficient formula for objects with form one**, given the torus class formula. -/
theorem relZetaGraphFormula_of_torus (hT : TorusClassFormula Λ) (hU : U.doublyBounded)
    (hform : ∀ u, DiamondIntegral.Section6.gammaMapValue U.form u = 1)
    (D : LabelledLatticeDecomposition (measuredLabelled U he hTail)) :
    RelZetaGraphFormula U he hTail hU D := by
  intro m
  have hfin := fun ν => (D.pieces ν).latPts_finite m
  refine graphFormula_of_partition U hU D m hfin
    (fun w hw => hmOverTerm_eq_zero_of_not_inLattice U hU hform m _ w hw) (fun w hw => ?_)
  rw [forwardLabelValue_latticeFibre U hU hform D m hfin w hw]
  refine Finset.sum_congr rfl fun ν _ => ?_
  refine (Finset.sum_congr rfl fun δ _ => ?_).trans (Finset.sum_coe_sort _ (fun _ =>
    RelRES.realize Λ (relativeTorus Λ ^ (D.pieces ν).freeArity * RelRES.classOf (D.pieces ν).residueFamily)))
  have hδI : δ.val ∈ (D.pieces ν).support :=
    ((hfin ν).mem_toFinset.mp (Finset.mem_filter.mp δ.property).1).1
  rw [LabelledLatticePiece.classOf_fibreFamily _ _ _ hδI, hT]

end Formula

/-! ### The class of the tuples with prescribed values -/

section TorusClass

variable {e : ℕ} {Λ : ResidueLabels e}

/-- A full value fibre acts on classes by the relative torus class. -/
theorem classOf_scale_valueFibre (Z : LabelledRESSet Λ) (γ : GammaU)
    (hγ : GammaDefinableClosureAtBase S_base γ) :
    RelRES.classOf (Z.scale (valueFibre γ hγ) (valueFibre_finite γ hγ)) =
      relativeTorus Λ * RelRES.classOf Z := by
  rw [RelRES.class_scale_fibre, RelRES.class_scale]
  congr 1
  exact (RelRES.ofAbsolute_chart Λ (DiamondIntegral.Section4.RESFibreObjects.torus S_base)).symm

/-- The coordinate selection between RV sets over the ground. -/
private def nearbyLimitSelect {k d : ℕ} (A : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) k))
    (B : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) d)) (σ : Fin d → Fin k)
    (h : ∀ a ∈ A.carrier, a ∘ σ ∈ B.carrier) : GammaGroundMap A B :=
  GammaGroundMap.ofGlobal A B (rvSelectCoordinates σ (DefSet.univ (rawRVSpace (M := 𝕌) k) S_base.real))
    (fun a => h a.val a.property)

private theorem nearbyLimitSelect_apply {k d : ℕ}
    (A : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) k))
    (B : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) d)) (σ : Fin d → Fin k)
    (h : ∀ a ∈ A.carrier, a ∘ σ ∈ B.carrier) (a : A) :
    (nearbyLimitSelect A B σ h a).val = a.val ∘ σ := rfl

private theorem nearbyLimit_packedFst_packPair {a b : ℕ}
    (A : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) a))
    (B : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) b)) (x : A) (y : B) :
    packedFst A B (gammaGroundRVPackPair A B x y) = x := by
  change GammaGroundMap.prodFst A B (gammaGroundRVUnpack A B (gammaGroundRVPackPair A B x y)) = x
  rw [gammaGroundRVUnpack_pair]
  rfl

private theorem nearbyLimit_packedSnd_packPair {a b : ℕ}
    (A : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) a))
    (B : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) b)) (x : A) (y : B) :
    packedSnd A B (gammaGroundRVPackPair A B x y) = y := by
  change GammaGroundMap.prodSnd A B (gammaGroundRVUnpack A B (gammaGroundRVPackPair A B x y)) = y
  rw [gammaGroundRVUnpack_pair]
  rfl

/-- Scaling by the empty tuple does not change the class. -/
theorem classOf_scale_valueTupleSet_zero (Y : LabelledRESSet Λ) (δ : Fin 0 → GammaU)
    (hδ : ∀ i, GammaDefinableClosureAtBase S_base (δ i)) :
    RelRES.classOf (Y.scale (valueTupleSet δ hδ) (valueTupleSet_finite δ hδ)) = RelRES.classOf Y := by
  rw [RelRES.class_scale]
  let A := valueTupleSet δ hδ
  let L := Λ.toGammaGroundDefSet
  have h0 : (Fin.elim0 : Fin 0 → RV0U) ∈ A.carrier := (mem_valueTupleSet δ hδ _).mpr fun i => i.elim0
  let u : A := ⟨Fin.elim0, h0⟩
  have hiso : RelRES.classOf (LabelledRESSet.constant Λ A (valueTupleSet_finite δ hδ)) =
      RelRES.classOf (LabelledRESSet.unit Λ) := by
    refine RelRES.class_iso ⟨⟨packedSnd A L, ?_, ?_⟩, fun _ => rfl⟩
    · intro z w h
      exact packed_ext A L (Subtype.ext (funext fun i => i.elim0)) h
    · intro z
      exact ⟨gammaGroundRVPackPair A L u z, nearbyLimit_packedSnd_packPair A L u z⟩
  rw [hiso, RelRES.class_one, one_mul]

/-- **The class of the tuples with prescribed values**: scaling by the RV tuples of values `δ` multiplies
the class by the `ℓ`-th power of the relative torus class. -/
theorem classOf_scale_valueTupleSet : ∀ (ℓ : ℕ) (Y : LabelledRESSet Λ) (δ : Fin ℓ → GammaU)
    (hδ : ∀ i, GammaDefinableClosureAtBase S_base (δ i)),
    RelRES.classOf (Y.scale (valueTupleSet δ hδ) (valueTupleSet_finite δ hδ)) =
      relativeTorus Λ ^ ℓ * RelRES.classOf Y
  | 0, Y, δ, hδ => by rw [classOf_scale_valueTupleSet_zero, pow_zero, one_mul]
  | ℓ + 1, Y, δ, hδ => by
    let A := valueTupleSet δ hδ
    let hδ' : ∀ i, GammaDefinableClosureAtBase S_base (Fin.tail δ i) := fun i => hδ i.succ
    let T := valueTupleSet (Fin.tail δ) hδ'
    let V := valueFibre (δ 0) (hδ 0)
    let Z := Y.scale T (valueTupleSet_finite _ hδ')
    let lhs := Y.scale A (valueTupleSet_finite δ hδ)
    let rhs := Z.scale V (valueFibre_finite (δ 0) (hδ 0))
    have hsel0 : ∀ a ∈ A.carrier, a ∘ (fun _ : Fin 1 => (0 : Fin (ℓ + 1))) ∈ V.carrier := by
      intro a ha
      exact (mem_valueFibre _ _ _).mpr ((mem_valueTupleSet δ hδ a).mp ha 0)
    have hselT : ∀ a ∈ A.carrier, a ∘ Fin.succ ∈ T.carrier := by
      intro a ha
      exact (mem_valueTupleSet _ hδ' _).mpr fun i => (mem_valueTupleSet δ hδ a).mp ha i.succ
    let s0 := nearbyLimitSelect A V _ hsel0
    let sT := nearbyLimitSelect A T _ hselT
    let F : GammaGroundMap lhs.domain rhs.domain :=
      packedPair (s0.comp (packedFst A Y.domain))
        (packedPair (sT.comp (packedFst A Y.domain)) (packedSnd A Y.domain))
    have hF : Function.Bijective F := by
      constructor
      · intro z z' h
        have h1 := (packedFst_pair _ _ z).symm.trans ((congrArg (packedFst _ _) h).trans (packedFst_pair _ _ z'))
        have h2 := (packedSnd_pair _ _ z).symm.trans ((congrArg (packedSnd _ _) h).trans (packedSnd_pair _ _ z'))
        have h3 := (packedFst_pair _ _ z).symm.trans ((congrArg (packedFst _ _) h2).trans (packedFst_pair _ _ z'))
        have h4 := (packedSnd_pair _ _ z).symm.trans ((congrArg (packedSnd _ _) h2).trans (packedSnd_pair _ _ z'))
        refine packed_ext A Y.domain (Subtype.ext (funext fun i => ?_)) h4
        refine Fin.cases ?_ (fun j => ?_) i
        · exact congrFun (congrArg Subtype.val h1) 0
        · exact congrFun (congrArg Subtype.val h3) j
      · intro w
        let a0 := packedFst V Z.domain w
        let w' := packedSnd V Z.domain w
        let a' := packedFst T Y.domain w'
        let v := packedSnd T Y.domain w'
        have hρ : (Fin.cons (a0.val 0) a'.val : Fin (ℓ + 1) → RV0U) ∈ A.carrier := by
          refine (mem_valueTupleSet δ hδ _).mpr fun i => ?_
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa only [Fin.cons_zero] using (mem_valueFibre _ _ _).mp a0.property
          · rw [Fin.cons_succ]
            exact (mem_valueTupleSet _ hδ' _).mp a'.property j
        let z := gammaGroundRVPackPair A Y.domain ⟨_, hρ⟩ v
        refine ⟨z, packed_ext V Z.domain ?_ ?_⟩
        · refine (packedFst_pair _ _ z).trans (Subtype.ext (funext fun i => ?_))
          have hi : i = 0 := Subsingleton.elim _ _
          subst hi
          change ((packedFst A Y.domain z).val ∘ fun _ : Fin 1 => (0 : Fin (ℓ + 1))) 0 = a0.val 0
          rw [nearbyLimit_packedFst_packPair]
          rfl
        · refine (packedSnd_pair _ _ z).trans (packed_ext T Y.domain ?_ ?_)
          · refine (packedFst_pair _ _ z).trans (Subtype.ext (funext fun j => ?_))
            change ((packedFst A Y.domain z).val ∘ Fin.succ) j = a'.val j
            rw [nearbyLimit_packedFst_packPair]
            rfl
          · exact (packedSnd_pair _ _ z).trans (nearbyLimit_packedSnd_packPair A Y.domain _ v)
    have hiso : RelRES.classOf lhs = RelRES.classOf rhs := by
      refine RelRES.class_iso ⟨⟨F, hF⟩, fun z => ?_⟩
      change Y.label (packedSnd T Y.domain (packedSnd V Z.domain (F z))) = Y.label (packedSnd A Y.domain z)
      rw [packedSnd_pair, packedSnd_pair]
    change RelRES.classOf lhs = _
    rw [hiso, classOf_scale_valueFibre, classOf_scale_valueTupleSet ℓ Y (Fin.tail δ) hδ', pow_succ]
    ring

/-- **The torus class formula** holds. -/
theorem torusClassFormula (Λ : ResidueLabels e) : TorusClassFormula Λ := by
  intro ℓ δ hδ
  have h := classOf_scale_valueTupleSet ℓ (LabelledRESSet.unit Λ) δ hδ
  rwa [RelRES.class_one, mul_one] at h

end TorusClass

/-! ### The limit of the relative zeta series of a form-one object -/

section Limit

variable {e n : ℕ} {Λ : ResidueLabels e}
  (U : DiamondIntegral.Section6.MeasuredRVObject (M := 𝕌) (ambient.G.real : Set 𝕌) n)
  (he : e ≤ U.object.arity)
  (hTail : ∀ t ∈ U.object.domain.carrier, t ∘ rvTailIndex he ∈ Λ.carrier)

/-- **The coefficient formula for objects with form one**, for every labelled lattice decomposition. -/
theorem relZetaGraphFormula_of_formOne (hU : U.doublyBounded)
    (hform : ∀ u, DiamondIntegral.Section6.gammaMapValue U.form u = 1)
    (D : LabelledLatticeDecomposition (measuredLabelled U he hTail)) :
    RelZetaGraphFormula U he hTail hU D :=
  relZetaGraphFormula_of_torus U he hTail (torusClassFormula Λ) hU hform D

/-- **The limit of the relative zeta series as a bounded value**: for a doubly bounded measured RV object
with form one and residue labels in its last coordinates, the relative zeta series has a limit at
infinity, and the limit is minus the realization over the labels of the bounded value of its labelled
object. -/
theorem relZeta_hasLimitM_evalB (hU : U.doublyBounded)
    (hform : ∀ u, DiamondIntegral.Section6.gammaMapValue U.form u = 1) :
    HasLimitM Lunit (relZeta ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU) (rvTailIndex he))
      (-RS.ofK0 (labelSpace e) (RelRES.realize Λ
        (evalB (measuredLabelled U he hTail) (measuredLabelled_totallyFinite U he hTail)))) := by
  obtain ⟨D⟩ := exists_labelledLatticeDecomposition_measured U he hTail hU
  exact relZeta_hasLimitM_of_graphFormula U he hTail hU D
    (relZetaGraphFormula_of_formOne U he hTail hU hform D)

/-- **The limit of the relative zeta series**: for a doubly bounded measured RV object with form one and
residue labels in its last coordinates, the relative zeta series has a limit at infinity, and the limit
is `-Vol_b` of the labelled lift of its labelled object. -/
theorem relZeta_hasLimitM_labelledVolB (hU : U.doublyBounded)
    (hform : ∀ u, DiamondIntegral.Section6.gammaMapValue U.form u = 1) :
    HasLimitM Lunit (relZeta ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU) (rvTailIndex he))
      (-RS.ofK0 (labelSpace e) (labelledVolB
        ((measuredLabelled U he hTail).liftObject (measuredLabelled_totallyFinite U he hTail)))) := by
  obtain ⟨D⟩ := exists_labelledLatticeDecomposition_measured U he hTail hU
  exact relZeta_hasLimitM_labelledVolB_lift_of_graphFormula U he hTail hU D
    (relZetaGraphFormula_of_formOne U he hTail hU hform D)

/-- **The limit for any labelled VF object with the same integral**: for a doubly bounded measured RV
object with form one and residue labels in its last coordinates, the relative zeta series has the limit
`-Vol_b(A)` for every labelled VF object `A` whose integral is the class of the labelled object. -/
theorem relZeta_hasLimitM_labelledVolB_of_integral (hU : U.doublyBounded)
    (hform : ∀ u, DiamondIntegral.Section6.gammaMapValue U.form u = 1)
    (A : LabelledVFObject Λ.toGammaGroundDefSet)
    (hA : integral A = labelledClass (measuredLabelled U he hTail)) :
    HasLimitM Lunit (relZeta ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU) (rvTailIndex he))
      (-RS.ofK0 (labelSpace e) (labelledVolB A)) := by
  obtain ⟨D⟩ := exists_labelledLatticeDecomposition_measured U he hTail hU
  exact relZeta_hasLimitM_labelledVolB_of_graphFormula U he hTail hU D
    (relZetaGraphFormula_of_formOne U he hTail hU hform D) A hA

end Limit

end MotivicDuality.Section2
