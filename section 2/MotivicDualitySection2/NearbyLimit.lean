import MotivicDualitySection2.NearbyLiftTrunc
import MotivicDualitySection2.LabelledLatticeDecomposition
import MotivicDualitySection2.NearbyArcs
import MotivicDualitySection2.LabelledVolume
import «section 8».Theorem811RV
import «section 8».GraphSeries

/-!
# The limit at infinity of the relative zeta series of a bounded labelled object

For a bounded chart `a` with a block `label` of label coordinates, the relative zeta series is
`Z(T) = Σ_{m ≥ 1} hmOver a m label · T^m`, with coefficients in `RS (labelSpace e)` (`relZeta`).

* `HasLimitM.zero_series`, `HasLimitM.finset_sum`: module limits of the zero series and of finite sums.
* `hasLimitM_graphSeries_smul`: the graph series of a doubly bounded definable `Γ`-set, multiplied by a
  module element `v`, has limit `-χ · v` (the module form of `graph_hasLimit`).
* `hmOver_eq_sum_of_superset`, `etaTerm_one_of_inLattice`, `lattice_of_functional_concrete`: the relative
  `η h_m` summed over any finite set of weights; the integer part of `T^{-m w}` at a lattice weight; the
  lattice condition at level `m` propagates along a definable functional relation at concrete points.
* `gammaDefinable_base_of_ground`, `mapDefinable_base_of_ground`: `Γ`-sets and maps definable over the
  ground (with its value-group names) are definable over the base of the Puiseux ambient.
* `chi_eq_gammaEuler_bounded`: on a bounded `Γ`-piece, the geometric Euler characteristic over the base of
  the Puiseux ambient is the bounded Euler characteristic over the ground.
* `LabelledLatticePiece.graphData`, `LabelledLatticePiece.realizedFactor`, `realize_evalB_eq_sum`: the graph
  map and the realized residue factor of a piece of a labelled lattice decomposition; the realization of
  the bounded value is the sum over the pieces of `χ` of the support times the realized factor.
* `measuredLabelled`: the labelled RV object of a measured RV object over the ground whose last
  coordinates are residue labels; it is totally finite, doubly bounded when the measured object is, and
  its labels are its last coordinates, so it has a labelled lattice decomposition
  (`exists_labelledLatticeDecomposition_measured`).
* `RelZetaGraphFormula`: the coefficient formula expressing `hmOver` of the chart of the measured object
  as a sum, over the pieces of a labelled lattice decomposition, of the coefficients of the graph series
  of the pieces times their realized residue factors. It is a hypothesis here: it is not proved in this
  file.
* `relZeta_hasLimitM_of_graphFormula`: under the coefficient formula, the relative zeta series has a
  limit, equal to `-RelRES.realize (evalB U)`; `relZeta_hasLimitM_labelledVolB_lift_of_graphFormula`
  states it as `-labelledVolB` of the labelled lift, and
  `relZeta_hasLimitM_labelledVolB_of_graphFormula` for any VF object whose integral is the class of the
  labelled object.
* Regression: `relZeta_push_point`, `relZeta_push_point_hasLimitM` (and `_empty`): over the point, the
  relative series is the absolute zeta series of Theorem 8.11 and has its limit;
  `relZeta_limit_push_point_of_graphFormula` (and `_empty`) compares the two limits.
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
open DiamondIntegral.Section7
open DiamondIntegral.Section8.Hm DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section6 (rvTailIndex)
open DiamondIntegral.Section8 (InLattice ratValue)
open DiamondIntegral.Section8.GammaCells (qpow eq_qpow_of_inLattice)
open Labelled

open private nativeObject nativeObject_domain labelNativeObject labelNativeObject_doublyBounded
  from MotivicDualitySection2.LabelledBounded

local instance nearbyLimitStructure : LRV.Structure Carrier := canonicalInterpret
local instance nearbyLimitModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

/-! ### Module limits of finite sums -/

section Limits

variable {M : Type*} [AddCommGroup M] [Module Rloc M]

/-- The zero series has limit zero. -/
theorem HasLimitM.zero_series (A : Rlocˣ) : HasLimitM A (0 : ℕ → M) 0 := by
  refine ⟨1, one_mem _, fun k _ => ?_, ?_⟩
  · simp [seriesConv]
  · simp [seriesConv]

/-- A limit is unchanged when the series is replaced by an equal one. -/
theorem HasLimitM.congr_series {A : Rlocˣ} {Z W : ℕ → M} {c : M} (h : HasLimitM A Z c)
    (hZW : ∀ k, Z k = W k) : HasLimitM A W c := by
  have he : Z = W := funext hZW
  exact he ▸ h

/-- A limit may be rewritten by an equality of values. -/
theorem HasLimitM.congr_value {A : Rlocˣ} {Z : ℕ → M} {c c' : M} (h : HasLimitM A Z c)
    (hc : c = c') : HasLimitM A Z c' :=
  hc ▸ h

/-- A finite sum of module-valued rational series has the sum of their limits. -/
theorem HasLimitM.finset_sum {ι : Type*} {A : Rlocˣ} (s : Finset ι) {Z : ι → ℕ → M} {c : ι → M}
    (h : ∀ i ∈ s, HasLimitM A (Z i) (c i)) :
    HasLimitM A (fun k => ∑ i ∈ s, Z i k) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ((HasLimitM.zero_series (M := M) A).congr_series fun k => by simp).congr_value (by simp)
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ((h1.add h2).congr_series fun k => ?_).congr_value ?_
    · rw [Finset.sum_insert ha]
      rfl
    · rw [Finset.sum_insert ha]

end Limits

/-! ### The graph series with module coefficients -/

section GraphTerms

variable (P : PuiseuxAmbient) {M : Type*} [AddCommGroup M] [Module Rloc M]

/-- **The graph series times a module element.** For a doubly bounded definable `Γ`-set `I` and a
definable map `E`, the graph series of `E` over `I`, multiplied by `v`, has limit `-χ(I) · v`. -/
theorem hasLimitM_graphSeries_smul {ℓ k : ℕ} (I : Set (Fin ℓ → Values.Gamma (M := P.N)))
    (hI : GammaOrderLogic.GammaDefinable (base P) I) (β : Values.Gamma (M := P.N))
    (hβ : ∀ z ∈ I, ∀ i, β⁻¹ ≤ z i ∧ z i ≤ β)
    (E : (Fin ℓ → Values.Gamma (M := P.N)) → Fin (k + 1) → Values.Gamma (M := P.N))
    (hE : ∀ j, GammaDefinableMaps.MapDefinable (base P) (fun δ => E δ j)) (v : M) :
    HasLimitM Lunit (fun m => PowerSeries.coeff m (graphSeries P Lunit I E) • v)
      (-((chi P I hI : ℤ) : Rloc) • v) := by
  have h := HasLimitM.of_ring (graph_hasLimit P I hI β hβ E hE (R := Rloc) Lunit)
    (LinearMap.toSpanSingleton Rloc M v)
  simpa only [LinearMap.toSpanSingleton_apply] using h

/-- The coefficient of degree `0` of a graph series vanishes. -/
theorem graphSeries_coeff_zero {ℓ k : ℕ} (I : Set (Fin ℓ → Values.Gamma (M := P.N)))
    (E : (Fin ℓ → Values.Gamma (M := P.N)) → Fin (k + 1) → Values.Gamma (M := P.N)) :
    PowerSeries.coeff 0 (graphSeries P Lunit I E) = (0 : Rloc) := by
  simp [graphSeries]

end GraphTerms

/-! ### The relative zeta series -/

section RelZeta

variable (P : PuiseuxAmbient) {k e : ℕ}

/-- **The relative zeta series** of a bounded chart with a block of label coordinates: the coefficient of
degree `m ≥ 1` is the relative `η h_m`, and the coefficient of degree `0` is `0`. -/
def relZeta (a : Chart (base P) k) (ha : RVMeasuredBounds.DomainBounded a)
    (label : Fin e → Fin a.arity) (m : ℕ) : RS (labelSpace e) :=
  if h : m = 0 then 0 else hmOver P a ha ⟨m, Nat.pos_of_ne_zero h⟩ label

/-- The coefficient of degree `0` of the relative zeta series. -/
theorem relZeta_zero (a : Chart (base P) k) (ha : RVMeasuredBounds.DomainBounded a)
    (label : Fin e → Fin a.arity) : relZeta P a ha label 0 = 0 := by
  simp [relZeta]

/-- The coefficient of positive degree `m` of the relative zeta series is `hmOver` at `m`. -/
theorem relZeta_pnat (a : Chart (base P) k) (ha : RVMeasuredBounds.DomainBounded a)
    (label : Fin e → Fin a.arity) (m : ℕ+) : relZeta P a ha label m = hmOver P a ha m label := by
  simp only [relZeta, m.ne_zero, ↓reduceDIte]
  rfl

/-- The term of weight `w` of the relative `η h_m` vanishes when `w` is not a weight of the lattice part. -/
theorem hmOverTerm_eq_zero (a : Chart (base P) k) (ha : RVMeasuredBounds.DomainBounded a) (m : ℕ+)
    (label : Fin e → Fin a.arity) (w : Values.Gamma (M := P.N)) (hw : w ∉ weights P a ha m) :
    hmOverTerm P a ha m label w = 0 := by
  have he : (resChartTrace P (fibreChart P a ha m w)).carrier = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx => hw ((mem_weights P a ha m w).mpr ⟨_, hx⟩)
  rw [hmOverTerm, forwardLabelValue_empty _ _ _ he, map_zero, smul_zero]

/-- The relative `η h_m` may be summed over any finite set of weights containing those of the lattice
part. -/
theorem hmOver_eq_sum_of_superset (a : Chart (base P) k) (ha : RVMeasuredBounds.DomainBounded a)
    (m : ℕ+) (label : Fin e → Fin a.arity) (S : Finset (Values.Gamma (M := P.N)))
    (hS : weights P a ha m ⊆ S) :
    hmOver P a ha m label = ∑ w ∈ S, hmOverTerm P a ha m label w :=
  Finset.sum_subset hS fun w _ hw => hmOverTerm_eq_zero P a ha m label w hw

/-- On a weight of the lattice at level `m`, the integer part of `T^{-m w}` evaluated at `𝕃` is the
power of `𝕃` given by the lattice exponent, as in the graph series. -/
theorem etaTerm_one_of_inLattice (m : ℕ+) {w : Values.Gamma (M := P.N)}
    (hw : InLattice (uniformizerValue P) m w) :
    etaTerm Lunit (-(m : ℚ) * ratValue (uniformizerValue P) w) (1 : Rloc) =
      ((Lunit ^ (-latExp P m w) : Rlocˣ) : Rloc) := by
  obtain ⟨z, rfl⟩ := eq_qpow_of_inLattice m.ne_zero hw
  have hm : ((m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
  have he : -((m : ℕ+) : ℚ) * ratValue (uniformizerValue P) (qpow (uniformizerValue P) ((z : ℚ) / (m : ℕ))) =
      ((-z : ℤ) : ℚ) := by
    rw [DiamondIntegral.Section8.GammaCells.ratValue_qpow (one_lt_uniformizerValue P)]
    push_cast
    field_simp
  rw [he, DiamondIntegral.Section8.Truncation.etaTerm_int, one_mul, latExp_qpow P m.ne_zero]

/-- **The lattice condition propagates along a definable functional relation at concrete points.** If
`G` is definable over the base and its points are determined by their first block, then for a concrete
point of `G` whose first block has values in the lattice at level `m`, so has its second block: the
action of the roots of unity of level `m` fixes the base, hence the concrete trace of `G`, and fixes the
first block. -/
theorem lattice_of_functional_concrete (m : ℕ+) {n n' : ℕ} {G : Set (Fin (n' + n) → P.N)}
    (hG : DefinableOverBase (base P) (fun _ : Fin (n' + n) => .rv) G)
    (hfun : ∀ w ∈ G, ∀ w' ∈ G, w ∘ FiniteTupleBlocks.headIndex n' n =
      w' ∘ FiniteTupleBlocks.headIndex n' n → w = w')
    (w₀ : Fin (n' + n) → Carrier) (hw₀ : P.e ∘ w₀ ∈ G)
    (hhead : ∀ i, InLattice (uniformizerValue P) m
      (codeValue (P.e (w₀ (FiniteTupleBlocks.headIndex n' n i))))) (j : Fin n') :
    InLattice (uniformizerValue P) m (codeValue (P.e (w₀ (FiniteTupleBlocks.tailIndex n' n j)))) := by
  have hsorted : ∀ i, iRV (P.e (w₀ i)) := fun i => hG.proper _ hw₀ i
  let σ := carrierAction (DiamondIntegral.Section8.Galois.levelRoots m)
  have hσG : P.e ∘ (σ ∘ w₀) ∈ G :=
    (raw_original_definable_invariant (DiamondIntegral.Section8.Galois.levelRoots m) _
      (trace_definable P hG) w₀).mpr hw₀
  have hfix : P.e ∘ (σ ∘ w₀) = P.e ∘ w₀ := by
    refine hfun _ hσG _ hw₀ ?_
    funext i
    exact congrArg P.e (fixed_of_lattice P m (hsorted _) (hhead i))
  have hfix' : σ ∘ w₀ = w₀ := funext fun i => P.e.injective (congrFun hfix i)
  by_contra hj
  exact moved_of_not_lattice P m (hsorted _) hj (congrFun hfix' (FiniteTupleBlocks.tailIndex n' n j))

/-- **Over the point, the relative zeta series is the absolute one**, when the label coordinates of the
points of the chart have value zero or are zero. -/
theorem relZeta_push_point (a : Chart (base P) k) (ha : RVMeasuredBounds.DomainBounded a)
    (label : Fin e → Fin a.arity)
    (hl : ∀ x : Fin a.arity → CanonicalRV.RVSort Carrier, (fun i => P.e (x i).val) ∈ a.domain →
      ∀ i, valuePatternWeights (valuePattern x) (label i) = 0) (m : ℕ) :
    RS.push (Rel.toPt (labelSpace e)).map (relZeta P a ha label m) =
      DiamondIntegral.Section8.Hm.zetaCoeff P (RVBoundedRing.objectClass (bdd P a ha)) m • RS.cls (Rel.toPt pt) := by
  by_cases hm : m = 0
  · subst hm
    simp [relZeta, DiamondIntegral.Section8.Hm.zetaCoeff]
  · simp only [relZeta, hm, ↓reduceDIte]
    exact hmOver_push_point P a ha ⟨m, Nat.pos_of_ne_zero hm⟩ label hl

/-- **Regression to Theorem 8.11**: pushed to the point, the relative zeta series has the limit of the
absolute zeta series, `-Θ 𝔼^◇` of the class of the chart. -/
theorem relZeta_push_point_hasLimitM (a : Chart (base P) k) (ha : RVMeasuredBounds.DomainBounded a)
    (label : Fin e → Fin a.arity)
    (hl : ∀ x : Fin a.arity → CanonicalRV.RVSort Carrier, (fun i => P.e (x i).val) ∈ a.domain →
      ∀ i, valuePatternWeights (valuePattern x) (label i) = 0) :
    HasLimitM Lunit (fun m => RS.push (Rel.toPt (labelSpace e)).map (relZeta P a ha label m))
      ((-(algebraMap EquivariantVariety.ModifiedRing Rloc
        (theta P (Ediamond P (RVBoundedRing.objectClass (bdd P a ha)))))) • RS.cls (Rel.toPt pt)) := by
  have h := HasLimitM.of_ring (theorem_8_11_rv P (bdd P a ha))
    (LinearMap.toSpanSingleton Rloc (RS pt) (RS.cls (Rel.toPt pt)))
  refine h.congr_series fun m => ?_
  rw [relZeta_push_point P a ha label hl m]
  simp [DiamondIntegral.Section8.Hm.zeta]

/-- **Regression with an empty label block**: over the point, the relative zeta series of a bounded chart
with no labels has the limit `-Θ 𝔼^◇` of Theorem 8.11. -/
theorem relZeta_push_point_hasLimitM_empty (a : Chart (base P) k)
    (ha : RVMeasuredBounds.DomainBounded a) :
    HasLimitM Lunit (fun m => RS.push (Rel.toPt (labelSpace 0)).map
        (relZeta P a ha (Fin.elim0 : Fin 0 → Fin a.arity) m))
      ((-(algebraMap EquivariantVariety.ModifiedRing Rloc
        (theta P (Ediamond P (RVBoundedRing.objectClass (bdd P a ha)))))) • RS.cls (Rel.toPt pt)) :=
  relZeta_push_point_hasLimitM P a ha _ fun _ _ i => i.elim0

end RelZeta

/-! ### From the ground to the base of the Puiseux ambient -/

section GammaBridge

/-- A `Γ`-set given by a piece over the ground is definable over the base of the Puiseux ambient: the
value-group names of the ground are definable over its real names. -/
theorem gammaDefinable_base_of_groundDefinable {n : ℕ} {I : Set (Fin n → GammaU)}
    (hI : GammaGroundDefinable ambient.hc S_base ((volumeGammaSpace ambient.hc).power (Fin n)) I) :
    GammaOrderLogic.GammaDefinable (base ambient) I := by
  have h2 := hI.toRealNames ambient.hγ
  have h3 := (EmptyGammaGround.definable_iff ambient.hc ambient.G.base.real
    ((volumeGammaSpace ambient.hc).power (Fin n)) I).mpr h2
  exact (Section3GammaCodeBridge.native_iff (hc := ambient.hc) (B := base ambient) I).mp h3

/-- A `Γ`-set definable over the ground is definable over the base of the Puiseux ambient. -/
theorem gammaDefinable_base_of_ground {n : ℕ} {I : Set (Fin n → GammaU)}
    (hI : GammaOrderLogic.GammaDefinable S_base I) :
    GammaOrderLogic.GammaDefinable (base ambient) I :=
  gammaDefinable_base_of_groundDefinable
    ((Section3GammaCodeBridge.native_iff (hc := ambient.hc) (B := S_base) I).mpr hI)

/-- A `Γ`-function definable over the ground is definable over the base of the Puiseux ambient. -/
theorem mapDefinable_base_of_ground {n : ℕ} {f : (Fin n → GammaU) → GammaU}
    (hf : FullGammaFunction (integrationGammaBase S_base) f) :
    GammaDefinableMaps.MapDefinable (base ambient) f :=
  gammaDefinable_base_of_ground ((Section3GammaCodeBridge.function_iff f).mp hf)

/-- **The two Euler characteristics of a bounded piece.** On a `Γ`-piece over the ground with bounded
support, the geometric Euler characteristic over the base of the Puiseux ambient (the one of the graph
series) is the bounded Euler characteristic over the ground (the one of the bounded evaluation). -/
theorem chi_eq_gammaEuler_bounded {n : ℕ} (G : GammaGroundGammaPiece ambient.hc S_base n)
    (hG : GammaOrderLogic.GammaDefinable (base ambient) G.carrier)
    (hb : ∃ β : GammaU, ∀ (γ : Fin n → GammaU), γ ∈ G.carrier → ∀ i, β⁻¹ ≤ γ i ∧ γ i ≤ β) :
    chi ambient G.carrier hG = gammaEuler small_S .bounded G := by
  obtain ⟨β, hβ⟩ := hb
  unfold gammaEuler chi
  rw [chi_agree_on_bounded_support n _ β⁻¹ β ?_]
  · exact GammaIntegralCongruence.integrateAll_congr ambient.G.model00 ambient.G.uncountable.le
      ambient.G.saturated _ _ _ _ _ _ .geometric n _ _ (fun _ => rfl)
  · intro z hz i
    have hz' : z ∈ G.carrier := by
      by_contra hn
      exact hz (by simp [GammaIndicators.indicatorFamily, Section3GammaChartBridge.chart, hn])
    exact hβ z hz' i

end GammaBridge

/-! ### The pieces of a labelled lattice decomposition -/

section Pieces

variable {e k : ℕ} {Λ : ResidueLabels e} {X : LabelledRVObject Λ.toGammaGroundDefSet k}

namespace LabelledLatticePiece

/-- The `Γ`-support of a piece, as a set of tuples of the value group. -/
def support (Q : LabelledLatticePiece X) : Set (Fin Q.freeArity → GammaU) :=
  Q.gamma.carrier

/-- The graph map of a piece: the form-one weight, followed by the values of the domain coordinates, as
functions of the free `Γ`-tuple. -/
def graphData (Q : LabelledLatticePiece X) (γ : Fin Q.freeArity → GammaU) : Fin (X.arity + 1) → GammaU :=
  Fin.cons (Q.dataMap γ 0) (Q.domainValues γ)

/-- The support of a piece is definable over the base of the Puiseux ambient. -/
theorem support_definable (Q : LabelledLatticePiece X) :
    GammaOrderLogic.GammaDefinable (base ambient) Q.support :=
  gammaDefinable_base_of_groundDefinable Q.gamma.definable

/-- The coordinates of the graph map of a piece are definable over the base of the Puiseux ambient. -/
theorem graphData_definable (Q : LabelledLatticePiece X) (j : Fin (X.arity + 1)) :
    GammaDefinableMaps.MapDefinable (base ambient) (fun γ => Q.graphData γ j) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [graphData, Fin.cons_zero] using mapDefinable_base_of_ground (Q.data_definable 0)
  · simpa only [graphData, Fin.cons_succ] using mapDefinable_base_of_ground (Q.domainValues_definable i)

/-- **The realized residue factor of a piece**: the realization over the labels of the class of its
residue family times one torus class for each free coordinate. -/
def realizedFactor (Q : LabelledLatticePiece X) : RS (labelSpace e) :=
  RS.ofK0 (labelSpace e)
    (RelRES.realize Λ (relativeTorus Λ ^ Q.freeArity * RelRES.classOf Q.residueFamily))

/-- On a piece, the bounded Euler weight times the residue class realizes to the Euler characteristic of
the support (over the base of the Puiseux ambient) times the realized residue factor. -/
theorem realize_eulerWeight (Q : LabelledLatticePiece X) :
    RS.ofK0 (labelSpace e) (RelRES.realize Λ
      (eulerWeight Λ .bounded _ Q.gamma * RelRES.classOf Q.residueFamily)) =
      ((chi ambient Q.support Q.support_definable : ℤ) : Rloc) • Q.realizedFactor := by
  have hc : chi ambient Q.support Q.support_definable = gammaEuler small_S .bounded Q.gamma :=
    chi_eq_gammaEuler_bounded Q.gamma Q.support_definable Q.gamma_bounded
  rw [hc, eulerWeight, mul_assoc,
    ← zsmul_eq_mul, map_zsmul, map_zsmul, realizedFactor, Int.cast_smul_eq_zsmul]

end LabelledLatticePiece

/-- A labelled lattice decomposition, as a relative decomposition. -/
def LabelledLatticeDecomposition.toRelative (D : LabelledLatticeDecomposition X) :
    RelativeDecomposition X where
  size := D.size
  pieces i := (D.pieces i).toRelativeProductPiece
  disjoint := D.disjoint
  cover := D.cover

/-- **The bounded value on a labelled lattice decomposition**: the realization of the bounded evaluation
is the sum over the pieces of the Euler characteristic of the support times the realized residue
factor. -/
theorem realize_evalB_eq_sum (hX : IsTotallyFinite X) (D : LabelledLatticeDecomposition X) :
    RS.ofK0 (labelSpace e) (RelRES.realize Λ (evalB X hX)) =
      ∑ ν : Fin D.size, ((chi ambient (D.pieces ν).support (D.pieces ν).support_definable : ℤ) : Rloc) •
        (D.pieces ν).realizedFactor := by
  rw [evalB_eq hX D.toRelative, map_sum, map_sum]
  exact Finset.sum_congr rfl fun ν _ => (D.pieces ν).realize_eulerWeight

end Pieces

/-! ### The labelled object of a measured RV object -/

section Measured

open DiamondIntegral.Section7.ChartOfMeasured (chartOf chartOf_bounded)

variable {e n : ℕ} {Λ : ResidueLabels e}

/-- **The labelled RV object of a measured RV object** over the real base of the ground: the native
object of its chart, with structural map the measured value map and with residue labels in its last `e`
coordinates. -/
def measuredLabelled (U : DiamondIntegral.Section6.MeasuredRVObject (M := 𝕌) (ambient.G.real : Set 𝕌) n)
    (he : e ≤ U.object.arity)
    (hTail : ∀ t ∈ U.object.domain.carrier, t ∘ rvTailIndex he ∈ Λ.carrier) :
    LabelledRVObject Λ.toGammaGroundDefSet n :=
  labelNativeObject U (rvTailIndex he) fun u => hTail u.val ((nativeObject_domain U).le u.property)

variable (U : DiamondIntegral.Section6.MeasuredRVObject (M := 𝕌) (ambient.G.real : Set 𝕌) n)
  (he : e ≤ U.object.arity) (hTail : ∀ t ∈ U.object.domain.carrier, t ∘ rvTailIndex he ∈ Λ.carrier)

/-- The labelled object of a measured RV object has the domain of the measured object. -/
theorem measuredLabelled_domain :
    (measuredLabelled U he hTail).domain.carrier = U.object.domain.carrier :=
  nativeObject_domain U

/-- The labels of the labelled object of a measured RV object are its last coordinates. -/
theorem measuredLabelled_label (u : (measuredLabelled U he hTail).domain) :
    ((measuredLabelled U he hTail).label u).val = u.val ∘ rvTailIndex he :=
  rfl

/-- The labelled object of a measured RV object is totally finite. -/
theorem measuredLabelled_totallyFinite : IsTotallyFinite (measuredLabelled U he hTail) :=
  (nativeObject U).finite

/-- The labelled object of a doubly bounded measured RV object is doubly bounded. -/
theorem measuredLabelled_doublyBounded (hU : U.doublyBounded) :
    (measuredLabelled U he hTail).doublyBounded :=
  labelNativeObject_doublyBounded hU _ _

/-- The labelled object of a doubly bounded measured RV object has a labelled lattice decomposition. -/
theorem exists_labelledLatticeDecomposition_measured (hU : U.doublyBounded) :
    Nonempty (LabelledLatticeDecomposition (measuredLabelled U he hTail)) :=
  exists_labelledLatticeDecomposition _ (measuredLabelled_doublyBounded U he hTail hU)
    (measuredLabelled_totallyFinite U he hTail) he (measuredLabelled_label U he hTail)

/-- **The coefficient formula for a labelled lattice decomposition.** For every `m ≥ 1`, the relative
`η h_m` of the chart of `U`, with the last `e` coordinates as labels, is the sum over the pieces of `D` of
the coefficient of degree `m` of the graph series of the piece (its support, with the form-one weight and
the domain values as graph map) times its realized residue factor. The formula holds when the form of `U`
is one (the weight of the graph map is the product of the structural values, while the corrected weight of
the chart also contains the form); for a general form it is false. -/
def RelZetaGraphFormula (hU : U.doublyBounded)
    (D : LabelledLatticeDecomposition (measuredLabelled U he hTail)) : Prop :=
  ∀ m : ℕ+, hmOver ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU) m (rvTailIndex he) =
    ∑ ν : Fin D.size, PowerSeries.coeff (m : ℕ)
      (graphSeries ambient Lunit (D.pieces ν).support (D.pieces ν).graphData) • (D.pieces ν).realizedFactor

/-- **The limit of the relative zeta series** of a doubly bounded measured RV object with residue labels in
its last coordinates, given the coefficient formula (which holds when the form is one) for a labelled lattice
decomposition: the series has a limit at infinity, and the limit is minus the realization over the labels
of the bounded value of its labelled object. -/
theorem relZeta_hasLimitM_of_graphFormula (hU : U.doublyBounded)
    (D : LabelledLatticeDecomposition (measuredLabelled U he hTail))
    (hD : RelZetaGraphFormula U he hTail hU D) :
    HasLimitM Lunit (relZeta ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU) (rvTailIndex he))
      (-RS.ofK0 (labelSpace e) (RelRES.realize Λ
        (evalB (measuredLabelled U he hTail) (measuredLabelled_totallyFinite U he hTail)))) := by
  have hsum := HasLimitM.finset_sum (A := Lunit) (Finset.univ : Finset (Fin D.size)) (fun ν _ =>
    hasLimitM_graphSeries_smul ambient (D.pieces ν).support (D.pieces ν).support_definable
      (D.pieces ν).gamma_bounded.choose (D.pieces ν).gamma_bounded.choose_spec
      (D.pieces ν).graphData (D.pieces ν).graphData_definable (D.pieces ν).realizedFactor)
  refine (hsum.congr_series fun m => ?_).congr_value ?_
  · by_cases hm : m = 0
    · subst hm
      simp only [relZeta_zero, graphSeries_coeff_zero, zero_smul, Finset.sum_const_zero]
    · have h := hD ⟨m, Nat.pos_of_ne_zero hm⟩
      simp only [relZeta, hm, ↓reduceDIte]
      exact h.symm
  · rw [realize_evalB_eq_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ => neg_smul _ _

/-- The bounded volume of a VF object whose integral is the class of a totally finite labelled RV object
is the realization of the bounded value of that object. -/
theorem labelledVolB_eq_realize_evalB {k : ℕ} (A : LabelledVFObject Λ.toGammaGroundDefSet)
    (X : LabelledRVObject Λ.toGammaGroundDefSet k) (hX : IsTotallyFinite X)
    (hA : integral A = labelledClass X) :
    labelledVolB A = RelRES.realize Λ (evalB X hX) := by
  rw [labelledVolB, hA, evalBMod_labelledClass_of_totallyFinite X hX]

/-- **The limit as a labelled bounded volume**: under the coefficient formula, the relative zeta series
has the limit `-Vol_b` of any labelled VF object whose integral is the class of the labelled object of
`U`. -/
theorem relZeta_hasLimitM_labelledVolB_of_graphFormula (hU : U.doublyBounded)
    (D : LabelledLatticeDecomposition (measuredLabelled U he hTail))
    (hD : RelZetaGraphFormula U he hTail hU D) (A : LabelledVFObject Λ.toGammaGroundDefSet)
    (hA : integral A = labelledClass (measuredLabelled U he hTail)) :
    HasLimitM Lunit (relZeta ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU) (rvTailIndex he))
      (-RS.ofK0 (labelSpace e) (labelledVolB A)) := by
  rw [labelledVolB_eq_realize_evalB A _ (measuredLabelled_totallyFinite U he hTail) hA]
  exact relZeta_hasLimitM_of_graphFormula U he hTail hU D hD

/-- The bounded volume of the lift of a totally finite labelled RV object is the realization of its
bounded value. -/
theorem labelledVolB_liftObject {k : ℕ} (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (hX : IsTotallyFinite X) : labelledVolB (X.liftObject hX) = RelRES.realize Λ (evalB X hX) :=
  labelledVolB_eq_realize_evalB _ X hX (integral_liftObject X hX)

/-- **The limit as the bounded volume of the lift**: under the coefficient formula, the relative zeta
series of `U` has the limit `-Vol_b` of the labelled lift of the labelled object of `U`. -/
theorem relZeta_hasLimitM_labelledVolB_lift_of_graphFormula (hU : U.doublyBounded)
    (D : LabelledLatticeDecomposition (measuredLabelled U he hTail))
    (hD : RelZetaGraphFormula U he hTail hU D) :
    HasLimitM Lunit (relZeta ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU) (rvTailIndex he))
      (-RS.ofK0 (labelSpace e) (labelledVolB
        ((measuredLabelled U he hTail).liftObject (measuredLabelled_totallyFinite U he hTail)))) :=
  relZeta_hasLimitM_labelledVolB_of_graphFormula U he hTail hU D hD _
    (integral_liftObject _ (measuredLabelled_totallyFinite U he hTail))

/-- **Regression to the point**: under the coefficient formula, pushing the relative limit to the point
gives the absolute limit `-Θ 𝔼^◇` of Theorem 8.11, when the label coordinates of the concrete points of
the chart have value zero or are zero. -/
theorem relZeta_limit_push_point_of_graphFormula (hU : U.doublyBounded)
    (D : LabelledLatticeDecomposition (measuredLabelled U he hTail))
    (hD : RelZetaGraphFormula U he hTail hU D)
    (hl : ∀ x : Fin (chartOf ambient.hc U).arity → CanonicalRV.RVSort Carrier,
      (fun i => ambient.e (x i).val) ∈ (chartOf ambient.hc U).domain →
        ∀ i, valuePatternWeights (valuePattern x) (rvTailIndex he i) = 0) :
    RS.push (Rel.toPt (labelSpace e)).map (-RS.ofK0 (labelSpace e) (RelRES.realize Λ
        (evalB (measuredLabelled U he hTail) (measuredLabelled_totallyFinite U he hTail)))) =
      (-(algebraMap EquivariantVariety.ModifiedRing Rloc (theta ambient (Ediamond ambient
        (RVBoundedRing.objectClass (bdd ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU))))))) •
          RS.cls (Rel.toPt pt) :=
  HasLimitM.unique ((relZeta_hasLimitM_of_graphFormula U he hTail hU D hD).map
    (RS.push (Rel.toPt (labelSpace e)).map))
    (relZeta_push_point_hasLimitM ambient _ _ (rvTailIndex he) hl)

/-- **Regression with an empty label block**: under the coefficient formula, with no labels, the pushed
relative limit is the absolute limit `-Θ 𝔼^◇` of Theorem 8.11. -/
theorem relZeta_limit_push_point_of_graphFormula_empty {Λ₀ : ResidueLabels 0}
    (U : DiamondIntegral.Section6.MeasuredRVObject (M := 𝕌) (ambient.G.real : Set 𝕌) n)
    (he : 0 ≤ U.object.arity)
    (hTail : ∀ t ∈ U.object.domain.carrier, t ∘ rvTailIndex he ∈ Λ₀.carrier) (hU : U.doublyBounded)
    (D : LabelledLatticeDecomposition (measuredLabelled U he hTail))
    (hD : RelZetaGraphFormula U he hTail hU D) :
    RS.push (Rel.toPt (labelSpace 0)).map (-RS.ofK0 (labelSpace 0) (RelRES.realize Λ₀
        (evalB (measuredLabelled U he hTail) (measuredLabelled_totallyFinite U he hTail)))) =
      (-(algebraMap EquivariantVariety.ModifiedRing Rloc (theta ambient (Ediamond ambient
        (RVBoundedRing.objectClass (bdd ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU))))))) •
          RS.cls (Rel.toPt pt) :=
  relZeta_limit_push_point_of_graphFormula U he hTail hU D hD fun _ _ i => i.elim0

end Measured

end MotivicDuality.Section2
