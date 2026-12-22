import MotivicDualitySection2.NearbyJetTrace
import MotivicDualitySection2.NearbyLimitFormula
import MotivicDualitySection2.NearbyTubeStrata

/-! # Comparison of the nearby class and the bounded tube volume -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry
open scoped AlgebraicGeometry BigOperators
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section6 (rvTailIndex rvTailIndex_comp)
open DiamondIntegral.Section6.DiamondSurjectivity (liftDataObject liftDataObject_doublyBounded)
open DiamondIntegral.Section7.ChartOfMeasured (chartOf chartOf_bounded)
open DiamondIntegral.Section8.Closed (ambient ValueGroup compatible base_nontrivial_value)
open DiamondIntegral.Section8.Hm DiamondIntegral.Section8.Truncation
open Labelled

attribute [local instance] ImmersedPresentation.finite

variable {X : Object} {hX : TrivialAction X} {f : Γ(X.scheme, ⊤)}
variable {a : AffineCoordinates X} {c : ResidueChart (nearbyZero hX f)}
variable {hc : c.cover = nearbyZeroCoordinates hX f a} {d : ℕ}

local instance nearbyComparisonChartImmersion (j : c.pres.index) : IsImmersion (c.emb j).hom :=
  c.emb_immersion j

private def nearbyTraceSeries {j : c.pres.index}
    (T : NearbyTubeStratification hX f a c hc (d + 1) j)
    (k : NearbyTubeStratumIndex hX f a c hc (d + 1) j) (n : ℕ) : RS (nearbyZero hX f) :=
  if hn : n = 0 then 0 else nearbyJetTraceStratumClass T k ⟨n, Nat.pos_of_ne_zero hn⟩

private theorem nearbyTraceSeries_hasLimit {j : c.pres.index}
    (T : NearbyTubeStratification hX f a c hc (d + 1) j)
    (k : NearbyTubeStratumIndex hX f a c hc (d + 1) j) :
    HasLimitM Lunit (nearbyTraceSeries T k)
      (-RS.push (c.pres.inclusion j) (RS.restrict (c.emb j)
        (RS.ofK0 _ (labelledVolB (T.graph k))))) := by
  obtain ⟨ω, hω, ⟨L⟩⟩ := exists_liftData ambient ValueGroup compatible base_nontrivial_value (T.diamond k)
  let U := liftDataObject L
  let Y := nearbyStrataContracted (T.graph k) (T.graph_proper k) L
  have hLift := chain_rv_le ambient ValueGroup L.special
  have hLabels : c.dim j ≤ (T.diamond k).labels := Nat.le_add_left _ _
  have he : c.dim j ≤ U.object.arity := hLabels.trans hLift
  have hIndex : nearbyStrataLiftLabelBlock (T.graph k) (T.graph_proper k) L = rvTailIndex he :=
    funext (rvTailIndex_comp hLabels hLift)
  have hTail : ∀ t ∈ U.object.domain.carrier, t ∘ rvTailIndex he ∈ (c.labels j).carrier := by
    intro t ht
    let u : Y.domain := ⟨t, (nearbyStrataContracted_domain (T.graph k) (T.graph_proper k) L).ge ht⟩
    have hLabel := (nearbyStrataContracted_coordinates (T.graph k) (T.graph_proper k) L u).2
    rw [hIndex] at hLabel
    exact hLabel ▸ (Y.label u).property
  have hContracted : Y = measuredLabelled U he hTail := by
    unfold Y nearbyStrataContracted measuredLabelled
    congr 1
  have hIntegral : integral (T.graph k) = labelledClass (measuredLabelled U he hTail) :=
    (nearbyStrataContracted_integral (T.graph k) (T.graph_proper k) L).trans
      (congrArg labelledClass hContracted)
  have hU : U.doublyBounded := liftDataObject_doublyBounded L
  have hForm := lift_form_one ambient ValueGroup (T.diamond k) (T.diamond_form k) ω hω L
  have hLimit := relZeta_hasLimitM_labelledVolB_of_integral U he hTail hU hForm (T.graph k) hIntegral
  have hTransport := hLimit.map ((RS.push (c.pres.inclusion j)).comp (RS.restrict (c.emb j)))
  refine (hTransport.congr_series ?_).congr_value ?_
  · intro n
    by_cases hn : n = 0
    · subst n
      simp [nearbyTraceSeries, relZeta_zero]
    · let m : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
      change RS.push (c.pres.inclusion j) (RS.restrict (c.emb j)
        (relZeta ambient (chartOf ambient.hc U) (chartOf_bounded ambient.hc U hU) (rvTailIndex he) m)) = _
      rw [relZeta_pnat, nearbyTraceSeries, dite_eq_right hn,
        nearbyJetTraceStratumClass_measuredLift m T k hω L]
      rw [show rvTailIndex hLift ∘ T.labelBlock k = rvTailIndex he from hIndex]
  · simp only [map_neg, LinearMap.comp_apply]

private theorem nearbyComparison_succ [SmoothOfRelativeDimension (d + 1) X.toC] :
    Prop23FirstFormula X hX f (d + 1) := by
  intro P hP g a c hc
  let T (j : c.pres.index) := nearbyTubeStratification hX f a c hc (d + 1) j
  have hLimit := HasLimitM.finset_sum Finset.univ (fun j _ =>
    HasLimitM.finset_sum Finset.univ (fun k _ => nearbyTraceSeries_hasLimit (T j) k))
  refine (hLimit.congr_series ?_).congr_value ?_
  · intro n
    by_cases hn : n = 0
    · subst n
      simp [nearbyTraceSeries, zetaCoeff]
    · let m : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
      calc
        (∑ j, ∑ k, nearbyTraceSeries (T j) k n) = ∑ j, ∑ k, nearbyJetTraceStratumClass (T j) k m := by
          simp only [nearbyTraceSeries, dite_eq_right hn, m]
        _ = Linv (n * (d + 1)) • RS.ofK0 _ (arcClass hX P hP f g m) :=
          nearbyTube_jetTrace (a := a) (c := c) (hc := hc) m P hP g
        _ = zetaCoeff hX P hP f g (d + 1) n := by
          simp only [zetaCoeff, dite_eq_right hn, Linv, Units.val_pow_eq_pow_val, m]
  · rw [nearbyTube_volB_eq_sum_strata T]
    simp only [map_sum, ← Finset.sum_neg_distrib, RS.restrict_ofK0, RS.push_ofK0]

/-- The normalized arc zeta series has limit equal to minus the bounded volume of the nearby tube. -/
theorem prop23FirstFormula (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (d : ℕ)
    [SmoothOfRelativeDimension d X.toC] : Prop23FirstFormula X hX f d := by
  cases d with
  | zero => exact prop23FirstFormula_dim_zero hX f
  | succ d => exact nearbyComparison_succ

/-- The nearby class defined by the arc zeta series equals the bounded volume of the nearby tube. -/
theorem prop23_psi (hX : TrivialAction X) (P : TubePresentation X) (hP : ∀ α i, P.b α i = 0)
    (f : Γ(X.scheme, ⊤)) (g : ArcPolynomialRepresentatives P f) (d : ℕ)
    [SmoothOfRelativeDimension d X.toC]
    (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f))
    (hc : c.cover = nearbyZeroCoordinates hX f a)
    (h : ∃ v, HasLimitM Lunit (zetaCoeff hX P hP f g d) v) :
    psi hX P hP f g d h = RS.ofK0 _ (volB c (KVF.cls (nearbyTube hX f a c hc))) := by
  have hLimit := prop23FirstFormula hX f d P hP g a c hc
  rw [psi, HasLimitM.unique h.choose_spec hLimit, neg_neg]

end MotivicDuality.Section2
