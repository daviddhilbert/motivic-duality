import MotivicDualitySection7.ThickStrata
import MotivicDualitySection7.UniformDecomposition

/-!
# Proposition 7.4: the cyclic tube formula

`Vol_{log,S}(C_m) = a^d P ψ_f` for `m` divisible by the integer of Lemma 7.2. This file first reduces it to the thickened tube:
`Vol_{log,S}(B_m) = a Vol_{log,S}(C_m)` (`B_m ≅ C_m × (1 + 𝔪)`), and `Vol_{log,S}(A_f) = a^d ψ_f` (bounded of degree `d`), so the
formula follows from `Vol_{log,S}(B_m) = a P Vol_{log,S}(A_f)`, the product formula (7.10), after cancelling the unit `a`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section7

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.GammaCells (qpow)
open DiamondIntegral.Section8.PuiseuxValues (uniformizerValue)
open DiamondIntegral.Section8.Closed (ambient)

attribute [local instance] ImmersedPresentation.finite

local instance cyclicVolumeChartImmersion {S : Object} (c : ResidueChart S) (j : c.pres.index) :
    IsImmersion (c.emb j).hom :=
  c.emb_immersion j

section Reduction

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) {d : ℕ} [SmoothOfRelativeDimension d X.toC]
variable (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a)

/-- The refined volume of the nearby tube: `Vol_{log,S}(A_f) = a^d ψ_f`. -/
theorem volLog_nearbyTube :
    volLog c (KVF.cls (nearbyTube hX f a c hc)) = CoeffAlg.a Lunit ^ d • RefinedModule.of Lunit (nearbyClass hX f) := by
  rw [volLog_of_boundedOfDegree (nearbyTube_bounded (d := d) hX f a c hc), nearbyClass_eq hX f a c hc]

/-- (7.10) gives Proposition 7.4: from `Vol_{log,S}(B_m) = a P Vol_{log,S}(A_f)`, `Vol_{log,S}(C_m) = a^d P ψ_f`. -/
theorem volLog_cyclicTubeSet_of_thick (m : ℕ+)
    (h : volLog c (KVF.cls (thickTubeSet hX f a c hc m)) =
      (CoeffAlg.a Lunit * CoeffAlg.P Lunit) • volLog c (KVF.cls (nearbyTube hX f a c hc))) :
    volLog c (KVF.cls (cyclicTubeSet hX f a c hc m)) =
      CoeffAlg.a Lunit ^ d • CoeffAlg.P Lunit • RefinedModule.of Lunit (nearbyClass hX f) := by
  rw [volLog_thickTubeSet, volLog_nearbyTube hX f (d := d) a c hc] at h
  have hu : IsUnit (CoeffAlg.a Lunit) := (CoeffAlg.aUnit Lunit).isUnit
  apply hu.smul_left_cancel.mp
  rw [h, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

omit [SmoothOfRelativeDimension d X.toC] in
/-- The product formula (7.10) from the stratum-by-stratum identity of refined values: if on every stratum the joint object has
`a P` times the refined value of the object at `t`, then `Vol_{log,S}(B_m) = a P Vol_{log,S}(A_f)`. -/
theorem volLog_thick_of_joint (m : ℕ+) (T : ∀ j, NearbyTubeStratification hX f a c hc d j)
    (h : ∀ j k, logEval (c.labels j) (labelledClass (jointObject hX f a c hc j (T j) k m)) =
      (CoeffAlg.a Lunit * CoeffAlg.P Lunit) • logEval (c.labels j) (labelledClass (baseObject hX f a c hc j (T j) k))) :
    volLog c (KVF.cls (thickTubeSet hX f a c hc m)) =
      (CoeffAlg.a Lunit * CoeffAlg.P Lunit) • volLog c (KVF.cls (nearbyTube hX f a c hc)) := by
  rw [volLog_thickTubeSet_strata hX f a c hc m T, volLog_nearbyTube_strata hX f a c hc T, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul, Finset.smul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => h j k)

omit [SmoothOfRelativeDimension d X.toC] in
/-- The bounded value of a stratum from any relative decomposition: `Σ_ν χ_b(P_ν) (𝕃 - 1)^{ℓ_ν} [V_ν]`. -/
theorem eb_logEval_baseObject (j : c.pres.index) (T : NearbyTubeStratification hX f a c hc d j) (k)
    (D : RelativeDecomposition (baseObject hX f a c hc j T k)) :
    RefinedModule.eb Lunit _ (logEval (c.labels j) (labelledClass (baseObject hX f a c hc j T k))) =
      ∑ i : Fin D.size, ((gammaEuler small_S .bounded (D.pieces i).gamma : Rloc) *
          ((Lunit : Rloc) - 1) ^ (D.pieces i).freeArity) •
        RS.ofK0 _ (residueCls (D.pieces i).residue (D.pieces i).label) := by
  rw [logEval_decomposition (baseObject_totallyFinite hX f a c hc j T k) D, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RefinedModule.eb_smul, RefinedModule.eb_apply, RefinedModule.of_re, map_mul, map_pow, CoeffAlg.eb_a, one_pow,
    one_mul, eb_gammaWeight]

/-- (7.6): the nearby class from the decompositions of the strata at `t`: `ψ_f = Σ_ν [V_ν → S] c^{ℓ_ν} χ_b(P_ν)`, the residue
classes pushed from the residue pieces to `S`. The residue varieties may be singular; no smoothness is used. -/
theorem eq_7_6 (T : ∀ j, NearbyTubeStratification hX f a c hc d j)
    (D : ∀ j k, RelativeDecomposition (baseObject hX f a c hc j (T j) k)) :
    nearbyClass hX f = ∑ j, (RS.push (c.pres.inclusion j) ∘ₗ RS.restrict (c.emb j))
      (∑ k, ∑ i : Fin (D j k).size, ((gammaEuler small_S .bounded ((D j k).pieces i).gamma : Rloc) *
          ((Lunit : Rloc) - 1) ^ ((D j k).pieces i).freeArity) •
        RS.ofK0 _ (residueCls ((D j k).pieces i).residue ((D j k).pieces i).label)) := by
  have h := (volLog_nearbyTube hX f (d := d) a c hc).symm.trans (volLog_nearbyTube_strata hX f a c hc T)
  have h' := congrArg (RefinedModule.eb Lunit (RS (nearbyZero hX f))) h
  rw [RefinedModule.eb_smul, RefinedModule.eb_apply, RefinedModule.of_re, map_pow, CoeffAlg.eb_a, one_pow,
    one_smul] at h'
  rw [h', map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RefinedModule.eb_map, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact eb_logEval_baseObject hX f a c hc j (T j) k (D j k)

/-- Proposition 7.4 on an adapted chart, from the per-stratum identities: one `N` for all strata of all residue pieces (the product of
theirs), and for every `m` divisible by it, `Vol_{log,S}(C_m) = a^d P ψ_f`. -/
theorem exists_N_cyclicTubeSet (T : ∀ j, NearbyTubeStratification hX f a c hc d j)
    (hjoint : ∀ j k, ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ+, N ∣ (m : ℕ) →
      logEval (c.labels j) (labelledClass (jointObject hX f a c hc j (T j) k m)) =
        (CoeffAlg.a Lunit * CoeffAlg.P Lunit) • logEval (c.labels j) (labelledClass (baseObject hX f a c hc j (T j) k))) :
    ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ+, N ∣ (m : ℕ) →
      volLog c (KVF.cls (cyclicTubeSet hX f a c hc m)) =
        CoeffAlg.a Lunit ^ d • CoeffAlg.P Lunit • RefinedModule.of Lunit (nearbyClass hX f) := by
  choose Nf hpos hN using hjoint
  refine ⟨∏ j, ∏ k, Nf j k, Finset.prod_pos fun j _ => Finset.prod_pos fun k _ => hpos j k, fun m hm => ?_⟩
  apply volLog_cyclicTubeSet_of_thick hX f a c hc m
  apply volLog_thick_of_joint hX f a c hc m T
  intro j k
  apply hN j k m
  exact dvd_trans (dvd_trans (Finset.dvd_prod_of_mem (fun k => Nf j k) (Finset.mem_univ k))
    (Finset.dvd_prod_of_mem (fun j => ∏ k, Nf j k) (Finset.mem_univ j))) hm

end Reduction

section Main

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) {d : ℕ} [hXd : SmoothOfRelativeDimension d X.toC]

/-- **Proposition 7.4** (7.8): there is `N > 0` such that for every `m` divisible by `N` and every residue chart of `X`,
`Vol_{log,S}(C_m) = a^d P ψ_f`, where `C_m` is the part over `S` of the twist of `j_! β_m`. -/
theorem proposition_7_4 : ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ+, N ∣ (m : ℕ) → ∀ c₀ : ResidueChart X,
    volLog (c₀.restrict (nearbyPair hX f).i (nearbyPair hX f).trivial_S) (cyclicTube hX f c₀ m) =
      CoeffAlg.a Lunit ^ d • CoeffAlg.P Lunit • RefinedModule.of Lunit (nearbyClass hX f) := by
  let a := stdCoords (X := X)
  let c := stdNearbyChart hX f
  have hc := stdNearbyChart_cover hX f
  let T (j : c.pres.index) := nearbyTubeStratification hX f a c hc d j
  obtain ⟨N, hN, h⟩ := exists_N_cyclicTubeSet hX f a c hc T
    (fun j k => logEval_jointObject hX f a c hc j (T j) k)
  exact ⟨N, hN, fun m hm c₀ => (volLog_cyclicTube hX f a c hc m c₀).trans (h m hm)⟩

/-- Proposition 7.4 for the geometric evaluation: `Vol_{g,S}(C_m) = 𝕃^{-d} (1 - 𝕃) ψ_f`. -/
theorem proposition_7_4_geometric : ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ+, N ∣ (m : ℕ) → ∀ c₀ : ResidueChart X,
    volG (c₀.restrict (nearbyPair hX f).i (nearbyPair hX f).trivial_S) (cyclicTube hX f c₀ m) =
      ((↑(Lunit⁻¹ ^ d) : Rloc) * (1 - (Lunit : Rloc))) • nearbyClass hX f := by
  obtain ⟨N, hN, h⟩ := proposition_7_4 (d := d) hX f
  refine ⟨N, hN, fun m hm c₀ => ?_⟩
  rw [← eg_volLog, h m hm c₀, RefinedModule.eg_smul, RefinedModule.eg_smul, RefinedModule.eg_of, map_pow,
    CoeffAlg.eg_a, CoeffAlg.eg_P, smul_smul, Units.val_pow_eq_pow_val]

/-- The punctured disc `W_m = {w ≠ 0 : v(w) > -1/m}` of (7.10). -/
def cyclicDisc (m : ℕ+) : VFStarObject S_base :=
  puncturedOpenBall (qpow (uniformizerValue ambient) ((-1 : ℚ) / (m : ℕ))) (smoothTube_qpow_definable _)

theorem volLogAbs_cyclicDisc (m : ℕ+) : volLogAbs (vfClass (cyclicDisc m)) = CoeffAlg.a Lunit * CoeffAlg.P Lunit :=
  volLogAbs_puncturedOpenBall _ _

/-- (7.9) and (7.10): for `m` divisible by the `N` of Lemma 7.2, `Vol_{log,S}(B_m) = Vol_{log,S}(A_f) Vol_log(W_m) = a^{d+1} P ψ_f`,
on any adapted chart. -/
theorem eq_7_9_7_10 (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f))
    (hc : c.cover = nearbyZeroCoordinates hX f a) :
    ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ+, N ∣ (m : ℕ) →
      volLog c (KVF.cls (thickTubeSet hX f a c hc m)) =
          volLogAbs (vfClass (cyclicDisc m)) • volLog c (KVF.cls (nearbyTube hX f a c hc)) ∧
        volLog c (KVF.cls (thickTubeSet hX f a c hc m)) =
          CoeffAlg.a Lunit ^ (d + 1) • CoeffAlg.P Lunit • RefinedModule.of Lunit (nearbyClass hX f) := by
  let T (j : c.pres.index) := nearbyTubeStratification hX f a c hc d j
  have hjoint := fun j k => logEval_jointObject hX f a c hc j (T j) k
  choose Nf hpos hN using hjoint
  refine ⟨∏ j, ∏ k, Nf j k, Finset.prod_pos fun j _ => Finset.prod_pos fun k _ => hpos j k, fun m hm => ?_⟩
  have h := volLog_thick_of_joint hX f a c hc m T (fun j k => hN j k m (dvd_trans (dvd_trans
    (Finset.dvd_prod_of_mem (fun k => Nf j k) (Finset.mem_univ k))
    (Finset.dvd_prod_of_mem (fun j => ∏ k, Nf j k) (Finset.mem_univ j))) hm))
  refine ⟨by rw [h, volLogAbs_cyclicDisc], ?_⟩
  rw [h, volLog_nearbyTube hX f (d := d) a c hc, smul_smul, smul_smul]
  congr 1
  ring

include hXd in
/-- **Proposition 7.5** (7.11), (7.12): for `m` divisible by the `N` of Proposition 7.4, `Λ_F β_m = P ψ_f`, `∂_{X,S} β_m = ψ_f` and
`Λ β_m = (1 - 𝕃) ψ_f`. -/
theorem proposition_7_5 : ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ+, N ∣ (m : ℕ) →
    (nearbyPair hX f).boundaryF (RefinedModule.of Lunit (beta hX f m)) =
        CoeffAlg.P Lunit • RefinedModule.of Lunit (nearbyClass hX f) ∧
      (nearbyPair hX f).boundary (beta hX f m) = nearbyClass hX f ∧
      (nearbyPair hX f).ordinaryBoundary (beta hX f m) = (1 - (Lunit : Rloc)) • nearbyClass hX f := by
  obtain ⟨N, hN, h⟩ := proposition_7_4 (d := d) hX f
  exact ⟨N, hN, fun m hm => boundaries_of_cyclicTube hX f (someChart hX) m (h m hm (someChart hX))⟩

/-- **Theorem 1.1** (1.4): `D_S ψ_f = 𝕃^{1-d} ψ_f`, and `ψ_f ∈ G_{d-1}(S)`. It uses `EquivariantCompactification` through
Theorem 1.2 and Theorem 6.1. -/
theorem theorem_1_1 (hC : EquivariantCompactification) :
    relDuality (nearbyPair hX f).trivial_S (nearbyClass hX f) = (↑(Lunit ^ (1 - (d : ℤ))) : Rloc) • nearbyClass hX f ∧
      nearbyClass hX f ∈ MotivicDuality.Section6.geom (nearbyZero hX f) (d - 1) := by
  obtain ⟨N, hN, h⟩ := proposition_7_4 (d := d) hX f
  exact theorem_1_1_of_cyclicTube hX f hC (someChart hX) ⟨N, hN⟩ (h ⟨N, hN⟩ dvd_rfl (someChart hX))

end Main

end MotivicDuality.Section7
