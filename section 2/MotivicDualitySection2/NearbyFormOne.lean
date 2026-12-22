import MotivicDualitySection2.NearbyChainTruncation
import MotivicDualitySection2.NearbyLiftTrunc
import MotivicDualitySection2.BoundedContraction
import «section 8».Lemma86

/-!
# The relative coefficient of an object with form one

The point-base proof computes `η h_m ∫^◇[A]` for an object `A` of positive degree with constant form `1`
(`zeta_coeff_of_form_one`): a measured lift `U` of `A` is joined to `A` by a special covariant chain, the
chain preserves the normalized truncation classes, and the truncation class of the scaled lift of `U` is
`η h_m [U] · 𝕃^{-mnL}`. Here the same is done over the space of labels, with a block `label` of residue
coordinates of `A` whose values on the concrete points are zero. The absolute left side (`∫^◇[A]` and its
zeta function) is not used: the relative coefficient is the relative class `fullClassOver` of the truncation
of `A`, and it equals the relative `η h_m` of the lift (`hmOver`), with the retained labels.

* `form_one_coeff_over_at`, `form_one_coeff_over`: at any scale, and at scale `0`, the relative class of the
  truncation of `A` is the relative `η h_m` of the chart of any measured lift of `A`.
* `exists_form_one_coeff_over`: a measured lift with this property exists.
* `form_one_coeff_over_indep`: the relative `η h_m` with the retained labels does not depend on the
  measured lift (no condition at scale `0` is needed).
* `trivialGauge_coeff_over`: the same for a proper invariant set with the constant form one.
* Regression: `zeta_coeff_of_form_one_of_over` recovers `zeta_coeff_of_form_one` with an empty label
  block, pushed to the point.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section9
open DiamondIntegral.Section2
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Hm DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section6 (SpecialCovariantChain rvTailIndex MeasuredRVLiftData gammaMapValue
  rawGammaPresentation measuredRVLift_properInvariant)
open DiamondIntegral.Section6.DiamondSurjectivity (liftDataObject liftDataObject_doublyBounded)
open DiamondIntegral.Section7.ChartOfMeasured (chartOf chartOf_bounded)
open Labelled

local instance nearbyFormOneStructure : LRV.Structure Carrier := canonicalInterpret
local instance nearbyFormOneModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

section FormOne

variable (P : PuiseuxAmbient)
variable (Gv : Type) [LinearOrderedCommGroupWithZero Gv] [Valued (VF P.N) Gv]
variable (hv : ∀ x y : VF P.N, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include hv in
/-- **The relative coefficient of an object with form one, at any scale.** Let `A` be an object of positive
degree `k + 1` with constant form `1`, `L` measured lift data of `A`, and `label` a block of residue
coordinates of `A` whose values on the concrete points of `A` are zero. At a scale `S` where the trace of
`A` is invariant at the cutoffs `c`, covered by `Q`, with nonzero labels and integral rational points, the
relative class of the truncation of the trace of `A`, over the labels, is `𝕃^{-m(k+1)S}` times the relative
`η h_m` of the chart of the lift, with the labels retained by the chain of `L`. -/
theorem form_one_coeff_over_at {k e : ℕ}
    (A : DiamondIntegral.Section6.DiamondCategory.VFObject (M := P.N) (P.G.real : Set P.N) (k + 1))
    (hA1 : ∀ p, gammaMapValue A.form p = 1)
    {ω : Map A.carrier (DefSet.univ (rawGammaPresentation (M := P.N)) (P.G.real : Set P.N))}
    (hω : ∀ p, (ω p).val = (A.form p).val) (L : MeasuredRVLiftData (G := Gv) A.carrier ω)
    (m : ℕ+) (label : Fin e → Fin A.labels)
    (hval : ∀ p : (Fin (k + 1) → Ser) × (Fin A.labels → RV), ePoint P p ∈ A.carrier.carrier →
      ∀ i, value (p.2 (label i)) = 0)
    (S : ℕ) (c : Fin (k + 1) → ℕ) (Q : Finset (Fin A.labels → ℤ))
    (hA0 : Invariant m c (mixedSet (strace P S A.carrier)))
    (hQ0 : Covers m Q (mixedSet (strace P S A.carrier)))
    (hnz0 : LabelsNonzero (mixedSet (strace P S A.carrier)))
    (hlow0 : RationalIntegral m (mixedSet (strace P S A.carrier))) :
    fullClassOver m c Q (strace_definableOver P S A.carrier) hA0 hQ0 (Sum.inr ∘ label) =
      Linv ((k + 1) * ((m : ℕ) * S)) • hmOver P (chartOf P.hc (liftDataObject L))
        (chartOf_bounded P.hc _ (liftDataObject_doublyBounded L)) m
        (rvTailIndex (chain_rv_le P Gv L.special) ∘ label) := by
  have hU := liftDataObject_doublyBounded L
  have hform := lift_form_one P Gv A hA1 ω hω L
  have hrs := chain_rv_le P Gv L.special
  have hvalS := labelValues_strace P A.carrier label hval
  have hteq := chain_teq_over P m Gv hv L.special hrs label hvalS
  obtain ⟨L0, b0, hlift⟩ := hmOver_eq_fullClassOver P (liftDataObject L) hU hform m
  have hPB : DiamondIntegral.Section6.ProperInvariant (P.G.real : Set P.N)
      (SpecialTransformations.Section4.rvLift (liftDataObject L).object).carrier :=
    measuredRVLift_properInvariant P.G.model00 P.hc P.G.uncountable P.G.saturated hv _ hU
  have gA := good_of_proper P m Gv hv _ A.proper
  have gB := good_of_proper P m Gv hv _ hPB
  obtain ⟨NA, hNA⟩ := gA.low
  obtain ⟨NB, hNB⟩ := gB.low
  set Lc := max L0 (max NA NB)
  obtain ⟨b2, hb12, hinvA⟩ := invariant_of_good P m gA (S + Lc)
    (fun i => max (bL m c Lc i) (b0 + (m : ℕ) * (S + Lc)))
  obtain ⟨b, hb2, hinvB⟩ := invariant_of_good P m gB (S + Lc) b2
  have hinvA' := invariant_mono m hb2 hinvA
  obtain ⟨QB, hQB⟩ := gB.cov (S + Lc)
  set Qf := Q.filter (fun q => ∀ i, q (label i) = 0)
  have hQf0 : Covers m Qf (mixedSet (strace P S A.carrier)) := covers_filter_labels m hQ0 label (hvalS S)
  have hQfl : ∀ q ∈ Qf, ∀ i, q (label i) = 0 := fun q hq => (Finset.mem_filter.mp hq).2
  have hQf1 : Covers m Qf (mixedSet (strace P (S + Lc) A.carrier)) := by
    have h := covers_scale m (L := Lc) hQf0 hlow0
    rwa [mixedSet_scale_strace] at h
  have hrA := hNA (S + Lc) (by omega)
  have hrB := hNB (S + Lc) (by omega)
  have e1 := hteq (S + Lc) b Qf QB hinvA' hinvB hQf1 hQB hrA hrB
  have hbb : ∀ i, b0 + (m : ℕ) * (S + Lc) ≤ b i := fun i =>
    le_trans (le_max_right _ _) ((hb12 i).trans (hb2 i))
  have e2 := hlift (S + Lc) (by omega) b hbb QB hinvB hQB (rvTailIndex hrs ∘ label)
  have hA1' : Invariant m (bL m c Lc) (mixedSet (strace P (S + Lc) A.carrier)) := by
    have h := invariant_scale m c Lc hA0
    rwa [mixedSet_scale_strace] at h
  have e3 := fullClassOver_strace_shift P m c A.carrier S Lc Qf hA0 hQf0 hnz0 hlow0 hA1' hQf1 label hQfl
  have hbL : ∀ i, bL m c Lc i ≤ b i := fun i => le_trans (le_max_left _ _) ((hb12 i).trans (hb2 i))
  have e4 := fullClassOver_strace_mono P m A.carrier (S + Lc) hbL Qf hA1' hinvA' hQf1 (gA.nz _) label hQfl
  rw [fullClassOver_strace_cover P m A.carrier S c Q Qf hA0 hQ0 hQf0]
  apply Linv_smul_cancel ((k + 1) * ((m : ℕ) * Lc))
  calc Linv ((k + 1) * ((m : ℕ) * Lc)) •
        fullClassOver m c Qf (strace_definableOver P S A.carrier) hA0 hQf0 (Sum.inr ∘ label)
      = fullClassOver m (bL m c Lc) Qf (strace_definableOver P (S + Lc) A.carrier) hA1' hQf1
          (Sum.inr ∘ label) := e3.symm
    _ = fullClassOver m b Qf (strace_definableOver P (S + Lc) A.carrier) hinvA' hQf1 (Sum.inr ∘ label) :=
          e4.symm
    _ = _ := e1
    _ = _ := e2
    _ = _ := by
          rw [smul_smul, ← Linv_add]
          congr 2
          ring

include hv in
/-- **The relative coefficient of an object with form one.** Let `A` be an object of positive degree with
constant form `1`, `L` measured lift data of `A`, and `label` a block of residue coordinates of `A` whose
values on the concrete points of `A` are zero. If the trace of `A` is invariant at the cutoffs `c`, covered
by `Q`, with nonzero labels and integral rational points, the relative class over the labels of the
truncation of the trace of `A` at level `m` is the relative `η h_m` of the chart of the lift, with the labels
retained by the chain of `L`. -/
theorem form_one_coeff_over {k e : ℕ}
    (A : DiamondIntegral.Section6.DiamondCategory.VFObject (M := P.N) (P.G.real : Set P.N) (k + 1))
    (hA1 : ∀ p, gammaMapValue A.form p = 1)
    {ω : Map A.carrier (DefSet.univ (rawGammaPresentation (M := P.N)) (P.G.real : Set P.N))}
    (hω : ∀ p, (ω p).val = (A.form p).val) (L : MeasuredRVLiftData (G := Gv) A.carrier ω)
    (m : ℕ+) (label : Fin e → Fin A.labels)
    (hval : ∀ p : (Fin (k + 1) → Ser) × (Fin A.labels → RV), ePoint P p ∈ A.carrier.carrier →
      ∀ i, value (p.2 (label i)) = 0)
    (c : Fin (k + 1) → ℕ) (Q : Finset (Fin A.labels → ℤ))
    (hA0 : Invariant m c (mixedSet (strace P 0 A.carrier)))
    (hQ0 : Covers m Q (mixedSet (strace P 0 A.carrier)))
    (hnz0 : LabelsNonzero (mixedSet (strace P 0 A.carrier)))
    (hlow0 : RationalIntegral m (mixedSet (strace P 0 A.carrier))) :
    fullClassOver m c Q (strace_definableOver P 0 A.carrier) hA0 hQ0 (Sum.inr ∘ label) =
      hmOver P (chartOf P.hc (liftDataObject L)) (chartOf_bounded P.hc _ (liftDataObject_doublyBounded L)) m
        (rvTailIndex (chain_rv_le P Gv L.special) ∘ label) := by
  rw [form_one_coeff_over_at P Gv hv A hA1 hω L m label hval 0 c Q hA0 hQ0 hnz0 hlow0, mul_zero, mul_zero,
    Linv, pow_zero, one_smul]

variable (hntB : ∃ x : P.G.fieldBase.field, x ≠ 0 ∧ Valued.v x.val ≠ 1)

include hv hntB in
/-- **A measured lift computing the relative coefficient exists**: under the hypotheses of
`form_one_coeff_over`, there are measured lift data of `A`, for a form extending the form of `A`, whose
relative `η h_m` with the retained labels is the relative class of the truncation of `A`. -/
theorem exists_form_one_coeff_over {k e : ℕ}
    (A : DiamondIntegral.Section6.DiamondCategory.VFObject (M := P.N) (P.G.real : Set P.N) (k + 1))
    (hA1 : ∀ p, gammaMapValue A.form p = 1) (m : ℕ+) (label : Fin e → Fin A.labels)
    (hval : ∀ p : (Fin (k + 1) → Ser) × (Fin A.labels → RV), ePoint P p ∈ A.carrier.carrier →
      ∀ i, value (p.2 (label i)) = 0)
    (c : Fin (k + 1) → ℕ) (Q : Finset (Fin A.labels → ℤ))
    (hA0 : Invariant m c (mixedSet (strace P 0 A.carrier)))
    (hQ0 : Covers m Q (mixedSet (strace P 0 A.carrier)))
    (hnz0 : LabelsNonzero (mixedSet (strace P 0 A.carrier)))
    (hlow0 : RationalIntegral m (mixedSet (strace P 0 A.carrier))) :
    ∃ (ω : Map A.carrier (DefSet.univ (rawGammaPresentation (M := P.N)) (P.G.real : Set P.N)))
      (_ : ∀ p, (ω p).val = (A.form p).val) (L : MeasuredRVLiftData (G := Gv) A.carrier ω),
      fullClassOver m c Q (strace_definableOver P 0 A.carrier) hA0 hQ0 (Sum.inr ∘ label) =
        hmOver P (chartOf P.hc (liftDataObject L)) (chartOf_bounded P.hc _ (liftDataObject_doublyBounded L)) m
          (rvTailIndex (chain_rv_le P Gv L.special) ∘ label) := by
  obtain ⟨ω, hω, ⟨L⟩⟩ := exists_liftData P Gv hv hntB A
  exact ⟨ω, hω, L, form_one_coeff_over P Gv hv A hA1 hω L m label hval c Q hA0 hQ0 hnz0 hlow0⟩

omit hntB in
include hv in
/-- **The relative coefficient does not depend on the measured lift.** For an object `A` of positive degree
with constant form `1` and a block `label` of residue coordinates of value zero on the concrete points, any
two measured lifts of `A` have the same relative `η h_m`, each with the labels retained by its chain. No
condition at scale `0` is needed: the comparison is made at a large scale. -/
theorem form_one_coeff_over_indep {k e : ℕ}
    (A : DiamondIntegral.Section6.DiamondCategory.VFObject (M := P.N) (P.G.real : Set P.N) (k + 1))
    (hA1 : ∀ p, gammaMapValue A.form p = 1)
    {ω ω' : Map A.carrier (DefSet.univ (rawGammaPresentation (M := P.N)) (P.G.real : Set P.N))}
    (hω : ∀ p, (ω p).val = (A.form p).val) (hω' : ∀ p, (ω' p).val = (A.form p).val)
    (L : MeasuredRVLiftData (G := Gv) A.carrier ω) (L' : MeasuredRVLiftData (G := Gv) A.carrier ω')
    (m : ℕ+) (label : Fin e → Fin A.labels)
    (hval : ∀ p : (Fin (k + 1) → Ser) × (Fin A.labels → RV), ePoint P p ∈ A.carrier.carrier →
      ∀ i, value (p.2 (label i)) = 0) :
    hmOver P (chartOf P.hc (liftDataObject L)) (chartOf_bounded P.hc _ (liftDataObject_doublyBounded L)) m
        (rvTailIndex (chain_rv_le P Gv L.special) ∘ label) =
      hmOver P (chartOf P.hc (liftDataObject L')) (chartOf_bounded P.hc _ (liftDataObject_doublyBounded L')) m
        (rvTailIndex (chain_rv_le P Gv L'.special) ∘ label) := by
  have gA := good_of_proper P m Gv hv _ A.proper
  obtain ⟨N, hN⟩ := gA.low
  obtain ⟨c, -, hc⟩ := invariant_of_good P m gA N (fun _ => 0)
  obtain ⟨Q, hQ⟩ := gA.cov N
  have e1 := form_one_coeff_over_at P Gv hv A hA1 hω L m label hval N c Q hc hQ (gA.nz N) (hN N le_rfl)
  have e2 := form_one_coeff_over_at P Gv hv A hA1 hω' L' m label hval N c Q hc hQ (gA.nz N) (hN N le_rfl)
  exact Linv_smul_cancel _ (e1.symm.trans e2)

omit hntB in
include hv in
/-- **The relative coefficient of a proper invariant set with the constant form one**: the statement of
`form_one_coeff_over` for the object `trivialGaugeObject` of a proper invariant set of positive degree with
finite RV fibres, and measured lift data for the constant form `1`. -/
theorem trivialGauge_coeff_over {k r e : ℕ}
    (carrier : DefSet (rawMixedSpace (M := P.N) (k + 1) r) (P.G.real : Set P.N))
    (proper : DiamondIntegral.Section6.ProperInvariant (P.G.real : Set P.N) carrier.carrier)
    (finiteRV : ∀ x : Fin (k + 1) → VF P.N, {t | (x, t) ∈ carrier.carrier}.Finite)
    {ω : Map carrier (DefSet.univ (rawGammaPresentation (M := P.N)) (P.G.real : Set P.N))}
    (hω : ∀ p, gammaMapValue ω p = 1) (L : MeasuredRVLiftData (G := Gv) carrier ω)
    (m : ℕ+) (label : Fin e → Fin r)
    (hval : ∀ p : (Fin (k + 1) → Ser) × (Fin r → RV), ePoint P p ∈ carrier.carrier →
      ∀ i, value (p.2 (label i)) = 0)
    (c : Fin (k + 1) → ℕ) (Q : Finset (Fin r → ℤ))
    (hA0 : Invariant m c (mixedSet (strace P 0 carrier)))
    (hQ0 : Covers m Q (mixedSet (strace P 0 carrier)))
    (hnz0 : LabelsNonzero (mixedSet (strace P 0 carrier)))
    (hlow0 : RationalIntegral m (mixedSet (strace P 0 carrier))) :
    fullClassOver m c Q (strace_definableOver P 0 carrier) hA0 hQ0 (Sum.inr ∘ label) =
      hmOver P (chartOf P.hc (liftDataObject L)) (chartOf_bounded P.hc _ (liftDataObject_doublyBounded L)) m
        (rvTailIndex (chain_rv_le P Gv L.special) ∘ label) :=
  form_one_coeff_over P Gv hv (trivialGaugeObject P.hc carrier proper finiteRV)
    (fun p => DiamondIntegral.Section6.gammaOneMap_value P.hc carrier p) (ω := ω) hω L m label hval c Q
    hA0 hQ0 hnz0 hlow0

end FormOne

/-! ### Regression to the point -/

section Regression

open DiamondIntegral.Section7.Theorem726 DiamondIntegral.Section7.DiamondRing

variable (P : PuiseuxAmbient)
variable (Gv : Type) [LinearOrderedCommGroupWithZero Gv] [Valued (VF P.N) Gv]
variable (hv : ∀ x y : VF P.N, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
variable (hntB : ∃ x : P.G.fieldBase.field, x ≠ 0 ∧ Valued.v x.val ≠ 1)

include hv hntB in
/-- **Regression: `zeta_coeff_of_form_one` is `form_one_coeff_over` with an empty label block, pushed to the
point**: for an object `A` of positive degree with constant form `1`, under the hypotheses at scale `0`,
`η h_m ∫^◇[A]` is the normalized class of the truncation of the trace of `A`. -/
theorem zeta_coeff_of_form_one_of_over {k : ℕ}
    (A : DiamondIntegral.Section6.DiamondCategory.VFObject (M := P.N) (P.G.real : Set P.N) (k + 1))
    (hA1 : ∀ p, gammaMapValue A.form p = 1) (m : ℕ+) (c : Fin (k + 1) → ℕ)
    (Q : Finset (Fin A.labels → ℤ))
    (hA0 : Invariant m c (mixedSet (strace P 0 A.carrier)))
    (hQ0 : Covers m Q (mixedSet (strace P 0 A.carrier)))
    (hnz0 : LabelsNonzero (mixedSet (strace P 0 A.carrier)))
    (hlow0 : RationalIntegral m (mixedSet (strace P 0 A.carrier))) :
    PowerSeries.coeff (m : ℕ) (zetaQ P (theorem_7_26_graded Gv P.G.model00 P.hc P.G.uncountable
      P.G.saturated hv P.G.real P.G.small_real (DiamondIntegral.Section8.Hm.base_nontrivial P)
      P.G.fieldBase hntB
      (ringClass Gv P.hc (unitObj Gv P.G.model00 P.hc P.G.uncountable P.G.saturated hv P.G.real
        P.G.small_real (DiamondIntegral.Section8.Hm.base_nontrivial P)) A))) =
      fullClass m c Q (strace_definableOver P 0 A.carrier) hA0 hQ0 := by
  obtain ⟨ω, hω, ⟨L⟩⟩ := exists_liftData P Gv hv hntB A
  rw [integral_lift P Gv hv hntB A ω hω L, zetaQ_quotient]
  unfold zeta
  rw [PowerSeries.coeff_mk]
  have h := form_one_coeff_over P Gv hv A hA1 hω L m (Fin.elim0 : Fin 0 → Fin A.labels)
    (fun _ _ i => i.elim0) c Q hA0 hQ0 hnz0 hlow0
  have h1 := congrArg (fun x => RS.ptEquiv (RS.push (Rel.toPt (labelSpace 0)).map x)) h
  simp only [fullClassOver_push_point m c Q _ hA0 hQ0 _ (fun _ _ i => i.elim0),
    hmOver_push_point P _ _ m _ (fun _ _ i => i.elim0), map_smul, RS.ptEquiv_pt, smul_eq_mul,
    mul_one] at h1
  exact h1.symm

end Regression

end MotivicDuality.Section2
