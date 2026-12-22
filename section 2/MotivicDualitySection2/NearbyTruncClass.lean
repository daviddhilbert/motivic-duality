import MotivicDualitySection2.RelativeRealization
import MotivicDualitySection2.LabeledBijections
import «section 8».TruncFull
import «section 8».TruncClasses
import «section 8».TruncLemma85

/-!
# Truncation classes over the space of labels

The point-base proof values a truncation `A[m;β]` of a set definable over `ℂ((t))` by the normalized
class `Θ([A[m;β]]) [𝔸]^{-mΣβ}` (`fullClass`), and each label pattern `q` of it by the class of its
coefficient set (`truncClass`). Here a block of coordinates of weight zero is kept as a label, and the
classes are taken over the space of labels, in the localized group `RS (labelSpace e)`.

* `forwardLabelValue_push_point_of_weights`, `forwardLabelValue_of_support_weights`: the concrete
  realization over the labels, when the label coordinates have value zero or are zero.
* `forwardLabelValue_descended`: the concrete realization of the descended set of a diagonal
  constructible object is its class over the labels (the relative form of `theta_diagonalRESClass`).
* `fullClassOver`, `truncClassOver`: the relative classes; `fullClassOver_push_point` and
  `truncClassOver_push_point` recover `fullClass` and `truncClass` over the point.
* `fullClassOver_eq_sum`: the full class is the sum of the pattern classes.
* `lemma_8_5_over`, `fullClassOver_cutoff`: increasing the cutoffs does not change the normalized
  classes; the label block is carried along by the restriction of indices.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Hm DiamondIntegral.Section8.Truncation
open Labelled

open private labelPatternClass framedLabelValue forwardLabelValue_eq_sum framedLabelClass_partition
  framedLabelClass_bijection realizationModifiedQuotient from MotivicDualitySection2.RelativeRealization

local instance nearbyTruncStructure : LRV.Structure Carrier := canonicalInterpret
local instance nearbyTruncModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ### The concrete realization with labels of weight zero -/

section Weights

variable {n e : ℕ}

/-- Coordinates supported on a frame of weight zero have value zero or are zero. -/
theorem valuePatternWeights_of_support {q : Fin n → ℚ}
    {A : DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c}} (hS : RationalFrameSupport q A)
    (label : Fin e → Fin n) (hq : ∀ i, q (label i) = 0) :
    ∀ r ∈ A.carrier, ∀ i, valuePatternWeights (valuePattern r) (label i) = 0 := by
  intro r hr i
  unfold valuePatternWeights valuePattern
  rcases hS r hr (label i) with h | h
  · rw [h]
    rfl
  · rw [h, hq i]
    rfl

private theorem nearbyTrunc_patternWeights {A : DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c}}
    {label : Fin e → Fin n} (ha : ∀ r ∈ A.carrier, ∀ i, valuePatternWeights (valuePattern r) (label i) = 0)
    {p : Fin n → WithTop ℚ} (hp : p ∈ actualValuePatterns A) : ∀ i, valuePatternWeights p (label i) = 0 := by
  obtain ⟨u, rfl⟩ := hp
  exact ha u.val u.property

/-- Pushing the concrete realization to a point gives the absolute comparison of its domain, when the
label coordinates have value zero or are zero. -/
theorem forwardLabelValue_push_point_of_weights (A : DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c})
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite) (label : Fin e → Fin n)
    (ha : ∀ r ∈ A.carrier, ∀ i, valuePatternWeights (valuePattern r) (label i) = 0) :
    K0.ptRing (K0.push (Rel.toPt (labelSpace e)).map (forwardLabelValue A hA label)) =
      theta_5_14_concrete (RESDimensionFreeReduction.quotient originalPuiseuxGround
        (resSetClass canonicalInterpret_isCanonical A hA)) := by
  rw [theta_5_14_concrete_mk, rawVarietyComparison_apply, rawRESComparison_resSetClass]
  unfold forwardLabelValue forwardRESValue
  rw [map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hl := nearbyTrunc_patternWeights ha ((actualValuePatterns_finite A hA).mem_toFinset.mp hp)
  simp only [labelPatternClass, framedLabelValue, dite_eq_left hl, valuePatternClass,
    DiagonalConstructible.toVarietyRing_objectClass]
  exact labelCls_push_point _ _ _

/-- If a single rational frame with labels of weight zero supports the whole domain, it computes the
concrete realization. -/
theorem forwardLabelValue_of_support_weights (A : DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c})
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite) (label : Fin e → Fin n)
    (q : Fin n → ℚ) (hlq : ∀ i, q (label i) = 0) (hS : RationalFrameSupport q A) :
    forwardLabelValue A hA label = labelCls (framedObject q A) label hlq := by
  have ha := valuePatternWeights_of_support hS label hlq
  let s := (actualValuePatterns_finite A hA).toFinset
  have hs : actualValuePatterns A ⊆ (s : Set _) :=
    fun _ hp => (actualValuePatterns_finite A hA).mem_toFinset.mpr hp
  have hpw p (hp : p ∈ s) := nearbyTrunc_patternWeights ha
    ((actualValuePatterns_finite A hA).mem_toFinset.mp hp)
  obtain ⟨hd, hc⟩ := canonical_pattern_partition A s hs
  have hpart := (framedLabelClass_partition A (fun p : s => patternPiece A p.val) q label hlq hd hc).trans
    (Finset.sum_coe_sort s fun p => labelCls (framedObject q (patternPiece A p)) label hlq)
  rw [forwardLabelValue_eq_sum A hA label s hs, hpart]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [labelPatternClass, framedLabelValue, dite_eq_left (hpw p hp)]
  exact (framedLabelClass_bijection (patternPiece A p) (patternPiece A p) q (valuePatternWeights p)
    (fun r hr => hS r hr.1) (patternPiece_rationalSupport A p) label label hlq (hpw p hp)
    (DefinableBijection.id _) (fun _ _ => rfl)).symm

private theorem nearbyTrunc_spectrum_congr {k : ℕ} {D E : Set (Fin k → ℂ)}
    (hD : (Set.univ : Set ℂ).Definable Language.ring D) (hE : (Set.univ : Set ℂ).Definable Language.ring E)
    (h : D = E) : complexSpectrumExtension D hD = complexSpectrumExtension E hE := by
  subst h
  rfl

private theorem nearbyTrunc_constructibleCls_congr {B : EquivariantVariety.Object} (Y : Rel B)
    {D E : Set Y.source.scheme} (hD : Topology.IsConstructible D) (hE : Topology.IsConstructible E) (hiD : Y.source.Invariant D)
    (hiE : Y.source.Invariant E) (h : D = E) :
    K0.constructibleCls Y D hD hiD = K0.constructibleCls Y E hE hiE := by
  subst h
  rfl

private theorem nearbyTrunc_labelCls_framed (X : DiagonalConstructible.Object) (label : Fin e → Fin X.arity)
    (he : ∀ i, X.weights (label i) = 0) {A : DefSet (rawRVSpace (M := Carrier) X.arity) {c | baseCarrier c}}
    (h : rationalFramedSet X.weights A = X.domain) :
    labelCls (framedObject X.weights A) label he = labelCls X label he := by
  unfold labelCls
  exact nearbyTrunc_constructibleCls_congr _ _ _ _ _ (nearbyTrunc_spectrum_congr _ _ h)

/-- **The relative form of `theta_diagonalRESClass`.** The concrete realization of the descended set of a
diagonal constructible object is its class over the space of labels. -/
theorem forwardLabelValue_descended (X : DiagonalConstructible.Object) (label : Fin e → Fin X.arity)
    (he : ∀ i, X.weights (label i) = 0) :
    forwardLabelValue (rationalDescendedSet X.weights X.domain X.definable)
      (rationalDescendedSet_finite_values X.weights X.domain X.definable) label = labelCls X label he := by
  rw [forwardLabelValue_of_support_weights _ _ label X.weights he (rationalDescendedSet_support X)]
  exact nearbyTrunc_labelCls_framed X label he (rational_framed_descent X)

end Weights

/-! ### The relative truncation classes -/

variable {n l e : ℕ} (m : ℕ+) (b : Fin n → ℕ) {X : Set (Fin (n + l) → Carrier)}

/-- Label coordinates of weight zero for the pattern `q` have weight zero in the truncation object. -/
theorem truncObject_label_weights {q : Fin l → ℤ} (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    {label : Fin e → Idx b ⊕ Fin l} (hl : ∀ i, stdWt m b q (label i) = 0) :
    ∀ i, (truncObject m b q hX (εt b l)).weights ((εt b l ∘ label) i) = 0 := by
  intro i
  rw [truncObject_weights]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact hl i

/-- **The class of one label pattern over the labels**: the class over `labelSpace e` of the coefficient
set of the pattern `q`, with labels the coordinates `label` of weight zero, times `[𝔸]^{-mΣβ}`. -/
def truncClassOver (q : Fin l → ℤ) (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    (label : Fin e → Idx b ⊕ Fin l) (hl : ∀ i, stdWt m b q (label i) = 0) : RS (labelSpace e) :=
  Linv (∑ i, b i) • RS.ofK0 (labelSpace e)
    (labelCls (truncObject m b q hX (εt b l)) (εt b l ∘ label) (truncObject_label_weights m b hX hl))

/-- **The normalized class of the truncation over the labels**: the concrete realization of the full
truncation set over `labelSpace e`, with labels the coordinates `label`, times `[𝔸]^{-mΣβ}`. -/
def fullClassOver (Q : Finset (Fin l → ℤ)) (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    (hA : Invariant m b (mixedSet X)) (hQ : Covers m Q (mixedSet X)) (label : Fin e → Idx b ⊕ Fin l) :
    RS (labelSpace e) :=
  Linv (∑ i, b i) • RS.ofK0 (labelSpace e)
    (forwardLabelValue (fullTruncDefSet m b Q hX hA hQ) (fullTruncSet_finite_values m b Q hX hA hQ)
      (εt b l ∘ label))

/-- If the label coordinates have weight zero for every pattern of `Q`, the points of the full truncation
set have value zero or zero coordinates there. -/
theorem fullTruncSet_label_weights (Q : Finset (Fin l → ℤ))
    (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X) (hA : Invariant m b (mixedSet X))
    (hQ : Covers m Q (mixedSet X)) (label : Fin e → Idx b ⊕ Fin l)
    (hQl : ∀ q ∈ Q, ∀ i, stdWt m b q (label i) = 0) :
    ∀ r ∈ (fullTruncDefSet m b Q hX hA hQ).carrier, ∀ i,
      valuePatternWeights (valuePattern r) ((εt b l ∘ label) i) = 0 := by
  intro r hr
  have hr' : r ∈ fullTruncSet m b (mixedSet X) := hr
  rw [fullTruncSet_eq_iUnion m b Q hX hA hQ] at hr'
  obtain ⟨q, hq, hrq⟩ := Set.mem_iUnion₂.mp hr'
  exact valuePatternWeights_of_support (rationalDescendedSet_support (truncObject m b q hX (εt b l)))
    (εt b l ∘ label) (truncObject_label_weights m b hX (hQl q hq)) r hrq

/-! ### Regression to the point -/

private theorem nearbyTrunc_push_point (k : ℕ) (x : K0 (labelSpace e)) :
    RS.push (Rel.toPt (labelSpace e)).map (Linv k • RS.ofK0 (labelSpace e) x) =
      (algebraMap EquivariantVariety.ModifiedRing Rloc (K0.ptRing (K0.push (Rel.toPt (labelSpace e)).map x)) *
        Linv k) • RS.cls (Rel.toPt pt) := by
  have h1 : RS.push (Rel.toPt (labelSpace e)).map (RS.ofK0 (labelSpace e) x) =
      RS.ofK0 pt (K0.push (Rel.toPt (labelSpace e)).map x) := RS.push_ofK0 _ x
  have h2 := K0.ptRing_smul_pt (K0.push (Rel.toPt (labelSpace e)).map x)
  rw [map_smul, h1]
  conv_lhs => rw [← h2]
  rw [map_smul, RS.cls, ← RS.algebraMap_smul, smul_smul, mul_comm (Linv k)]

/-- **Over the point, `truncClassOver` is `truncClass`.** -/
theorem truncClassOver_push_point (q : Fin l → ℤ) (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    (label : Fin e → Idx b ⊕ Fin l) (hl : ∀ i, stdWt m b q (label i) = 0) :
    RS.push (Rel.toPt (labelSpace e)).map (truncClassOver m b q hX label hl) =
      truncClass m b q hX • RS.cls (Rel.toPt pt) := by
  have h3 := labelCls_push_point (truncObject m b q hX (εt b l)) (εt b l ∘ label)
    (truncObject_label_weights m b hX hl)
  rw [truncClassOver, nearbyTrunc_push_point, h3, truncClass, dcClass,
    DiagonalConstructible.toVarietyRing_objectClass]
  rfl

/-- **Over the point, `fullClassOver` is `fullClass`**, when the label coordinates have weight zero for
every pattern of `Q`. -/
theorem fullClassOver_push_point (Q : Finset (Fin l → ℤ))
    (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X) (hA : Invariant m b (mixedSet X))
    (hQ : Covers m Q (mixedSet X)) (label : Fin e → Idx b ⊕ Fin l)
    (hQl : ∀ q ∈ Q, ∀ i, stdWt m b q (label i) = 0) :
    RS.push (Rel.toPt (labelSpace e)).map (fullClassOver m b Q hX hA hQ label) =
      fullClass m b Q hX hA hQ • RS.cls (Rel.toPt pt) := by
  have h3 := forwardLabelValue_push_point_of_weights _ (fullTruncSet_finite_values m b Q hX hA hQ)
    (εt b l ∘ label) (fullTruncSet_label_weights m b Q hX hA hQ label hQl)
  rw [fullClassOver, nearbyTrunc_push_point, h3, fullClass]

/-! ### The full class as a sum over label patterns -/

/-- **The relative form of `patternSet_class`.** The concrete realization of the descended set of one label
pattern is the class over the labels of its truncation object. -/
theorem forwardLabelValue_patternSet (q : Fin l → ℤ) (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    (label : Fin e → Idx b ⊕ Fin l) (hl : ∀ i, stdWt m b q (label i) = 0) :
    forwardLabelValue (patternSet m b q hX) (rationalDescendedSet_finite_values _ _ _) (εt b l ∘ label) =
      labelCls (truncObject m b q hX (εt b l)) (εt b l ∘ label) (truncObject_label_weights m b hX hl) :=
  forwardLabelValue_descended _ _ _

/-- The concrete realization of a union of pattern sets is the sum of their realizations, when the labels of
the points are nonzero. -/
theorem forwardLabelValue_union_eq_sum (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    (hA : Invariant m b (mixedSet X)) (hnz : LabelsNonzero (mixedSet X)) (Q₀ : Finset (Fin l → ℤ))
    (L : Fin e → Fin (Kt b l)) :
    forwardLabelValue (unionDefSet m b Q₀ hX) (unionDefSet_finite m b Q₀ hX) L =
      ∑ q ∈ Q₀, forwardLabelValue (patternSet m b q hX) (rationalDescendedSet_finite_values _ _ _) L := by
  induction Q₀ using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    apply forwardLabelValue_empty
    simp [unionDefSet]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    have hdis : ∀ r ∈ (patternSet m b a hX).carrier, r ∉ (unionDefSet m b s hX).carrier := by
      intro r hra hrs
      obtain ⟨q, hq, hrq⟩ := Set.mem_iUnion₂.mp hrs
      have hqa : q ≠ a := fun h => ha (h ▸ hq)
      obtain ⟨j, hj⟩ : ∃ j, q j ≠ a j := by
        by_contra hall
        push Not at hall
        exact hqa (funext hall)
      have h1 := (mem_patternSet m b a hX hA r).mp hra
      have h2 := (mem_patternSet m b q hX hA r).mp hrq
      obtain ⟨p, hp, -, -, hw⟩ := h1.1
      have hlab : taggedRVEquiv (r (εt b l (.inr j))) = p.2 j := congrFun hw (.inr j)
      apply line_disjoint (γ := zlev m (a j)) (δ := zlev m (q j))
        (fun h => hj (zlev_injective m h).symm) (r := taggedRVEquiv (r (εt b l (.inr j))))
      · rw [hlab]
        exact hnz p hp j
      · exact h1.2 j
      · exact h2.2 j
    apply forwardLabelValue_scissor
    · intro r hr
      exact Set.mem_iUnion₂.mpr ⟨a, Finset.mem_insert_self a s, hr⟩
    · ext r
      constructor
      · intro hr
        obtain ⟨q, hq, hrq⟩ := Set.mem_iUnion₂.mp hr
        exact ⟨Set.mem_iUnion₂.mpr ⟨q, Finset.mem_insert_of_mem hq, hrq⟩, fun hra => hdis r hra hr⟩
      · rintro ⟨hr, hra⟩
        obtain ⟨q, hq, hrq⟩ := Set.mem_iUnion₂.mp hr
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact absurd hrq hra
        · exact Set.mem_iUnion₂.mpr ⟨q, hq, hrq⟩

/-- **The full class over the labels is the sum of the pattern classes**, when the labels of the points are
nonzero and the label coordinates have weight zero for every pattern of `Q`. -/
theorem fullClassOver_eq_sum (Q : Finset (Fin l → ℤ))
    (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X) (hA : Invariant m b (mixedSet X))
    (hQ : Covers m Q (mixedSet X)) (hnz : LabelsNonzero (mixedSet X)) (label : Fin e → Idx b ⊕ Fin l)
    (hQl : ∀ q ∈ Q, ∀ i, stdWt m b q (label i) = 0) :
    fullClassOver m b Q hX hA hQ label = ∑ q ∈ Q.attach, truncClassOver m b q.1 hX label (hQl q.1 q.2) := by
  have h1 : forwardLabelValue (fullTruncDefSet m b Q hX hA hQ) (fullTruncSet_finite_values m b Q hX hA hQ)
      (εt b l ∘ label) = forwardLabelValue (unionDefSet m b Q hX) (unionDefSet_finite m b Q hX) (εt b l ∘ label) :=
    forwardLabelValue_congr _ _ _ _ _ (fullTruncSet_eq_iUnion m b Q hX hA hQ)
  rw [fullClassOver, h1, forwardLabelValue_union_eq_sum m b hX hA hnz,
    ← Finset.sum_attach Q (fun q => forwardLabelValue (patternSet m b q hX)
      (rationalDescendedSet_finite_values _ _ _) (εt b l ∘ label)), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [truncClassOver, forwardLabelValue_patternSet m b q.1 hX label (hQl q.1 q.2)]

/-! ### Increasing the cutoffs -/

section Cutoff

variable {b} {b' : Fin n → ℕ} (h : ∀ i, b i ≤ b' i)

/-- The coordinate permutation from the truncation coordinates at the larger cutoffs to the extra
coefficients followed by the truncation coordinates at the smaller cutoffs. -/
def extendPerm : Fin (Kt b' l) ≃ Fin (Fintype.card (Extra b b') + Kt b l) :=
  (εt b' l).symm.trans ((splitEquiv h).trans ((Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (Fintype.equivFin (Extra b b')) (εt b l)).trans finSumFinEquiv)))

/-- An old coordinate, seen among the new ones, is its restriction of indices. -/
theorem splitEquiv_symm_inl (a : Idx b ⊕ Fin l) :
    (splitEquiv h).symm (.inl a) = Sum.map (restrictIdx h) id a := by
  cases a <;> rfl

/-- The permutation sends an old coordinate to its restriction of indices. -/
theorem extendPerm_symm_natAdd (a : Idx b ⊕ Fin l) :
    (extendPerm (l := l) h).symm (Fin.natAdd (Fintype.card (Extra b b')) (εt b l a)) =
      εt b' l (Sum.map (restrictIdx h) id a) := by
  simp only [extendPerm, Equiv.symm_trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_symm,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_apply_apply, Equiv.sumComm_symm, Equiv.sumComm_apply,
    Sum.swap_inr, Equiv.symm_symm]
  rw [splitEquiv_symm_inl]

/-- The restriction of indices keeps the weights. -/
theorem stdWt_map_restrictIdx (q : Fin l → ℤ) (a : Idx b ⊕ Fin l) :
    stdWt m b' q (Sum.map (restrictIdx h) id a) = stdWt m b q a := by
  cases a <;> rfl

/-- The permutation keeps the weights. -/
theorem extendPerm_weights (q : Fin l → ℤ) (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X) :
    ∀ i, (DiagonalConstructible.product
      (DiagonalConstructible.affineSpace (extraWt m (Fintype.equivFin (Extra b b'))))
      (truncObject m b q hX (εt b l))).weights (extendPerm h i) =
        (truncObject m b' q hX (εt b' l)).weights i := by
  intro i
  obtain ⟨a, rfl⟩ := (εt b' l).surjective i
  change (Fin.append (extraWt m (Fintype.equivFin (Extra b b'))) (stdWt m b q ∘ (εt b l).symm))
      (finSumFinEquiv (Equiv.sumCongr (Fintype.equivFin (Extra b b')) (εt b l)
        (Equiv.sumComm _ _ (splitEquiv h ((εt b' l).symm (εt b' l a)))))) =
    stdWt m b' q ((εt b' l).symm (εt b' l a))
  rw [Equiv.symm_apply_apply]
  have ha : a = (splitEquiv h).symm (splitEquiv h a) := (Equiv.symm_apply_apply _ _).symm
  rcases hs : splitEquiv h a with (k | j) | x
  · rw [hs] at ha
    rw [ha, splitEquiv_symm_low]
    simp only [Equiv.sumComm_apply, Sum.swap_inl, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, Fin.append_right, Function.comp_apply, Equiv.symm_apply_apply, stdWt,
      Sum.elim_inl]
    rfl
  · rw [hs] at ha
    rw [ha, splitEquiv_symm_label]
    simp only [Equiv.sumComm_apply, Sum.swap_inl, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, Fin.append_right, Function.comp_apply, Equiv.symm_apply_apply, stdWt,
      Sum.elim_inr]
  · rw [hs] at ha
    rw [ha, splitEquiv_symm_extra]
    simp only [Equiv.sumComm_apply, Sum.swap_inr, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, Fin.append_left, extraWt, stdWt, Sum.elim_inl]
    rw [Equiv.symm_apply_apply]

/-- The permutation identifies the coefficient sets. -/
theorem extendPerm_domain (q : Fin l → ℤ) (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    (hA : Invariant m b (mixedSet X)) :
    ∀ x : Fin (Kt b' l) → ℂ, x ∈ (truncObject m b' q hX (εt b' l)).domain ↔
      x ∘ (extendPerm h).symm ∈ (DiagonalConstructible.product
        (DiagonalConstructible.affineSpace (extraWt m (Fintype.equivFin (Extra b b'))))
        (truncObject m b q hX (εt b l))).domain := by
  intro x
  rw [truncObject_domain]
  change x ∘ εt b' l ∈ coeffSet m b' q (mixedSet X) ↔
    True ∧ (fun j => (x ∘ (extendPerm h).symm) (Fin.natAdd (Fintype.card (Extra b b')) j)) ∈
      (truncObject m b q hX (εt b l)).domain
  rw [truncObject_domain, true_and, coeffSet_extend m h q _ hA]
  simp only [Set.mem_ofPred_eq]
  have he : (fun j => (x ∘ (extendPerm h).symm) (Fin.natAdd (Fintype.card (Extra b b')) j)) ∘ εt b l =
      restrictC h (x ∘ εt b' l) := by
    funext a
    simp only [Function.comp_apply, extendPerm_symm_natAdd]
    cases a with
    | inl k => rfl
    | inr j => rfl
  rw [he]

/-- **The truncation object at the larger cutoffs is an affine space times the one at the smaller
cutoffs**, the affine factor first. -/
def truncObject_affine_iso (q : Fin l → ℤ) (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    (hA : Invariant m b (mixedSet X)) :
    DiagonalConstructible.Iso (truncObject m b' q hX (εt b' l))
      (DiagonalConstructible.product
        (DiagonalConstructible.affineSpace (extraWt m (Fintype.equivFin (Extra b b'))))
        (truncObject m b q hX (εt b l))) :=
  reindexIso _ _ (extendPerm h) (extendPerm_weights m h q hX) (extendPerm_domain m h q hX hA)

/-- **Lemma 8.5 over the labels.** Increasing the cutoffs multiplies the class over the labels by the class
of an affine space and keeps the label block, so the normalized class does not change. -/
theorem lemma_8_5_over (q : Fin l → ℤ) (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    (hA : Invariant m b (mixedSet X)) (label : Fin e → Idx b ⊕ Fin l) (hl : ∀ i, stdWt m b q (label i) = 0) :
    truncClassOver m b' q hX (Sum.map (restrictIdx h) id ∘ label)
        (fun i => (stdWt_map_restrictIdx m h q (label i)).trans (hl i)) =
      truncClassOver m b q hX label hl := by
  have hcard : (∑ i, b' i) = (∑ i, b i) + Fintype.card (Extra b b') := by
    have h1 := card_extend (l := l) h
    rw [card_idx, card_idx] at h1
    omega
  let A := DiagonalConstructible.affineSpace (extraWt m (Fintype.equivFin (Extra b b')))
  let T := truncObject m b q hX (εt b l)
  have hw := truncObject_label_weights m b hX hl
  have hw' := truncObject_label_weights m b' hX (q := q) (label := Sum.map (restrictIdx h) id ∘ label)
    (fun i => (stdWt_map_restrictIdx m h q (label i)).trans (hl i))
  have hf : ∀ (x : (truncObject m b' q hX (εt b' l)).domain) i,
      x.val ((εt b' l ∘ (Sum.map (restrictIdx h) id ∘ label)) i) =
        ((truncObject_affine_iso m h q hX hA).equiv x).val
          ((Fin.natAdd (Fintype.card (Extra b b')) ∘ (εt b l ∘ label)) i) := by
    intro x i
    change _ = x.val ((extendPerm h).symm (Fin.natAdd (Fintype.card (Extra b b')) (εt b l (label i))))
    rw [extendPerm_symm_natAdd]
    rfl
  have key := (labelCls_iso (truncObject_affine_iso m h q hX hA) _
    (Fin.natAdd (Fintype.card (Extra b b')) ∘ (εt b l ∘ label)) hw'
    (fun i => (Fin.append_right A.weights T.weights ((εt b l ∘ label) i)).trans (hw i)) hf).trans
    (labelCls_product A T (εt b l ∘ label) hw)
  have hAff : realizationModifiedQuotient (DiagonalConstructible.geometricValue A) =
      modifiedAffineLineClass ^ Fintype.card (Extra b b') := by
    rw [← dcClass_affineSpace (extraWt m (Fintype.equivFin (Extra b b'))), dcClass,
      DiagonalConstructible.toVarietyRing_objectClass]
    rfl
  rw [truncClassOver, truncClassOver, key, hAff, map_smul, ← RS.algebraMap_smul, smul_smul, map_pow,
    ← Lunit_val, hcard, Linv, Linv, pow_add]
  have hu : (Lunit : Rloc) * ((Lunit⁻¹ : Rlocˣ) : Rloc) = 1 := Units.mul_inv Lunit
  congr 1
  calc _ = ((Lunit⁻¹ : Rlocˣ) : Rloc) ^ (∑ i, b i) *
        ((Lunit : Rloc) * ((Lunit⁻¹ : Rlocˣ) : Rloc)) ^ Fintype.card (Extra b b') := by ring
    _ = _ := by rw [hu, one_pow, mul_one]

/-- **Lemma 8.5 for the full class over the labels**: it does not depend on the cutoffs. -/
theorem fullClassOver_cutoff (Q : Finset (Fin l → ℤ))
    (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X) (hA : Invariant m b (mixedSet X))
    (hQ : Covers m Q (mixedSet X)) (hnz : LabelsNonzero (mixedSet X)) (label : Fin e → Idx b ⊕ Fin l)
    (hQl : ∀ q ∈ Q, ∀ i, stdWt m b q (label i) = 0) :
    fullClassOver m b' Q hX (invariant_mono m h hA) hQ (Sum.map (restrictIdx h) id ∘ label) =
      fullClassOver m b Q hX hA hQ label := by
  have hQl' : ∀ q ∈ Q, ∀ i, stdWt m b' q ((Sum.map (restrictIdx h) id ∘ label) i) = 0 :=
    fun q hq i => (stdWt_map_restrictIdx m h q (label i)).trans (hQl q hq i)
  rw [fullClassOver_eq_sum m b' Q hX _ hQ hnz _ hQl', fullClassOver_eq_sum m b Q hX hA hQ hnz label hQl]
  exact Finset.sum_congr rfl fun q _ => lemma_8_5_over m h q.1 hX hA label (hQl q.1 q.2)

end Cutoff

end MotivicDuality.Section2
