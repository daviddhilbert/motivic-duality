import MotivicDualitySection2.NearbyTruncClass
import MotivicDualitySection2.BaseVolumes
import «section 8».TruncChain

/-!
# Equality of truncation classes over the space of labels

The point-base proof compares the normalized truncation classes of two concrete sets through a
correspondence of their rational integral points (`fullClass_eq_of_correspondence`), and chains such
comparisons along the steps of a covariant chain (`TEq`, `teq_trans`, `teq_of_step`). Here the same is
done for the classes over the space of labels (`fullClassOver`), when the correspondence keeps the label
coordinates.

* `forwardLabelValue_bijection_of_weights`: a label-preserving definable bijection preserves the concrete
  realization, when the label coordinates have value zero or are zero.
* `fullClassOver_eq_of_correspondence`, `fullClassOver_eq_of_thickened`, `fullClassOver_eq_of_ambient`:
  invariance of the relative classes.
* `fullClassOver_scale`, `fullClassOver_strace_shift`: changing the scale multiplies the relative class by
  a power of `[𝔸]⁻¹`, with labels among the residue coordinates.
* `GoodOver`: the bounds of `Good`, with covers of label patterns that vanish on the labels
  (`goodOver_of_values`; `labelValues_of_bijective` carries the needed values along a bijection).
* `TEqOver`: equality of the relative classes at every admissible scale and cutoff, with labels among the
  residue coordinates, and `teqOver_refl`, `teqOver_trans`, `teqOver_of_cofinal`, `teqOver_of_step`.
* Regression: `fullClass_eq_of_fullClassOver_eq`, `teq_of_teqOver` and the absolute statements recovered
  from the relative ones with an empty label block.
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
  framedLabelClass_bijection from MotivicDualitySection2.RelativeRealization

local instance nearbyTruncChainStructure : LRV.Structure Carrier := canonicalInterpret
local instance nearbyTruncChainModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ### Label-preserving bijections with labels of weight zero -/

section Weights

variable {n n' e : ℕ}

private theorem nearbyTruncChain_patternWeights
    {A : DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c}} {label : Fin e → Fin n}
    (ha : ∀ r ∈ A.carrier, ∀ i, valuePatternWeights (valuePattern r) (label i) = 0)
    {p : Fin n → WithTop ℚ} (hp : p ∈ actualValuePatterns A) : ∀ i, valuePatternWeights p (label i) = 0 := by
  obtain ⟨u, rfl⟩ := hp
  exact ha u.val u.property

/-- **A label-preserving definable bijection preserves the concrete realization**, when the label
coordinates have value zero or are zero on both sides. -/
theorem forwardLabelValue_bijection_of_weights (A : DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c})
    (B : DefSet (rawRVSpace (M := Carrier) n') {c | baseCarrier c})
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (hB : (Set.range (fun u : B => fun i => Values.vrv (u.val i))).Finite)
    (label : Fin e → Fin n) (label' : Fin e → Fin n')
    (ha : ∀ r ∈ A.carrier, ∀ i, valuePatternWeights (valuePattern r) (label i) = 0)
    (hb : ∀ r ∈ B.carrier, ∀ i, valuePatternWeights (valuePattern r) (label' i) = 0)
    (f : DefinableBijection A B) (hf : ∀ (u : A) i, u.val (label i) = (f.map u).val (label' i)) :
    forwardLabelValue A hA label = forwardLabelValue B hB label' := by
  let s := (actualValuePatterns_finite A hA).toFinset
  let t := (actualValuePatterns_finite B hB).toFinset
  have hs : actualValuePatterns A ⊆ (s : Set _) :=
    fun _ hp => (actualValuePatterns_finite A hA).mem_toFinset.mpr hp
  have ht : actualValuePatterns B ⊆ (t : Set _) :=
    fun _ hp => (actualValuePatterns_finite B hB).mem_toFinset.mpr hp
  have hps p (hp : p ∈ s) := nearbyTruncChain_patternWeights ha
    ((actualValuePatterns_finite A hA).mem_toFinset.mp hp)
  have hqt q (hq : q ∈ t) := nearbyTruncChain_patternWeights hb
    ((actualValuePatterns_finite B hB).mem_toFinset.mp hq)
  calc
    forwardLabelValue A hA label = ∑ p ∈ s, labelPatternClass A label p :=
      forwardLabelValue_eq_sum A hA label s hs
    _ = ∑ p ∈ s, ∑ q ∈ t, framedLabelValue (rvMapSlice f.map p q) label p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [labelPatternClass, framedLabelValue, dite_eq_left (hps p hp)]
      obtain ⟨hd, hc⟩ := rvMapSlice_partition f.map p t ht
      exact (framedLabelClass_partition (patternPiece A p)
        (fun q : t => rvMapSlice f.map p q.val) _ label (hps p hp) hd hc).trans
        (Finset.sum_coe_sort t fun q =>
          labelCls (framedObject (valuePatternWeights p) (rvMapSlice f.map p q)) label (hps p hp))
    _ = ∑ p ∈ s, ∑ q ∈ t, framedLabelValue (rvSliceImage f.map p q) label' q := by
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
      simp only [framedLabelValue, dite_eq_left (hps p hp), dite_eq_left (hqt q hq)]
      exact framedLabelClass_bijection _ _ _ _ (rvMapSlice_support f.map p q)
        (rvSliceImage_support f.map p q) label label' (hps p hp) (hqt q hq)
        (rvSliceBijection f p q) (fun u l => hf ⟨u.val, rvMapSlice_subset f.map p q u.property⟩ l)
    _ = ∑ q ∈ t, ∑ p ∈ s, framedLabelValue (rvSliceImage f.map p q) label' q := Finset.sum_comm
    _ = ∑ q ∈ t, labelPatternClass B label' q := by
      refine Finset.sum_congr rfl fun q hq => Eq.symm ?_
      simp only [labelPatternClass, framedLabelValue, dite_eq_left (hqt q hq)]
      obtain ⟨hd, hc⟩ := rvSliceImage_partition f q s hs
      exact (framedLabelClass_partition (patternPiece B q)
        (fun p : s => rvSliceImage f.map p.val q) _ label' (hqt q hq) hd hc).trans
        (Finset.sum_coe_sort s fun p =>
          labelCls (framedObject (valuePatternWeights q) (rvSliceImage f.map p q)) label' (hqt q hq))
    _ = forwardLabelValue B hB label' := (forwardLabelValue_eq_sum B hB label' t ht).symm

end Weights

/-! ### Invariance under correspondences -/

section Correspondence

variable {n l l' e : ℕ} (m : ℕ+) (b : Fin n → ℕ)

/-- The relative class depends only on the concrete points of the set, not on the finite cover of label
patterns. -/
theorem fullClassOver_congr {X X' : Set (Fin (n + l) → Carrier)} (h : mixedSet X = mixedSet X')
    (Q Q' : Finset (Fin l → ℤ)) (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    (hX' : DefinableOver {c | baseCarrier c} (mixedSorts n l) X')
    (hA : Invariant m b (mixedSet X)) (hA' : Invariant m b (mixedSet X'))
    (hQ : Covers m Q (mixedSet X)) (hQ' : Covers m Q' (mixedSet X')) (label : Fin e → Idx b ⊕ Fin l) :
    fullClassOver m b Q hX hA hQ label = fullClassOver m b Q' hX' hA' hQ' label := by
  have e1 := forwardLabelValue_congr (fullTruncDefSet m b Q hX hA hQ) (fullTruncDefSet m b Q' hX' hA' hQ')
    (fullTruncSet_finite_values m b Q hX hA hQ) (fullTruncSet_finite_values m b Q' hX' hA' hQ')
    (εt b l ∘ label) (by simp only [fullTruncDefSet, h])
  unfold fullClassOver
  rw [e1]

variable {X : Set (Fin (n + l) → Carrier)} {Y : Set (Fin (n + l') → Carrier)}

/-- **Invariance of the relative truncation classes.** Let `Φ` map the rational integral points of `X`
bijectively onto those of `Y`, such that two points have the same truncation iff their images do, such
that the induced relation on truncations is definable, and such that the label coordinates of the
truncation of a point and of its image agree. Then the classes over the labels agree. -/
theorem fullClassOver_eq_of_correspondence
    (Q : Finset (Fin l → ℤ)) (Q' : Finset (Fin l' → ℤ))
    (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    (hY : DefinableOver {c | baseCarrier c} (mixedSorts n l') Y)
    (hA : Invariant m b (mixedSet X)) (hB : Invariant m b (mixedSet Y))
    (hQ : Covers m Q (mixedSet X)) (hQ' : Covers m Q' (mixedSet Y))
    (Φ : (Fin n → Ser) × (Fin l → RV) → (Fin n → Ser) × (Fin l' → RV))
    (hmaps : ∀ p ∈ mixedSet X, RI m p → Φ p ∈ mixedSet Y ∧ RI m (Φ p))
    (hsurj : ∀ p' ∈ mixedSet Y, RI m p' → ∃ p ∈ mixedSet X, RI m p ∧ Φ p = p')
    (hresp : ∀ p ∈ mixedSet X, ∀ p' ∈ mixedSet X, RI m p → RI m p' →
      (truncOf m b p = truncOf m b p' ↔ truncOf m b (Φ p) = truncOf m b (Φ p')))
    (hgraph : (rawRVSpace (M := Carrier) (Kt b l)).RelationDefinable (rawRVSpace (M := Carrier) (Kt b l'))
      {c | baseCarrier c} (fun r r' => ∃ p ∈ mixedSet X, RI m p ∧ r = truncOf m b p ∧ r' = truncOf m b (Φ p)))
    (label : Fin e → Idx b ⊕ Fin l) (label' : Fin e → Idx b ⊕ Fin l')
    (hQl : ∀ q ∈ Q, ∀ i, stdWt m b q (label i) = 0) (hQl' : ∀ q ∈ Q', ∀ i, stdWt m b q (label' i) = 0)
    (hlab : ∀ p ∈ mixedSet X, RI m p → ∀ i,
      truncOf m b p (εt b l (label i)) = truncOf m b (Φ p) (εt b l' (label' i))) :
    fullClassOver m b Q hX hA hQ label = fullClassOver m b Q' hY hB hQ' label' := by
  let SX := fullTruncDefSet m b Q hX hA hQ
  let SY := fullTruncDefSet m b Q' hY hB hQ'
  have hpt : ∀ r : SX, ∃ p ∈ mixedSet X, RI m p ∧ r.val = truncOf m b p :=
    fun r => (mem_fullTruncSet_iff m b _ r.val).mp r.property
  choose pt hptX hptRI hptEq using hpt
  let F : SX → SY := fun r => ⟨truncOf m b (Φ (pt r)),
    (mem_fullTruncSet_iff m b _ _).mpr ⟨Φ (pt r), (hmaps _ (hptX r) (hptRI r)).1,
      (hmaps _ (hptX r) (hptRI r)).2, rfl⟩⟩
  have hF : ∀ (r : SX) (p : (Fin n → Ser) × (Fin l → RV)), p ∈ mixedSet X → RI m p →
      r.val = truncOf m b p → (F r).val = truncOf m b (Φ p) := by
    intro r p hp hRI hr
    exact (hresp _ (hptX r) _ hp (hptRI r) hRI).mp ((hptEq r).symm.trans hr)
  let f : Map SX SY := ⟨F, by
    refine (hgraph.congr _ _ ?_)
    intro r r'
    constructor
    · rintro ⟨p, hp, hRI, rfl, rfl⟩
      have hr : truncOf m b p ∈ SX.carrier := (mem_fullTruncSet_iff m b _ _).mpr ⟨p, hp, hRI, rfl⟩
      exact ⟨⟨_, hr⟩, rfl, hF ⟨_, hr⟩ p hp hRI rfl⟩
    · rintro ⟨a, rfl, rfl⟩
      exact ⟨pt a, hptX a, hptRI a, hptEq a, rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro r s hrs
      apply Subtype.ext
      have h1 : (F r).val = (F s).val := congrArg Subtype.val hrs
      rw [hptEq r, hptEq s]
      exact (hresp _ (hptX r) _ (hptX s) (hptRI r) (hptRI s)).mpr h1
    · intro s
      obtain ⟨p', hp', hRI', hs⟩ := (mem_fullTruncSet_iff m b _ s.val).mp s.property
      obtain ⟨p, hp, hRI, rfl⟩ := hsurj p' hp' hRI'
      have hr : truncOf m b p ∈ SX.carrier := (mem_fullTruncSet_iff m b _ _).mpr ⟨p, hp, hRI, rfl⟩
      exact ⟨⟨_, hr⟩, Subtype.ext ((hF ⟨_, hr⟩ p hp hRI rfl).trans hs.symm)⟩
  have hcls := forwardLabelValue_bijection_of_weights SX SY
    (fullTruncSet_finite_values m b Q hX hA hQ) (fullTruncSet_finite_values m b Q' hY hB hQ')
    (εt b l ∘ label) (εt b l' ∘ label')
    (fullTruncSet_label_weights m b Q hX hA hQ label hQl)
    (fullTruncSet_label_weights m b Q' hY hB hQ' label' hQl') ⟨f, hbij⟩ (fun u i => by
      change u.val (εt b l (label i)) = truncOf m b (Φ (pt u)) (εt b l' (label' i))
      rw [hptEq u]
      exact hlab _ (hptX u) (hptRI u) i)
  unfold fullClassOver
  rw [hcls]

/-- **Invariance of the relative truncation classes through a thickened graph.** `W` is a set of pairs,
definable over `ℂ((t))` and `(β, β)`-invariant, containing `(p, Φ p)` for the rational integral points
of `X`, and whose rational integral pairs `(p, p')` have `p ∈ X`, `p' ∈ Y` and `p'[m;β] = (Φ p)[m;β]`;
the truncations of `p` and `Φ p` agree on the label coordinates. -/
theorem fullClassOver_eq_of_thickened
    (Q : Finset (Fin l → ℤ)) (Q' : Finset (Fin l' → ℤ))
    (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    (hY : DefinableOver {c | baseCarrier c} (mixedSorts n l') Y)
    (hA : Invariant m b (mixedSet X)) (hB : Invariant m b (mixedSet Y))
    (hQ : Covers m Q (mixedSet X)) (hQ' : Covers m Q' (mixedSet Y))
    (Φ : (Fin n → Ser) × (Fin l → RV) → (Fin n → Ser) × (Fin l' → RV))
    (hmaps : ∀ p ∈ mixedSet X, RI m p → Φ p ∈ mixedSet Y ∧ RI m (Φ p))
    (hsurj : ∀ p' ∈ mixedSet Y, RI m p' → ∃ p ∈ mixedSet X, RI m p ∧ Φ p = p')
    (hresp : ∀ p ∈ mixedSet X, ∀ p' ∈ mixedSet X, RI m p → RI m p' →
      (truncOf m b p = truncOf m b p' ↔ truncOf m b (Φ p) = truncOf m b (Φ p')))
    (W : Set (Fin ((n + n) + (l + l')) → Carrier))
    (hW : DefinableOver {c | baseCarrier c} (mixedSorts (n + n) (l + l')) W)
    (hWA : Invariant m (Fin.append b b) (mixedSet W))
    (hW1 : ∀ p p', joinP p p' ∈ mixedSet W → RI m p → RI m p' →
      p ∈ mixedSet X ∧ p' ∈ mixedSet Y ∧ truncOf m b p' = truncOf m b (Φ p))
    (hW2 : ∀ p ∈ mixedSet X, RI m p → joinP p (Φ p) ∈ mixedSet W)
    (label : Fin e → Idx b ⊕ Fin l) (label' : Fin e → Idx b ⊕ Fin l')
    (hQl : ∀ q ∈ Q, ∀ i, stdWt m b q (label i) = 0) (hQl' : ∀ q ∈ Q', ∀ i, stdWt m b q (label' i) = 0)
    (hlab : ∀ p ∈ mixedSet X, RI m p → ∀ i,
      truncOf m b p (εt b l (label i)) = truncOf m b (Φ p) (εt b l' (label' i))) :
    fullClassOver m b Q hX hA hQ label = fullClassOver m b Q' hY hB hQ' label' := by
  have hWQ := covers_pairs m hQ hQ' (fun p p' h hp hp' => ⟨(hW1 p p' h hp hp').1, (hW1 p p' h hp hp').2.1⟩)
  refine fullClassOver_eq_of_correspondence m b Q Q' hX hY hA hB hQ hQ' Φ hmaps hsurj hresp
    ((pairTrunc_relation_definable m b _ hW hWA hWQ).congr _ _ fun r r' => ?_) label label' hQl hQl' hlab
  constructor
  · rintro ⟨p, p', hW', hp, hp', rfl, rfl⟩
    exact ⟨p, (hW1 p p' hW' hp hp').1, hp, rfl, (hW1 p p' hW' hp hp').2.2⟩
  · rintro ⟨p, hp, hRI, rfl, rfl⟩
    exact ⟨p, Φ p, hW2 p hp hRI, hRI, (hmaps p hp hRI).2, rfl, rfl⟩

/-- A label pattern that vanishes on residue coordinates gives these coordinates weight zero. -/
theorem stdWt_residueLabel {q : Fin l → ℤ} {label : Fin e → Fin l} (hl : ∀ i, q (label i) = 0) :
    ∀ i, stdWt m b q ((Sum.inr ∘ label) i) = 0 := by
  intro i
  simp [stdWt, zlev, hl i]

/-- Label patterns that vanish on residue coordinates give these coordinates weight zero. -/
theorem stdWt_residueLabels {Q : Finset (Fin l → ℤ)} {label : Fin e → Fin l}
    (hQl : ∀ q ∈ Q, ∀ i, q (label i) = 0) : ∀ q ∈ Q, ∀ i, stdWt m b q ((Sum.inr ∘ label) i) = 0 :=
  fun q hq => stdWt_residueLabel m b (hQl q hq)

/-- The truncation of a concrete point at a residue coordinate is that coordinate. -/
theorem truncOf_residue (p : (Fin n → Ser) × (Fin l → RV)) (j : Fin l) :
    truncOf m b p (εt b l (Sum.inr j)) = rvTag (p.2 j) := by
  simp only [truncOf, Equiv.symm_apply_apply, Sum.elim_inr]

end Correspondence

/-! ### One ambient step -/

section Ambient

variable (P : PuiseuxAmbient) {n l l' e : ℕ} (m : ℕ+) (b : Fin n → ℕ) (L : ℕ)
variable {A : DefSet (rawMixedSpace (M := P.N) n l) (P.G.real : Set P.N)}
  {B : DefSet (rawMixedSpace (M := P.N) n l') (P.G.real : Set P.N)} (F : Map A B)

/-- The induced map of concrete points keeps the residue coordinates that `F` keeps. -/
theorem phiPt_residue (labelA : Fin e → Fin l) (labelB : Fin e → Fin l')
    (hFl : ∀ (a : A) i, (F a).val.2 (labelB i) = a.val.2 (labelA i))
    {p : (Fin n → Ser) × (Fin l → RV)} (hp : p ∈ mixedSet (strace P L A)) (i : Fin e) :
    (phiPt P L F p).2 (labelB i) = p.2 (labelA i) := by
  rw [mem_strace] at hp
  have h1 := congrArg (fun a => a.2 (labelB i)) (phiPt_spec P L F hp)
  simp only [hFl] at h1
  change eRV P (p.2 (labelA i)) = eRV P ((phiPt P L F p).2 (labelB i)) at h1
  exact (Sum.inr_injective (P.e.injective (congrArg Subtype.val h1))).symm

/-- **One ambient step preserves the relative truncation class.** As `fullClass_eq_of_ambient`, when `F`
keeps the residue coordinates `labelA` as `labelB`, and the label patterns vanish there. -/
theorem fullClassOver_eq_of_ambient (hbij : Function.Bijective F)
    (hF : ∀ a a' : A, DiamondIntegral.Section6.Congruent (rad P m b L) a.val.1 a'.val.1 → a.val.2 = a'.val.2 →
      DiamondIntegral.Section6.Congruent (rad P m b L) (F a).val.1 (F a').val.1 ∧ (F a).val.2 = (F a').val.2)
    (hG : ∀ a a' : A,
      DiamondIntegral.Section6.Congruent (rad P m b L) (F a).val.1 (F a').val.1 → (F a).val.2 = (F a').val.2 →
      DiamondIntegral.Section6.Congruent (rad P m b L) a.val.1 a'.val.1 ∧ a.val.2 = a'.val.2)
    (hXinv : Invariant m b (mixedSet (strace P L A))) (hYinv : Invariant m b (mixedSet (strace P L B)))
    (QX : Finset (Fin l → ℤ)) (QY : Finset (Fin l' → ℤ))
    (hQX : Covers m QX (mixedSet (strace P L A))) (hQY : Covers m QY (mixedSet (strace P L B)))
    (hlowX : RationalIntegral m (mixedSet (strace P L A))) (hlowY : RationalIntegral m (mixedSet (strace P L B)))
    (labelA : Fin e → Fin l) (labelB : Fin e → Fin l')
    (hFl : ∀ (a : A) i, (F a).val.2 (labelB i) = a.val.2 (labelA i))
    (hQlX : ∀ q ∈ QX, ∀ i, q (labelA i) = 0) (hQlY : ∀ q ∈ QY, ∀ i, q (labelB i) = 0) :
    fullClassOver m b QX (strace_definableOver P L A) hXinv hQX (Sum.inr ∘ labelA) =
      fullClassOver m b QY (strace_definableOver P L B) hYinv hQY (Sum.inr ∘ labelB) := by
  have hBd : {c | baseCarrier c}.Definable LRV (strace P L B) := by
    obtain ⟨h, -⟩ := (definableOver_iff_normalized_raw _ _ _).mp (strace_definableOver P L B)
    rwa [SpecialTransformations.Section4.canonical_normalize_eq canonicalInterpret_isCanonical] at h
  have hRI : ∀ {p : (Fin n → Ser) × (Fin l → RV)}, p ∈ mixedSet (strace P L A) → RI m p →
      RI m (phiPt P L F p) := by
    intro p hp hr
    have hrat := phiPt_rational P m L F hp ⟨fun i => (hr.1 i).1, hr.2⟩
    exact ⟨fun i => ⟨hrat.1 i, hlowY _ (phiPt_mem P L F hp) hrat.1 i⟩, hrat.2⟩
  refine fullClassOver_eq_of_thickened m b QX QY _ _ hXinv hYinv hQX hQY (phiPt P L F)
    (fun p hp hr => ⟨phiPt_mem P L F hp, hRI hp hr⟩) ?_ ?_ (fromPair (thickPair P m b L F))
    (fromPair_definableOver (thickPair_definable P m b L F hBd)) (thick_invariant P m b L F hF hXinv hYinv) ?_ ?_
    (Sum.inr ∘ labelA) (Sum.inr ∘ labelB) (stdWt_residueLabels m b hQlX) (stdWt_residueLabels m b hQlY) ?_
  · intro p' hp' hr'
    obtain ⟨p, hp, hrat, rfl⟩ := phiPt_surj P m L F hbij hp' ⟨fun i => (hr'.1 i).1, hr'.2⟩
    exact ⟨p, hp, ⟨fun i => ⟨hrat.1 i, hlowX _ hp hrat.1 i⟩, hrat.2⟩, rfl⟩
  · intro p hp p' hp' hr hr'
    rw [truncOf_eq_iff m b hr hr', truncOf_eq_iff m b (hRI hp hr) (hRI hp' hr')]
    constructor
    · rintro ⟨hc, hl⟩
      obtain ⟨h1, h2⟩ := phiPt_congr P m b L F hF hp hp' hc (funext hl)
      exact ⟨h1, fun j => congrFun h2 j⟩
    · rintro ⟨hc, hl⟩
      obtain ⟨h1, h2⟩ := phiPt_congr_inv P m b L F hG hp hp' hc (funext hl)
      exact ⟨h1, fun j => congrFun h2 j⟩
  · intro p p' hW hr hr'
    rw [mem_fromPair, mem_thickPair] at hW
    obtain ⟨hp, hp', hc, hl⟩ := hW
    refine ⟨hp, hp', (truncOf_eq_iff m b hr' (hRI hp hr)).mpr ⟨congrS_symm hc, fun j => (congrFun hl j).symm⟩⟩
  · intro p hp hr
    rw [mem_fromPair, mem_thickPair]
    exact ⟨hp, phiPt_mem P L F hp, congrS_refl m b _, rfl⟩
  · intro p hp _ i
    simp only [Function.comp_apply, truncOf_residue, phiPt_residue P L F labelA labelB hFl hp i]

/-- **A bijection keeping the label coordinates carries their values**: if the label coordinates of the
points of the trace of `A` have value zero, so do those of the trace of `B`. -/
theorem labelValues_of_bijective (hbij : Function.Bijective F) (labelA : Fin e → Fin l) (labelB : Fin e → Fin l')
    (hFl : ∀ (a : A) i, (F a).val.2 (labelB i) = a.val.2 (labelA i))
    (hval : ∀ p ∈ mixedSet (strace P L A), ∀ i, value (p.2 (labelA i)) = 0) :
    ∀ p' ∈ mixedSet (strace P L B), ∀ i, value (p'.2 (labelB i)) = 0 := by
  intro p' hp' i
  have hp'' := (mem_strace P L B p').mp hp'
  obtain ⟨p0, hp0⟩ := exists_concrete_image P (invMap P F hbij) (unscaleP L p') hp''
  have hmem : ePoint P (unscaleP L (scaleP L p0)) ∈ A.carrier := by
    rw [unscaleP_scaleP, ← hp0]
    exact (invMap P F hbij ⟨_, hp''⟩).property
  have hphi : phiPt P L F (scaleP L p0) = p' := by
    apply phiPt_eq P L F hmem
    have he : (⟨ePoint P (unscaleP L (scaleP L p0)), hmem⟩ : A) = invMap P F hbij ⟨_, hp''⟩ := by
      apply Subtype.ext
      change ePoint P (unscaleP L (scaleP L p0)) = _
      rw [unscaleP_scaleP, hp0]
    rw [he, apply_invMap]
  have hsp : scaleP L p0 ∈ mixedSet (strace P L A) := (mem_strace P L A _).mpr hmem
  rw [← hphi, phiPt_residue P L F labelA labelB hFl hsp i]
  exact hval _ hsp i

end Ambient

/-! ### Changing the scale -/

section Scale

variable {n l e : ℕ} (m : ℕ+) (b : Fin n → ℕ) (L : ℕ) {X : Set (Fin (n + l) → Carrier)}

/-- **The relative class of one label pattern of `t^L X`.** Scaling by `t^L` shifts the coefficients of the
field coordinates and keeps the residue coordinates, so with labels among the residue coordinates the class
over the labels is multiplied by `[𝔸]^{-mnL}`. -/
theorem truncClassOver_scale (q : Fin l → ℤ) (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    (hlow : RationalIntegral m (mixedSet X)) (label : Fin e → Fin l) (hl : ∀ i, q (label i) = 0) :
    truncClassOver m (bL m b L) q (scaleRaw_definableOver L hX) (Sum.inr ∘ label)
        (stdWt_residueLabel m (bL m b L) hl) =
      Linv (n * ((m : ℕ) * L)) • truncClassOver m b q hX (Sum.inr ∘ label) (stdWt_residueLabel m b hl) := by
  let ε := Fintype.equivFin (Idx b ⊕ Fin l)
  let ε' := Fintype.equivFin (Idx (bL m b L) ⊕ Fin l)
  let X0 := truncObject m b q hX ε
  let Y0 := truncObject m (bL m b L) q (scaleRaw_definableOver L hX) ε'
  let ι0 : Fin X0.arity → Fin Y0.arity := fun a => ε' (shiftIdx m b L (ε.symm a))
  have hι0 : Function.Injective ι0 := by
    intro a a' h
    have h1 := shiftIdx_injective m b L (ε'.injective h)
    exact ε.symm.injective h1
  have hd0 : ∀ y : Fin Y0.arity → ℂ, y ∈ Y0.domain ↔ y ∘ ι0 ∈ X0.domain ∧
      ∀ k, (∀ a, ι0 a ≠ k) → y k = 0 := by
    intro y
    have hY : Y0.domain = {x | x ∘ ε' ∈ coeffSet m (bL m b L) q (mixedSet (scaleRaw L X))} :=
      truncObject_domain m (bL m b L) q (scaleRaw_definableOver L hX) ε'
    have hX0 : X0.domain = {x | x ∘ ε ∈ coeffSet m b q (mixedSet X)} := truncObject_domain m b q hX ε
    rw [hY, hX0]
    change y ∘ ε' ∈ coeffSet m (bL m b L) q (mixedSet (scaleRaw L X)) ↔
      (y ∘ ι0) ∘ ε ∈ coeffSet m b q (mixedSet X) ∧ _
    rw [coeffSet_scale m b L q hlow]
    have hcomp : (y ∘ ι0) ∘ ε = (y ∘ ε') ∘ shiftIdx m b L := by
      funext a
      simp [ι0]
    rw [hcomp]
    refine and_congr Iff.rfl ⟨fun hz k hk => ?_, fun hz i j hj => ?_⟩
    · have hk' : ∀ a, shiftIdx m b L a ≠ ε'.symm k := by
        intro a ha
        apply hk (ε a)
        simp [ι0, ha]
      obtain ⟨i, j, hj, hkj⟩ := off_shiftIdx m b L hk'
      have := hz i j hj
      rw [← hkj] at this
      simpa using this
    · refine hz (ε' (.inl ⟨i, j⟩)) fun a ha => ?_
      have h1 := ε'.injective ha
      rcases hs : ε.symm a with ⟨i', j'⟩ | j'
      · rw [hs] at h1
        simp only [shiftIdx, Sum.map_inl, shiftK, Sum.inl.injEq, Sigma.mk.inj_iff] at h1
        obtain ⟨rfl, h2⟩ := h1
        have h3 := congrArg Fin.val (eq_of_heq h2)
        simp only at h3
        omega
      · rw [hs] at h1
        simp [shiftIdx] at h1
  have hw0 : ∀ (η : CompatibleRoots ℂ) a, compatibleRootCharacter η (Multiplicative.ofAdd (Y0.weights (ι0 a))) =
      compatibleRootCharacter η (Multiplicative.ofAdd (X0.weights a)) := by
    intro η a
    change compatibleRootCharacter η (Multiplicative.ofAdd (stdWt m (bL m b L) q (ε'.symm (ι0 a)))) =
      compatibleRootCharacter η (Multiplicative.ofAdd (stdWt m b q (ε.symm a)))
    simp only [ι0, Equiv.symm_apply_apply]
    rcases ε.symm a with ⟨i, j⟩ | j
    · simp only [shiftIdx, Sum.map_inl, shiftK, stdWt, Sum.elim_inl]
      have he : lev m ((j : ℕ) + (m : ℕ) * L) = lev m j + L := by
        rw [lev, lev]
        push_cast
        have hm : ((m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
        field_simp
      rw [he, character_add_nat]
    · rfl
  have hlab : ∀ i, ι0 (ε (Sum.inr (label i))) = ε' (Sum.inr (label i)) := by
    intro i
    simp only [ι0, Equiv.symm_apply_apply]
    rfl
  have hcls := labelCls_iso (zeroExtIso X0 Y0 ι0 hι0 hd0 hw0) (ε ∘ (Sum.inr ∘ label)) (ε' ∘ (Sum.inr ∘ label))
    (truncObject_label_weights m b hX (stdWt_residueLabel m b hl))
    (truncObject_label_weights m (bL m b L) (scaleRaw_definableOver L hX) (stdWt_residueLabel m (bL m b L) hl))
    (fun x i => by
      change x.val (ε (Sum.inr (label i))) = extZero ι0 x.val (ε' (Sum.inr (label i)))
      rw [← hlab i, extZero_apply hι0])
  change Linv (∑ i, bL m b L i) • RS.ofK0 (labelSpace e) (labelCls Y0 (ε' ∘ (Sum.inr ∘ label)) _) =
    Linv (n * ((m : ℕ) * L)) • (Linv (∑ i, b i) • RS.ofK0 (labelSpace e) (labelCls X0 (ε ∘ (Sum.inr ∘ label)) _))
  rw [← hcls, sum_bL, Linv_add, smul_smul, mul_comm]

/-- **The relative class of `t^L X`**: with labels among the residue coordinates, scaling by `t^L` and
raising the cutoffs by `mL` multiplies the class over the labels by `[𝔸]^{-mnL}`. -/
theorem fullClassOver_scale (Q : Finset (Fin l → ℤ)) (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    (hA : Invariant m b (mixedSet X)) (hQ : Covers m Q (mixedSet X)) (hnz : LabelsNonzero (mixedSet X))
    (hlow : RationalIntegral m (mixedSet X)) (label : Fin e → Fin l) (hQl : ∀ q ∈ Q, ∀ i, q (label i) = 0) :
    fullClassOver m (bL m b L) Q (scaleRaw_definableOver L hX) (invariant_scale m b L hA)
        (covers_scale m L hQ hlow) (Sum.inr ∘ label) =
      Linv (n * ((m : ℕ) * L)) • fullClassOver m b Q hX hA hQ (Sum.inr ∘ label) := by
  rw [fullClassOver_eq_sum m _ Q _ _ _ (labelsNonzero_scale L hnz) _ (stdWt_residueLabels m _ hQl),
    fullClassOver_eq_sum m b Q hX hA hQ hnz _ (stdWt_residueLabels m b hQl), Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ => truncClassOver_scale m b L q.1 hX hlow label (hQl q.1 q.2)

end Scale

/-! ### Equality of relative classes of ambient sets -/

section Chain

variable (P : PuiseuxAmbient) {n e : ℕ} (m : ℕ+)

/-- Multiplication by a power of `[𝔸]⁻¹` is injective on the localized group over the labels. -/
theorem Linv_smul_cancel {x y : RS (labelSpace e)} (k : ℕ) (h : Linv k • x = Linv k • y) : x = y := by
  have hu : IsUnit (Linv k) := (Units.isUnit _).pow k
  have h1 := congrArg (fun z => ((hu.unit⁻¹ : Rlocˣ) : Rloc) • z) h
  simp only [smul_smul, IsUnit.val_inv_mul, one_smul] at h1
  exact h1

/-- **Changing the scale of a trace**, over the labels: with labels among the residue coordinates, the
relative class at scale `L + k` and cutoffs `b + mk` is the one at scale `L` and cutoffs `b` times
`[𝔸]^{-mnk}`. -/
theorem fullClassOver_strace_shift {l : ℕ} (b : Fin n → ℕ)
    (A : DefSet (rawMixedSpace (M := P.N) n l) (P.G.real : Set P.N)) (L k : ℕ)
    (Q : Finset (Fin l → ℤ)) (hA : Invariant m b (mixedSet (strace P L A)))
    (hQ : Covers m Q (mixedSet (strace P L A))) (hnz : LabelsNonzero (mixedSet (strace P L A)))
    (hlow : RationalIntegral m (mixedSet (strace P L A)))
    (hA' : Invariant m (bL m b k) (mixedSet (strace P (L + k) A)))
    (hQ' : Covers m Q (mixedSet (strace P (L + k) A)))
    (label : Fin e → Fin l) (hQl : ∀ q ∈ Q, ∀ i, q (label i) = 0) :
    fullClassOver m (bL m b k) Q (strace_definableOver P (L + k) A) hA' hQ' (Sum.inr ∘ label) =
      Linv (n * ((m : ℕ) * k)) • fullClassOver m b Q (strace_definableOver P L A) hA hQ (Sum.inr ∘ label) := by
  rw [← fullClassOver_scale m b k Q (strace_definableOver P L A) hA hQ hnz hlow label hQl]
  exact fullClassOver_congr m _ (mixedSet_scale_strace P A L k).symm Q Q _ _ _ _ _ _ _

/-- **Moving up the cutoffs**, over the labels, with labels among the residue coordinates. -/
theorem fullClassOver_strace_mono {r : ℕ} (A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N))
    (L : ℕ) {b b' : Fin n → ℕ} (h : ∀ i, b i ≤ b' i) (Q : Finset (Fin r → ℤ))
    (hA : Invariant m b (mixedSet (strace P L A))) (hA' : Invariant m b' (mixedSet (strace P L A)))
    (hQ : Covers m Q (mixedSet (strace P L A))) (hnz : LabelsNonzero (mixedSet (strace P L A)))
    (label : Fin e → Fin r) (hQl : ∀ q ∈ Q, ∀ i, q (label i) = 0) :
    fullClassOver m b' Q (strace_definableOver P L A) hA' hQ (Sum.inr ∘ label) =
      fullClassOver m b Q (strace_definableOver P L A) hA hQ (Sum.inr ∘ label) :=
  fullClassOver_cutoff m h Q (strace_definableOver P L A) hA hQ hnz (Sum.inr ∘ label)
    (stdWt_residueLabels m b hQl)

/-- If the label coordinates of the points have value zero, the patterns of a cover that vanish on the
label coordinates still cover. -/
theorem covers_filter_labels {r : ℕ} {Q : Finset (Fin r → ℤ)} {S : Set ((Fin n → Ser) × (Fin r → RV))}
    (hQ : Covers m Q S) (label : Fin e → Fin r) (hval : ∀ p ∈ S, ∀ i, value (p.2 (label i)) = 0) :
    Covers m (Q.filter fun q => ∀ i, q (label i) = 0) S := by
  intro p hp hr hu
  obtain ⟨q, hq, hl⟩ := hQ p hp hr hu
  refine ⟨q, Finset.mem_filter.mpr ⟨hq, fun i => ?_⟩, hl⟩
  have hv := hval p hp i
  rcases value_line (hl (label i)) with h | h
  · rw [hv] at h
    exact absurd h WithTop.zero_ne_top
  · rw [hv] at h
    have h' : zlev m (q (label i)) = 0 := by exact_mod_cast h.symm
    have hm : ((m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
    rw [zlev, div_eq_zero_iff] at h'
    rcases h' with h' | h'
    · exact_mod_cast h'
    · exact absurd h' hm

/-- **The bounds needed to compare relative truncation classes**: those of `Good`, and at every scale a
finite cover of label patterns that vanish on the label coordinates. -/
structure GoodOver {r : ℕ} (A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N))
    (label : Fin e → Fin r) : Prop where
  /-- The bounds of the absolute comparison. -/
  good : Good P m A
  /-- At every scale, a cover of label patterns that vanish on the label coordinates. -/
  cov : ∀ L, ∃ Q : Finset (Fin r → ℤ), Covers m Q (mixedSet (strace P L A)) ∧ ∀ q ∈ Q, ∀ i, q (label i) = 0

/-- A good set whose label coordinates have value zero at every scale is good over the labels. -/
theorem goodOver_of_values {r : ℕ} {A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N)}
    (gA : Good P m A) (label : Fin e → Fin r)
    (hval : ∀ L, ∀ p ∈ mixedSet (strace P L A), ∀ i, value (p.2 (label i)) = 0) : GoodOver P m A label := by
  refine ⟨gA, fun L => ?_⟩
  obtain ⟨Q, hQ⟩ := gA.cov L
  exact ⟨_, covers_filter_labels m hQ label (hval L), fun q hq => (Finset.mem_filter.mp hq).2⟩

/-- With an empty label block, every good set is good over the labels. -/
theorem goodOver_empty {r : ℕ} {A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N)}
    (gA : Good P m A) : GoodOver P m A (Fin.elim0 : Fin 0 → Fin r) := by
  refine ⟨gA, fun L => ?_⟩
  obtain ⟨Q, hQ⟩ := gA.cov L
  exact ⟨Q, hQ, fun _ _ i => i.elim0⟩

/-- **Equality of the relative normalized truncation classes** of two ambient sets with label blocks
`labelA`, `labelB` among their residue coordinates, at every admissible scale and cutoff. -/
def TEqOver {r s : ℕ} (A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N))
    (B : DefSet (rawMixedSpace (M := P.N) n s) (P.G.real : Set P.N)) (labelA : Fin e → Fin r)
    (labelB : Fin e → Fin s) : Prop :=
  ∀ (L : ℕ) (b : Fin n → ℕ) (QA : Finset (Fin r → ℤ)) (QB : Finset (Fin s → ℤ))
    (hA : Invariant m b (mixedSet (strace P L A))) (hB : Invariant m b (mixedSet (strace P L B)))
    (hQA : Covers m QA (mixedSet (strace P L A))) (hQB : Covers m QB (mixedSet (strace P L B))),
    RationalIntegral m (mixedSet (strace P L A)) → RationalIntegral m (mixedSet (strace P L B)) →
    fullClassOver m b QA (strace_definableOver P L A) hA hQA (Sum.inr ∘ labelA) =
      fullClassOver m b QB (strace_definableOver P L B) hB hQB (Sum.inr ∘ labelB)

/-- `TEqOver` is reflexive. -/
theorem teqOver_refl {r : ℕ} (A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N))
    (label : Fin e → Fin r) : TEqOver P m A A label label :=
  fun _ b QA QB hA hB hQA hQB _ _ => fullClassOver_congr m b rfl QA QB _ _ hA hB hQA hQB _

/-- The relative class of a trace does not depend on the cover of label patterns. -/
theorem fullClassOver_strace_cover {r : ℕ} (A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N))
    (L : ℕ) (b : Fin n → ℕ) (Q Q' : Finset (Fin r → ℤ)) (hA : Invariant m b (mixedSet (strace P L A)))
    (hQ : Covers m Q (mixedSet (strace P L A))) (hQ' : Covers m Q' (mixedSet (strace P L A)))
    (label : Fin e → Idx b ⊕ Fin r) :
    fullClassOver m b Q (strace_definableOver P L A) hA hQ label =
      fullClassOver m b Q' (strace_definableOver P L A) hA hQ' label :=
  fullClassOver_congr m b rfl Q Q' _ _ hA hA hQ hQ' label

/-- **Transitivity of `TEqOver`** between sets that are good over their labels: change the scale and take a
common finer cutoff for the middle trace. -/
theorem teqOver_trans {r s t : ℕ} {A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N)}
    {B : DefSet (rawMixedSpace (M := P.N) n s) (P.G.real : Set P.N)}
    {C : DefSet (rawMixedSpace (M := P.N) n t) (P.G.real : Set P.N)}
    {labelA : Fin e → Fin r} {labelB : Fin e → Fin s} {labelC : Fin e → Fin t}
    (gA : GoodOver P m A labelA) (gB : GoodOver P m B labelB) (gC : GoodOver P m C labelC)
    (hAB : TEqOver P m A B labelA labelB) (hBC : TEqOver P m B C labelB labelC) :
    TEqOver P m A C labelA labelC := by
  intro L b QA0 QC0 hA hC hQA0 hQC0 rA rC
  obtain ⟨QA, hQA, hQlA⟩ := gA.cov L
  obtain ⟨QC, hQC, hQlC⟩ := gC.cov L
  rw [fullClassOver_strace_cover P m A L b QA0 QA hA hQA0 hQA,
    fullClassOver_strace_cover P m C L b QC0 QC hC hQC0 hQC]
  obtain ⟨N, hN⟩ := gB.good.low
  let k := N
  have hLk : N ≤ L + k := Nat.le_add_left N L
  obtain ⟨QB, hQB, -⟩ := gB.cov (L + k)
  obtain ⟨b', hbb', hB'⟩ := invariant_of_good P m gB.good (L + k) (bL m b k)
  have hA1 : Invariant m (bL m b k) (mixedSet (strace P (L + k) A)) := by
    have h := invariant_scale m b k hA
    rwa [mixedSet_scale_strace] at h
  have hC1 : Invariant m (bL m b k) (mixedSet (strace P (L + k) C)) := by
    have h := invariant_scale m b k hC
    rwa [mixedSet_scale_strace] at h
  have hQA1 : Covers m QA (mixedSet (strace P (L + k) A)) := by
    have h := covers_scale m k hQA rA
    rwa [mixedSet_scale_strace] at h
  have hQC1 : Covers m QC (mixedSet (strace P (L + k) C)) := by
    have h := covers_scale m k hQC rC
    rwa [mixedSet_scale_strace] at h
  have rA1 : RationalIntegral m (mixedSet (strace P (L + k) A)) := by
    have h := rationalIntegral_scale m k rA
    rwa [mixedSet_scale_strace] at h
  have rC1 : RationalIntegral m (mixedSet (strace P (L + k) C)) := by
    have h := rationalIntegral_scale m k rC
    rwa [mixedSet_scale_strace] at h
  have hA2 := invariant_mono m hbb' hA1
  have hC2 := invariant_mono m hbb' hC1
  have e1 := fullClassOver_strace_shift P m b A L k QA hA hQA (gA.good.nz L) rA hA1 hQA1 labelA hQlA
  have e2 := fullClassOver_strace_shift P m b C L k QC hC hQC (gC.good.nz L) rC hC1 hQC1 labelC hQlC
  have e3 := fullClassOver_strace_mono P m A (L + k) hbb' QA hA1 hA2 hQA1 (gA.good.nz _) labelA hQlA
  have e4 := fullClassOver_strace_mono P m C (L + k) hbb' QC hC1 hC2 hQC1 (gC.good.nz _) labelC hQlC
  have e5 := hAB (L + k) b' QA QB hA2 hB' hQA1 hQB rA1 (hN _ hLk)
  have e6 := hBC (L + k) b' QB QC hB' hC2 hQB hQC1 (hN _ hLk) rC1
  apply Linv_smul_cancel (n * ((m : ℕ) * k))
  rw [← e1, ← e2, ← e3, ← e4, e5, e6]

/-- **The cofinal criterion** over the labels: it suffices to compare the relative classes at cofinally many
cutoffs, for covers of label patterns that vanish on the label coordinates. -/
theorem teqOver_of_cofinal {r s : ℕ} {A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N)}
    {B : DefSet (rawMixedSpace (M := P.N) n s) (P.G.real : Set P.N)}
    {labelA : Fin e → Fin r} {labelB : Fin e → Fin s}
    (gA : GoodOver P m A labelA) (gB : GoodOver P m B labelB)
    (h : ∀ (L : ℕ) (b0 : Fin n → ℕ), ∃ b : Fin n → ℕ, (∀ i, b0 i ≤ b i) ∧
      ∀ (QA : Finset (Fin r → ℤ)) (QB : Finset (Fin s → ℤ))
        (hA : Invariant m b (mixedSet (strace P L A))) (hB : Invariant m b (mixedSet (strace P L B)))
        (hQA : Covers m QA (mixedSet (strace P L A))) (hQB : Covers m QB (mixedSet (strace P L B))),
        (∀ q ∈ QA, ∀ i, q (labelA i) = 0) → (∀ q ∈ QB, ∀ i, q (labelB i) = 0) →
        RationalIntegral m (mixedSet (strace P L A)) → RationalIntegral m (mixedSet (strace P L B)) →
        fullClassOver m b QA (strace_definableOver P L A) hA hQA (Sum.inr ∘ labelA) =
          fullClassOver m b QB (strace_definableOver P L B) hB hQB (Sum.inr ∘ labelB)) :
    TEqOver P m A B labelA labelB := by
  intro L b0 QA0 QB0 hA hB hQA0 hQB0 rA rB
  obtain ⟨QA, hQA, hQlA⟩ := gA.cov L
  obtain ⟨QB, hQB, hQlB⟩ := gB.cov L
  rw [fullClassOver_strace_cover P m A L b0 QA0 QA hA hQA0 hQA,
    fullClassOver_strace_cover P m B L b0 QB0 QB hB hQB0 hQB]
  obtain ⟨b, hb, heq⟩ := h L b0
  rw [← fullClassOver_strace_mono P m A L hb QA hA (invariant_mono m hb hA) hQA (gA.good.nz L) labelA hQlA,
    ← fullClassOver_strace_mono P m B L hb QB hB (invariant_mono m hb hB) hQB (gB.good.nz L) labelB hQlB]
  exact heq QA QB _ _ hQA hQB hQlA hQlB rA rB

/-- **A compatible bijection keeping the labels preserves the relative truncation class.** -/
theorem teqOver_of_step {r s : ℕ} {A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N)}
    {B : DefSet (rawMixedSpace (M := P.N) n s) (P.G.real : Set P.N)}
    {labelA : Fin e → Fin r} {labelB : Fin e → Fin s}
    (gA : GoodOver P m A labelA) (gB : GoodOver P m B labelB)
    (F : Map A B) (hbij : Function.Bijective F) (hF : StepCompat P m F)
    (hFl : ∀ (a : A) i, (F a).val.2 (labelB i) = a.val.2 (labelA i)) : TEqOver P m A B labelA labelB := by
  refine teqOver_of_cofinal P m gA gB fun L b0 => ?_
  obtain ⟨b, hb, h1, h2⟩ := hF L b0
  exact ⟨b, hb, fun QA QB hA hB hQA hQB hlA hlB rA rB =>
    fullClassOver_eq_of_ambient P m b L F hbij h1 h2 hA hB QA QB hQA hQB rA rB labelA labelB hFl hlA hlB⟩

end Chain

/-! ### Regression to the point -/

section Regression

variable {n l l' e : ℕ} (m : ℕ+) (b : Fin n → ℕ)

/-- **Pushed to the point, equal relative classes give equal absolute classes**, when the label coordinates
have weight zero for every pattern of the covers. -/
theorem fullClass_eq_of_fullClassOver_eq {X : Set (Fin (n + l) → Carrier)} {Y : Set (Fin (n + l') → Carrier)}
    (Q : Finset (Fin l → ℤ)) (Q' : Finset (Fin l' → ℤ))
    (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    (hY : DefinableOver {c | baseCarrier c} (mixedSorts n l') Y)
    (hA : Invariant m b (mixedSet X)) (hB : Invariant m b (mixedSet Y))
    (hQ : Covers m Q (mixedSet X)) (hQ' : Covers m Q' (mixedSet Y))
    (label : Fin e → Idx b ⊕ Fin l) (label' : Fin e → Idx b ⊕ Fin l')
    (hQl : ∀ q ∈ Q, ∀ i, stdWt m b q (label i) = 0) (hQl' : ∀ q ∈ Q', ∀ i, stdWt m b q (label' i) = 0)
    (h : fullClassOver m b Q hX hA hQ label = fullClassOver m b Q' hY hB hQ' label') :
    fullClass m b Q hX hA hQ = fullClass m b Q' hY hB hQ' := by
  have h1 := congrArg (fun x => RS.ptEquiv (RS.push (Rel.toPt (labelSpace e)).map x)) h
  simp only [fullClassOver_push_point m b Q hX hA hQ label hQl,
    fullClassOver_push_point m b Q' hY hB hQ' label' hQl', map_smul, RS.ptEquiv_pt, smul_eq_mul,
    mul_one] at h1
  exact h1

/-- **Regression: the absolute invariance under correspondences** is the relative one with an empty label
block, pushed to the point. -/
theorem fullClass_eq_of_correspondence_of_over {X : Set (Fin (n + l) → Carrier)}
    {Y : Set (Fin (n + l') → Carrier)} (Q : Finset (Fin l → ℤ)) (Q' : Finset (Fin l' → ℤ))
    (hX : DefinableOver {c | baseCarrier c} (mixedSorts n l) X)
    (hY : DefinableOver {c | baseCarrier c} (mixedSorts n l') Y)
    (hA : Invariant m b (mixedSet X)) (hB : Invariant m b (mixedSet Y))
    (hQ : Covers m Q (mixedSet X)) (hQ' : Covers m Q' (mixedSet Y))
    (Φ : (Fin n → Ser) × (Fin l → RV) → (Fin n → Ser) × (Fin l' → RV))
    (hmaps : ∀ p ∈ mixedSet X, RI m p → Φ p ∈ mixedSet Y ∧ RI m (Φ p))
    (hsurj : ∀ p' ∈ mixedSet Y, RI m p' → ∃ p ∈ mixedSet X, RI m p ∧ Φ p = p')
    (hresp : ∀ p ∈ mixedSet X, ∀ p' ∈ mixedSet X, RI m p → RI m p' →
      (truncOf m b p = truncOf m b p' ↔ truncOf m b (Φ p) = truncOf m b (Φ p')))
    (hgraph : (rawRVSpace (M := Carrier) (Kt b l)).RelationDefinable (rawRVSpace (M := Carrier) (Kt b l'))
      {c | baseCarrier c} (fun r r' => ∃ p ∈ mixedSet X, RI m p ∧ r = truncOf m b p ∧ r' = truncOf m b (Φ p))) :
    fullClass m b Q hX hA hQ = fullClass m b Q' hY hB hQ' :=
  fullClass_eq_of_fullClassOver_eq m b Q Q' hX hY hA hB hQ hQ' (Fin.elim0 : Fin 0 → Idx b ⊕ Fin l)
    Fin.elim0 (fun _ _ i => i.elim0) (fun _ _ i => i.elim0)
    (fullClassOver_eq_of_correspondence m b Q Q' hX hY hA hB hQ hQ' Φ hmaps hsurj hresp hgraph Fin.elim0
      Fin.elim0 (fun _ _ i => i.elim0) (fun _ _ i => i.elim0) (fun _ _ _ i => i.elim0))

end Regression

section RegressionChain

variable (P : PuiseuxAmbient) {n l l' e : ℕ} (m : ℕ+)

/-- **Regression: the absolute change of scale** is the relative one with an empty label block, pushed to
the point. -/
theorem fullClass_strace_shift_of_over (b : Fin n → ℕ)
    (A : DefSet (rawMixedSpace (M := P.N) n l) (P.G.real : Set P.N))
    (L k : ℕ) (Q : Finset (Fin l → ℤ)) (hA : Invariant m b (mixedSet (strace P L A)))
    (hQ : Covers m Q (mixedSet (strace P L A))) (hnz : LabelsNonzero (mixedSet (strace P L A)))
    (hlow : RationalIntegral m (mixedSet (strace P L A)))
    (hA' : Invariant m (bL m b k) (mixedSet (strace P (L + k) A)))
    (hQ' : Covers m Q (mixedSet (strace P (L + k) A))) :
    fullClass m (bL m b k) Q (strace_definableOver P (L + k) A) hA' hQ' =
      fullClass m b Q (strace_definableOver P L A) hA hQ * Linv (n * ((m : ℕ) * k)) := by
  have h := fullClassOver_strace_shift P m b A L k Q hA hQ hnz hlow hA' hQ' (Fin.elim0 : Fin 0 → Fin l)
    (fun _ _ i => i.elim0)
  have h1 := congrArg (fun x => RS.ptEquiv (RS.push (Rel.toPt (labelSpace 0)).map x)) h
  simp only [map_smul, fullClassOver_push_point m (bL m b k) Q _ hA' hQ' _ (fun _ _ i => i.elim0),
    fullClassOver_push_point m b Q _ hA hQ _ (fun _ _ i => i.elim0), RS.ptEquiv_pt, smul_eq_mul,
    mul_one] at h1
  rw [h1, mul_comm]

/-- **Regression: the absolute ambient step** `fullClass_eq_of_ambient` is the relative one with an empty
label block, pushed to the point. -/
theorem fullClass_eq_of_ambient_of_over (b : Fin n → ℕ) (L : ℕ)
    {A : DefSet (rawMixedSpace (M := P.N) n l) (P.G.real : Set P.N)}
    {B : DefSet (rawMixedSpace (M := P.N) n l') (P.G.real : Set P.N)} (F : Map A B)
    (hbij : Function.Bijective F)
    (hF : ∀ a a' : A, DiamondIntegral.Section6.Congruent (rad P m b L) a.val.1 a'.val.1 → a.val.2 = a'.val.2 →
      DiamondIntegral.Section6.Congruent (rad P m b L) (F a).val.1 (F a').val.1 ∧ (F a).val.2 = (F a').val.2)
    (hG : ∀ a a' : A,
      DiamondIntegral.Section6.Congruent (rad P m b L) (F a).val.1 (F a').val.1 → (F a).val.2 = (F a').val.2 →
      DiamondIntegral.Section6.Congruent (rad P m b L) a.val.1 a'.val.1 ∧ a.val.2 = a'.val.2)
    (hXinv : Invariant m b (mixedSet (strace P L A))) (hYinv : Invariant m b (mixedSet (strace P L B)))
    (QX : Finset (Fin l → ℤ)) (QY : Finset (Fin l' → ℤ))
    (hQX : Covers m QX (mixedSet (strace P L A))) (hQY : Covers m QY (mixedSet (strace P L B)))
    (hlowX : RationalIntegral m (mixedSet (strace P L A))) (hlowY : RationalIntegral m (mixedSet (strace P L B))) :
    fullClass m b QX (strace_definableOver P L A) hXinv hQX =
      fullClass m b QY (strace_definableOver P L B) hYinv hQY :=
  fullClass_eq_of_fullClassOver_eq m b QX QY _ _ hXinv hYinv hQX hQY _ _
    (stdWt_residueLabels m b (label := (Fin.elim0 : Fin 0 → Fin l)) fun _ _ i => i.elim0)
    (stdWt_residueLabels m b (label := (Fin.elim0 : Fin 0 → Fin l')) fun _ _ i => i.elim0)
    (fullClassOver_eq_of_ambient P m b L F hbij hF hG hXinv hYinv QX QY hQX hQY hlowX hlowY Fin.elim0 Fin.elim0
      (fun _ i => i.elim0) (fun _ _ i => i.elim0) (fun _ _ i => i.elim0))

/-- **Pushed to the point, `TEqOver` gives `TEq`.** -/
theorem teq_of_teqOver {r s : ℕ} {A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N)}
    {B : DefSet (rawMixedSpace (M := P.N) n s) (P.G.real : Set P.N)}
    {labelA : Fin e → Fin r} {labelB : Fin e → Fin s}
    (gA : GoodOver P m A labelA) (gB : GoodOver P m B labelB) (h : TEqOver P m A B labelA labelB) :
    TEq P m A B := by
  intro L b QA0 QB0 hA hB hQA0 hQB0 rA rB
  obtain ⟨QA, hQA, hQlA⟩ := gA.cov L
  obtain ⟨QB, hQB, hQlB⟩ := gB.cov L
  rw [fullClass_Q m b QA0 QA _ hA hQA0 hQA, fullClass_Q m b QB0 QB _ hB hQB0 hQB]
  exact fullClass_eq_of_fullClassOver_eq m b QA QB _ _ hA hB hQA hQB _ _ (stdWt_residueLabels m b hQlA)
    (stdWt_residueLabels m b hQlB) (h L b QA QB hA hB hQA hQB rA rB)

/-- **Regression: the absolute step lemma** `teq_of_step` follows from the relative one with an empty label
block. -/
theorem teq_of_step_of_over {r s : ℕ} {A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N)}
    {B : DefSet (rawMixedSpace (M := P.N) n s) (P.G.real : Set P.N)} (gA : Good P m A) (gB : Good P m B)
    (F : Map A B) (hbij : Function.Bijective F) (hF : StepCompat P m F) : TEq P m A B :=
  teq_of_teqOver P m (goodOver_empty P m gA) (goodOver_empty P m gB)
    (teqOver_of_step P m (goodOver_empty P m gA) (goodOver_empty P m gB) F hbij hF (fun _ i => i.elim0))

end RegressionChain

end MotivicDuality.Section2
