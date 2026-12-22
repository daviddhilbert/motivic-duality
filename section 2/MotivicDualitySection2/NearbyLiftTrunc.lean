import MotivicDualitySection2.NearbyTruncClass
import MotivicDualitySection2.BaseVolumes
import «section 8».LiftClass

/-!
# The relative `h_m` on bounded charts and the truncation of a lift

The point-base proof computes `η h_m` of a bounded chart by the weighted lattice-fibre formula
(`HmCharts.hmValue`, `LiftHm.zetaCoeff_chart`): a sum over the corrected weights `w` of the lattice part,
of the class of the fibre of weight `w` times `T^{-m w}`, keeping the integer part. Here the class of each
fibre is replaced by its concrete realization over the space of labels (`forwardLabelValue`), with a block
of label coordinates of the chart.

* `resChartTrace`, `resPieceTrace`: the concrete traces of an RES chart and of a definable part of it, with
  `Θ` of the chart class equal to the class of the trace.
* `hmOver`: the relative `η h_m` of a bounded chart, in `RS (labelSpace e)`; `hmOver_push_point` recovers
  `zetaCoeff` over the point.
* `hmOver_U`: for the chart of a doubly bounded measured RV object with form `1`, the value splits by the
  value patterns of the structural coordinates (the relative form of `zetaCoeff_U`);
  `zetaCoeff_U_of_hmOver` recovers `zetaCoeff_U` over the point.
* `piece_classOver`, `fullClassOver_lift`, `hmOver_eq_fullClassOver`: the normalized class over the labels
  of the truncation of the scaled lift `t^L 𝕃U` is `hmOver [U] · 𝕃^{-mnL}` (the relative forms of
  `piece_class`, `fullClass_lift` and `lift_class`). No condition on the values of the label coordinates is
  needed: a label-preserving definable bijection preserves the concrete realization in general.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4 RVMeasuredCharts RVVolumeMaps
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Hm DiamondIntegral.Section8.Truncation DiamondIntegral.Section8.ValueMaps
open DiamondIntegral.Section8.RESPieces DiamondIntegral.Section8.PuiseuxValues DiamondIntegral.Section8.GammaCells
open DiamondIntegral.Section8 (ratValue)
open Labelled

open private labelPatternClass framedLabelValue forwardLabelValue_eq_sum framedLabelClass_partition
  framedLabelClass_bijection framedLabelClass_empty realizationModifiedQuotient from MotivicDualitySection2.RelativeRealization

local instance nearbyLiftTruncStructure : LRV.Structure Carrier := canonicalInterpret
local instance nearbyLiftTruncModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ### Partitions and coordinate selections for the concrete realization -/

section Realization

variable {n e : ℕ}

private theorem nearbyLift_framedLabelValue_partition {I : Type} [Fintype I]
    (A : DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c})
    (D : I → DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c}) (label : Fin e → Fin n)
    (p : Fin n → WithTop ℚ) (hd : Pairwise (fun i j => Disjoint (D i).carrier (D j).carrier))
    (hc : ∀ r, r ∈ A.carrier ↔ ∃ i, r ∈ (D i).carrier) :
    framedLabelValue A label p = ∑ i, framedLabelValue (D i) label p := by
  unfold framedLabelValue
  by_cases hp : ∀ l, valuePatternWeights p (label l) = 0
  · simp only [dite_eq_left hp]
    exact framedLabelClass_partition A D _ label hp hd hc
  · simp only [dite_eq_right hp, Finset.sum_const_zero]

private theorem nearbyLift_framedLabelValue_empty
    (A : DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c}) (label : Fin e → Fin n)
    (p : Fin n → WithTop ℚ) (hA : A.carrier = ∅) : framedLabelValue A label p = 0 := by
  unfold framedLabelValue
  split
  · exact framedLabelClass_empty A _ label _ hA
  · rfl

private theorem nearbyLift_labelPatternClass_partition {I : Type} [Fintype I]
    (A : DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c})
    (D : I → DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c}) (label : Fin e → Fin n)
    (hd : Pairwise (fun i j => Disjoint (D i).carrier (D j).carrier))
    (hc : ∀ r, r ∈ A.carrier ↔ ∃ i, r ∈ (D i).carrier) (p : Fin n → WithTop ℚ) :
    labelPatternClass A label p = ∑ i, labelPatternClass (D i) label p := by
  unfold labelPatternClass
  apply nearbyLift_framedLabelValue_partition
  · intro i j hij
    exact Set.disjoint_left.mpr fun r hri hrj => Set.disjoint_left.mp (hd hij)
      ((patternPiece_mem_iff _ p r).mp hri).1 ((patternPiece_mem_iff _ p r).mp hrj).1
  · intro r
    rw [patternPiece_mem_iff, hc]
    constructor
    · rintro ⟨⟨i, hi⟩, hv⟩
      exact ⟨i, (patternPiece_mem_iff _ p r).mpr ⟨hi, hv⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨h1, h2⟩ := (patternPiece_mem_iff _ p r).mp hi
      exact ⟨⟨i, h1⟩, h2⟩

/-- The concrete realization is additive over a finite partition. -/
private theorem nearbyLift_forwardLabelValue_partition {I : Type} [Fintype I]
    (A : DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c})
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (D : I → DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c})
    (hD : ∀ i, (Set.range (fun u : D i => fun j => Values.vrv (u.val j))).Finite) (label : Fin e → Fin n)
    (hd : Pairwise (fun i j => Disjoint (D i).carrier (D j).carrier))
    (hc : ∀ r, r ∈ A.carrier ↔ ∃ i, r ∈ (D i).carrier) :
    forwardLabelValue A hA label = ∑ i, forwardLabelValue (D i) (hD i) label := by
  let s := (actualValuePatterns_finite A hA).toFinset
  have hs : actualValuePatterns A ⊆ (s : Set _) :=
    fun _ hp => (actualValuePatterns_finite A hA).mem_toFinset.mpr hp
  have hDs : ∀ i, actualValuePatterns (D i) ⊆ (s : Set _) := fun i =>
    (actualValuePatterns_mono (D i) A (fun r hr => (hc r).mpr ⟨i, hr⟩)).trans hs
  rw [forwardLabelValue_eq_sum A hA label s hs,
    Finset.sum_congr rfl fun i _ => forwardLabelValue_eq_sum (D i) (hD i) label s (hDs i), Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => nearbyLift_labelPatternClass_partition A D label hd hc p

/-- On one slice of a label-preserving definable bijection, the source and target patterns have the same
label weights, so the framed classes agree. -/
private theorem nearbyLift_framedLabelValue_slice {m : ℕ}
    {A : DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c}}
    {B : DefSet (rawRVSpace (M := Carrier) m) {c | baseCarrier c}}
    (label : Fin e → Fin n) (label' : Fin e → Fin m)
    (f : DefinableBijection A B) (hf : ∀ (u : A) l, u.val (label l) = (f.map u).val (label' l))
    (p : Fin n → WithTop ℚ) (q : Fin m → WithTop ℚ) :
    framedLabelValue (rvMapSlice f.map p q) label p = framedLabelValue (rvSliceImage f.map p q) label' q := by
  by_cases hne : (rvMapSlice f.map p q).carrier.Nonempty
  · obtain ⟨r, hr⟩ := hne
    obtain ⟨u, -, hpu, hqu⟩ := (rvMapSlice_mem f.map p q r).mp hr
    have hpq : ∀ l, p (label l) = q (label' l) := fun l => by
      rw [← hpu, ← hqu]
      simp only [valuePattern]
      rw [hf u l]
    have hiff : (∀ l, valuePatternWeights p (label l) = 0) ↔ (∀ l, valuePatternWeights q (label' l) = 0) := by
      simp only [valuePatternWeights, hpq]
    unfold framedLabelValue
    by_cases hp : ∀ l, valuePatternWeights p (label l) = 0
    · simp only [dite_eq_left hp, dite_eq_left (hiff.mp hp)]
      exact framedLabelClass_bijection _ _ _ _ (rvMapSlice_support f.map p q)
        (rvSliceImage_support f.map p q) label label' hp (hiff.mp hp)
        (rvSliceBijection f p q) (fun u l => hf ⟨u.val, rvMapSlice_subset f.map p q u.property⟩ l)
    · simp only [dite_eq_right hp, dite_eq_right (mt hiff.mpr hp)]
  · have he1 : (rvMapSlice f.map p q).carrier = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have he2 : (rvSliceImage f.map p q).carrier = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨u, -, hpu, hqu⟩ := (rvSliceImage_mem f.map p q r).mp hr
      exact hne ⟨u.val, (rvMapSlice_mem f.map p q u.val).mpr ⟨u, rfl, hpu, hqu⟩⟩
    rw [nearbyLift_framedLabelValue_empty _ _ _ he1, nearbyLift_framedLabelValue_empty _ _ _ he2]

/-- A label-preserving definable bijection preserves the concrete realization, without any condition on the
values of the label coordinates. -/
private theorem nearbyLift_forwardLabelValue_bijection {m : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c})
    (B : DefSet (rawRVSpace (M := Carrier) m) {c | baseCarrier c})
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (hB : (Set.range (fun u : B => fun i => Values.vrv (u.val i))).Finite)
    (label : Fin e → Fin n) (label' : Fin e → Fin m)
    (f : DefinableBijection A B) (hf : ∀ (u : A) l, u.val (label l) = (f.map u).val (label' l)) :
    forwardLabelValue A hA label = forwardLabelValue B hB label' := by
  let s := (actualValuePatterns_finite A hA).toFinset
  let t := (actualValuePatterns_finite B hB).toFinset
  have hs : actualValuePatterns A ⊆ (s : Set _) :=
    fun _ hp => (actualValuePatterns_finite A hA).mem_toFinset.mpr hp
  have ht : actualValuePatterns B ⊆ (t : Set _) :=
    fun _ hp => (actualValuePatterns_finite B hB).mem_toFinset.mpr hp
  calc
    forwardLabelValue A hA label = ∑ p ∈ s, labelPatternClass A label p :=
      forwardLabelValue_eq_sum A hA label s hs
    _ = ∑ p ∈ s, ∑ q ∈ t, framedLabelValue (rvMapSlice f.map p q) label p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      obtain ⟨hd, hc⟩ := rvMapSlice_partition f.map p t ht
      exact (nearbyLift_framedLabelValue_partition (patternPiece A p)
        (fun q : t => rvMapSlice f.map p q.val) label p hd hc).trans
        (Finset.sum_coe_sort t fun q => framedLabelValue (rvMapSlice f.map p q) label p)
    _ = ∑ p ∈ s, ∑ q ∈ t, framedLabelValue (rvSliceImage f.map p q) label' q :=
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        nearbyLift_framedLabelValue_slice label label' f hf p q
    _ = ∑ q ∈ t, ∑ p ∈ s, framedLabelValue (rvSliceImage f.map p q) label' q := Finset.sum_comm
    _ = ∑ q ∈ t, labelPatternClass B label' q := by
      refine Finset.sum_congr rfl fun q _ => Eq.symm ?_
      obtain ⟨hd, hc⟩ := rvSliceImage_partition f q s hs
      exact (nearbyLift_framedLabelValue_partition (patternPiece B q)
        (fun p : s => rvSliceImage f.map p.val q) label' q hd hc).trans
        (Finset.sum_coe_sort s fun p => framedLabelValue (rvSliceImage f.map p q) label' q)
    _ = forwardLabelValue B hB label' := (forwardLabelValue_eq_sum B hB label' t ht).symm

/-- The definable bijection given by a coordinate selection that is bijective between two RV sets. -/
private def nearbyLiftReindex {K1 K2 : ℕ} (A : DefSet (rawRVSpace (M := Carrier) K1) {c | baseCarrier c})
    (B : DefSet (rawRVSpace (M := Carrier) K2) {c | baseCarrier c})
    (π : Fin K2 → Fin K1) (hmaps : ∀ r ∈ A.carrier, (fun j => r (π j)) ∈ B.carrier)
    (hinj : ∀ r ∈ A.carrier, ∀ r' ∈ A.carrier, (fun j => r (π j)) = (fun j => r' (π j)) → r = r')
    (hsurj : ∀ s ∈ B.carrier, ∃ r ∈ A.carrier, (fun j => r (π j)) = s) : DefinableBijection A B := by
  let F : A → B := fun r => ⟨fun j => r.val (π j), hmaps r.val r.property⟩
  have hgraph : (rawRVSpace (M := Carrier) K1).RelationDefinable (rawRVSpace (M := Carrier) K2)
      {c | baseCarrier c} (fun x y => ∃ a : A, a.val = x ∧ (F a).val = y) := by
    have hAd : {c | baseCarrier c}.Definable LRV ((rawRVSpace (M := Carrier) K1).preimage A.carrier) :=
      A.definable
    have hdom : {c | baseCarrier c}.Definable LRV (rawRVSpace (M := Carrier) K2).domain :=
      (rawRVSpace (M := Carrier) K2).definable_domain _
    have heq : {c | baseCarrier c}.Definable LRV
        {z : Fin K1 ⊕ Fin K2 → Carrier | ∀ j, z (.inr j) = z (.inl (π j))} := by
      convert Set.definable_iInter_of_finite fun j : Fin K2 =>
        (Set.DefinableFun.proj (L := LRV) (A := {c : Carrier | baseCarrier c})
          (i := (Sum.inr j : Fin K1 ⊕ Fin K2))).ofPred_eq
        (Set.DefinableFun.proj (L := LRV) (A := {c : Carrier | baseCarrier c})
          (i := (Sum.inl (π j) : Fin K1 ⊕ Fin K2))) using 1
      ext z
      simp
    change {c | baseCarrier c}.Definable LRV ((rawRVSpace (M := Carrier) K1).relation
      (rawRVSpace (M := Carrier) K2) (fun x y => ∃ a : A, a.val = x ∧ (F a).val = y))
    convert (hAd.preimage_comp Sum.inl).inter ((hdom.preimage_comp Sum.inr).inter heq) using 1
    ext z
    rw [rawRV_relation_iff]
    constructor
    · rintro ⟨x, y, ⟨a, rfl, rfl⟩, hx, hy⟩
      refine ⟨?_, ?_, fun j => ?_⟩
      · rw [Set.mem_preimage, ← hx]
        exact (rawRV_preimage_iff _ _).mpr ⟨a.val, a.property, rfl⟩
      · rw [Set.mem_preimage, ← hy]
        exact ⟨_, rfl⟩
      · have h1 := congrFun hy j
        have h2 := congrFun hx (π j)
        change z (Sum.inr j) = z (Sum.inl (π j))
        change (a.val (π j)).val = z (Sum.inr j) at h1
        change (a.val (π j)).val = z (Sum.inl (π j)) at h2
        rw [← h1, ← h2]
    · rintro ⟨hl, hr, heqz⟩
      obtain ⟨x, hx, hxz⟩ := (rawRV_preimage_iff _ _).mp hl
      obtain ⟨y, hyz⟩ := hr
      refine ⟨x, y, ⟨⟨x, hx⟩, rfl, ?_⟩, hxz, hyz⟩
      funext j
      apply Subtype.ext
      have h1 := congrFun hyz j
      have h2 := congrFun hxz (π j)
      have h3 := heqz j
      change (y j).val = z (Sum.inr j) at h1
      change (x (π j)).val = z (Sum.inl (π j)) at h2
      change (x (π j)).val = (y j).val
      rw [h2, h1, h3]
  refine ⟨⟨F, hgraph⟩, ?_, ?_⟩
  · intro r r' h
    exact Subtype.ext (hinj r.val r.property r'.val r'.property (congrArg Subtype.val h))
  · intro s
    obtain ⟨r, hr, hrs⟩ := hsurj s.val s.property
    exact ⟨⟨r, hr⟩, Subtype.ext hrs⟩

/-- A coordinate selection that is bijective between two RV sets and carries the label block preserves the
concrete realization. -/
private theorem nearbyLift_forwardLabelValue_reindex {K1 K2 : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) K1) {c | baseCarrier c})
    (B : DefSet (rawRVSpace (M := Carrier) K2) {c | baseCarrier c})
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (hB : (Set.range (fun u : B => fun i => Values.vrv (u.val i))).Finite)
    (π : Fin K2 → Fin K1) (hmaps : ∀ r ∈ A.carrier, (fun j => r (π j)) ∈ B.carrier)
    (hinj : ∀ r ∈ A.carrier, ∀ r' ∈ A.carrier, (fun j => r (π j)) = (fun j => r' (π j)) → r = r')
    (hsurj : ∀ s ∈ B.carrier, ∃ r ∈ A.carrier, (fun j => r (π j)) = s)
    (label : Fin e → Fin K1) (label' : Fin e → Fin K2) (hl : ∀ i, π (label' i) = label i) :
    forwardLabelValue A hA label = forwardLabelValue B hB label' := by
  refine nearbyLift_forwardLabelValue_bijection A B hA hB label label'
    (nearbyLiftReindex A B π hmaps hinj hsurj) fun u i => ?_
  change u.val (label i) = u.val (π (label' i))
  rw [hl i]

end Realization

/-! ### Concrete traces of RES charts -/

section Traces

variable (P : PuiseuxAmbient)

local notation "Γ" => Values.Gamma (M := P.N)
local notation "π" => uniformizerValue P

private theorem nearbyLift_defSet_ext {k : ℕ} {A B : DefSet (rawRVSpace (M := Carrier) k) {c | baseCarrier c}}
    (h : A.carrier = B.carrier) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- **The concrete trace of an RES chart**: the concrete RV tuples whose image in the ambient model lies in
the domain of the chart. -/
def resChartTrace {k : ℕ} (C : RESChart (base P) k) :
    DefSet (rawRVSpace (M := Carrier) C.arity) {c | baseCarrier c} where
  carrier := {x | (fun i => P.e (x i).val) ∈ C.domain}
  definable := by
    obtain ⟨D, -, hmem, -⟩ := ambient_chart_class P.hc P.e (base P) P.hB
      (fun _ h => absurd h (Set.notMem_empty _)) C
    have h : D.carrier = {x | (fun i => P.e (x i).val) ∈ C.domain} := Set.ext hmem
    rw [← h]
    exact D.definable

/-- `Θ` of an RES chart is the class of its concrete trace. -/
theorem resChartTrace_theta {k : ℕ} (C : RESChart (base P) k) :
    ∃ hD : (Set.range (fun u : resChartTrace P C => fun i => Values.vrv (u.val i))).Finite,
      theta P (nativeRESChartClass C) = theta_5_14_concrete (RESDimensionFreeReduction.quotient
        originalPuiseuxGround (resSetClass canonicalInterpret_isCanonical (resChartTrace P C) hD)) := by
  obtain ⟨D, hD, hmem, h⟩ := ambient_chart_class P.hc P.e (base P) P.hB
    (fun _ h => absurd h (Set.notMem_empty _)) C
  have he : D = resChartTrace P C := nearbyLift_defSet_ext (Set.ext hmem)
  subst he
  exact ⟨hD, h⟩

/-- The concrete trace of an RES chart has finitely many value tuples. -/
theorem resChartTrace_finite {k : ℕ} (C : RESChart (base P) k) :
    (Set.range (fun u : resChartTrace P C => fun i => Values.vrv (u.val i))).Finite :=
  (resChartTrace_theta P C).fst

/-- **The concrete trace of a definable part of an RES chart.** -/
def resPieceTrace {k : ℕ} (C : RESChart (base P) k) (I : Set (Fin C.arity → P.N))
    (hI : DefinableOverBase (base P) (fun _ : Fin C.arity => .rv) I) (hs : I ⊆ C.domain) :
    DefSet (rawRVSpace (M := Carrier) C.arity) {c | baseCarrier c} where
  carrier := {x | (fun i => P.e (x i).val) ∈ I}
  definable := by
    obtain ⟨D, -, hmem, -⟩ := theta_classOn P C I hI hs
    have h : D.carrier = {x | (fun i => P.e (x i).val) ∈ I} := Set.ext hmem
    rw [← h]
    exact D.definable

/-- `Θ` of a definable part of an RES chart is the class of its concrete trace. -/
theorem resPieceTrace_theta {k : ℕ} (C : RESChart (base P) k) (I : Set (Fin C.arity → P.N))
    (hI : DefinableOverBase (base P) (fun _ : Fin C.arity => .rv) I) (hs : I ⊆ C.domain) :
    ∃ hD : (Set.range (fun u : resPieceTrace P C I hI hs => fun i => Values.vrv (u.val i))).Finite,
      theta P (classOn C I) = theta_5_14_concrete (RESDimensionFreeReduction.quotient
        originalPuiseuxGround (resSetClass canonicalInterpret_isCanonical (resPieceTrace P C I hI hs) hD)) := by
  obtain ⟨D, hD, hmem, h⟩ := theta_classOn P C I hI hs
  have he : D = resPieceTrace P C I hI hs := nearbyLift_defSet_ext (Set.ext hmem)
  subst he
  exact ⟨hD, h⟩

/-- The concrete trace of a definable part of an RES chart has finitely many value tuples. -/
theorem resPieceTrace_finite {k : ℕ} (C : RESChart (base P) k) (I : Set (Fin C.arity → P.N))
    (hI : DefinableOverBase (base P) (fun _ : Fin C.arity => .rv) I) (hs : I ⊆ C.domain) :
    (Set.range (fun u : resPieceTrace P C I hI hs => fun i => Values.vrv (u.val i))).Finite :=
  (resPieceTrace_theta P C I hI hs).fst

end Traces

/-! ### The relative `h_m` of a bounded chart -/

section HmOver

variable (P : PuiseuxAmbient) {k e : ℕ}

local notation "Γ" => Values.Gamma (M := P.N)
local notation "π" => uniformizerValue P

/-- **The term of weight `w` of the relative `η h_m`**: the concrete realization over the labels of the
trace of the lattice part of weight `w`, times the integer part of `T^{-m w}` evaluated at `𝕃`. -/
def hmOverTerm (a : Chart (base P) k) (ha : RVMeasuredBounds.DomainBounded a) (m : ℕ+)
    (label : Fin e → Fin a.arity) (w : Γ) : RS (labelSpace e) :=
  etaTerm Lunit (-(m : ℚ) * ratValue π w) (1 : Rloc) •
    RS.ofK0 (labelSpace e) (forwardLabelValue (resChartTrace P (fibreChart P a ha m w))
      (resChartTrace_finite P (fibreChart P a ha m w)) label)

/-- **The relative `η h_m` of a bounded chart**, with the label block `label`: the sum over the corrected
weights `w` of the lattice part of the relative classes of the fibres, weighted by the integer part of
`T^{-m w}`. -/
def hmOver (a : Chart (base P) k) (ha : RVMeasuredBounds.DomainBounded a) (m : ℕ+)
    (label : Fin e → Fin a.arity) : RS (labelSpace e) :=
  ∑ w ∈ weights P a ha m, hmOverTerm P a ha m label w

private theorem nearbyLift_push_point (r : Rloc) (x : K0 (labelSpace e)) :
    RS.push (Rel.toPt (labelSpace e)).map (r • RS.ofK0 (labelSpace e) x) =
      (r * algebraMap EquivariantVariety.ModifiedRing Rloc
        (K0.ptRing (K0.push (Rel.toPt (labelSpace e)).map x))) • RS.cls (Rel.toPt pt) := by
  have h1 : RS.push (Rel.toPt (labelSpace e)).map (RS.ofK0 (labelSpace e) x) =
      RS.ofK0 pt (K0.push (Rel.toPt (labelSpace e)).map x) := RS.push_ofK0 _ x
  have h2 := K0.ptRing_smul_pt (K0.push (Rel.toPt (labelSpace e)).map x)
  rw [map_smul, h1]
  conv_lhs => rw [← h2]
  rw [map_smul, RS.cls, ← RS.algebraMap_smul, smul_smul]

private theorem nearbyLift_etaTerm_one_mul (q : ℚ) (y : Rloc) :
    etaTerm Lunit q (1 : Rloc) * y = etaTerm Lunit q y := by
  unfold etaTerm
  split_ifs <;> ring

/-- **Over the point, the relative `η h_m` is `η h_m`**, when the label coordinates of the points of the
chart have value zero or are zero. -/
theorem hmOver_push_point (a : Chart (base P) k) (ha : RVMeasuredBounds.DomainBounded a) (m : ℕ+)
    (label : Fin e → Fin a.arity)
    (hl : ∀ x : Fin a.arity → CanonicalRV.RVSort Carrier, (fun i => P.e (x i).val) ∈ a.domain →
      ∀ i, valuePatternWeights (valuePattern x) (label i) = 0) :
    RS.push (Rel.toPt (labelSpace e)).map (hmOver P a ha m label) =
      zetaCoeff P (RVBoundedRing.objectClass (bdd P a ha)) m • RS.cls (Rel.toPt pt) := by
  rw [zetaCoeff_chart P (bdd P a ha) m, hmOver, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨hD, hθ⟩ := resChartTrace_theta P (fibreChart P a ha m w)
  have hw : ∀ r ∈ (resChartTrace P (fibreChart P a ha m w)).carrier, ∀ i,
      valuePatternWeights (valuePattern r) (label i) = 0 := fun r hr => hl r hr.1.1
  have h3 := forwardLabelValue_push_point_of_weights _ (resChartTrace_finite P (fibreChart P a ha m w)) label hw
  rw [hmOverTerm, nearbyLift_push_point, h3, ← hθ, nearbyLift_etaTerm_one_mul]

end HmOver

/-! ### The chart of a measured RV object -/

section ChartU

open DiamondIntegral.Section7.ChartOfMeasured

variable (P : PuiseuxAmbient) {n e : ℕ}
  (U : DiamondIntegral.Section6.MeasuredRVObject (M := P.N) (P.G.real : Set P.N) n)

local notation "Γ" => Values.Gamma (M := P.N)
local notation "π" => uniformizerValue P

/-- The lattice points of weight `w` of the chart of `U` whose structural coordinates have the values
`π^{z_i/m}`. -/
def liftPiece (m : ℕ+) (w : Γ) (z : Fin n → ℤ) : Set (Fin (chartOf P.hc U).arity → P.N) :=
  {u | u ∈ latticeFibre P (chartOf P.hc U) m w ∧
    ∀ i ∈ Finset.univ, codeValue ((chartOf P.hc U).coordinate u i) = qpow π ((z i : ℚ) / (m : ℕ))}

/-- The lattice points with a prescribed value pattern are definable. -/
theorem liftPiece_definable (hU : U.doublyBounded) (m : ℕ+) (w : Γ) (z : Fin n → ℤ) :
    DefinableOverBase (base P) (fun _ : Fin (chartOf P.hc U).arity => .rv) (liftPiece P U m w z) :=
  coord_values_definable P (chartOf P.hc U) (latticeFibre_definable' P _ (chartOf_bounded P.hc U hU) m w)
    (fun _ hu => hu.1.1) _ (fun _ => qpow_definable P _) Finset.univ

/-- **The concrete label piece of weight `w` and value pattern `z`** of the chart of `U`. -/
def liftPieceSet (hU : U.doublyBounded) (m : ℕ+) (w : Γ) (z : Fin n → ℤ) :
    DefSet (rawRVSpace (M := Carrier) U.object.arity) {c | baseCarrier c} :=
  resPieceTrace P (fibreChart P (chartOf P.hc U) (chartOf_bounded P.hc U hU) m w) (liftPiece P U m w z)
    (liftPiece_definable P U hU m w z) (fun _ hu => hu.1)

/-- The concrete label piece has finitely many value tuples. -/
theorem liftPieceSet_finite (hU : U.doublyBounded) (m : ℕ+) (w : Γ) (z : Fin n → ℤ) :
    (Set.range (fun u : liftPieceSet P U hU m w z => fun i => Values.vrv (u.val i))).Finite :=
  resPieceTrace_finite P _ _ _ _

/-- The concrete label piece is a label piece in the sense of the point-base proof. -/
theorem liftPieceSet_isPiece (hU : U.doublyBounded) (m : ℕ+) (w : Γ) (z : Fin n → ℤ) :
    IsPiece P U m w z (liftPieceSet P U hU m w z) := by
  intro x
  change (_ ∧ ∀ i ∈ Finset.univ, _) ↔ _
  simp only [Finset.mem_univ, true_implies]
  exact Iff.rfl

/-- **The relative `η h_m` of the chart of `U` as a sum over value patterns** (the relative form of
`zetaCoeff_U`): for a doubly bounded `U` with form `1` whose concrete values have the patterns `Z`, the
term of weight `w` is the sum over `z ∈ Z` of the relative classes of the label pieces times `𝕃^{-Σz}`. -/
theorem hmOver_U (hU : U.doublyBounded)
    (hform : ∀ u, DiamondIntegral.Section6.gammaMapValue U.form u = 1) (m : ℕ+) (Z : Finset (Fin n → ℤ))
    (hZ : ∀ (t : Fin U.object.arity → RV) (ht : eRVs P t ∈ U.object.domain.carrier),
      (∀ j, LabelRational m (t j)) → ∃ z ∈ Z, ∀ i, rvq (fcv P U t ht i) = (z i : ℚ) / (m : ℕ))
    (label : Fin e → Fin U.object.arity) :
    hmOver P (chartOf P.hc U) (chartOf_bounded P.hc U hU) m label =
      ∑ w ∈ weights P (chartOf P.hc U) (chartOf_bounded P.hc U hU) m, ∑ z ∈ Z,
        ((Lunit ^ (-(∑ i, z i)) : Rlocˣ) : Rloc) •
          RS.ofK0 (labelSpace e) (forwardLabelValue (liftPieceSet P U hU m w z)
            (liftPieceSet_finite P U hU m w z) label) := by
  unfold hmOver
  refine Finset.sum_congr rfl fun w _ => ?_
  have hd : Pairwise (fun z z' : Z => Disjoint (liftPieceSet P U hU m w z.1).carrier
      (liftPieceSet P U hU m w z'.1).carrier) := by
    intro z z' hzz'
    refine Set.disjoint_left.mpr fun x hx hx' => hzz' (Subtype.ext ?_)
    have h1 := (liftPieceSet_isPiece P U hU m w z.1 x).mp hx
    have h2 := (liftPieceSet_isPiece P U hU m w z'.1 x).mp hx'
    funext i
    have h3 := qpow_injective P ((h1.2 i).symm.trans (h2.2 i))
    have hm : ((m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
    field_simp at h3
    exact_mod_cast h3
  have hc : ∀ x, x ∈ (resChartTrace P (fibreChart P (chartOf P.hc U) (chartOf_bounded P.hc U hU) m w)).carrier ↔
      ∃ z : Z, x ∈ (liftPieceSet P U hU m w z.1).carrier := by
    intro x
    constructor
    · intro hx
      obtain ⟨ht, -, hci⟩ := chart_weight P U hform hx.1.1
      have hrat : ∀ j, LabelRational m (taggedRVEquiv (x j)) := fun j =>
        label_rational_of_lattice P m (hx.1.2 j)
      obtain ⟨z, hz, hzv⟩ := hZ _ ht hrat
      exact ⟨⟨z, hz⟩, (liftPieceSet_isPiece P U hU m w z x).mpr
        ⟨hx, fun i => (hci i).trans (congrArg (qpow π) (hzv i))⟩⟩
    · rintro ⟨z, hz⟩
      exact ((liftPieceSet_isPiece P U hU m w z.1 x).mp hz).1
  have hpart0 := nearbyLift_forwardLabelValue_partition
    (resChartTrace P (fibreChart P (chartOf P.hc U) (chartOf_bounded P.hc U hU) m w)) (resChartTrace_finite P _)
    (fun z : Z => liftPieceSet P U hU m w z.1) (fun z => liftPieceSet_finite P U hU m w z.1) label hd hc
  have hpart := hpart0.trans (Finset.sum_coe_sort Z (fun z => forwardLabelValue (liftPieceSet P U hU m w z)
      (liftPieceSet_finite P U hU m w z) label))
  refine (congrArg (fun v => etaTerm Lunit (-(m : ℚ) * ratValue π w) (1 : Rloc) • RS.ofK0 (labelSpace e) v)
    hpart).trans ?_
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hne : (liftPieceSet P U hU m w z).carrier.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hx' := (liftPieceSet_isPiece P U hU m w z x).mp hx
    obtain ⟨ht, hwt, hci⟩ := chart_weight P U hform hx'.1.1.1
    have hzi : ∀ i, rvq (fcv P U _ ht i) = (z i : ℚ) / (m : ℕ) := fun i =>
      qpow_injective P ((hci i).symm.trans (hx'.2 i))
    have hw' : w = qpow π (((∑ i, z i : ℤ) : ℚ) / (m : ℕ)) := by
      have h1 : w = (chartOf P.hc U).correctedWeight (fun i => P.e (x i).val) := hx'.1.2.symm
      rw [h1, hwt]
      congr 1
      rw [Finset.sum_congr rfl fun i _ => hzi i, ← Finset.sum_div]
      push_cast
      rfl
    rw [hw', ratValue_qpow]
    have hm : ((m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
    have he : -((m : ℕ) : ℚ) * (((∑ i, z i : ℤ) : ℚ) / (m : ℕ)) = ((-(∑ i, z i) : ℤ) : ℚ) := by
      field_simp
      push_cast
      ring
    rw [he, etaTerm_int, one_mul]
  · have hempty : (liftPieceSet P U hU m w z).carrier = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [forwardLabelValue_empty _ _ _ hempty, map_zero, smul_zero, smul_zero]

/-- **Over the point, `hmOver_U` is `zetaCoeff_U`**: with the concrete label pieces, `η h_m [U]` is the sum
over the weights and the value patterns of their classes times `𝕃^{-Σz}`. -/
theorem zetaCoeff_U_of_hmOver (hU : U.doublyBounded)
    (hform : ∀ u, DiamondIntegral.Section6.gammaMapValue U.form u = 1) (m : ℕ+) (Z : Finset (Fin n → ℤ))
    (hZ : ∀ (t : Fin U.object.arity → RV) (ht : eRVs P t ∈ U.object.domain.carrier),
      (∀ j, LabelRational m (t j)) → ∃ z ∈ Z, ∀ i, rvq (fcv P U t ht i) = (z i : ℚ) / (m : ℕ)) :
    zetaCoeff P (RVBoundedRing.objectClass (objOf P.hc P.G.real U hU)) m =
      ∑ w ∈ weights P (chartOf P.hc U) (chartOf_bounded P.hc U hU) m, ∑ z ∈ Z,
        algebraMap _ Rloc (theta_5_14_concrete (RESDimensionFreeReduction.quotient originalPuiseuxGround
          (resSetClass canonicalInterpret_isCanonical (liftPieceSet P U hU m w z)
            (liftPieceSet_finite P U hU m w z)))) * ((Lunit ^ (-(∑ i, z i)) : Rlocˣ) : Rloc) := by
  have h0 : zetaCoeff P (RVBoundedRing.objectClass (objOf P.hc P.G.real U hU)) m • RS.cls (Rel.toPt pt) =
      RS.push (Rel.toPt (labelSpace 0)).map (hmOver P (chartOf P.hc U) (chartOf_bounded P.hc U hU) m
        (Fin.elim0 : Fin 0 → Fin U.object.arity)) :=
    (hmOver_push_point P (chartOf P.hc U) (chartOf_bounded P.hc U hU) m _ fun _ _ i => i.elim0).symm
  have h1 := congrArg RS.ptEquiv h0
  rw [map_smul, RS.ptEquiv_pt, smul_eq_mul, mul_one] at h1
  rw [h1, hmOver_U P U hU hform m Z hZ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [nearbyLift_push_point, map_smul, RS.ptEquiv_pt, smul_eq_mul, mul_one,
    forwardLabelValue_push_point_of_weights _ _ _ fun _ _ i => i.elim0, mul_comm]

end ChartU

/-! ### The truncation of the scaled lift over the labels -/

section Lift

open DiamondIntegral.Section7.ChartOfMeasured

variable (P : PuiseuxAmbient) {n e : ℕ}
  (U : DiamondIntegral.Section6.MeasuredRVObject (M := P.N) (P.G.real : Set P.N) n)
  (m : ℕ+) (L : ℕ) (b : Fin n → ℕ)

local notation "π" => uniformizerValue P

/-- Selection of the free coordinates and the labels, the free coordinates first. -/
private def nearbyLiftSelect (z : Fin n → ℤ) :
    Fin (nfree m L b z + U.object.arity) → Fin (Kt b U.object.arity) :=
  Fin.append (fun s => εt b U.object.arity (.inl ((εf m L b z).symm s).val))
    (fun j => εt b U.object.arity (.inr j))

/-- The class of the residue lines of the free coordinates is a power of `[𝔸]`. -/
private theorem nearbyLift_Lines_realization (z : Fin n → ℤ) :
    realizationModifiedQuotient (DiagonalConstructible.toVarietyRing
      (forwardRESValue (Lines m L b z) (Lines_finite m L b z))) = modifiedAffineLineClass ^ nfree m L b z := by
  have h := Lines_theta m L b z
  rw [theta_5_14_concrete_mk, rawVarietyComparison_apply, rawRESComparison_resSetClass] at h
  exact h

variable (hform : ∀ u, DiamondIntegral.Section6.gammaMapValue U.form u = 1)
variable (Q : Finset (Fin U.object.arity → ℤ))
  (hA : Invariant m b (mixedSet (strace P L (SpecialTransformations.Section4.rvLift U.object))))
  (hQ : Covers m Q (mixedSet (strace P L (SpecialTransformations.Section4.rvLift U.object))))

include hform in
/-- **The class over the labels of a truncation piece** (the relative form of `piece_class`): the part of the
truncation of `t^L 𝕃U` over a label piece `D` is the product of `D` and the residue lines of the free
coordinates, and the label block is carried by `D`. -/
theorem piece_classOver {w : Values.Gamma (M := P.N)} {z : Fin n → ℤ}
    {D : DefSet (rawRVSpace (M := Carrier) U.object.arity) {c | baseCarrier c}} (hD : IsPiece P U m w z D)
    (hDf : (Set.range (fun u : D => fun i => Values.vrv (u.val i))).Finite)
    (hz0 : ∀ i, 0 ≤ z i + (m : ℕ) * L) (hzb : ∀ i, lead m L z i ≤ b i)
    (lab : Fin e → Fin U.object.arity) :
    forwardLabelValue (Tpiece b (fullTruncDefSet m b Q (strace_definableOver P L _) hA hQ) D)
        (Tpiece_finite b _ (fullTruncSet_finite_values m b Q _ hA hQ) D)
        (εt b U.object.arity ∘ (Sum.inr ∘ lab)) =
      modifiedAffineLineClass ^ nfree m L b z • forwardLabelValue D hDf lab := by
  let T := fullTruncDefSet m b Q (strace_definableOver P L (SpecialTransformations.Section4.rvLift U.object)) hA hQ
  let PD := resSetProduct canonicalInterpret_isCanonical (Lines m L b z) D (Lines_finite m L b z) hDf
  have hPD : (Set.range (fun u : PD => fun i => Values.vrv (u.val i))).Finite :=
    originalDomain_finite_values canonicalInterpret_isCanonical _
  have h1 : forwardLabelValue (Tpiece b T D) (Tpiece_finite b _ (fullTruncSet_finite_values m b Q _ hA hQ) D)
      (εt b U.object.arity ∘ (Sum.inr ∘ lab)) = forwardLabelValue PD hPD (Fin.natAdd (nfree m L b z) ∘ lab) := by
    refine nearbyLift_forwardLabelValue_reindex _ _ _ _ (nearbyLiftSelect P U m L b z) ?_ ?_ ?_ _ _
      (fun i => by simp only [nearbyLiftSelect, Function.comp_apply, Fin.append_right])
    · rintro r ⟨hrT, hrD⟩
      rw [resSetProduct_mem]
      refine ⟨?_, ?_⟩
      · rw [mem_Lines]
        intro s'
        simp only [nearbyLiftSelect, Fin.append_left]
        obtain ⟨p, -, -, rfl⟩ := (mem_fullTruncSet_iff m b _ r).mp hrT
        rw [truncOf_coeff]
        exact coeffRV_mem_line _ _
      · convert hrD using 1
        funext j
        simp only [nearbyLiftSelect, Fin.append_right]
    · rintro r ⟨hrT, hrD⟩ r' ⟨hr'T, -⟩ heq
      obtain ⟨⟨x, t⟩, hp, -, rfl⟩ := (mem_fullTruncSet_iff m b _ r).mp hrT
      obtain ⟨⟨x', t'⟩, hp', -, rfl⟩ := (mem_fullTruncSet_iff m b _ r').mp hr'T
      have hlab : t = t' := funext fun j => by
        have h := congrFun heq (Fin.natAdd _ j)
        simp only [nearbyLiftSelect, Fin.append_right, truncOf_label] at h
        exact taggedRVEquiv.symm.injective h
      subst hlab
      have hDp : (fun j => rvTag (t j)) ∈ D.carrier := by
        convert hrD using 1
        funext j
        exact (truncOf_label m b (x, t) j).symm
      obtain ⟨_hU, u, hu, hz⟩ := labels_data P U m hform hD hDp
      obtain ⟨_hU1, hx⟩ := (mem_lift P U L x t).mp hp
      obtain ⟨_hU2, hx'⟩ := (mem_lift P U L x' t).mp hp'
      have hxu : ∀ i, rvOfField (tInv L * x i) = some (u i) := fun i => (hx i).trans (hu i)
      have hx'u : ∀ i, rvOfField (tInv L * x' i) = some (u i) := fun i => (hx' i).trans (hu i)
      funext a
      obtain ⟨c, rfl⟩ : ∃ c, a = εt b _ c := ⟨(εt b _).symm a, by simp⟩
      rcases c with kk | j
      · by_cases hf : lead m L z kk.1 < (kk.2 : ℕ)
        · have h := congrFun heq (Fin.castAdd _ (εf m L b z ⟨kk, hf⟩))
          simpa only [nearbyLiftSelect, Fin.append_left, Equiv.symm_apply_apply] using h
        · push Not at hf
          rw [truncOf_coeff, truncOf_coeff]
          simp only [truncPoint]
          rcases Nat.lt_or_eq_of_le hf with hlt | heq'
          · rw [(cf_lift m L x hxu z hz hz0 kk.1 kk.2).1 hlt, (cf_lift m L x' hx'u z hz hz0 kk.1 kk.2).1 hlt]
          · rw [(cf_lift m L x hxu z hz hz0 kk.1 kk.2).2 heq', (cf_lift m L x' hx'u z hz hz0 kk.1 kk.2).2 heq']
      · rw [truncOf_label, truncOf_label]
    · intro s hs
      rw [resSetProduct_mem] at hs
      obtain ⟨hsL, hsD⟩ := hs
      rw [mem_Lines] at hsL
      let t : Fin U.object.arity → RV := fun j => taggedRVEquiv (s (Fin.natAdd _ j))
      have htD : (fun j => rvTag (t j)) ∈ D.carrier := by
        convert hsD using 1
        funext j
        exact taggedRVEquiv.symm_apply_apply _
      obtain ⟨hU, u, hu, hz⟩ := labels_data P U m hform hD htD
      let c : Idx b → ℂ := fun kk =>
        if h : lead m L z kk.1 < (kk.2 : ℕ) then
          lineCoeff (taggedRVEquiv (s (Fin.castAdd _ (εf m L b z ⟨kk, h⟩))))
        else if (kk.2 : ℕ) = lead m L z kk.1 then ((u kk.1).2 : ℂ) else 0
      let x := polyRep m b c
      have hlead : ∀ i, c ⟨i, ⟨lead m L z i, Nat.lt_succ_of_le (hzb i)⟩⟩ = ((u i).2 : ℂ) := by
        intro i
        simp only [c, lt_irrefl, dite_false, ite_true]
      have hrv : ∀ i, rvOfField (tInv L * x i) = some (u i) := by
        intro i
        have hui : u i = (Multiplicative.ofAdd ((z i : ℚ) / (m : ℕ)), (u i).2) :=
          Prod.ext (by show (u i).1 = Multiplicative.ofAdd ((z i : ℚ) / (m : ℕ)); rw [← hz i]; rfl) rfl
        rw [hui]
        apply rv_of_coeffs
        · intro δ hδ
          rw [cf_tInv_mul]
          by_cases hlev : ∃ j : Fin (b i + 1), δ + L = lev m j
          · obtain ⟨j, hj⟩ := hlev
            rw [hj, cf_polyRep_level]
            have hjl : (j : ℕ) < lead m L z i := by
              rw [← lev_lt_lead_iff m L z i (hz0 i)]
              linarith
            simp only [c, not_lt.mpr hjl.le, dite_false, hjl.ne, ite_false]
          · push Not at hlev
            exact cf_polyRep_of_not_level m b c i _ hlev
        · rw [cf_tInv_mul]
          have he : (z i : ℚ) / (m : ℕ) + L = lev m ((⟨lead m L z i, Nat.lt_succ_of_le (hzb i)⟩ :
              Fin (b i + 1)) : ℕ) := (lev_lead m L z i (hz0 i)).symm
          rw [he, cf_polyRep_level, hlead]
      have hlift : (x, t) ∈ mixedSet (strace P L (SpecialTransformations.Section4.rvLift U.object)) :=
        (mem_lift P U L x t).mpr ⟨hU, fun i => (hrv i).trans (hu i).symm⟩
      have hRI : RI m (x, t) := by
        refine ⟨fun i => ⟨polyRep_rational m b c i, polyRep_integral m b c i⟩, fun j => ?_⟩
        have h1 := ((hD _).mp htD).1.1.2 j
        exact label_rational_of_lattice P m (r := rvTag (t j)) h1
      refine ⟨truncOf m b (x, t), ⟨(mem_fullTruncSet_iff m b _ _).mpr ⟨_, hlift, hRI, rfl⟩, ?_⟩, ?_⟩
      · convert htD using 1
        funext j
        exact truncOf_label m b (x, t) j
      · funext a
        refine Fin.addCases (fun s' => ?_) (fun j => ?_) a
        · simp only [nearbyLiftSelect, Fin.append_left]
          rw [truncOf_coeff]
          set kk := ((εf m L b z).symm s')
          have hf : lead m L z kk.val.1 < (kk.val.2 : ℕ) := kk.property
          change rvTag (truncPoint m b (polyRep m b c) kk.val) = _
          rw [truncPoint_polyRep]
          simp only [c, hf, dite_true]
          have hk : (⟨kk.val, hf⟩ : Free m L b z) = kk := rfl
          rw [hk, Equiv.apply_symm_apply]
          apply taggedRVEquiv.injective
          change coeffRV (lev m kk.val.2) (lineCoeff (taggedRVEquiv (s (Fin.castAdd _ s')))) = _
          exact coeffRV_lineCoeff (hsL s')
        · simp only [nearbyLiftSelect, Fin.append_right]
          rw [truncOf_label]
          exact taggedRVEquiv.symm_apply_apply _
  have h2 := forwardLabelValue_product (Lines m L b z) D PD (Lines_finite m L b z) hDf hPD lab
    (fun u => resSetProduct_mem canonicalInterpret_isCanonical _ _ _ _ u)
  rw [h1, h2, nearbyLift_Lines_realization]

include hform in
/-- **The normalized class over the labels of the truncation of `t^L 𝕃U`** (the relative form of
`fullClass_lift`): with labels a block `lab` of the labels of `U`, it is `𝕃^{-mnL}` times the sum over the
weights `w` and the value patterns `z ∈ Z` of the relative classes of the label pieces times `𝕃^{-Σz}`. -/
theorem fullClassOver_lift (hU : U.doublyBounded) (Z : Finset (Fin n → ℤ))
    (hZ : ∀ (t : Fin U.object.arity → RV) (ht : eRVs P t ∈ U.object.domain.carrier),
      (∀ j, LabelRational m (t j)) → ∃ z ∈ Z, ∀ i, rvq (fcv P U t ht i) = (z i : ℚ) / (m : ℕ))
    (D : Values.Gamma (M := P.N) → (Fin n → ℤ) →
      DefSet (rawRVSpace (M := Carrier) U.object.arity) {c | baseCarrier c})
    (hDf : ∀ w z, (Set.range (fun u : D w z => fun i => Values.vrv (u.val i))).Finite)
    (hD : ∀ w z, IsPiece P U m w z (D w z))
    (hz0 : ∀ z ∈ Z, ∀ i, 0 ≤ z i + (m : ℕ) * L) (hzb : ∀ z ∈ Z, ∀ i, lead m L z i ≤ b i)
    (lab : Fin e → Fin U.object.arity) :
    fullClassOver m b Q (strace_definableOver P L _) hA hQ (Sum.inr ∘ lab) =
      Linv (n * ((m : ℕ) * L)) • ∑ w ∈ weights P (chartOf P.hc U) (chartOf_bounded P.hc U hU) m, ∑ z ∈ Z,
        ((Lunit ^ (-(∑ i, z i)) : Rlocˣ) : Rloc) •
          RS.ofK0 (labelSpace e) (forwardLabelValue (D w z) (hDf w z) lab) := by
  set W := weights P (chartOf P.hc U) (chartOf_bounded P.hc U hU) m
  let T := fullTruncDefSet m b Q (strace_definableOver P L (SpecialTransformations.Section4.rvLift U.object)) hA hQ
  let I := ↥(W ×ˢ Z)
  have hd : Pairwise (fun i j : I =>
      Disjoint (Tpiece b T (D i.1.1 i.1.2)).carrier (Tpiece b T (D j.1.1 j.1.2)).carrier) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun r hri hrj => hij ?_
    have h1 := (hD _ _ _).mp hri.2
    have h2 := (hD _ _ _).mp hrj.2
    apply Subtype.ext
    apply Prod.ext
    · exact h1.1.2.symm.trans h2.1.2
    · funext i'
      have h3 := qpow_injective P ((h1.2 i').symm.trans (h2.2 i'))
      have hm : ((m : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
      field_simp at h3
      exact_mod_cast h3
  have hcov : ∀ r, r ∈ T.carrier ↔ ∃ i : I, r ∈ (Tpiece b T (D i.1.1 i.1.2)).carrier := by
    intro r
    constructor
    · intro hr
      obtain ⟨⟨x, t⟩, hp, hRI, rfl⟩ := (mem_fullTruncSet_iff m b _ r).mp hr
      obtain ⟨ht, -⟩ := (mem_lift P U L x t).mp hp
      obtain ⟨z, hz, hzv⟩ := hZ t ht hRI.2
      have hdom : (fun j => P.e (rvTag (t j)).val) ∈ (chartOf P.hc U).domain := ⟨eRVs P t, ht, rfl⟩
      have hlat : (fun j => P.e (rvTag (t j)).val) ∈ latticeDomain P (chartOf P.hc U) m :=
        ⟨hdom, fun j => lattice_of_label_rational P m (hRI.2 j)⟩
      let w := (chartOf P.hc U).correctedWeight (fun j => P.e (rvTag (t j)).val)
      have hw : w ∈ W := (mem_weights P _ _ m w).mpr ⟨_, hlat, rfl⟩
      have hlabD : (fun j => rvTag (t j)) ∈ (D w z).carrier := by
        refine (hD w z _).mpr ⟨⟨hlat, rfl⟩, fun i => ?_⟩
        obtain ⟨ht', -, hci⟩ := chart_weight P U hform hdom
        rw [hci i]
        exact congrArg (qpow π) (hzv i)
      refine ⟨⟨(w, z), Finset.mem_product.mpr ⟨hw, hz⟩⟩, hr, ?_⟩
      convert hlabD using 1
      funext j
      exact truncOf_label m b (x, t) j
    · rintro ⟨i, hr, -⟩
      exact hr
  have hpart := nearbyLift_forwardLabelValue_partition T (fullTruncSet_finite_values m b Q _ hA hQ)
    (fun i : I => Tpiece b T (D i.1.1 i.1.2))
    (fun i => Tpiece_finite b T (fullTruncSet_finite_values m b Q _ hA hQ) _)
    (εt b U.object.arity ∘ (Sum.inr ∘ lab)) hd hcov
  have hsum := hpart.trans ((Finset.sum_coe_sort (W ×ˢ Z) (fun p => forwardLabelValue (Tpiece b T (D p.1 p.2))
    (Tpiece_finite b T (fullTruncSet_finite_values m b Q _ hA hQ) _)
    (εt b U.object.arity ∘ (Sum.inr ∘ lab)))).trans (Finset.sum_product _ _ _))
  unfold fullClassOver
  rw [hsum, map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [piece_classOver P U m L b hform Q hA hQ (hD w z) (hDf w z) (hz0 z hz) (hzb z hz) lab, map_smul,
    ← RS.algebraMap_smul, smul_smul, smul_smul]
  congr 1
  rw [map_pow, ← Lunit_val, mul_comm, units_identity _ _ _ _ (exponent_eq m L b z (hz0 z hz) (hzb z hz)),
    mul_comm]

end Lift

/-! ### The relative `h_m` of a lift is the class of its truncation -/

section LiftClass

open DiamondIntegral.Section7.ChartOfMeasured

variable (P : PuiseuxAmbient) {n : ℕ}
  (U : DiamondIntegral.Section6.MeasuredRVObject (M := P.N) (P.G.real : Set P.N) n)

/-- **The truncation class of a lift over the labels** (the relative form of `lift_class`). For a doubly
bounded measured RV object `U` with form `1`, at large scales `L` and cutoffs `b`, and for every block `lab`
of labels of `U`, the normalized class over the labels of the truncation of `t^L 𝕃U` is
`hmOver [U] · 𝕃^{-mnL}`. -/
theorem hmOver_eq_fullClassOver (hU : U.doublyBounded)
    (hform : ∀ u, DiamondIntegral.Section6.gammaMapValue U.form u = 1) (m : ℕ+) :
    ∃ L0 b0 : ℕ, ∀ L, L0 ≤ L → ∀ b : Fin n → ℕ, (∀ i, b0 + (m : ℕ) * L ≤ b i) →
      ∀ (Q : Finset (Fin U.object.arity → ℤ))
        (hA : Invariant m b (mixedSet (strace P L (SpecialTransformations.Section4.rvLift U.object))))
        (hQ : Covers m Q (mixedSet (strace P L (SpecialTransformations.Section4.rvLift U.object))))
        {e : ℕ} (lab : Fin e → Fin U.object.arity),
        fullClassOver m b Q (strace_definableOver P L _) hA hQ (Sum.inr ∘ lab) =
          Linv (n * ((m : ℕ) * L)) • hmOver P (chartOf P.hc U) (chartOf_bounded P.hc U hU) m lab := by
  obtain ⟨a, c, hpat⟩ := value_patterns P U hU m
  refine ⟨a.natAbs, c.toNat, fun L hL b hb Q hA hQ e lab => ?_⟩
  have hbox : ∀ z ∈ (patternBox a c : Finset (Fin n → ℤ)), ∀ i, a ≤ z i ∧ z i ≤ c := fun z hz i =>
    Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz i)
  have hm1 : (1 : ℤ) ≤ (m : ℕ) := by exact_mod_cast m.pos
  have hz0 : ∀ z ∈ (patternBox a c : Finset (Fin n → ℤ)), ∀ i, 0 ≤ z i + (m : ℕ) * L := by
    intro z hz' i
    have h1 := (hbox z hz' i).1
    have h2 : (a.natAbs : ℤ) ≤ L := by exact_mod_cast hL
    have h3 : -(a.natAbs : ℤ) ≤ a := by omega
    nlinarith
  have hzb : ∀ z ∈ (patternBox a c : Finset (Fin n → ℤ)), ∀ i, lead m L z i ≤ b i := by
    intro z hz' i
    have h1 := (hbox z hz' i).2
    have h2 := hb i
    unfold lead
    have h3 : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
    omega
  rw [fullClassOver_lift P U m L b hform Q hA hQ hU (patternBox a c) hpat (liftPieceSet P U hU m)
    (liftPieceSet_finite P U hU m) (liftPieceSet_isPiece P U hU m) hz0 hzb lab,
    hmOver_U P U hU hform m (patternBox a c) hpat lab]

end LiftClass

end MotivicDuality.Section2

