import MotivicDualitySection2.NearbyTruncChain
import «section 8».TruncSteps
import «section 6».RetainedRVTags

/-!
# Special covariant chains preserve the truncation classes over the labels

The point-base proof compares the normalized truncation classes of the two ends of a special covariant
chain (`chain_teq`): each step respects congruence at cofinally many cutoffs, and the comparisons are
chained by transitivity. Here the same is done for the classes over the space of labels
(`fullClassOver`, `TEqOver`). Every step of a special covariant chain keeps the old residue coordinates as
the tail of the new ones (`SpecialCovariantChain.retainsRV`), so a block of label coordinates among the
residue coordinates of the source is carried to the block `rvTailIndex _ ∘ label` of the target.

* `chain_rv_le`, `chain_retains`: the residue arity grows along a chain, and the old residue coordinates
  are kept as its tail.
* `labelValues_strace`: label coordinates of value zero on the concrete points have value zero on the
  scaled traces.
* `chain_labelValues`, `chain_goodOver`: if the label coordinates of the source have value zero, so have
  those of the target, and both ends are good over their labels.
* `chain_teq_over`: the relative classes of the two ends agree, at every level `m`, scale and cutoff.
* Regression: `chain_teq_of_over` recovers `chain_teq` from the relative statement with an empty label
  block.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section9
open DiamondIntegral.Section2
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Hm DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section6 (SpecialCovariantChain rvTailIndex rvTailIndex_self rvTailIndex_comp
  regularization regularization_bijective)
open Labelled

local instance nearbyChainTruncStructure : LRV.Structure Carrier := canonicalInterpret
local instance nearbyChainTruncModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

/-! ### Label coordinates along a chain -/

section Labels

variable (P : PuiseuxAmbient) {n e : ℕ}
variable (Gv : Type) [LinearOrderedCommGroupWithZero Gv] [Valued (VF P.N) Gv]

/-- The residue arity does not decrease along a special covariant chain. -/
theorem chain_rv_le {r s : ℕ} {A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N)}
    {B : DefSet (rawMixedSpace (M := P.N) n s) (P.G.real : Set P.N)} {f : Map A B}
    (h : SpecialCovariantChain (G := Gv) A B f) : r ≤ s :=
  h.retainsRV.fst

/-- **A special covariant chain keeps the old residue coordinates**: the `i`-th residue coordinate of a
point is the `rvTailIndex _ i`-th residue coordinate of its image. -/
theorem chain_retains {r s : ℕ} {A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N)}
    {B : DefSet (rawMixedSpace (M := P.N) n s) (P.G.real : Set P.N)} {f : Map A B}
    (h : SpecialCovariantChain (G := Gv) A B f) (hrs : r ≤ s) :
    ∀ (a : A) (i : Fin r), (f a).val.2 (rvTailIndex hrs i) = a.val.2 i := by
  obtain ⟨_, hf⟩ := h.retainsRV
  exact hf

/-- **Label values on the scaled traces.** If the label coordinates of the concrete points of `A` have
value zero, so do those of the points of every scaled trace (scaling does not move residue coordinates). -/
theorem labelValues_strace {r : ℕ} (A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N))
    (label : Fin e → Fin r)
    (h0 : ∀ p : (Fin n → Ser) × (Fin r → RV), ePoint P p ∈ A.carrier → ∀ i, value (p.2 (label i)) = 0) :
    ∀ L, ∀ p ∈ mixedSet (strace P L A), ∀ i, value (p.2 (label i)) = 0 := by
  intro L p hp i
  exact h0 (unscaleP L p) ((mem_strace P L A p).mp hp) i

/-- **The label values are carried along a chain**: if the label coordinates of the points of the traces
of the source have value zero, so do the retained coordinates of the points of the traces of the target. -/
theorem chain_labelValues {r s : ℕ} {A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N)}
    {B : DefSet (rawMixedSpace (M := P.N) n s) (P.G.real : Set P.N)} {f : Map A B}
    (h : SpecialCovariantChain (G := Gv) A B f) (hrs : r ≤ s) (label : Fin e → Fin r)
    (hval : ∀ L, ∀ p ∈ mixedSet (strace P L A), ∀ i, value (p.2 (label i)) = 0) :
    ∀ L, ∀ p ∈ mixedSet (strace P L B), ∀ i, value (p.2 ((rvTailIndex hrs ∘ label) i)) = 0 :=
  fun L => labelValues_of_bijective P L f (h.bijective P.G.model00) label (rvTailIndex hrs ∘ label)
    (fun a i => chain_retains P Gv h hrs a (label i)) (hval L)

end Labels

/-! ### Chains -/

section Chain

variable (P : PuiseuxAmbient) {n e : ℕ} (m : ℕ+)
variable (Gv : Type) [LinearOrderedCommGroupWithZero Gv] [Valued (VF P.N) Gv]
variable (hv : ∀ x y : VF P.N, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

include hv in
/-- **Both ends of a chain are good over their labels**, when the label coordinates of the source have
value zero at every scale; the labels of the target are the retained ones. -/
theorem chain_goodOver {r s : ℕ} {A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N)}
    {B : DefSet (rawMixedSpace (M := P.N) n s) (P.G.real : Set P.N)} {f : Map A B}
    (h : SpecialCovariantChain (G := Gv) A B f) (hrs : r ≤ s) (label : Fin e → Fin r)
    (hval : ∀ L, ∀ p ∈ mixedSet (strace P L A), ∀ i, value (p.2 (label i)) = 0) :
    GoodOver P m A label ∧ GoodOver P m B (rvTailIndex hrs ∘ label) := by
  obtain ⟨hA', hB'⟩ := chain_proper P Gv hv h
  exact ⟨goodOver_of_values P m (good_of_proper P m Gv hv A hA') label hval,
    goodOver_of_values P m (good_of_proper P m Gv hv B hB') _ (chain_labelValues P Gv h hrs label hval)⟩

include hv in
/-- **Special covariant chains preserve the relative normalized truncation classes.** If the label
coordinates `label` of the source have value zero at every scale, the classes over the labels of the source,
with labels `label`, and of the target, with the retained labels `rvTailIndex hrs ∘ label`, agree at every
level `m`, scale and cutoff. -/
theorem chain_teq_over {r s : ℕ} {A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N)}
    {B : DefSet (rawMixedSpace (M := P.N) n s) (P.G.real : Set P.N)} {f : Map A B}
    (h : SpecialCovariantChain (G := Gv) A B f) (hrs : r ≤ s) (label : Fin e → Fin r)
    (hval : ∀ L, ∀ p ∈ mixedSet (strace P L A), ∀ i, value (p.2 (label i)) = 0) :
    TEqOver P m A B label (rvTailIndex hrs ∘ label) := by
  induction h with
  | identity A hA =>
      have hl : rvTailIndex hrs ∘ label = label := funext fun i => rvTailIndex_self (label i)
      rw [hl]
      exact teqOver_refl P m A label
  | regularize A hA hVF =>
      have hc := SpecialCovariantChain.regularize (G := Gv) A hA hVF
      obtain ⟨gA, gB⟩ := chain_goodOver P m Gv hv hc hrs label hval
      exact teqOver_of_step P m gA gB (regularization A) (regularization_bijective A)
        (regularize_compat P m Gv hv A hA hVF) (fun a i => chain_retains P Gv hc hrs a (label i))
  | centripetal A D =>
      have hc := SpecialCovariantChain.centripetal (G := Gv) A D
      obtain ⟨gA, gB⟩ := chain_goodOver P m Gv hv hc hrs label hval
      exact teqOver_of_step P m gA gB D.bijection (D.bijective P.G.model00)
        (centripetal_compat P m Gv hv A D) (fun a i => chain_retains P Gv hc hrs a (label i))
  | zeroCentered A D =>
      have hc := SpecialCovariantChain.zeroCentered (G := Gv) A D
      obtain ⟨gA, gB⟩ := chain_goodOver P m Gv hv hc hrs label hval
      exact teqOver_of_step P m gA gB D.bijection (D.bijective P.G.model00)
        (zeroCentered_compat P m A D) (fun a i => chain_retains P Gv hc hrs a (label i))
  | comp hf hg ihf ihg =>
      have h1 := chain_rv_le P Gv hf
      have h2 := chain_rv_le P Gv hg
      obtain ⟨gA, gB⟩ := chain_goodOver P m Gv hv hf h1 label hval
      have hvalB := chain_labelValues P Gv hf h1 label hval
      obtain ⟨-, gC⟩ := chain_goodOver P m Gv hv hg h2 (rvTailIndex h1 ∘ label) hvalB
      have e1 := ihf h1 label hval
      have e2 := ihg h2 (rvTailIndex h1 ∘ label) hvalB
      have hl : rvTailIndex h2 ∘ (rvTailIndex h1 ∘ label) = rvTailIndex hrs ∘ label :=
        funext fun i => rvTailIndex_comp h1 h2 (label i)
      rw [hl] at e2 gC
      exact teqOver_trans P m gA gB gC e1 e2

include hv in
/-- **The relative comparison along a chain, with its labels**: the residue arity grows, both ends are
good over their labels, and the relative classes agree. -/
theorem chain_teq_over_good {r s : ℕ} {A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N)}
    {B : DefSet (rawMixedSpace (M := P.N) n s) (P.G.real : Set P.N)} {f : Map A B}
    (h : SpecialCovariantChain (G := Gv) A B f) (label : Fin e → Fin r)
    (hval : ∀ L, ∀ p ∈ mixedSet (strace P L A), ∀ i, value (p.2 (label i)) = 0) :
    ∃ hrs : r ≤ s, GoodOver P m A label ∧ GoodOver P m B (rvTailIndex hrs ∘ label) ∧
      TEqOver P m A B label (rvTailIndex hrs ∘ label) :=
  ⟨chain_rv_le P Gv h, (chain_goodOver P m Gv hv h (chain_rv_le P Gv h) label hval).1,
    (chain_goodOver P m Gv hv h (chain_rv_le P Gv h) label hval).2,
    chain_teq_over P m Gv hv h (chain_rv_le P Gv h) label hval⟩

/-! ### Regression to the point -/

include hv in
/-- **Regression: `chain_teq` is `chain_teq_over` with an empty label block, pushed to the point.** -/
theorem chain_teq_of_over {r s : ℕ} {A : DefSet (rawMixedSpace (M := P.N) n r) (P.G.real : Set P.N)}
    {B : DefSet (rawMixedSpace (M := P.N) n s) (P.G.real : Set P.N)} {f : Map A B}
    (h : SpecialCovariantChain (G := Gv) A B f) : TEq P m A B := by
  have hval : ∀ L, ∀ p ∈ mixedSet (strace P L A), ∀ i : Fin 0, value (p.2 ((Fin.elim0 : Fin 0 → Fin r) i)) = 0 :=
    fun _ _ _ i => i.elim0
  obtain ⟨gA, gB⟩ := chain_goodOver P m Gv hv h (chain_rv_le P Gv h) Fin.elim0 hval
  exact teq_of_teqOver P m gA gB (chain_teq_over P m Gv hv h (chain_rv_le P Gv h) Fin.elim0 hval)

end Chain

end MotivicDuality.Section2
