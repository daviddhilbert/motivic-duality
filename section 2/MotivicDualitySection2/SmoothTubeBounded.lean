import MotivicDualitySection2.SmoothTube
import MotivicDualitySection2.BaseBounded

/-! # Bounded degree of smooth tubes -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry Topology TopologicalSpace FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4
open SpecialTransformations.Section9 (vfValue_min_le_sub)
open DiamondIntegral.Section2 (RVValueDoublyBounded rv tupleRV vfValue)
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section6
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.GammaCells (qpow)
open DiamondIntegral.Section8.PuiseuxValues (uniformizerValue qpow_definable)
open DiamondIntegral.Section8.Hm Labelled

open scoped AlgebraicGeometry

open private vfScale_label vfUnpack_snd from MotivicDualitySection2.BaseClasses

private theorem mem_tubeBounded_totalGraph {e : ℕ} {Λ : Labels e}
    (X : LabelledVFObject Λ) (x : Fin X.A.vfArity → VFU) (t : Fin (X.A.rvArity + e) → RV0U) :
    (x, t) ∈ X.totalGraph.carrier ↔
      ∃ h : (x, t ∘ Fin.castAdd e) ∈ X.A.domain.carrier,
        (X.h ⟨(x, t ∘ Fin.castAdd e), h⟩).val = t ∘ Fin.natAdd X.A.rvArity := by
  change (∃ a : X.A.domain, (a.val.1, Fin.append a.val.2 (X.h a).val) = (x, t)) ↔ _
  constructor
  · rintro ⟨⟨⟨a, b⟩, hab⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hb : Fin.append b (X.h ⟨(a, b), hab⟩).val ∘ Fin.castAdd e = b :=
      funext (Fin.append_left _ _)
    refine ⟨hb.symm ▸ hab, ?_⟩
    have ha : (⟨(a, Fin.append b (X.h ⟨(a, b), hab⟩).val ∘ Fin.castAdd e), hb.symm ▸ hab⟩ :
        X.A.domain) = ⟨(a, b), hab⟩ := Subtype.ext (Prod.ext rfl hb)
    rw [ha]
    exact (funext (Fin.append_right _ _)).symm
  · rintro ⟨h, ht⟩
    refine ⟨⟨(x, t ∘ Fin.castAdd e), h⟩, Prod.ext rfl ?_⟩
    rw [ht]
    funext i
    exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

private theorem mem_tubeBounded_scaledLiftGraph {e r k : ℕ} {Λ : Labels e}
    (U : LabelledRVObject Λ k) (hU : IsTotallyFinite U)
    (γ : Fin r → GammaU) (hγ : ∀ i, GammaDefinableClosureAtBase S_base (γ i))
    (x : Fin (r + k) → VFU) (t : Fin ((0 + U.arity) + e) → RV0U) :
    (x, t) ∈ ((U.liftObject hU).scale (smoothTubeOpenBallProduct γ hγ)).totalGraph.carrier ↔
      (∀ i, (γ i).val < vfValue (x (Fin.castAdd k i))) ∧
      ∃ ht : (t ∘ Fin.castAdd e ∘ Fin.natAdd 0) ∈ U.domain.carrier,
        tupleRV 𝕌 (x ∘ Fin.natAdd r) = (U.p ⟨_, ht⟩).val ∧
        (U.label ⟨_, ht⟩).val = t ∘ Fin.natAdd (0 + U.arity) := by
  let A := smoothTubeOpenBallProduct γ hγ
  let X := U.liftObject hU
  let Y := X.scale A
  let q := (x, t ∘ Fin.castAdd e)
  have hdom : q ∈ Y.A.domain.carrier ↔
      (∀ i, (γ i).val < vfValue (x (Fin.castAdd k i))) ∧
      ∃ ht : (t ∘ Fin.castAdd e ∘ Fin.natAdd 0) ∈ U.domain.carrier,
        tupleRV 𝕌 (x ∘ Fin.natAdd r) = (U.p ⟨_, ht⟩).val := by
    change q ∈ (gammaGroundMixedProductDomain A.domain X.A.domain).carrier ↔ _
    rw [mem_gammaGroundMixedProductDomain]
    rfl
  have hlabel (h : q ∈ Y.A.domain.carrier) :
      (Y.h ⟨q, h⟩).val = (U.label ⟨_, ((hdom.mp h).2).choose⟩).val := by
    rw [vfScale_label]
    apply congrArg (fun u : U.domain => (U.label u).val)
    apply Subtype.ext
    exact congrArg Prod.snd (vfUnpack_snd A.domain X.A.domain ⟨q, h⟩)
  change (x, t) ∈ Y.totalGraph.carrier ↔ _
  rw [mem_tubeBounded_totalGraph]
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨(hdom.mp h).1, ((hdom.mp h).2).choose, ((hdom.mp h).2).choose_spec,
      (hlabel h).symm.trans ht⟩
  · rintro ⟨hx, hUdom, hrv, ht⟩
    have h := hdom.mpr ⟨hx, hUdom, hrv⟩
    exact ⟨h, (hlabel h).trans ht⟩

private theorem tubeBounded_scaledLift_properInvariant {e r k : ℕ} {Λ : ResidueLabels e}
    (U : LabelledRVObject Λ.toGammaGroundDefSet k) (hU : IsTotallyFinite U)
    (γ : Fin r → GammaU) (hγ : ∀ i, GammaDefinableClosureAtBase S_base (γ i))
    (δ : Fin k → GammaU)
    (hδ : ∀ (u : U.domain) i, Values.vrv ((U.p u).val i) = (δ i).val)
    (hdom : RVValueDoublyBounded U.domain.carrier)
    (hname : ∀ ρ ∈ Set.range (Fin.append γ δ), (ambient.G.real : Set 𝕌).Definable LRV
      {z : Fin 1 → 𝕌 | z 0 ∈ Values.gammaPullback {ρ}}) :
    ProperInvariant (ambient.G.real : Set 𝕌)
      ((U.liftObject hU).scale (smoothTubeOpenBallProduct γ hγ)).totalGraph.carrier := by
  let Y := (U.liftObject hU).scale (smoothTubeOpenBallProduct γ hγ)
  let α := Fin.append γ δ
  refine ⟨Y.totalGraph.definable, ?_, ?_, ?_⟩
  · obtain ⟨ρ, hρ⟩ := Finite.bddBelow_range α
    refine ⟨ρ, ?_⟩
    rintro ⟨x, t⟩ ht i
    obtain ⟨hx, hu, hrv, _⟩ := (mem_tubeBounded_scaledLiftGraph U hU γ hγ x t).mp ht
    change ρ.val ≤ vfValue (x i)
    refine (show ρ.val ≤ (α i).val from hρ (Set.mem_range_self i)).trans ?_
    refine Fin.addCases (m := r) (n := k) (fun i => ?_) (fun i => ?_) i
    · simpa only [α, Fin.append_left] using (hx i).le
    · have hv : vfValue (x (Fin.natAdd r i)) = (δ i).val :=
        (congrArg Values.vrv (congrFun hrv i)).trans (hδ ⟨_, hu⟩ i)
      simpa only [α, Fin.append_right] using hv.ge
  · obtain ⟨ρ, hρ⟩ := hdom
    refine ⟨max ρ 1, ?_⟩
    rintro ⟨x, t⟩ ht i
    obtain ⟨_, hu, _, hlabel⟩ := (mem_tubeBounded_scaledLiftGraph U hU γ hγ x t).mp ht
    change ((max ρ 1)⁻¹).val ≤ Values.vrv (t i) ∧ Values.vrv (t i) ≤ (max ρ 1).val
    refine Fin.addCases (m := 0 + U.arity) (n := e) (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (m := 0) (n := U.arity) (fun i => (Fin.elim0 i : False).elim) (fun k => ?_) j
      have h := hρ _ hu k
      exact ⟨(Subtype.coe_le_coe.mpr (inv_le_inv' (le_max_left ρ 1))).trans h.1,
        h.2.trans (Subtype.coe_le_coe.mpr (le_max_left ρ 1))⟩
    · have h : Values.vrv (t (Fin.natAdd (0 + U.arity) j)) = 1 :=
        (congrArg Values.vrv (congrFun hlabel j)).symm.trans
          (Λ.value_one _ (U.label ⟨_, hu⟩).property j)
      change ((max ρ 1)⁻¹).val ≤ Values.vrv (t (Fin.natAdd (0 + U.arity) j)) ∧
        Values.vrv (t (Fin.natAdd (0 + U.arity) j)) ≤ (max ρ 1).val
      rw [h]
      change (max ρ 1)⁻¹ ≤ (1 : GammaU) ∧ (1 : GammaU) ≤ max ρ 1
      exact ⟨by simpa only [inv_one] using inv_le_inv' (le_max_right ρ (1 : GammaU)),
        le_max_right ρ 1⟩
  · intro t
    refine ⟨α, fun i => (hname (α i) (Set.mem_range_self i)).mono Set.subset_union_left, ?_⟩
    have step (x y : Fin (r + k) → VFU) (hxy : DiamondIntegral.Section6.Congruent α x y)
        (hx : (x, t) ∈ Y.totalGraph.carrier) : (y, t) ∈ Y.totalGraph.carrier := by
      obtain ⟨hb, hu, hrv, hl⟩ := (mem_tubeBounded_scaledLiftGraph U hU γ hγ x t).mp hx
      apply (mem_tubeBounded_scaledLiftGraph U hU γ hγ y t).mpr
      refine ⟨fun i => ?_, hu, ?_, hl⟩
      · have hc : (γ i).val < vfValue (x (Fin.castAdd k i) - y (Fin.castAdd k i)) := by
          simpa only [α, Fin.append_left] using hxy (Fin.castAdd k i)
        have hv := vfValue_min_le_sub (x (Fin.castAdd k i))
          (x (Fin.castAdd k i) - y (Fin.castAdd k i))
        rw [sub_sub_cancel] at hv
        exact (lt_min (hb i) hc).trans_le hv
      · funext i
        have hv : vfValue (x (Fin.natAdd r i)) = (δ i).val :=
          (congrArg Values.vrv (congrFun hrv i)).trans (hδ ⟨_, hu⟩ i)
        have hc : (δ i).val < vfValue (y (Fin.natAdd r i) - x (Fin.natAdd r i)) := by
          simpa only [α, Fin.append_right] using hxy.symm (Fin.natAdd r i)
        exact (rv_eq_of_close_at_radius (δ i) hv.le hc).trans (congrFun hrv i)
    intro x y hxy
    exact ⟨step x y hxy, step y x (DiamondIntegral.Section6.Congruent.symm hxy)⟩

private theorem tubeBounded_fixedRVValues {k : ℕ} {D : Set (Fin k → RV0U)}
    (γ : Fin k → GammaU) (hγ : ∀ u ∈ D, ∀ i, Values.vrv (u i) = (γ i).val) :
    RVValueDoublyBounded D := by
  obtain ⟨ρ, hρ⟩ := (Set.finite_range fun i => max (γ i) (γ i)⁻¹).bddAbove
  refine ⟨ρ, fun u hu i => ?_⟩
  rw [hγ u hu i]
  change ρ⁻¹ ≤ γ i ∧ γ i ≤ ρ
  have hi := hρ (Set.mem_range_self i)
  exact ⟨by simpa only [inv_inv] using inv_le_inv' ((le_max_right _ _).trans hi),
    (le_max_left _ _).trans hi⟩

private theorem tubeBounded_qpow_named (q : ℚ) :
    (ambient.G.real : Set 𝕌).Definable LRV
      {z : Fin 1 → 𝕌 | z 0 ∈ Values.gammaPullback {qpow (uniformizerValue ambient) q}} :=
  ((emptyGamma_sorted_definable_iff ambient.hc (ambient.G.real : Set 𝕌)
    (fun _ : Fin 1 => .rv) _).mp (qpow_definable ambient q)).1

open private keptCount zeroCount positiveCount stratumPiece stratumKeep stratumZero stratumPositive
  scaleValue stratum_kept_value stratum_arity from MotivicDualitySection2.SmoothTube
open private cls_mem_boundedOfDegree_of_lift from MotivicDualitySection2.BaseBounded

variable {m n : ℕ} {q : Fin m → ℚ} {U B : Object}
variable (f : Morphism U (rationalAffineObject q)) [IsClosedImmersion f.hom]
variable (N : ℕ+) (b : Fin m → ℤ) (p : Morphism U B) (c : ResidueChart B) (C : Set U.scheme)
variable (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) (hB : TrivialAction B)
variable (hC : IsConstructible C) (hCinv : U.Invariant C)

include hCinv in
private theorem tubeBounded_stratum (β : Fin n ↪ Fin m) (Z : Finset (Fin m))
    (hstratum : C ⊆ (embeddingCoordinates f).etaleLocus 0 β ∩
      smoothTubeZeroPattern (embeddingCoordinates f) 0 Z) (j : c.pres.index) :
    KLabelledVF.cls ((smoothTube f N b p c C hb hB hC).piece j) ∈
      KLabelledVF.boundedOfDegree (c.labels j).toGammaGroundDefSet n := by
  let X := stratumPiece f p c C hC j N b hb hB
  let V := smoothTubeStratumRV f p c C hC j N b hb hB hCinv β Z hstratum
  let hV := smoothTubeStratumRV_finite f p c C hC j N b hb hB hCinv β Z hstratum
  let A := smoothTubeStratumBalls (q := q) β Z
  let Y := (V.liftObject hV).scale A
  let γ (i : Fin (zeroCount β Z)) := scaleValue (q := q) (stratumZero β Z i)
  let δ (i : Fin (positiveCount β Z)) := scaleValue (q := q) (stratumKeep Z (stratumPositive β Z i))
  let γcentre (i : Fin (keptCount Z)) := scaleValue (q := q) (stratumKeep Z i)
  have hγ := stratum_kept_value f p c C hC j N b hb hB hCinv β Z hstratum
  have hvalues (u : V.domain) (i : Fin (keptCount Z + c.dim j)) :
      Values.vrv (u.val i) = (Fin.append γcentre (fun _ : Fin (c.dim j) => (1 : GammaU)) i).val := by
    obtain ⟨z, hz⟩ := (smoothTubeResidueCentre_mem_iff X (stratumKeep Z) γcentre hγ u.val).mp u.property
    rw [← hz]
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · simpa only [Fin.append_left] using hγ z j
    · rw [Fin.append_right, Fin.append_right]
      exact (c.labels j).value_one _ (X.h z).property k
  have hproper : ProperInvariant (ambient.G.real : Set 𝕌) Y.totalGraph.carrier := by
    refine tubeBounded_scaledLift_properInvariant V hV γ
      (fun i => smoothTube_qpow_definable (q (stratumZero β Z i))) δ ?_ ?_ ?_
    · intro u i
      change Values.vrv (u.val (Fin.castAdd (c.dim j) (stratumPositive β Z i))) = (δ i).val
      simpa only [Fin.append_left] using hvalues u (Fin.castAdd (c.dim j) (stratumPositive β Z i))
    · exact tubeBounded_fixedRVValues _ fun u hu i => hvalues ⟨u, hu⟩ i
    · rintro _ ⟨i, rfl⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        exact tubeBounded_qpow_named _
      · rw [Fin.append_right]
        exact tubeBounded_qpow_named _
  have hdeg : Y.A.vfArity = n :=
    (Nat.add_comm (zeroCount β Z) (positiveCount β Z)).trans (stratum_arity β Z)
  rw [KLabelledVF.cls_iso (smoothTube_stratum_product f p c C hC j N b hb hB hCinv β Z hstratum)]
  obtain ⟨W, hW, hBounded, _, ⟨g, hg⟩, _⟩ := integral_eq_doublyBounded Y hproper
  have hY : KLabelledVF.cls Y ∈ KLabelledVF.boundedOfDegree (c.labels j).toGammaGroundDefSet Y.A.vfArity :=
    cls_mem_boundedOfDegree_of_lift (hU := hW) hBounded ⟨g, hg⟩
  exact (congrArg (fun k => KLabelledVF.cls Y ∈
    KLabelledVF.boundedOfDegree (c.labels j).toGammaGroundDefSet k) hdeg).mp hY

include hCinv in
/-- The class of a smooth tube is bounded in the relative dimension of its source. -/
theorem smoothTube_bounded [SmoothOfRelativeDimension n U.toC] :
    KVF.cls (smoothTube f N b p c C hb hB hC) ∈ KVF.boundedOfDegree c n := by
  obtain ⟨S, hS, hSinv, hSC, hpart⟩ := smoothTube_embedding_strata (n := n) f C hC N b hb hCinv
  intro j
  change KLabelledVF.cls ((smoothTube f N b p c C hb hB hC).piece j) ∈ _
  rw [smoothTube_class_partition f p c C hC j N b hb hB hCinv S hS hSinv
    (fun i _ hx => (hSC i hx).1.1) hpart]
  apply AddSubgroup.sum_mem
  intro i _
  exact tubeBounded_stratum f N b p c (S i) hb hB (hS i) (hSinv i) i.1 i.2
    (fun _ hx => ⟨(hSC i hx).1.2, (hSC i hx).2⟩) j

include hCinv in
/-- The geometric volume of a smooth tube is its bounded volume scaled by the inverse Lefschetz power. -/
theorem smoothTube_volG_of_volB [SmoothOfRelativeDimension n U.toC] :
    volG c (KVF.cls (smoothTube f N b p c C hb hB hC)) =
      (↑(Lunit⁻¹ ^ n) : Rloc) • RS.ofK0 B (volB c (KVF.cls (smoothTube f N b p c C hb hB hC))) :=
  volG_of_boundedOfDegree (smoothTube_bounded f N b p c C hb hB hC hCinv)

end MotivicDuality.Section2
