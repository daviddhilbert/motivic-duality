import FubiniTheorems.Fubini.Completed18GroundLiftInput
import FubiniTheorems.Fubini.Completed18TwoOrders
import IntegrationSection5.GammaUnaryChain
import IntegrationSection6.CanonicalFiniteContractionIsomorphisms
import IntegrationSection6.CommonHeadOrderComparison
import IntegrationSection6.ContractionOrderBridge
import IntegrationSection6.FinitePullbackPartitionGluing
import IntegrationSection6.GammaContractionExtensionIsomorphisms
import IntegrationSection6.GammaFiniteMixedBijections
import IntegrationSection6.GammaRVParameterFieldBase
import IntegrationSection6.GammaUnaryChainUnivRealization
import IntegrationSection6.KernelDegreeZero
import IntegrationSection6.PreparedPartitionBlowups
import IntegrationSection6.UnaryPartitionImageFactors
import MotivicDualitySection2.LabelledGround

/-! # The kernel theorem with RV parameters -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2.Labelled

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section5 SpecialTransformations.Section7
open IntegrationInACVF.Section5 IntegrationInACVF.Section6 IntegrationInACVF.Section6.FiniteRV
open DiamondIntegral.Section8.Closed (ambient)

variable {M : Type} [sM : LRV.Structure M] [hM : M ⊨ Axioms.ACVF]
variable {B : Base (M := M)} {S : Set M} {n a b k : ℕ}

/-- Contraction order preserves the blowup class with selected RV coordinates. -/
theorem contraction_order_independent_small {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hs : Saturated M κ) (h00 : M ⊨ Axioms.ACVF00)
    (hreal : Cardinal.mk B.real < κ) (hgamma : Cardinal.mk B.gamma < κ)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ B.gamma) (hδ1 : 1 < δ) (FBase : VFFieldBase B.real)
    (n : ℕ) :
    ContractionOrderIndependent hκ.le hs h00 hreal n := by
  induction n with
  | zero =>
    intro a k U hU ρ hfin σ υ C E hC hE P Q
    have he : υ = σ := Subsingleton.elim _ _
    subst υ
    exact gamma_same_order_recursive_comparison hκ hs h00 hreal hgamma δ hδ hδ1 U hU ρ hfin σ C E hC hE P Q
  | succ n ih =>
    intro a k U hU ρ hfin σ υ C E hC hE P Q
    by_cases h0 : σ 0 = υ 0
    · exact gamma_common_head_order_comparison hκ hs h00 hreal hgamma δ hδ hδ1 FBase ih
        U hU ρ hfin σ υ h0 C E hC hE P Q
    · cases n with
      | zero => exact False.elim (h0 (by apply Fin.ext; omega))
      | succ n =>
        obtain ⟨π, hπ0, hπ1⟩ := exists_contraction_bridge_order σ υ h0
        obtain ⟨D, hD, _, _, _⟩ := standard_contraction_exists_with_natural_graph hs h00 B hreal FBase
          (Set.subset_univ _) U hU π
        obtain ⟨F, hF, _, _, _⟩ := standard_contraction_exists_with_natural_graph hs h00 B hreal FBase
          (Set.subset_univ _) U hU ((swapFirstTwo n).trans π)
        obtain ⟨R⟩ := gammaSelectedRVPresentation_exists D.target (gamma_program_final_set D.program hD)
          (orderedSelectedIndex D.program ρ)
          (ordered_selected_fibres_finite hκ.le hs hreal D.program hD ρ (vfPermutation_selected_finite U π ρ hfin))
        obtain ⟨T⟩ := gammaSelectedRVPresentation_exists F.target (gamma_program_final_set F.program hF)
          (orderedSelectedIndex F.program ρ)
          (ordered_selected_fibres_finite hκ.le hs hreal F.program hF ρ
            (vfPermutation_selected_finite U ((swapFirstTwo n).trans π) ρ hfin))
        have H1 := gamma_common_head_order_comparison hκ hs h00 hreal hgamma δ hδ hδ1 FBase ih
          U hU ρ hfin σ π hπ0.symm C D hC hD P R
        have hFirst : ((swapFirstTwo n).trans π) 0 = υ 0 := by
          change π (swapFirstTwo n 0) = υ 0
          rw [swapFirstTwo_zero]
          exact hπ1
        have H3 := gamma_common_head_order_comparison hκ hs h00 hreal hgamma δ hδ hδ1 FBase ih
          U hU ρ hfin ((swapFirstTwo n).trans π) υ hFirst F E hF hE T Q
        have H := lemma_6_16_selected_univ hκ hs h00 hreal hgamma δ hδ hδ1
          (fun t x => DiamondIntegral.Section5.completed_two_order_input hκ hs h00
            ⟨(B.real ∪ Set.range (fun j => (t j).val)) ∪ Set.range (fun j => (x j).val), B.gamma⟩
            (small_union_range hκ.le _
              (small_union_range hκ.le B.real hreal (fun j => (t j).val)) (fun j => (x j).val))
            δ hδ hδ1)
          U hU ρ hfin D F hD hF
        have Hcast := H.castDegree (orderedVolumeDegree_eq (n + 2) k).symm
        have H2 := Hcast.corollary_6_6
          (gammaContractionPresentationIso hκ.le hs hreal (Set.subset_univ _) hU ρ hfin D hD R)
          (gammaContractionPresentationIso hκ.le hs hreal (Set.subset_univ _) hU ρ hfin F hF T)
        exact H1.trans (H2.trans H3)

/-- Finite contractions with selected RV coordinates have the same blowup class over the
universal real presentation. -/
theorem selected_contractions_all_orders_univ_small {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hs : Saturated M κ) (h00 : M ⊨ Axioms.ACVF00)
    (hreal : Cardinal.mk B.real < κ) (hgamma : Cardinal.mk B.gamma < κ)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ B.gamma) (hδ1 : 1 < δ) (FBase : VFFieldBase B.real)
    (U : DefSet (M := M) Set.univ n a) (hU : GammaSetDefinable B (carrier U)) (ρ : Fin k → Fin a)
    (hfin : ∀ (x : Fin n → VF (M := M)) (t : Fin k → RV (M := M)),
      {r : Fin a → RV (M := M) | (x, r) ∈ carrier U ∧ r ∘ ρ = t}.Finite)
    {σ υ : Equiv.Perm (Fin n)} (C : StandardContraction U σ) (E : StandardContraction U υ)
    (hC : GammaProgramDefinable B C.program) (hE : GammaProgramDefinable B E.program) :
    GammaIsp hκ.le hs h00 hreal
      (gammaFiniteSelectedContraction hκ.le hs hreal (Set.subset_univ _) hU ρ hfin C hC)
      (gammaFiniteSelectedContraction hκ.le hs hreal (Set.subset_univ _) hU ρ hfin E hE) := by
  obtain ⟨P⟩ := gammaSelectedRVPresentation_exists C.target (gamma_program_final_set C.program hC)
    (orderedSelectedIndex C.program ρ)
    (ordered_selected_fibres_finite hκ.le hs hreal C.program hC ρ (vfPermutation_selected_finite U σ ρ hfin))
  obtain ⟨Q⟩ := gammaSelectedRVPresentation_exists E.target (gamma_program_final_set E.program hE)
    (orderedSelectedIndex E.program ρ)
    (ordered_selected_fibres_finite hκ.le hs hreal E.program hE ρ (vfPermutation_selected_finite U υ ρ hfin))
  have H := contraction_order_independent_small hκ hs h00 hreal hgamma δ hδ hδ1 FBase n
    U hU ρ hfin σ υ C E hC hE P Q
  have H' := H.corollary_6_6
    (gammaIsoSymm (gammaContractionPresentationIso hκ.le hs hreal (Set.subset_univ _) hU ρ hfin C hC P))
    (gammaIsoSymm (gammaContractionPresentationIso hκ.le hs hreal (Set.subset_univ _) hU ρ hfin E hE Q))
  have H'' := H'.castDegree (orderedVolumeDegree_eq n k)
  simpa only [gammaCastDegree_symm] using H''

/-- Finite contractions with selected RV coordinates have the same blowup class in any real
presentation. -/
theorem selected_contractions_all_orders_small {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hs : Saturated M κ) (h00 : M ⊨ Axioms.ACVF00)
    (hreal : Cardinal.mk B.real < κ) (hgamma : Cardinal.mk B.gamma < κ)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ B.gamma) (hδ1 : 1 < δ) (FBase : VFFieldBase B.real)
    (hBS : B.real ⊆ S)
    (U : DefSet (M := M) S n a) (hU : GammaSetDefinable B (carrier U)) (ρ : Fin k → Fin a)
    (hfin : ∀ (x : Fin n → VF (M := M)) (t : Fin k → RV (M := M)),
      {r : Fin a → RV (M := M) | (x, r) ∈ carrier U ∧ r ∘ ρ = t}.Finite)
    {σ υ : Equiv.Perm (Fin n)} (C : StandardContraction U σ) (E : StandardContraction U υ)
    (hC : GammaProgramDefinable B C.program) (hE : GammaProgramDefinable B E.program) :
    GammaIsp hκ.le hs h00 hreal
      (gammaFiniteSelectedContraction hκ.le hs hreal hBS hU ρ hfin C hC)
      (gammaFiniteSelectedContraction hκ.le hs hreal hBS hU ρ hfin E hE) := by
  have H := selected_contractions_all_orders_univ_small hκ hs h00 hreal hgamma δ hδ hδ1 FBase
    (extendBase U (Set.subset_univ _)) hU ρ hfin
    (extendStandardContraction C (Set.subset_univ _)) (extendStandardContraction E (Set.subset_univ _))
    (gamma_extendStandardContraction C (Set.subset_univ _) hC) (gamma_extendStandardContraction E (Set.subset_univ _) hE)
  exact H.corollary_6_6
    (gammaSelectedContractionExtensionIso hκ.le hs hreal hBS (Set.subset_univ _) hU ρ hfin C hC)
    (gammaSelectedContractionExtensionIso hκ.le hs hreal hBS (Set.subset_univ _) hU ρ hfin E hE)

/-- Finite standard contractions in any two orders have the same blowup class. -/
theorem finite_contractions_all_orders_small {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hs : Saturated M κ) (h00 : M ⊨ Axioms.ACVF00)
    (hreal : Cardinal.mk B.real < κ) (hgamma : Cardinal.mk B.gamma < κ)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ B.gamma) (hδ1 : 1 < δ) (FBase : VFFieldBase B.real)
    (hBS : B.real ⊆ S)
    (U : DefSet (M := M) S n a) (hU : GammaSetDefinable B (carrier U))
    (hfin : ∀ x : Fin n → VF (M := M), {r : Fin a → RV (M := M) | (x, r) ∈ carrier U}.Finite)
    {σ υ : Equiv.Perm (Fin n)} (C : StandardContraction U σ) (E : StandardContraction U υ)
    (hC : GammaProgramDefinable B C.program) (hE : GammaProgramDefinable B E.program) :
    GammaIsp hκ.le hs h00 hreal (gammaFiniteContraction hκ.le hs hreal hBS hU hfin C hC)
      (gammaFiniteContraction hκ.le hs hreal hBS hU hfin E hE) :=
  (selected_contractions_all_orders_small hκ hs h00 hreal hgamma δ hδ hδ1 FBase hBS U hU
    Fin.elim0 (empty_selected_fibres U hfin) C E hC hE).corollary_6_6
      (gammaIsoSymm (gammaEmptySelectedContractionIso hκ.le hs hreal hBS hU hfin C hC))
      (gammaIsoSymm (gammaEmptySelectedContractionIso hκ.le hs hreal hBS hU hfin E hE))

/-- A finite standard contraction of an RV pullback has the blowup class of its RV data. -/
theorem pullback_contraction_comparison_small {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hs : Saturated M κ) (h00 : M ⊨ Axioms.ACVF00)
    (hreal : Cardinal.mk B.real < κ) (hgamma : Cardinal.mk B.gamma < κ)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ B.gamma) (hδ1 : 1 < δ) (FBase : VFFieldBase B.real)
    (hBS : B.real ⊆ S)
    (U : DefSet (M := M) S n a) (hU : GammaSetDefinable B (carrier U)) (hPull : IsRVPullback (carrier U))
    (hfin : ∀ x : Fin n → VF (M := M), {r : Fin a → RV (M := M) | (x, r) ∈ carrier U}.Finite)
    (hUF : Map.FiniteFibres (rvObjectVolume (pullbackObject U)))
    {σ : Equiv.Perm (Fin n)} (C : StandardContraction U σ) (hC : GammaProgramDefinable B C.program) :
    GammaIsp hκ.le hs h00 hreal (gammaPullbackAt hBS U hU hUF).toGamma
      (gammaFiniteContraction hκ.le hs hreal hBS hU hfin C hC) := by
  obtain ⟨D, hD, ⟨e⟩⟩ := exists_canonical_finite_contraction_iso hκ.le hs hreal hBS U hU hPull hfin hUF
  exact (finite_contractions_all_orders_small hκ hs h00 hreal hgamma δ hδ hδ1 FBase hBS
    U hU hfin D C hD hC).corollary_6_6 e (gammaIsoRefl _)

/-- A definable unary chain preserves the blowup class of finite standard contractions. -/
theorem unary_chain_contractions_small {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hs : Saturated M κ) (h00 : M ⊨ Axioms.ACVF00)
    (hreal : Cardinal.mk B.real < κ) (hgamma : Cardinal.mk B.gamma < κ)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ B.gamma) (hδ1 : 1 < δ) (FBase : VFFieldBase B.real)
    {U : DefSet (M := M) Set.univ (n + 1) a} {V : DefSet (M := M) Set.univ (n + 1) b}
    (T : UnaryChain Set.univ (n + 1) U V) :
    ∀ (_hT : GammaUnaryChainDefinable B T)
    (hU : GammaSetDefinable B (carrier U)) (hV : GammaSetDefinable B (carrier V))
    (hfinU : ∀ x : Fin (n + 1) → VF (M := M), {r : Fin a → RV (M := M) | (x, r) ∈ carrier U}.Finite)
    (hfinV : ∀ x : Fin (n + 1) → VF (M := M), {r : Fin b → RV (M := M) | (x, r) ∈ carrier V}.Finite)
    {σ υ : Equiv.Perm (Fin (n + 1))} (C : StandardContraction U σ) (E : StandardContraction V υ)
    (hC : GammaProgramDefinable B C.program) (hE : GammaProgramDefinable B E.program),
    GammaIsp hκ.le hs h00 hreal (gammaFiniteContraction hκ.le hs hreal (Set.subset_univ _) hU hfinU C hC)
      (gammaFiniteContraction hκ.le hs hreal (Set.subset_univ _) hV hfinV E hE) := by
  induction T with
  | nil U =>
    intro hT hU hV hfinU hfinV σ υ C E hC hE
    exact finite_contractions_all_orders_small hκ hs h00 hreal hgamma δ hδ hδ1 FBase
      (Set.subset_univ _) U hU hfinU C E hC hE
  | @cons a c b U W V i f hf hi tail ih =>
    intro hT hU hV hfinU hfinV σ υ C E hC hE
    let fΓ : GammaIso B (carrier U) (carrier W) := ⟨Equiv.ofBijective f hf, hT.1⟩
    have hW := fΓ.target_definable (gammaLogicInput B)
    have hfinW := finite_rv_fibres_of_gamma_bijection hκ.le hs hreal f hf hT.1 hfinU
    let ρ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
    obtain ⟨D, hD, _, _, _⟩ := standard_contraction_exists_with_natural_graph hs h00 B hreal FBase
      (Set.subset_univ _) U hU ρ
    obtain ⟨F, hF, _, _, _⟩ := standard_contraction_exists_with_natural_graph hs h00 B hreal FBase
      (Set.subset_univ _) W hW ρ
    have H1 := finite_contractions_all_orders_small hκ hs h00 hreal hgamma δ hδ hδ1 FBase
      (Set.subset_univ _) U hU hfinU C D hC hD
    have hi' : UnaryRelative f (ρ 0) := by simpa only [ρ, Equiv.swap_apply_left] using hi
    have H2 := corollary_6_15_finite hκ hs h00 hreal hgamma δ hδ hδ1 (Set.subset_univ _)
      U W hU hW hfinU hfinW f hf hT.1 hi' D F hD hF
    have H3 := ih hT.2 hW hV hfinW hfinV F E hF hE
    exact H1.trans (H2.trans H3)

/-- RV pullbacks joined by a definable unary chain have the same blowup class. -/
theorem pullback_unary_chain_comparison_small {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hs : Saturated M κ) (h00 : M ⊨ Axioms.ACVF00)
    (hreal : Cardinal.mk B.real < κ) (hgamma : Cardinal.mk B.gamma < κ)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ B.gamma) (hδ1 : 1 < δ) (FBase : VFFieldBase B.real)
    (U : DefSet (M := M) Set.univ (n + 1) a) (V : DefSet (M := M) Set.univ (n + 1) b)
    (hU : GammaSetDefinable B (carrier U)) (hV : GammaSetDefinable B (carrier V))
    (hUP : IsRVPullback (carrier U)) (hVP : IsRVPullback (carrier V))
    (hfinU : ∀ x : Fin (n + 1) → VF (M := M), {r : Fin a → RV (M := M) | (x, r) ∈ carrier U}.Finite)
    (hfinV : ∀ x : Fin (n + 1) → VF (M := M), {r : Fin b → RV (M := M) | (x, r) ∈ carrier V}.Finite)
    (hUF : Map.FiniteFibres (rvObjectVolume (pullbackObject U)))
    (hVF : Map.FiniteFibres (rvObjectVolume (pullbackObject V)))
    (T : GammaUnaryChain B (n + 1) (carrier U) (carrier V)) :
    GammaIsp hκ.le hs h00 hreal (gammaPullbackAt (Set.subset_univ _) U hU hUF).toGamma
      (gammaPullbackAt (Set.subset_univ _) V hV hVF).toGamma := by
  have Ht := gammaUnaryChain_univ_realization T hU hV
  have hUeq : gammaDefSetUniv (carrier U) hU = U := defSet_eq_of_carrier_eq rfl
  have hVeq : gammaDefSetUniv (carrier V) hV = V := defSet_eq_of_carrier_eq rfl
  rw [hUeq, hVeq] at Ht
  obtain ⟨t, ht⟩ := Ht
  obtain ⟨C, hC, _, _, _⟩ := standard_contraction_exists_with_natural_graph hs h00 B hreal FBase
    (Set.subset_univ _) U hU (Equiv.refl _)
  obtain ⟨E, hE, _, _, _⟩ := standard_contraction_exists_with_natural_graph hs h00 B hreal FBase
    (Set.subset_univ _) V hV (Equiv.refl _)
  have H1 := pullback_contraction_comparison_small hκ hs h00 hreal hgamma δ hδ hδ1 FBase
    (Set.subset_univ _) U hU hUP hfinU hUF C hC
  have H2 := unary_chain_contractions_small hκ hs h00 hreal hgamma δ hδ hδ1 FBase
    t ht hU hV hfinU hfinV C E hC hE
  have H3 := pullback_contraction_comparison_small hκ hs h00 hreal hgamma δ hδ hδ1 FBase
    (Set.subset_univ _) V hV hVP hfinV hVF E hE
  exact H1.trans (H2.trans H3.symm)

/-- Isomorphic lifts of finite RV objects in positive degree give a common blowup. -/
theorem kernel_positive_small {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hs : Saturated M κ) (h00 : M ⊨ Axioms.ACVF00)
    (hreal : Cardinal.mk B.real < κ) (hgamma : Cardinal.mk B.gamma < κ)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ B.gamma) (hδ1 : 1 < δ) (FBase : VFFieldBase B.real)
    (U V : GammaRVFiniteObject B (n + 1)) (e : GammaIso B U.lift V.lift) :
    GammaIsp hκ.le hs h00 hreal U V := by
  let UA := gammaUniversalObject U
  let VA := gammaUniversalObject V
  let A := typedLift UA.object.obj
  let C := typedLift VA.object.obj
  have hA : GammaSetDefinable B (carrier A) := by rw [typedLift_carrier]; exact U.toGammaRVObject.lift_definable
  have hC : GammaSetDefinable B (carrier C) := by rw [typedLift_carrier]; exact V.toGammaRVObject.lift_definable
  let e' : GammaIso B (carrier A) (carrier C) := e.congr (typedLift_carrier UA.object.obj).symm (typedLift_carrier VA.object.obj).symm
  obtain ⟨Q, _⟩ := lemma_5_6_iso hκ.le hs h00 hreal δ hδ1 e'
  let D := unaryPartitionSource e' Q
  let E := unaryPartitionTarget e' Q
  have hD (i : Q.pieces) : GammaSetDefinable B (carrier (D i)) := Q.definable i.val i.property
  have hE (i : Q.pieces) : GammaSetDefinable B (carrier (E i)) :=
    (gammaRestrictionIso e' i.val (Q.subset i.val i.property) (Q.definable i.val i.property)).target_definable (gammaLogicInput B)
  have hDA (i : Q.pieces) : carrier (D i) ⊆ carrier A := Q.subset i.val i.property
  have hEC (i : Q.pieces) : carrier (E i) ⊆ carrier C := gammaRestrictionTarget_subset e' i.val (Q.subset i.val i.property)
  have hDdisj (i j : Q.pieces) (hij : i ≠ j) : Disjoint (carrier (D i)) (carrier (D j)) :=
    Q.disjoint i.val i.property j.val j.property (fun h => hij (Subtype.ext h))
  have hEdisj (i j : Q.pieces) (hij : i ≠ j) : Disjoint (carrier (E i)) (carrier (E j)) :=
    gammaRestrictionTarget_disjoint e' i.val j.val (Q.subset i.val i.property) (Q.subset j.val j.property) (hDdisj i j hij)
  obtain ⟨P⟩ := prepared_mixed_partition_exists (Nat.zero_lt_succ n) hs h00 hreal FBase A hA
    (typedLift_pullback UA.object.obj) D hD hDA hDdisj (unaryPartitionSource_cover e' Q)
  obtain ⟨R⟩ := prepared_mixed_partition_exists (Nat.zero_lt_succ n) hs h00 hreal FBase C hC
    (typedLift_pullback VA.object.obj) E hE hEC hEdisj (unaryPartitionTarget_cover e' Q)
  obtain ⟨hPF, HU⟩ := prepared_partition_blowup hκ.le hs h00 hreal UA D P
  obtain ⟨hRF, HV⟩ := prepared_partition_blowup hκ.le hs h00 hreal VA E R
  have hPΓ := GammaChainDefinable.target B P.special.chain P.gamma
  have hRΓ := GammaChainDefinable.target B R.special.chain R.gamma
  have hfinA : ∀ x : Fin (n + 1) → VF (M := M),
      {r : Fin (rvObjectArity UA.object.obj) → RV (M := M) | (x, r) ∈ carrier A}.Finite := by
    intro x
    simpa only [A, typedLift_carrier] using finite_lift_fibres_of_finite_volume UA.object.obj UA.object.property x
  have hfinC : ∀ x : Fin (n + 1) → VF (M := M),
      {r : Fin (rvObjectArity VA.object.obj) → RV (M := M) | (x, r) ∈ carrier C}.Finite := by
    intro x
    simpa only [C, typedLift_carrier] using finite_lift_fibres_of_finite_volume VA.object.obj VA.object.property x
  have hfinP := finite_rv_fibres_of_gamma_bijection hκ.le hs hreal P.special.toMap P.special.bijective
    (GammaChainDefinable.graph (gammaLogicInput B) P.special.chain P.gamma) hfinA
  have hfinR := finite_rv_fibres_of_gamma_bijection hκ.le hs hreal R.special.toMap R.special.bijective
    (GammaChainDefinable.graph (gammaLogicInput B) R.special.chain R.gamma) hfinC
  have H := gamma_pullback_partition_gluing hκ.le hs h00 hreal P.target R.target hPΓ hRΓ hPF hRF
    P.pieces R.pieces P.definable R.definable P.subset R.subset P.disjoint R.disjoint
    P.piecePullback R.piecePullback Finset.univ P.cover R.cover (fun i => by
      obtain ⟨t⟩ := unaryPartition_image_factor e' Q i
      let chain := (gammaUnaryChainInverse (P.unary i)).append (t.append (R.unary i))
      exact pullback_unary_chain_comparison_small hκ hs h00 hreal hgamma δ hδ hδ1 FBase
        (P.pieces i) (R.pieces i) (P.definable i) (R.definable i) (P.piecePullback i) (R.piecePullback i)
        (fun x => (hfinP x).subset (fun r hr => P.subset i hr))
        (fun x => (hfinR x).subset (fun r hr => R.subset i hr))
        (pullback_finite_of_subset (P.subset i) hPF) (pullback_finite_of_subset (R.subset i) hRF) chain)
  exact GammaIsp.of_presented (Set.subset_univ _) (Set.subset_univ _) (HU.trans (H.trans HV.symm))

/-- Isomorphic lifts of finite RV objects of the same degree give a common blowup. -/
theorem kernel_small {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hs : Saturated M κ) (h00 : M ⊨ Axioms.ACVF00)
    (hreal : Cardinal.mk B.real < κ) (hgamma : Cardinal.mk B.gamma < κ)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ B.gamma) (hδ1 : 1 < δ) (FBase : VFFieldBase B.real)
    (U V : GammaRVFiniteObject B k) (e : GammaIso B U.lift V.lift) : GammaIsp hκ.le hs h00 hreal U V := by
  cases k with
  | zero => exact GammaIsp.of_iso (gamma_zero_lift_iso U V e)
  | succ n => exact kernel_positive_small hκ hs h00 hreal hgamma δ hδ hδ1 FBase U V e

/-- The kernel theorem with a weak cardinal bound and a valued field base. -/
theorem kernel_small_of_aleph0_le {κ : Cardinal} (hκ : Cardinal.aleph0 ≤ κ)
    (hs : Saturated M κ) (h00 : M ⊨ Axioms.ACVF00)
    (hreal : Cardinal.mk B.real < κ) (hgamma : Cardinal.mk B.gamma < κ)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ B.gamma) (hδ1 : 1 < δ) (FBase : VFFieldBase B.real)
    (U V : GammaRVFiniteObject B k) (e : GammaIso B U.lift V.lift) : GammaIsp hκ hs h00 hreal U V :=
  kernel_small (aleph0_lt_of_small_vf_field_base h00 FBase hreal)
    hs h00 hreal hgamma δ hδ hδ1 FBase U V e

/-- Over a VF and value-group generated base in a canonical ambient, lift isomorphism is
equivalent to a common blowup. -/
theorem kernel_iff_of_canonical_presentation
    (hcan : CanonicalStructure.IsCanonical (M := M)) {κ : Cardinal} (hκ : Cardinal.aleph0 ≤ κ)
    (hs : Saturated M κ) (h00 : M ⊨ Axioms.ACVF00)
    (hreal : Cardinal.mk B.real < κ) (hgamma : Cardinal.mk B.gamma < κ) (hB : VFGammaGeneratedBase B)
    (δ : Values.Gamma (M := M)) (hδ : δ ∈ B.gamma) (hδ1 : 1 < δ) (FBase : VFFieldBase B.real)
    (U V : GammaRVFiniteObject B k) :
    Nonempty (GammaIso B U.lift V.lift) ↔ GammaIsp hκ hs h00 hreal U V := by
  constructor
  · rintro ⟨e⟩
    exact kernel_small_of_aleph0_le hκ hs h00 hreal hgamma δ hδ hδ1 FBase U V e
  · intro H
    exact H.liftIso hcan hB

/-- Isomorphic lifts over the ground with an RV tuple named give a common blowup. -/
theorem kernel_Br {e k : ℕ} (r : Fin e → RV0U)
    (U V : GammaRVFiniteObject (Br r) k) (f : GammaIso (Br r) U.lift V.lift) :
    GammaIsp ambient.G.uncountable.le ambient.G.saturated ambient.G.model00 (small_Br r).1 U V := by
  obtain ⟨δ, hδ, hδ1⟩ := DiamondIntegral.Section5.completed18ContextPositive ambient.G
  have FBase : VFFieldBase (Br r).real :=
    VFFieldBase.withRVParameters ambient.G.fieldBase.toVFFieldBase (rvValues r) (fun i => (r i).property)
  exact kernel_small ambient.G.uncountable ambient.G.saturated ambient.G.model00
    (small_Br r).1 (small_Br r).2 δ hδ hδ1 FBase U V f

end MotivicDuality.Section2.Labelled
