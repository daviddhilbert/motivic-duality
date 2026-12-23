import MotivicDualitySection7.TubeFamily

/-!
# The bounded lift of a stratum of the tube over `ℂ ∪ {t}`

Each stratum of the tube `A_f` is the fibre at `t` of a family definable over the complex numbers, so it is definable over the small
parameter set `ℂ ∪ {t}`. Its proper invariance holds over that set: the radius is the value of `t`, which is named over it. So the
bounded lift (Lemma 6.21 of Forey and Yin), with its measured contraction retaining the existing leading-term coordinates and hence the
residue label, exists over `ℂ ∪ {t}` itself and not only over the field of Laurent series. Its graph and its target are then fibres at `t`
of families definable over the complex numbers.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

noncomputable section

namespace MotivicDuality.Section7

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open FirstOrder FirstOrder.Language
open DiamondIntegral.Section2 (rv vfValue)
open DiamondIntegral.Section3 DiamondIntegral.Section5 EquivariantVariety
open DiamondIntegral.Section6
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Milnor (piV fN tN)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4

/-! ### The value of `t` is named over `ℂ ∪ {t}` -/

/-- The value of `t`, as a set of leading terms, is definable over `ℂ ∪ {t}`. -/
theorem piV_named_S0 : S0s.Definable LRV {z : Fin 1 → 𝕌 | z 0 ∈ Values.gammaPullback {piV ambient}} := by
  have ht : S0s.DefinableFun LRV (fun _ : Fin 1 → 𝕌 => iRv (tN ambient).val) :=
    rvFun_definableFun (LRV.definableFun_const _ tN_mem_S0s)
  have hl : S0s.Definable LRV {z : Fin 1 → 𝕌 | iLe (z 0) (iRv (tN ambient).val)} :=
    (raw_le_definable S0s).preimage_map (show S0s.DefinableMap LRV (fun z : Fin 1 → 𝕌 => ![z 0, iRv (tN ambient).val]) from
      fun i => by fin_cases i; exact Set.DefinableFun.proj LRV; exact ht)
  have hr : S0s.Definable LRV {z : Fin 1 → 𝕌 | iLe (iRv (tN ambient).val) (z 0)} :=
    (raw_le_definable S0s).preimage_map (show S0s.DefinableMap LRV (fun z : Fin 1 → 𝕌 => ![iRv (tN ambient).val, z 0]) from
      fun i => by fin_cases i; exact ht; exact Set.DefinableFun.proj LRV)
  have hrv : S0s.Definable LRV {z : Fin 1 → 𝕌 | iRV (z 0)} := (definableAt_sort S0s .rv).raw_definable
  have hne : S0s.Definable LRV {z : Fin 1 → 𝕌 | z 0 ≠ iRVZero} := by
    have h0 : S0s.DefinableFun LRV (fun _ : Fin 1 → 𝕌 => (iRVZero : 𝕌)) :=
      Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvZero) |>.comp
        (show S0s.DefinableMap LRV (fun _ : Fin 1 → 𝕌 => (Fin.elim0 : Fin 0 → 𝕌)) from fun i => i.elim0)
    exact ((Set.DefinableFun.proj LRV (A := S0s) (i := (0 : Fin 1))).ofPred_eq h0).compl
  convert hrv.inter (hne.inter (hl.inter hr)) using 1
  ext z
  constructor
  · rintro ⟨hRV, h0, hγ⟩
    have hv : Values.vrv ⟨z 0, hRV⟩ = Values.vrv (CanonicalRV.encodedRv (tN ambient)) :=
      congrArg Subtype.val (Set.mem_singleton_iff.mp hγ)
    exact ⟨hRV, h0, (Values.vrv_le_iff ⟨z 0, hRV⟩ _).mp hv.le, (Values.vrv_le_iff _ ⟨z 0, hRV⟩).mp hv.ge⟩
  · rintro ⟨hRV, h0, hle, hge⟩
    refine ⟨hRV, h0, Set.mem_singleton_iff.mpr (Subtype.ext ?_)⟩
    exact le_antisymm ((Values.vrv_le_iff ⟨z 0, hRV⟩ _).mpr hle) ((Values.vrv_le_iff _ ⟨z 0, hRV⟩).mpr hge)

/-- The value of `t` is definable over `ℂ ∪ {t}`, in the sense of the value-group parameters. -/
theorem piV_definable_S0 : GammaDefinableClosureAtBase ⟨S0s, ∅⟩ (piV ambient) :=
  (gamma_real_codes_iff ambient.hc S0s {piV ambient}).mpr piV_named_S0

theorem nontrivialGamma_S0 : DiamondIntegral.Section2.NontrivialDefinableGamma ⟨S0s, ∅⟩ :=
  ⟨piV ambient, 1, piV_definable_S0, DiamondIntegral.Section4.GammaGroupNames.one_definable_base _,
    (DiamondIntegral.Section8.PuiseuxValues.one_lt_uniformizerValue ambient).ne'⟩

theorem S0s_vf : ∀ x ∈ S0s, iVF x := by
  rintro x (rfl | ⟨c, rfl⟩)
  · exact (tN ambient).property
  · exact Subtype.property _

theorem tN_mem_algebraicClosureField_S0 : tN ambient ∈ vfAlgebraicClosureField S0s :=
  (mem_vfAlgebraicClosureField S0s _).mpr (algebraicAt_of_mem tN_mem_S0s (tN ambient).property)

/-! ### A stratum of the tube over `ℂ ∪ {t}` -/

section Stratum

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a) {d : ℕ}
variable (j : c.pres.index) (T : NearbyTubeStratification hX f a c hc d j) (k : NearbyTubeStratumIndex hX f a c hc d j)

/-- The stratum of the tube is definable over `ℂ ∪ {t}`. -/
theorem stratumCarrier_definable_S0 :
    (rawMixedSpace (M := 𝕌) d (stratumLabels hX f a c hc j T k)).Definable S0s (T.diamond k).carrier.carrier := by
  have hmap : S0s.DefinableMap LRV (fun z : Fin d ⊕ Fin (stratumLabels hX f a c hc j T k) → 𝕌 =>
      (Sum.elim (fun _ : Unit => (tN ambient).val) z : Unit ⊕ (Fin d ⊕ Fin (stratumLabels hX f a c hc j T k)) → 𝕌)) := by
    intro m
    rcases m with _ | m
    · exact LRV.definableFun_const _ tN_mem_S0s
    · exact Set.DefinableFun.proj LRV
  have h := ((stratumCodes_definable hX f a c hc j T k).mono CCs_sub_S0s).preimage_map hmap
  convert mixedValues_preimage_definable _ h using 1
  ext p
  exact (mem_stratumCodes_t hX f a c hc j T k p).symm

/-- The stratum as a definable set over `ℂ ∪ {t}`. -/
def stratumCarrierS0 : DefSet (rawMixedSpace (M := 𝕌) d (stratumLabels hX f a c hc j T k)) S0s :=
  ⟨(T.diamond k).carrier.carrier, stratumCarrier_definable_S0 hX f a c hc j T k⟩

/-- The stratum is proper invariant over `ℂ ∪ {t}`, with the value of `t` as radius in every fibre. -/
theorem stratum_proper_S0 : ProperInvariant S0s (T.diamond k).carrier.carrier where
  definable := stratumCarrier_definable_S0 hX f a c hc j T k
  vfBounded := (T.graph_proper k).vfBounded
  rvBounded := (T.graph_proper k).rvBounded
  radii u := ⟨fun _ => piV ambient, fun _ => piV_named_S0.mono Set.subset_union_left,
    fun x y hxy => T.graph_congruent k u x y hxy⟩

/-- The stratum, with the constant form one, as an object of the diamond category over `ℂ ∪ {t}`. -/
def stratumS0 : DiamondCategory.VFObject S0s d :=
  trivialGaugeObject ambient.hc (stratumCarrierS0 hX f a c hc j T k) (stratum_proper_S0 hX f a c hc j T k)
    (fun x => (T.diamond k).finiteRV x)

/-- The bounded lift of the stratum exists over `ℂ ∪ {t}` in positive dimension: Lemma 6.21 of Forey and Yin over the small
parameter set `ℂ ∪ {t}`, with the form one. -/
theorem exists_liftData_S0_succ (n : ℕ) (hd : d = n + 1) :
    ∃ ω : Map (stratumS0 hX f a c hc j T k).carrier (DefSet.univ (rawGammaPresentation (M := 𝕌)) S0s),
      (∀ p, (ω p).val = ((stratumS0 hX f a c hc j T k).form p).val) ∧
      Nonempty (MeasuredRVLiftData (G := DiamondIntegral.Section8.Closed.ValueGroup) (stratumS0 hX f a c hc j T k).carrier ω) := by
  subst hd
  let A := stratumS0 hX f a c hc j T k
  let ω := gammaFormExtension A.form
  have hGraph := gammaFormExtension_graph_definable A.form
  let C : Fin 1 → DefSet (rawMixedSpace (M := 𝕌) (n + 1) A.labels) S0s := fun _ => A.carrier
  have hLevels : ∀ i γ, ProperInvariantGeometry {p | p ∈ (C i).carrier ∧ ω p = γ} := by
    intro i γ
    have he : {p | p ∈ (C i).carrier ∧ ω p = γ} = A.levelSet γ := by
      ext p
      constructor
      · rintro ⟨hp, hγ⟩
        exact ⟨hp, (gammaFormExtension_at A.form ⟨p, hp⟩).symm.trans hγ⟩
      · rintro ⟨hp, hγ⟩
        exact ⟨hp, (gammaFormExtension_at A.form ⟨p, hp⟩).trans hγ⟩
    exact he.symm ▸ A.levelSet_geometry γ
  have ht0 : (⟨tN ambient, tN_mem_algebraicClosureField_S0⟩ : vfAlgebraicClosureField S0s) ≠ 0 := by
    intro h
    have h' : tN ambient = 0 := congrArg Subtype.val h
    exact DiamondIntegral.Section8.Remark815.rvt_ne_zero ambient (by rw [h']; exact (CanonicalRV.encodedRv_zero_iff 0).mpr rfl)
  have htv : Valued.v (tN ambient) ≠ (1 : DiamondIntegral.Section8.Closed.ValueGroup) := by
    intro h
    have h1 : VFValued.predV (1 : VFU) (tN ambient) :=
      (DiamondIntegral.Section8.Closed.compatible 1 (tN ambient)).mpr (by rw [h, map_one])
    have h2 := (Values.vf_pred_iff_gamma_le 1 (tN ambient)).mp h1
    rw [map_one] at h2
    exact absurd (DiamondIntegral.Section8.Remark815.one_lt_tN ambient) (not_lt_of_ge h2)
  obtain ⟨_, hT⟩ := lemma_6_21 (G := DiamondIntegral.Section8.Closed.ValueGroup) ambient.G.model00 ambient.hc
    (DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine (M := 𝕌)) ambient.G.uncountable
    ambient.G.saturated DiamondIntegral.Section8.Closed.compatible S0s
    (DiamondIntegral.Section8.Remark815.S0_small ambient) nontrivialGamma_S0 S0s_vf le_rfl
    (subset_algebraicClosureSet S0s)
    ⟨⟨tN ambient, tN_mem_algebraicClosureField_S0⟩, ht0, htv⟩
    A.carrier C (fun _ => le_rfl) (fun _ => A.proper) (fun p hp => ⟨0, hp⟩) ω hGraph hLevels
  obtain ⟨L, _, _⟩ := hT 0 A.finiteRV
  exact ⟨_, fun p => gammaFormExtension_at A.form p, ⟨L⟩⟩

/-- The bounded lift of the stratum exists over `ℂ ∪ {t}` in every dimension. In dimension zero the stratum is a finite set
of labels, and its lift is the zero-arity measured lift. -/
theorem exists_liftData_S0 :
    ∃ ω : Map (stratumS0 hX f a c hc j T k).carrier (DefSet.univ (rawGammaPresentation (M := 𝕌)) S0s),
      (∀ p, (ω p).val = ((stratumS0 hX f a c hc j T k).form p).val) ∧
      Nonempty (MeasuredRVLiftData (G := DiamondIntegral.Section8.Closed.ValueGroup) (stratumS0 hX f a c hc j T k).carrier ω) := by
  rcases Nat.eq_zero_or_eq_succ_pred d with hd | hd
  · subst hd
    exact ⟨(stratumS0 hX f a c hc j T k).form, fun _ => rfl,
      ⟨DiamondIntegral.Section7.Proposition724Zero.zeroData DiamondIntegral.Section8.Closed.ValueGroup _⟩⟩
  · exact exists_liftData_S0_succ hX f a c hc j T k _ hd

end Stratum

end MotivicDuality.Section7
