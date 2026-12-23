import MotivicDualitySection7.TubeFamily
import Section6.RVReductQE

/-!
# Descent of RV definability to the constants and the uniformizer

The Laurent series field contributes only its leading terms to definitions
of RV sets. Each such leading term is represented by a complex monomial.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section7

open FirstOrder FirstOrder.Language
open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Milnor (tN)
open DiamondIntegral.Section8.PuiseuxValues (tSeries tSeries_coe)
open HahnSeries
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open SpecialTransformations.Section5 (RV)
open SpecialTransformations.Section6 (SubRV)
open SpecialTransformations.Section6.RVGraphLanguage

private theorem puiseux_monomial_coe (c : ℂ) (m : ℤ) :
    ((puiseuxConstant c * tSeries ^ m : DiamondIntegral.Section5.PuiseuxSeries ℂ) : HahnSeries ℚ ℂ) =
      single (m : ℚ) c := by
  change (puiseuxSubfield ℂ).subtype (puiseuxConstant c * tSeries ^ m) = _
  rw [map_mul, map_zpow₀]
  change (puiseuxConstant c : HahnSeries ℚ ℂ) * (tSeries : HahnSeries ℚ ℂ) ^ m = _
  rw [puiseuxConstant_coe, tSeries_coe, C_apply]
  have ht : (single (1 : ℚ) (1 : ℂ)) ^ m = single (m : ℚ) 1 := by
    cases m with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, single_pow]
      simp [nsmul_eq_mul]
    | negSucc k =>
      rw [zpow_negSucc, single_pow, inv_single]
      simp [nsmul_eq_mul]
  rw [ht, single_mul_single, zero_add, mul_one]

private theorem puiseux_base_rv_monomial (b : DiamondIntegral.Section5.PuiseuxSeries ℂ)
    (hb : b ∈ puiseuxBaseSubfield ℂ) :
    ∃ (c : ℂ) (m : ℤ), rvOfField b = rvOfField (puiseuxConstant c * tSeries ^ m) := by
  by_cases hb0 : b = 0
  · exact ⟨0, 0, by simp [hb0]⟩
  obtain ⟨f, hf⟩ := hb
  have hf0 : f ≠ 0 := by
    intro h
    apply hb0
    rw [← hf, h, map_zero]
  have hb' : (b : HahnSeries ℚ ℂ) ≠ 0 := fun h => hb0 (Subtype.ext h)
  let c := (b : HahnSeries ℚ ℂ).leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hb'
  refine ⟨c, f.order, ?_⟩
  have he := puiseux_monomial_coe c f.order
  have hmono : puiseuxConstant c * tSeries ^ f.order ≠ 0 := by
    intro h
    exact single_ne_zero hc (he.symm.trans (congrArg (fun x : DiamondIntegral.Section5.PuiseuxSeries ℂ =>
      (x : HahnSeries ℚ ℂ)) h))
  apply (DiamondIntegral.Section8.Truncation.rvOfField_eq_iff hb0 hmono).mpr
  rw [he, order_single hc, leadingCoeff_of_single]
  refine ⟨?_, rfl⟩
  rw [← hf]
  change (embDomain _ f).order = _
  rw [hahnEmbDomain_order _ f hf0]
  simp [rationalExponentMap]

private theorem realRV_monomial {r : 𝕌} (hr : r ∈ ambient.G.real) (hRV : iRV r) :
    ∃ (c : ℂ) (m : ℤ), r = (CanonicalRV.encodedRv
      (ambientComplexFieldHom ambient.e c * tN ambient ^ m)).val := by
  obtain ⟨a, ha⟩ := ambient.G.fieldBase.rv_lift r hr hRV
  have ha' : a.val.val ∈ (ambient.G.real : Set 𝕌) :=
    (ambient.G.fieldBase.mem_iff a.val).mp a.property
  change a.val.val ∈ ambient.G.base.real at ha'
  rw [ambient.hB, ← ambientLaurent_carrier ambient.e ambient.hc] at ha'
  have ha_mem := (vfFieldCarrier_vf (ambientLaurentSubfield ambient.e) a.val).mp ha'
  obtain ⟨b, hb, hba⟩ := (Subfield.mem_map (f := ambientPuiseuxFieldHom ambient.e)).mp ha_mem
  obtain ⟨c, m, hm⟩ := puiseux_base_rv_monomial b hb
  refine ⟨c, m, ?_⟩
  change (CanonicalRV.encodedRv a.val).val = r at ha
  have hmap : ambientPuiseuxFieldHom ambient.e (puiseuxConstant c * tSeries ^ m) =
    ambientComplexFieldHom ambient.e c * tN ambient ^ m :=
    (map_mul _ _ _).trans (congrArg₂ (· * ·) rfl (map_zpow₀ _ _ _))
  rw [← ha, ← hba, ← hmap, ambientPuiseux_rv_val, ambientPuiseux_rv_val, hm]

private theorem monomialRV_definable_S0 (c : ℂ) (m : ℤ) :
    S0s.Definable₁ LRV {(CanonicalRV.encodedRv
      (ambientComplexFieldHom ambient.e c * tN ambient ^ m)).val} := by
  let K := vfDefinableClosureField S0s
  have hc : ambientComplexFieldHom ambient.e c ∈ K :=
    definableClosureAt_of_mem (CCs_sub_S0s
      (DiamondIntegral.Section8.Remark815.CC_complex ambient c)) (Subtype.property _)
  have ht : tN ambient ∈ K :=
    definableClosureAt_of_mem tN_mem_S0s (tN ambient).property
  let x := ambientComplexFieldHom ambient.e c * tN ambient ^ m
  have hx : x ∈ K := K.mul_mem hc (K.zpow_mem ht m)
  have hr : DefinableClosureAt S0s .rv (iRv x.val) :=
    definableClosureAt_function_symbol S0s Fn.rvMap ![x.val]
      (fun i => by fin_cases i; exact x.property)
      (fun i => by fin_cases i; exact hx)
  exact hr.raw_definable

private theorem realRV_definable_S0 {r : 𝕌} (hr : r ∈ ambient.G.real) (hRV : iRV r) :
    S0s.Definable₁ LRV {r} := by
  obtain ⟨c, m, rfl⟩ := realRV_monomial hr hRV
  exact monomialRV_definable_S0 c m

private def rawRVNames (R : LRV.Substructure 𝕌) : Set 𝕌 :=
  {b | b ∈ R ∧ iRV b}

private abbrev rvLanguage (R : LRV.Substructure 𝕌) :=
  RVBase[[SubRV (R : Set 𝕌)]]

private def rvLanguageMap (R : LRV.Substructure 𝕌) : rvLanguage R →ᴸ LRV[[rawRVNames R]] :=
  LHom.sumMap
    (show RVBase →ᴸ LRV from
      { onFunction := fun _ f => f.val, onRelation := fun _ r => r.val })
    (LHom.constantsOnMap (fun b : SubRV (R : Set 𝕌) =>
      (⟨b.val.val, b.property, b.val.property⟩ : rawRVNames R)))

/-- A quantifier-free formula of the RV reduct defines a set in the full language on RV tuples. -/
private theorem rvDefinition_definable (R : LRV.Substructure 𝕌) {n : ℕ}
    {A : Set (Fin n → 𝕌)} (hs : ∀ z ∈ A, ∀ i, iRV (z i))
    (φ : (rvLanguage R).Formula (Fin n)) (hq : φ.IsQF)
    (hφ : ∀ u : Fin n → RV (M := 𝕌), (fun i => (u i).val) ∈ A ↔
      @Formula.Realize _ _ (ambientWithParameters R) _ φ u) :
    (rawRVNames R).Definable LRV A := by
  let F := rvLanguageMap R
  let rvModel : (rvLanguage R).Structure (RV (M := 𝕌)) := ambientWithParameters R
  let rvReduct : (rvLanguage R).Structure 𝕌 := F.reduct 𝕌
  let j : (rvLanguage R).Embedding (RV (M := 𝕌)) 𝕌 :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_fun' := by
        intro k f z
        cases f with
        | inl f => rfl
        | inr f =>
          cases k with
          | zero => rfl
          | succ k => exact isEmptyElim f
      map_rel' := by
        intro k r z
        cases r with
        | inl r => rfl
        | inr r => exact isEmptyElim r }
  have hreal (u : Fin n → RV (M := 𝕌)) :
      (F.onFormula φ).Realize (j ∘ u) ↔ φ.Realize u := by
    rw [LHom.realize_onFormula F]
    have h := hq.realize_embedding j (v := u) (xs := (default : Fin 0 → RV (M := 𝕌)))
    rwa [show j ∘ (default : Fin 0 → RV (M := 𝕌)) = default from Subsingleton.elim _ _] at h
  have hdom : (rawRVNames R).Definable LRV {z : Fin n → 𝕌 | ∀ i, iRV (z i)} := by
    have h := tuple_domain_definable (rawRVNames R) (fun _ : Fin n => SortTag.rv)
    rw [RawDefinable, canonical_normalize_eq ambient.hc] at h
    exact h
  have hformula : (rawRVNames R).Definable LRV {z | (F.onFormula φ).Realize z} :=
    ⟨F.onFormula φ, rfl⟩
  convert hdom.inter hformula using 1
  ext z
  refine ⟨fun hz => ⟨hs z hz, ?_⟩, fun ⟨hz, hp⟩ => ?_⟩
  · exact (hreal (fun i => ⟨z i, hs z hz i⟩)).mpr ((hφ _).mp hz)
  · exact (hφ (fun i => ⟨z i, hz i⟩)).mpr ((hreal _).mp hp)

/-- An RV set definable over the real Laurent series base is definable over `ℂ ∪ {t}`. -/
theorem rvDefinable_real_S0 {n : ℕ} (A : Set (Fin n → 𝕌))
    (hA : DefinableOverBase ⟨(ambient.G.real : Set 𝕌), ∅⟩ (fun _ : Fin n => SortTag.rv) A) :
    S0s.Definable LRV A := by
  obtain ⟨hd, hs⟩ := (emptyGamma_sorted_definable_iff ambient.hc (ambient.G.real : Set 𝕌) _ A).mp hA
  let U : Set (Fin n → RV (M := 𝕌)) := {u | (fun i => (u i).val) ∈ A}
  have heq : RawRVSet U = A := by
    ext z
    exact ⟨fun ⟨u, hu, he⟩ => he ▸ hu, fun hz => ⟨fun i => ⟨z i, hs z hz i⟩, hz, rfl⟩⟩
  have hU : RawDefinable (ambient.G.real : Set 𝕌) (RawRVSet U) := by
    rw [heq, RawDefinable, canonical_normalize_eq ambient.hc]
    exact hd
  obtain ⟨φ, hq, hφ⟩ := rvQFDefinitions_of_acvf ambient.G.real n U hU
  exact SpecialTransformations.DefinableConstants.eliminate_parameters A
    (fun _ hb => realRV_definable_S0 hb.1 hb.2)
    (rvDefinition_definable ambient.G.real hs φ hq hφ)

/-- A set of RV tuples definable over the Laurent series field (with its named values) is definable over `ℂ ∪ {t}`. -/
theorem rvDefinable_S0 {n : ℕ} (A : Set (Fin n → 𝕌))
    (hA : DefinableOverBase S_base (fun _ : Fin n => SortTag.rv) A) :
    S0s.Definable LRV A :=
  rvDefinable_real_S0 A ((realGammaGround_definable_iff S_base ambient.hγ _ A).mp hA)

/-- The raw tuples of a ground-definable RV set are definable over `ℂ ∪ {t}`. -/
theorem gammaGround_rv_definable_S0 {n : ℕ}
    (X : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) n)) :
    S0s.Definable LRV (Section3RVCodeBridge.rawDomain X) :=
  rvDefinable_S0 _ (Section3RVCodeBridge.rawDomain_definable X)

/-- The raw RV codes of a ground-definable value-group piece are definable over `ℂ ∪ {t}`. -/
theorem gammaGround_gamma_definable_S0 {ℓ : ℕ}
    (I : GammaGroundGammaPiece ambient.hc S_base ℓ) :
    S0s.Definable LRV (GammaRVChartPresentation.sharp I.carrier) := by
  rw [← Section3GammaRVCodeBridge.rawDomain_codeLift I]
  exact gammaGround_rv_definable_S0 (gammaGroundGammaRVCodeLift I).domain

end MotivicDuality.Section7
