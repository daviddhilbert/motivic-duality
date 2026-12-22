import Batteries.Tactic.OpenPrivate
import MotivicDualitySection2.RelativeRealization
import MotivicDualitySection2.ConstructibleBases
import FubiniTheorems.Decomposition.ComplexConstructibleDomains
import FubiniTheorems.Decomposition.ComplexResidueDefinability
import FubiniTheorems.Decomposition.ElementaryRESExtensionData
import FubiniTheorems.Decomposition.ImmersionCoordinateGraphs
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMonotoneBases

/-! # Residue points of constructible torus loci -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Closed (ambient)
open EquivariantVariety Labelled

local instance : LRV.Structure Carrier := canonicalInterpret
local instance : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- The torus in label space, where every coordinate is nonzero. -/
def torusLocus (e : ℕ) : Set (labelSpace e).scheme :=
  ⋂ i : Fin e, (PrimeSpectrum.basicOpen (MvPolynomial.X i : MvPolynomial (Fin e) ℂ) :
    Set (PrimeSpectrum (MvPolynomial (Fin e) ℂ)))

/-- The torus locus is open in label space. -/
theorem isOpen_torusLocus (e : ℕ) : IsOpen (torusLocus e) :=
  isOpen_iInter_of_finite fun _ => PrimeSpectrum.isOpen_basicOpen

/-- The torus locus is constructible in label space. -/
theorem isConstructible_torusLocus (e : ℕ) : IsConstructible (torusLocus e) :=
  IsConstructible.iInter fun _ => PrimeSpectrum.isConstructible_basicOpen

/-- A complex tuple is in the torus exactly when every entry is nonzero. -/
theorem complexTupleSpectrumPoint_mem_torusLocus {e : ℕ} (x : Fin e → ℂ) :
    complexTupleSpectrumPoint x ∈ torusLocus e ↔ ∀ i, x i ≠ 0 := by
  simp [torusLocus, complexTupleSpectrumPoint, RingHom.mem_ker]

private abbrev ConcreteRV (e : ℕ) :=
  GammaGroundDefSet canonicalInterpret_isCanonical
    (EmptyGammaGround.base (Set.range laurentCoefficientEnumeration)) (rawRVSpace (M := Carrier) e)

private abbrev AmbientRV (e : ℕ) :=
  GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)

private abbrev AmbientCoefficientRV (e : ℕ) :=
  GammaGroundDefSet ambient.hc (EmptyGammaGround.base (Set.range
    (ambient.e ∘ laurentCoefficientEnumeration))) (rawRVSpace (M := 𝕌) e)

private def coefficientDomain {e : ℕ} (A : AmbientRV e) : AmbientCoefficientRV e where
  carrier := A.carrier
  definable := (EmptyGammaGround.definable_iff _ _ _ _).mpr
    (ambient.hB ▸ A.definable.toRealNames ambient.hγ)

private abbrev extendRV {e : ℕ} (A : ConcreteRV e) : AmbientCoefficientRV e :=
  elementaryNativeRVExtension canonicalInterpret_isCanonical ambient.hc ambient.e
    laurentCoefficientEnumeration A

private abbrev restrictRV {e : ℕ} (A : AmbientCoefficientRV e) : ConcreteRV e :=
  elementaryNativeRVRestriction canonicalInterpret_isCanonical ambient.hc ambient.e
    laurentCoefficientEnumeration A

private theorem restrictRV_mem {e : ℕ} (A : AmbientCoefficientRV e)
    (r : Fin e → CanonicalRV.RVSort Carrier) :
    r ∈ (restrictRV A).carrier ↔ elementaryRVMap ambient.e ∘ r ∈ A.carrier :=
  elementaryNativeRVRestriction_mem canonicalInterpret_isCanonical ambient.hc ambient.e
    laurentCoefficientEnumeration A r

private theorem ambientRV_eq_of_trace {e : ℕ} (A B : AmbientRV e)
    (h : ∀ r : Fin e → CanonicalRV.RVSort Carrier,
      elementaryRVMap ambient.e ∘ r ∈ A.carrier ↔ elementaryRVMap ambient.e ∘ r ∈ B.carrier) :
    A.carrier = B.carrier := by
  have hA : (extendRV (restrictRV (coefficientDomain A))).carrier = A.carrier :=
    elementaryNativeRVExtension_restriction canonicalInterpret_isCanonical ambient.hc ambient.e
      laurentCoefficientEnumeration (coefficientDomain A)
  rw [← hA]
  exact elementaryNativeRVExtension_carrier_eq canonicalInterpret_isCanonical ambient.hc ambient.e
    laurentCoefficientEnumeration (coefficientDomain B) _ (by
      ext r
      rw [restrictRV_mem, restrictRV_mem]
      exact (h r).symm)

private def concreteResPoints {e : ℕ} (C : Set (labelSpace e).scheme)
    (hC : IsConstructible C) : ConcreteRV e :=
  rawRVSetNative canonicalInterpret_isCanonical laurentCoefficientEnumeration
    ⟨complexResidueImage {x | complexTupleSpectrumPoint x ∈ C},
      laurentCoefficientEnumeration_range.symm ▸
        complex_residue_image_definable _ (complex_constructible_domain_definable C hC)⟩
    (by rintro _ ⟨x, _, rfl⟩ i; exact (rvTag (residueLift (x i))).property)

private theorem mem_concreteResPoints {e : ℕ} (C : Set (labelSpace e).scheme)
    (hC : IsConstructible C) (r : Fin e → CanonicalRV.RVSort Carrier) :
    r ∈ (concreteResPoints C hC).carrier ↔
      ∃ x : Fin e → ℂ, complexTupleSpectrumPoint x ∈ C ∧ (rvTag ∘ residueLift ∘ x) = r := by
  change rvValues r ∈ complexResidueImage {x | complexTupleSpectrumPoint x ∈ C} ↔ _
  exact ⟨fun ⟨x, hx, he⟩ => ⟨x, hx, rvValues_injective he⟩,
    fun ⟨x, hx, he⟩ => ⟨x, hx, congrArg rvValues he⟩⟩

private theorem residueTuple_injective {e : ℕ} :
    Function.Injective (fun x : Fin e → ℂ => rvTag ∘ residueLift ∘ x) := by
  intro x y h
  funext i
  have hi := congrArg (fun r : CanonicalRV.RVSort Carrier => residue (rvPart r.val)) (congrFun h i)
  simpa only [Function.comp_apply, rvTag, rvPart, residueLift_coefficient] using hi

private theorem concreteResidue_value_one (c : ℂ) :
    Values.vrv (rvTag (residueLift c)) = (1 : Values.Gamma (M := Carrier)).val ↔ c ≠ 0 := by
  rw [gammaRational_vrv_iff, gammaRational_one]
  change PuiseuxOriginal.value (residueLift c) = ((0 : ℚ) : WithTop ℚ) ↔ _
  by_cases hc : c = 0 <;> simp [residueLift, PuiseuxOriginal.value, hc]

private theorem exists_residueTuple {e : ℕ} (r : Fin e → CanonicalRV.RVSort Carrier)
    (hr : ∀ i, Values.vrv (r i) = (1 : Values.Gamma (M := Carrier)).val) :
    ∃ x : Fin e → ℂ, (rvTag ∘ residueLift ∘ x) = r := by
  refine ⟨fun i => lineCoefficient (taggedRVEquiv (r i)), ?_⟩
  funext i
  have hi := (gammaRational_vrv_iff 1 (r i)).mp (hr i)
  rw [gammaRational_one] at hi
  exact (congrArg rvTag
    (linePoint_coefficient 0 ⟨taggedRVEquiv (r i), Or.inr hi⟩)).trans
    (taggedRVEquiv.symm_apply_apply _)

private theorem elementaryRVMap_value_one (r : CanonicalRV.RVSort Carrier) :
    Values.vrv (elementaryRVMap ambient.e r) = 1 ↔
      Values.vrv r = (1 : Values.Gamma (M := Carrier)).val := by
  rw [← elementaryGammaTopMap_vrv, ← Values.gamma_val_one (M := 𝕌),
    ← elementaryGammaTopMap_one ambient.e]
  exact (elementaryGammaTopMap_injective ambient.e).eq_iff

private theorem concreteResPoints_extension_subset {e : ℕ} (C : Set (labelSpace e).scheme)
    (hC : IsConstructible C) (hT : C ⊆ torusLocus e) :
    (extendRV (concreteResPoints C hC)).carrier ⊆ (residueTorus e).carrier := by
  let T := coefficientDomain (residueTorus e).toGammaGroundDefSet
  have hsub : (concreteResPoints C hC).carrier ⊆ (restrictRV T).carrier := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := (mem_concreteResPoints C hC r).mp hr
    rw [restrictRV_mem]
    intro i
    exact (elementaryRVMap_value_one _).mpr ((concreteResidue_value_one _).mpr
      ((complexTupleSpectrumPoint_mem_torusLocus x).mp (hT hx) i))
  exact (elementaryNativeRVExtension_subset canonicalInterpret_isCanonical ambient.hc ambient.e
    laurentCoefficientEnumeration _ _ hsub).trans
    (elementaryNativeRVExtension_restriction canonicalInterpret_isCanonical ambient.hc ambient.e
      laurentCoefficientEnumeration T).subset

/-- The ambient residue labels cut out by the complex constructible torus locus. -/
def resPoints {e : ℕ} (C : Set (labelSpace e).scheme) (hC : IsConstructible C)
    (hT : C ⊆ torusLocus e) : ResidueLabels e where
  toGammaGroundDefSet := (extendRV (concreteResPoints C hC)).monoBase
    (by rw [EmptyGammaGround.base, ambient.hB]) (Set.empty_subset _)
  value_one := fun r hr => concreteResPoints_extension_subset C hC hT hr

/-- The Puiseux trace consists of the tagged complex tuples of the constructible locus. -/
theorem mem_resPoints_trace_iff {e : ℕ} (C : Set (labelSpace e).scheme) (hC : IsConstructible C)
    (hT : C ⊆ torusLocus e) (r : Fin e → CanonicalRV.RVSort Carrier) :
    elementaryRVMap ambient.e ∘ r ∈ (resPoints C hC hT).carrier ↔
      ∃ x : Fin e → ℂ, complexTupleSpectrumPoint x ∈ C ∧ (rvTag ∘ residueLift ∘ x) = r :=
  (elementaryNativeRVExtension_mem_image canonicalInterpret_isCanonical ambient.hc ambient.e
    laurentCoefficientEnumeration (concreteResPoints C hC) r).trans
    (mem_concreteResPoints C hC r)

/-- A complex tuple belongs to the residue trace exactly when its scheme point is in the locus. -/
theorem mem_resPoints_trace {e : ℕ} (C : Set (labelSpace e).scheme) (hC : IsConstructible C)
    (hT : C ⊆ torusLocus e) (x : Fin e → ℂ) :
    elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ x) ∈ (resPoints C hC hT).carrier ↔
      complexTupleSpectrumPoint x ∈ C := by
  rw [mem_resPoints_trace_iff]
  exact ⟨fun ⟨y, hy, he⟩ => residueTuple_injective he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private theorem residueTorus_trace {e : ℕ} (x : Fin e → ℂ) :
    elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ x) ∈ (residueTorus e).carrier ↔
      complexTupleSpectrumPoint x ∈ torusLocus e := by
  rw [complexTupleSpectrumPoint_mem_torusLocus]
  change (∀ i, Values.vrv (elementaryRVMap ambient.e (rvTag (residueLift (x i)))) = 1) ↔ _
  simp only [elementaryRVMap_value_one, concreteResidue_value_one]

private theorem ambientRV_eq_of_complex_trace {e : ℕ} (A B : AmbientRV e)
    (hA : A.carrier ⊆ (residueTorus e).carrier) (hB : B.carrier ⊆ (residueTorus e).carrier)
    (h : ∀ x : Fin e → ℂ,
      elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ x) ∈ A.carrier ↔
        elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ x) ∈ B.carrier) :
    A.carrier = B.carrier := by
  apply ambientRV_eq_of_trace
  intro r
  by_cases hr : elementaryRVMap ambient.e ∘ r ∈ (residueTorus e).carrier
  · obtain ⟨x, rfl⟩ := exists_residueTuple r fun i => (elementaryRVMap_value_one _).mp (hr i)
    exact h x
  · exact iff_of_false (fun ha => hr (hA ha)) (fun hb => hr (hB hb))

/-- The complex points uniquely determine a definable residue locus over the ground. -/
theorem resPoints_carrier_eq_of_trace {e : ℕ} (C : Set (labelSpace e).scheme)
    (hC : IsConstructible C) (hT : C ⊆ torusLocus e) (Λ : ResidueLabels e)
    (hΛ : ∀ x : Fin e → ℂ,
      elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ x) ∈ Λ.carrier ↔
        complexTupleSpectrumPoint x ∈ C) :
    Λ.carrier = (resPoints C hC hT).carrier := by
  apply ambientRV_eq_of_complex_trace Λ.toGammaGroundDefSet (resPoints C hC hT).toGammaGroundDefSet
    Λ.value_one (resPoints C hC hT).value_one
  intro x
  exact (hΛ x).trans (mem_resPoints_trace C hC hT x).symm

/-- Taking residue points commutes with intersections of constructible torus loci. -/
theorem resPoints_inter {e : ℕ} {C D : Set (labelSpace e).scheme}
    (hC : IsConstructible C) (hD : IsConstructible D)
    (hCT : C ⊆ torusLocus e) (hDT : D ⊆ torusLocus e) :
    (resPoints (C ∩ D) (hC.inter hD) (Set.inter_subset_left.trans hCT)).carrier =
      (resPoints C hC hCT).carrier ∩ (resPoints D hD hDT).carrier := by
  let Λ := resPoints C hC hCT
  let Δ := resPoints D hD hDT
  let U : ResidueLabels e :=
    ⟨Λ.toGammaGroundDefSet.inter Δ.toGammaGroundDefSet, fun r hr => Λ.value_one r hr.1⟩
  symm
  apply resPoints_carrier_eq_of_trace _ _ _ U
  intro x
  change (_ ∈ Λ.carrier ∧ _ ∈ Δ.carrier) ↔
    (complexTupleSpectrumPoint x ∈ C ∧ complexTupleSpectrumPoint x ∈ D)
  rw [mem_resPoints_trace, mem_resPoints_trace]

/-- Taking residue points commutes with unions of constructible torus loci. -/
theorem resPoints_union {e : ℕ} {C D : Set (labelSpace e).scheme}
    (hC : IsConstructible C) (hD : IsConstructible D)
    (hCT : C ⊆ torusLocus e) (hDT : D ⊆ torusLocus e) :
    (resPoints (C ∪ D) (hC.union hD) (Set.union_subset hCT hDT)).carrier =
      (resPoints C hC hCT).carrier ∪ (resPoints D hD hDT).carrier := by
  let Λ := resPoints C hC hCT
  let Δ := resPoints D hD hDT
  let U : ResidueLabels e := ⟨Λ.toGammaGroundDefSet.union Δ.toGammaGroundDefSet,
    fun r hr => hr.elim (Λ.value_one r) (Δ.value_one r)⟩
  symm
  apply resPoints_carrier_eq_of_trace _ _ _ U
  intro x
  change (_ ∈ Λ.carrier ∨ _ ∈ Δ.carrier) ↔
    (complexTupleSpectrumPoint x ∈ C ∨ complexTupleSpectrumPoint x ∈ D)
  rw [mem_resPoints_trace, mem_resPoints_trace]

/-- Taking residue points commutes with complements relative to the torus. -/
theorem resPoints_compl {e : ℕ} (C : Set (labelSpace e).scheme) (hC : IsConstructible C)
    (hT : C ⊆ torusLocus e) :
    (resPoints (torusLocus e \ C) ((isConstructible_torusLocus e).sdiff hC)
      Set.sdiff_subset).carrier = (residueTorus e).carrier \ (resPoints C hC hT).carrier := by
  let T := residueTorus e
  let Λ := resPoints C hC hT
  let U : ResidueLabels e :=
    ⟨T.toGammaGroundDefSet.sdiff Λ.toGammaGroundDefSet, fun r hr => T.value_one r hr.1⟩
  symm
  apply resPoints_carrier_eq_of_trace _ _ _ U
  intro x
  change (_ ∈ T.carrier ∧ _ ∉ Λ.carrier) ↔
    (complexTupleSpectrumPoint x ∈ torusLocus e ∧ complexTupleSpectrumPoint x ∉ C)
  rw [residueTorus_trace, mem_resPoints_trace]

open private puiseuxTrace mem_puiseuxTrace labelGraph labelGraphBijection
  labelGraphBijection_apply puiseuxTraceBijection traceIso_preserves
  puiseuxTrace_label_value labelIndex constructibleCls_congr mem_labelGraph
  labelPatternClass framedLabelValue valuePatternWeights_label puiseuxTrace_finite labelGraph_finite
  from MotivicDualitySection2.RelativeRealization

private theorem realize_unit_of_trace {e : ℕ} (Λ : ResidueLabels e)
    (C : Set (labelSpace e).scheme) (hC : IsConstructible C)
    (htrace : ∀ x : Fin e → ℂ,
      elementaryRVMap ambient.e ∘ (fun i => rvTag (residueLift (x i))) ∈ Λ.carrier ↔
        complexTupleSpectrumPoint x ∈ C) :
    RelRES.realize Λ (RelRES.classOf (LabelledRESSet.unit Λ)) =
      K0.constructibleCls ⟨labelSpace e, Morphism.id _⟩ C hC
        ((labelSpace_trivial e).invariant C) := by
  rw [RelRES.realize_classOf]
  let X := LabelledRESSet.unit Λ
  let A := puiseuxTrace X.domain
  have hv (u : A) (i : Fin e) :
      Values.vrv (u.val i) = (1 : Values.Gamma (M := Carrier)).val := by
    apply elementaryGammaTopMap_injective ambient.e
    rw [elementaryGammaTopMap_vrv, elementaryGammaTopMap_one]
    exact Λ.value_one _ ((mem_puiseuxTrace X.domain _).mp u.property) i
  have hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite := by
    apply (Set.finite_singleton (fun _ : Fin e => (1 : Values.Gamma (M := Carrier)).val)).subset
    rintro _ ⟨u, rfl⟩
    exact Set.mem_singleton_iff.mpr (funext (hv u))
  have hv₀ (u : A) (i : Fin e) : valuePattern u.val i = 0 := by
    simpa only [valuePattern, gammaRational_one, WithTop.coe_zero] using
      (gammaRational_vrv_iff 1 _).mp (hv u i)
  have hforward : realizeFamily X = forwardLabelValue A hA id := by
    unfold realizeFamily
    refine (forwardLabelValue_bijection A _ hA _ id (labelIndex X)
      hv₀ (puiseuxTrace_label_value X) (puiseuxTraceBijection (labelGraphBijection X)) ?_).symm
    intro u i
    refine (traceIso_preserves (labelGraphBijection X) id (labelIndex X) ?_ u i).symm
    intro x j
    rw [labelGraphBijection_apply]
    exact Fin.append_right x.val x.val j
  let q : Fin e → ℚ := fun _ => 0
  have hS : RationalFrameSupport q A :=
    fun u hu i => Or.inr (hv₀ ⟨u, hu⟩ i)
  change realizeFamily X = _
  rw [hforward, forwardLabelValue_of_support A hA id q (fun _ => rfl) hS hv₀]
  let Y := framedObject q A
  have hm : labelMap Y.weights id (fun _ => rfl) = Morphism.id (labelSpace e) := by
    generalize h₁ : labelMap Y.weights id (fun _ => rfl) = f
    generalize h₂ : Morphism.id (labelSpace e) = g
    have he : f.hom = g.hom := by
      rw [← h₁, ← h₂, labelMap_hom, MvPolynomial.rename_id]
      exact Spec.map_id _
    cases f
    cases g
    cases he
    rfl
  change labelCls Y id _ = _
  unfold labelCls
  rw [hm]
  have hD : complexSpectrumExtension Y.domain Y.definable = C := by
    apply constructible_eq_of_complex_points _ _ (complexSpectrumExtension_constructible _ _) hC
    intro φ
    rw [← complexTupleSpectrumPoint_algHom φ, complexSpectrumExtension_point]
    change rationalFrame q _ ∈ A.carrier ↔ _
    rw [mem_puiseuxTrace]
    exact htrace _
  exact constructibleCls_congr _ hD

/-- Realizing the identity family on residue points gives the relative class of the locus. -/
theorem realize_resPoints {e : ℕ} (C : Set (labelSpace e).scheme) (hC : IsConstructible C)
    (hT : C ⊆ torusLocus e) :
    RelRES.realize _ (RelRES.classOf (LabelledRESSet.unit (resPoints C hC hT))) =
      K0.constructibleCls ⟨labelSpace e, Morphism.id _⟩ C hC
        ((labelSpace_trivial e).invariant C) :=
  realize_unit_of_trace _ C hC (mem_resPoints_trace C hC hT)

private theorem constructibleCls_mem_supported {B : Object} (X : Rel B)
    {D : Set X.source.scheme} (hD : IsConstructible D) (hiD : X.source.Invariant D)
    {C : Set B.scheme} (h : D ⊆ X.map.hom ⁻¹' C) :
    K0.constructibleCls X D hD hiD ∈ K0.supported B C := by
  let P := Classical.choice (invariant_constructible_immersed_presentation X.source D hD hiD)
  let := P.finite
  rw [K0.constructibleCls_eq _ _ _ _ P]
  apply sum_mem
  intro i _
  apply K0.cls_mem_supported
  rintro _ ⟨x, rfl⟩
  exact h (P.contained i (Set.mem_range_self x))

private theorem labelCls_mem_supported {e : ℕ} (Y : DiagonalConstructible.Object)
    (label : Fin e → Fin Y.arity) (hlabel : ∀ i, Y.weights (label i) = 0)
    {C : Set (labelSpace e).scheme} (hC : IsConstructible C)
    (h : ∀ x ∈ Y.domain, complexTupleSpectrumPoint (x ∘ label) ∈ C) :
    labelCls Y label hlabel ∈ K0.supported (labelSpace e) C := by
  let f := labelMap Y.weights label hlabel
  let D := complexSpectrumExtension Y.domain Y.definable
  let := (rationalAffineObject Y.weights).noetherian
  have hD := complexSpectrumExtension_constructible Y.domain Y.definable
  have hpre : IsConstructible (f.hom ⁻¹' C) :=
    hC.preimage f.hom.continuous (fun _ _ _ _ _ _ => NoetherianSpace.isCompact _)
  have hsub : D ⊆ f.hom ⁻¹' C := by
    have heq : D ∩ f.hom ⁻¹' C = D := by
      apply constructible_eq_of_complex_points _ _ (hD.inter hpre) hD
      intro φ
      rw [← complexTupleSpectrumPoint_algHom φ]
      simp only [Set.mem_inter_iff, Set.mem_preimage, complexSpectrumExtension_point]
      exact ⟨And.left, fun hx => ⟨hx, by
        change Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) label).toRingHom)
          (complexTupleSpectrumPoint (fun i => φ (MvPolynomial.X i))) ∈ C
        rw [complexTupleSpectrumPoint_coordinate]
        exact h _ hx⟩⟩
    rw [← heq]
    exact Set.inter_subset_right
  exact constructibleCls_mem_supported ⟨_, f⟩ hD
    (complexSpectrumExtension_invariant _ _ _ Y.invariant) hsub

private theorem realizeFamily_mem_supported {e : ℕ} {Λ : ResidueLabels e}
    (X : LabelledRESSet Λ) {C : Set (labelSpace e).scheme} (hC : IsConstructible C)
    (htrace : ∀ x : Fin e → ℂ,
      elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ x) ∈ Λ.carrier →
        complexTupleSpectrumPoint x ∈ C) :
    realizeFamily X ∈ K0.supported (labelSpace e) C := by
  unfold realizeFamily forwardLabelValue
  apply sum_mem
  intro p _
  unfold labelPatternClass framedLabelValue
  split_ifs with hp
  · apply labelCls_mem_supported _ _ _ hC
    intro x hx
    change Fin (X.arity + e) → ℂ at x
    apply htrace
    let A := puiseuxTrace (labelGraph X)
    let q := valuePatternWeights p
    change rationalFrame q x ∈ (patternPiece A p).carrier at hx
    have hm := ((mem_puiseuxTrace (labelGraph X) _).mp
      ((patternPiece_mem_iff A p _).mp hx).1)
    obtain ⟨u, hu⟩ := (mem_labelGraph X _).mp hm
    have he : elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ (x ∘ labelIndex X)) =
        (X.label u).val := by
      funext i
      have hu' := congrFun hu (labelIndex X i)
      change elementaryRVMap ambient.e (rvTag (linePoint (q (labelIndex X i))
        (x (labelIndex X i)))) = _ at hu'
      have hqi : q (labelIndex X i) = 0 := hp i
      rw [hqi] at hu'
      change elementaryRVMap ambient.e (rvTag (linePoint 0 (x (labelIndex X i)))) = _
      simpa only [Function.comp_apply, labelIndex, Fin.append_right] using hu'
    rw [he]
    exact (X.label u).property
  · exact (K0.supported (labelSpace e) C).zero_mem

private theorem realizeFamily_project {d e : ℕ} {Θ : ResidueLabels d} {Λ : ResidueLabels e}
    (Z : LabelledRESSet Θ) (X : LabelledRESSet Λ) (a : Fin e → Fin d)
    (f : GammaGroundBijection Z.domain X.domain)
    (hf : ∀ (z : Z.domain) i, (X.label (f.map z)).val i = (Z.label z).val (a i)) :
    realizeFamily X = forwardLabelValue (puiseuxTrace (labelGraph Z))
      (puiseuxTrace_finite _ (labelGraph_finite Z)) (labelIndex Z ∘ a) := by
  let b := (labelGraphBijection X).comp (f.comp (labelGraphBijection Z).symm)
  have hb (w : labelGraph Z) (i : Fin e) :
      (b.map w).val (labelIndex X i) = w.val ((labelIndex Z ∘ a) i) := by
    obtain ⟨z, rfl⟩ := (labelGraphBijection Z).bijective.surjective w
    change ((labelGraphBijection X).map (f.map ((labelGraphBijection Z).symm.map
      ((labelGraphBijection Z).map z)))).val _ = _
    have hz : (labelGraphBijection Z).symm.map ((labelGraphBijection Z).map z) = z :=
      GammaGroundMap.inverse_apply (labelGraphBijection Z).map (labelGraphBijection Z).bijective z
    rw [hz, labelGraphBijection_apply, labelGraphBijection_apply]
    simpa only [labelIndex, Function.comp_apply, Fin.append_right] using hf z i
  unfold realizeFamily
  refine (forwardLabelValue_bijection _ _ _ _ (labelIndex Z ∘ a) (labelIndex X)
    (fun z i => puiseuxTrace_label_value Z z (a i)) (puiseuxTrace_label_value X)
    (puiseuxTraceBijection b) ?_).symm
  exact fun z i => (traceIso_preserves b _ _ hb z i).symm

private theorem residue_labelMap_comp {n d e : ℕ} (q : Fin n → ℚ)
    (label : Fin d → Fin n) (a : Fin e → Fin d) (h : ∀ i, q (label i) = 0) :
    (labelMap (fun _ : Fin d => 0) a (fun _ => rfl)).comp (labelMap q label h) =
      labelMap q (label ∘ a) (fun i => h (a i)) := by
  generalize hf : (labelMap (fun _ : Fin d => 0) a (fun _ => rfl)).comp
    (labelMap q label h) = f
  generalize hg : labelMap q (label ∘ a) (fun i => h (a i)) = g
  have he : f.hom = g.hom := by
    rw [← hf, ← hg]
    change (labelMap q label h).hom ≫ (labelMap (fun _ : Fin d => 0) a (fun _ => rfl)).hom = _
    rw [labelMap_hom, labelMap_hom, labelMap_hom, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    exact MvPolynomial.rename_rename a label p
  cases f
  cases g
  cases he
  rfl

private theorem push_labelCls_project {d e : ℕ} (Y : DiagonalConstructible.Object)
    (label : Fin d → Fin Y.arity) (a : Fin e → Fin d) (h : ∀ i, Y.weights (label i) = 0) :
    K0.push (labelMap (fun _ : Fin d => 0) a (fun _ => rfl)) (labelCls Y label h) =
      labelCls Y (label ∘ a) (fun i => h (a i)) := by
  unfold labelCls
  rw [K0.push_constructibleCls]
  exact congrArg
    (fun f : Morphism (rationalAffineObject Y.weights) (labelSpace e) =>
      K0.constructibleCls ⟨_, f⟩ (complexSpectrumExtension Y.domain Y.definable)
        (complexSpectrumExtension_constructible _ _)
        (complexSpectrumExtension_invariant _ _ _ Y.invariant))
    (residue_labelMap_comp Y.weights label a h)

private theorem push_forwardLabelValue_project {n d e : ℕ}
    (A : DefSet (rawRVSpace (M := Carrier) n) {c | baseCarrier c})
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (label : Fin d → Fin n) (a : Fin e → Fin d)
    (h : ∀ (u : A) i, valuePattern u.val (label i) = 0) :
    K0.push (labelMap (fun _ : Fin d => 0) a (fun _ => rfl)) (forwardLabelValue A hA label) =
      forwardLabelValue A hA (label ∘ a) := by
  classical
  unfold forwardLabelValue
  rw [map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hw := valuePatternWeights_label label h ((actualValuePatterns_finite A hA).mem_toFinset.mp hp)
  have hwa : ∀ i, valuePatternWeights p ((label ∘ a) i) = 0 := fun i => hw (a i)
  simp only [labelPatternClass, framedLabelValue, dite_eq_left hw, dite_eq_left hwa]
  exact push_labelCls_project (valuePatternObject A p) label a hw

private theorem realizeFamily_eq_push_project {d e : ℕ}
    {Θ : ResidueLabels d} {Λ : ResidueLabels e}
    (Z : LabelledRESSet Θ) (X : LabelledRESSet Λ) (a : Fin e → Fin d)
    (f : GammaGroundBijection Z.domain X.domain)
    (hf : ∀ (z : Z.domain) i, (X.label (f.map z)).val i = (Z.label z).val (a i)) :
    realizeFamily X =
      K0.push (labelMap (fun _ : Fin d => 0) a (fun _ => rfl)) (realizeFamily Z) := by
  rw [realizeFamily_project Z X a f hf]
  exact (push_forwardLabelValue_project _ _ _ a (puiseuxTrace_label_value Z)).symm

open private morphism_eq_of_points from MotivicDualitySection2.ConstructibleBases

private theorem piecewise_push_of_supported {H B B' : Object} {C : Set B.scheme}
    (g : PiecewiseMorphism B B' C) (p : Morphism H B) (q : Morphism H B')
    {E : Set H.scheme}
    (hE : ∀ t ∈ E, ∃ hp : p.hom t ∈ C, g.pointMap ⟨p.hom t, hp⟩ = q.hom t)
    {a : K0 H} (ha : a ∈ K0.supported H E) :
    g.push (K0.push p a) = K0.push q a := by
  refine AddMonoidHom.eqOn_closure (f := g.push.comp (K0.push p)) (g := K0.push q) ?_ ha
  rintro _ ⟨X, rfl, hX⟩
  let := g.finite
  let (i : g.index) := g.immersion i
  let Y := X.push p
  let L := fun i => commonImmersionLeft Y.map (g.inclusion i)
  let R := fun i => commonImmersionRight Y.map (g.inclusion i)
  let P := fun i => commonImmersionObject Y.map (g.inclusion i)
  let (i : g.index) : IsImmersion (L i).hom := reducedPullbackFst_immersion _ _
  have hpart (z : X.source.scheme) : ∃! i, z ∈ Set.range (L i).hom := by
    have hz : Y.map.hom z ∈ C := (hE _ (hX (Set.mem_range_self z))).choose
    simpa only [L, ← Set.mem_preimage, show ∀ i : g.index,
      Set.range (commonImmersionLeft Y.map (g.inclusion i)).hom =
        Y.map.hom ⁻¹' Set.range (g.inclusion i).hom from
      fun i => reducedPullbackFst_range Y.map.hom (g.inclusion i).hom]
      using (g.partition (Y.map.hom z)).mp hz
  have hp (i : g.index) : (X.push q).map.comp (L i) = (g.map i).comp (R i) := by
    apply morphism_eq_of_points
    intro z
    have hz : p.hom (X.map.hom ((L i).hom z)) = (g.inclusion i).hom ((R i).hom z) :=
      congrArg (fun f => f z) (reducedPullback_condition Y.map.hom (g.inclusion i).hom)
    obtain ⟨hc, he⟩ := hE _ (hX (Set.mem_range_self ((L i).hom z)))
    have hs : (⟨p.hom (X.map.hom ((L i).hom z)), hc⟩ : C) =
        ⟨(g.inclusion i).hom ((R i).hom z), g.contained i (Set.mem_range_self _)⟩ :=
      Subtype.ext hz
    rw [hs, g.pointMap_inclusion] at he
    exact he.symm
  change g.push (K0.push p (K0.cls X)) = K0.push q (K0.cls X)
  rw [K0.push_cls, K0.push_cls, g.push_apply, K0.cls_finite_immersed_partition (X.push q) P L hpart]
  exact Finset.sum_congr rfl fun i _ => by
    rw [K0.restrict_cls, K0.push_cls]
    change K0.cls ⟨P i, (g.map i).comp (R i)⟩ = K0.cls ⟨P i, (X.push q).map.comp (L i)⟩
    rw [hp]

/-- Change the labels of a family by composing its label map with a definable map. -/
def Labelled.LabelledRESSet.relabel {e e' : ℕ} {Λ : ResidueLabels e} {Λ' : ResidueLabels e'}
    (X : LabelledRESSet Λ) (f : GammaGroundMap Λ.toGammaGroundDefSet Λ'.toGammaGroundDefSet) :
    LabelledRESSet Λ' where
  arity := X.arity
  domain := X.domain
  label := f.comp X.label
  finite_values := X.finite_values

section Graph

open DiamondIntegral.Section4.Section3RVCodeBridge

set_option maxHeartbeats 2000000

private def residueGraphPiece {e e' : ℕ} {C : Set (labelSpace e).scheme}
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C) (i : g.index) :
    (g.piece i).scheme ⟶ (labelSpace (e + e')).scheme :=
  (rationalAffinePair (fun _ => 0) (fun _ => 0) (g.inclusion i) (g.map i)).hom

private theorem residueGraphPiece_immersion {e e' : ℕ} {C : Set (labelSpace e).scheme}
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C) (i : g.index) :
    IsImmersion (residueGraphPiece g i) :=
  let := g.immersion i
  rationalAffinePair_immersion _ _ _ _

/-- The constructible graph of a piecewise morphism in the concatenated label coordinates. -/
def residueGraphLocus {e e' : ℕ} {C : Set (labelSpace e).scheme}
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C) :
    Set (labelSpace (e + e')).scheme :=
  ⋃ i, Set.range (residueGraphPiece g i)

/-- The graph of a piecewise morphism is constructible. -/
theorem residueGraphLocus_constructible {e e' : ℕ} {C : Set (labelSpace e).scheme}
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C) :
    IsConstructible (residueGraphLocus g) := by
  let := g.finite
  let := (labelSpace (e + e')).noetherian
  apply IsConstructible.iUnion
  intro i
  let := residueGraphPiece_immersion g i
  exact locallyClosed_constructible_of_noetherian (residueGraphPiece g i).isLocallyClosed_range

private theorem residueGraphPiece_coords {e e' : ℕ} {C : Set (labelSpace e).scheme}
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C) (i : g.index)
    (p : (g.piece i).scheme) (z : Fin (e + e') → ℂ)
    (hz : residueGraphPiece g i p = complexTupleSpectrumPoint z) :
    (g.inclusion i).hom p = complexTupleSpectrumPoint (fun j => z (Fin.castAdd e' j)) ∧
    (g.map i).hom p = complexTupleSpectrumPoint (fun j => z (Fin.natAdd e j)) := by
  have hL := congrArg (fun h => h p)
    (rationalAffinePairMap_fst (fun _ => 0) (fun _ => 0) (g.inclusion i) (g.map i))
  have hR := congrArg (fun h => h p)
    (rationalAffinePairMap_snd (fun _ => 0) (fun _ => 0) (g.inclusion i) (g.map i))
  change (rationalAffineLeft (fun _ : Fin e => 0) (fun _ : Fin e' => 0)).hom
    (residueGraphPiece g i p) = (g.inclusion i).hom p at hL
  change (rationalAffineRight (fun _ : Fin e => 0) (fun _ : Fin e' => 0)).hom
    (residueGraphPiece g i p) = (g.map i).hom p at hR
  rw [hz] at hL hR
  exact ⟨hL.symm.trans (complexTupleSpectrumPoint_coordinate (Fin.castAdd e') z),
    hR.symm.trans (complexTupleSpectrumPoint_coordinate (Fin.natAdd e) z)⟩

private theorem residueGraphLocus_graph {e e' : ℕ} {C : Set (labelSpace e).scheme}
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C)
    (x : Fin e → ℂ) (y : Fin e' → ℂ) :
    complexTupleSpectrumPoint (Fin.append x y) ∈ residueGraphLocus g →
    ∃ hx : complexTupleSpectrumPoint x ∈ C,
      g.pointMap ⟨complexTupleSpectrumPoint x, hx⟩ = complexTupleSpectrumPoint y := by
  intro h
  obtain ⟨i, p, hp⟩ := Set.mem_iUnion.mp h
  have hxy : (g.inclusion i).hom p = complexTupleSpectrumPoint x ∧
      (g.map i).hom p = complexTupleSpectrumPoint y := by
    simpa only [Fin.append_left, Fin.append_right] using residueGraphPiece_coords g i p _ hp
  refine ⟨hxy.1 ▸ g.contained i (Set.mem_range_self p), ?_⟩
  have he : (⟨complexTupleSpectrumPoint x, hxy.1 ▸ g.contained i (Set.mem_range_self p)⟩ : C) =
      ⟨(g.inclusion i).hom p, g.contained i (Set.mem_range_self p)⟩ := Subtype.ext hxy.1.symm
  exact (congrArg g.pointMap he).trans ((g.pointMap_inclusion i p).trans hxy.2)

private theorem residueGraphLocus_exists {e e' : ℕ} {C : Set (labelSpace e).scheme}
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C)
    (x : Fin e → ℂ) (hx : complexTupleSpectrumPoint x ∈ C) :
    ∃ y : Fin e' → ℂ, complexTupleSpectrumPoint (Fin.append x y) ∈ residueGraphLocus g := by
  obtain ⟨i, ⟨p, hp⟩, _⟩ := (g.partition (complexTupleSpectrumPoint x)).mp hx
  have hImage : complexTupleSpectrumPoint x ∈ Spec.map (CommRingCat.ofHom
      (MvPolynomial.rename (R := ℂ) (Fin.castAdd e' : Fin e → Fin (e + e'))).toRingHom) ''
        residueGraphLocus g := by
    refine ⟨residueGraphPiece g i p, Set.mem_iUnion.mpr ⟨i, Set.mem_range_self p⟩, ?_⟩
    exact (congrArg (fun h => h p)
      (rationalAffinePairMap_fst (fun _ => 0) (fun _ => 0) (g.inclusion i) (g.map i))).trans hp
  obtain ⟨z, hz, hleft⟩ := complex_coordinate_lift (Fin.castAdd e') _
    (residueGraphLocus_constructible g) x hImage
  refine ⟨fun j => z (Fin.natAdd e j), ?_⟩
  have he : Fin.append x (fun j => z (Fin.natAdd e j)) = z := by
    rw [← hleft]
    exact Fin.append_castAdd_natAdd (f := z)
  rwa [he]

/-- The complex points of the graph give the point map of the piecewise morphism. -/
theorem residueGraphLocus_iff {e e' : ℕ} {C : Set (labelSpace e).scheme}
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C)
    (x : Fin e → ℂ) (y : Fin e' → ℂ) :
    complexTupleSpectrumPoint (Fin.append x y) ∈ residueGraphLocus g ↔
    ∃ hx : complexTupleSpectrumPoint x ∈ C,
      g.pointMap ⟨complexTupleSpectrumPoint x, hx⟩ = complexTupleSpectrumPoint y := by
  refine ⟨residueGraphLocus_graph g x y, ?_⟩
  rintro ⟨hx, hy⟩
  obtain ⟨z, hz⟩ := residueGraphLocus_exists g x hx
  obtain ⟨_, hzg⟩ := residueGraphLocus_graph g x z hz
  have he := complexTupleSpectrumPoint_injective (hy.symm.trans hzg)
  exact he ▸ hz

private abbrev residueCode (c : ℂ) : Carrier := Sum.inr (residueLift c)

private theorem residueCode_injective : Function.Injective residueCode := by
  intro x y h
  exact (residueLift_coefficient x).symm.trans
    ((congrArg residue (Sum.inr.inj h)).trans (residueLift_coefficient y))

private abbrev rawResPoints {e : ℕ} (C : Set (labelSpace e).scheme) (hC : IsConstructible C) :=
  nativeRawDomainSet canonicalInterpret_isCanonical laurentCoefficientEnumeration (concreteResPoints C hC)

private theorem mem_rawResPoints {e : ℕ} (C : Set (labelSpace e).scheme) (hC : IsConstructible C)
    (r : Fin e → Carrier) :
    r ∈ (rawResPoints C hC).val ↔ ∃ x, complexTupleSpectrumPoint x ∈ C ∧ residueCode ∘ x = r := by
  change r ∈ rawDomain (concreteResPoints C hC) ↔ _
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (mem_concreteResPoints C hC s).mp hs
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rvTag ∘ residueLift ∘ x, (mem_concreteResPoints C hC _).mpr ⟨x, hx, rfl⟩, rfl⟩

private theorem residueGraphLocus_rawFiber {e e' : ℕ} {C : Set (labelSpace e).scheme}
    {D : Set (labelSpace e').scheme} (hC : IsConstructible C) (hD : IsConstructible D)
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C)
    (hg : ∀ x : C, g.pointMap x ∈ D) (r : (rawResPoints C hC).val) :
    (∃! t : Fin e' → Carrier, Fin.append r.val t ∈
      (rawResPoints (residueGraphLocus g) (residueGraphLocus_constructible g)).val) ∧
    (∀ t : Fin e' → Carrier, Fin.append r.val t ∈
      (rawResPoints (residueGraphLocus g) (residueGraphLocus_constructible g)).val →
      t ∈ (rawResPoints D hD).val) := by
  obtain ⟨x, hx, hr⟩ := (mem_rawResPoints C hC r.val).mp r.property
  have hf (t : Fin e' → Carrier) (ht : Fin.append r.val t ∈
      (rawResPoints (residueGraphLocus g) (residueGraphLocus_constructible g)).val) :
      ∃ y : Fin e' → ℂ, g.pointMap ⟨complexTupleSpectrumPoint x, hx⟩ =
        complexTupleSpectrumPoint y ∧ residueCode ∘ y = t := by
    obtain ⟨z, hz, hz'⟩ := (mem_rawResPoints _ _ _).mp ht
    have hzx : z ∘ Fin.castAdd e' = x := by
      funext i
      apply residueCode_injective
      rw [← hr] at hz'
      simpa only [Function.comp_apply, Fin.append_left] using congrFun hz' (Fin.castAdd e' i)
    have ht' : residueCode ∘ (z ∘ Fin.natAdd e) = t := by
      funext j
      simpa only [Function.comp_apply, Fin.append_right] using congrFun hz' (Fin.natAdd e j)
    have hg' : complexTupleSpectrumPoint (Fin.append x (z ∘ Fin.natAdd e)) ∈ residueGraphLocus g := by
      have he : Fin.append x (z ∘ Fin.natAdd e) = z :=
        hzx ▸ Fin.append_castAdd_natAdd (f := z)
      exact he.symm ▸ hz
    obtain ⟨_, hy⟩ := residueGraphLocus_graph g x _ hg'
    exact ⟨z ∘ Fin.natAdd e, hy, ht'⟩
  obtain ⟨y, hy⟩ := residueGraphLocus_exists g x hx
  have hyt : Fin.append r.val (residueCode ∘ y) ∈
      (rawResPoints (residueGraphLocus g) (residueGraphLocus_constructible g)).val :=
    (mem_rawResPoints _ _ _).mpr ⟨Fin.append x y, hy, by rw [raw_tuple_comp_append, hr]⟩
  refine ⟨⟨residueCode ∘ y, hyt, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := hf t ht
    obtain ⟨_, hyv⟩ := residueGraphLocus_graph g x y hy
    have he : v = y := complexTupleSpectrumPoint_injective (hv.symm.trans hyv)
    rw [he]
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := hf t ht
    exact (mem_rawResPoints D hD _).mpr ⟨v, hv ▸ hg ⟨_, hx⟩, rfl⟩

private def residueGraphRawFun {e e' : ℕ} {C : Set (labelSpace e).scheme}
    {D : Set (labelSpace e').scheme} (hC : IsConstructible C) (hD : IsConstructible D)
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C)
    (hg : ∀ x : C, g.pointMap x ∈ D) :
    (rawResPoints C hC).val → (rawResPoints D hD).val := fun r =>
  let h := residueGraphLocus_rawFiber hC hD g hg r
  ⟨Classical.choose h.1, h.2 _ (Classical.choose_spec h.1).1⟩

private theorem residueGraphRawFun_graph {e e' : ℕ} {C : Set (labelSpace e).scheme}
    {D : Set (labelSpace e').scheme} (hC : IsConstructible C) (hD : IsConstructible D)
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C)
    (hg : ∀ x : C, g.pointMap x ∈ D) :
    (rawResPoints (residueGraphLocus g) (residueGraphLocus_constructible g)).val =
      {w | ∃ a : (rawResPoints C hC).val, w = Fin.append a.val (residueGraphRawFun hC hD g hg a).val} := by
  ext w
  constructor
  · intro hw
    obtain ⟨z, hz, hz'⟩ := (mem_rawResPoints (residueGraphLocus g)
      (residueGraphLocus_constructible g) w).mp hw
    let x := z ∘ Fin.castAdd e'
    let y := z ∘ Fin.natAdd e
    have hzxy : Fin.append x y = z := Fin.append_castAdd_natAdd (f := z)
    have hxy : complexTupleSpectrumPoint (Fin.append x y) ∈ residueGraphLocus g := hzxy.symm ▸ hz
    obtain ⟨hx, _⟩ := residueGraphLocus_graph g x y hxy
    let r : (rawResPoints C hC).val := ⟨residueCode ∘ x, (mem_rawResPoints C hC _).mpr ⟨x, hx, rfl⟩⟩
    have hr : w = Fin.append r.val (residueCode ∘ y) := by
      rw [← hz', ← raw_tuple_comp_append, hzxy]
    refine ⟨r, hr.trans ?_⟩
    apply congrArg (Fin.append r.val)
    exact (Classical.choose_spec (residueGraphLocus_rawFiber hC hD g hg r).1).2 _
      (by
        change Fin.append r.val (residueCode ∘ y) ∈
          (rawResPoints (residueGraphLocus g) (residueGraphLocus_constructible g)).val
        exact hr ▸ hw)
  · rintro ⟨r, rfl⟩
    exact (Classical.choose_spec (residueGraphLocus_rawFiber hC hD g hg r).1).1

private def residueGraphRawMap {e e' : ℕ} {C : Set (labelSpace e).scheme}
    {D : Set (labelSpace e').scheme} (hC : IsConstructible C) (hD : IsConstructible D)
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C)
    (hg : ∀ x : C, g.pointMap x ∈ D) :
    RawDefinableGraphMap laurentCoefficientEnumeration (rawResPoints C hC) (rawResPoints D hD) :=
  ⟨residueGraphRawFun hC hD g hg, residueGraphRawFun_graph hC hD g hg ▸
    (rawResPoints (residueGraphLocus g) (residueGraphLocus_constructible g)).property⟩

private def residueGraphAmbientMap {e e' : ℕ} {C : Set (labelSpace e).scheme}
    {D : Set (labelSpace e').scheme} (hC : IsConstructible C) (hD : IsConstructible D)
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C)
    (hg : ∀ x : C, g.pointMap x ∈ D) :
    GammaGroundMap
      (elementaryNativeRVExtension canonicalInterpret_isCanonical ambient.hc ambient.e
        laurentCoefficientEnumeration (concreteResPoints C hC))
      (elementaryNativeRVExtension canonicalInterpret_isCanonical ambient.hc ambient.e
        laurentCoefficientEnumeration (concreteResPoints D hD)) :=
  rawGraphNativeMap ambient.hc (ambient.e ∘ laurentCoefficientEnumeration)
    (elementaryNativeRawExtension_sorted canonicalInterpret_isCanonical ambient.e
      laurentCoefficientEnumeration (concreteResPoints C hC))
    (elementaryNativeRawExtension_sorted canonicalInterpret_isCanonical ambient.e
      laurentCoefficientEnumeration (concreteResPoints D hD))
    ((residueGraphRawMap hC hD g hg).extension ambient.e laurentCoefficientEnumeration)

/-- The graph lies in the torus when both source and target do. -/
theorem residueGraphLocus_torus {e e' : ℕ} {C : Set (labelSpace e).scheme}
    {D : Set (labelSpace e').scheme} (hCT : C ⊆ torusLocus e)
    (hDT : D ⊆ torusLocus e') (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C)
    (hg : ∀ x : C, g.pointMap x ∈ D) :
    residueGraphLocus g ⊆ torusLocus (e + e') := by
  have hG := residueGraphLocus_constructible g
  have he : residueGraphLocus g ∩ torusLocus (e + e') = residueGraphLocus g := by
    apply constructible_eq_of_complex_points _ _ (hG.inter (isConstructible_torusLocus _)) hG
    intro φ
    rw [← complexTupleSpectrumPoint_algHom φ]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    let z := fun i => φ (MvPolynomial.X i)
    let x := z ∘ Fin.castAdd e'
    let y := z ∘ Fin.natAdd e
    have hz : Fin.append x y = z := Fin.append_castAdd_natAdd (f := z)
    have hxy : complexTupleSpectrumPoint (Fin.append x y) ∈ residueGraphLocus g := hz.symm ▸ h
    obtain ⟨hx, hy⟩ := residueGraphLocus_graph g x y hxy
    have htx := (complexTupleSpectrumPoint_mem_torusLocus x).mp (hCT hx)
    have hty := (complexTupleSpectrumPoint_mem_torusLocus y).mp (hDT
      (hy ▸ hg ⟨complexTupleSpectrumPoint x, hx⟩))
    apply (complexTupleSpectrumPoint_mem_torusLocus z).mpr
    intro k
    exact Fin.addCases (motive := fun i => z i ≠ 0) htx hty k
  exact he ▸ Set.inter_subset_right

/-- The definable map on residue tuples given by the graph of a piecewise morphism. -/
def resMap {e e' : ℕ} {C : Set (labelSpace e).scheme} {D : Set (labelSpace e').scheme}
    (hC : IsConstructible C) (hCT : C ⊆ torusLocus e)
    (hD : IsConstructible D) (hDT : D ⊆ torusLocus e')
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C)
    (hg : ∀ x : C, g.pointMap x ∈ D) :
    GammaGroundMap (resPoints C hC hCT).toGammaGroundDefSet (resPoints D hD hDT).toGammaGroundDefSet :=
  (residueGraphAmbientMap hC hD g hg).monoBase
    (by rw [EmptyGammaGround.base, ambient.hB]) (Set.empty_subset _)

/-- A pair of ambient tuples lies on the residue graph exactly when the map sends one to the other. -/
theorem resMap_graph_iff {e e' : ℕ} {C : Set (labelSpace e).scheme} {D : Set (labelSpace e').scheme}
    (hC : IsConstructible C) (hCT : C ⊆ torusLocus e)
    (hD : IsConstructible D) (hDT : D ⊆ torusLocus e')
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C)
    (hg : ∀ x : C, g.pointMap x ∈ D)
    (x : (resPoints C hC hCT).toGammaGroundDefSet) (y : Fin e' → RV0U) :
    (resMap hC hCT hD hDT g hg x).val = y ↔
      Fin.append x.val y ∈ (resPoints (residueGraphLocus g) (residueGraphLocus_constructible g)
        (residueGraphLocus_torus hCT hDT g hg)).carrier := by
  let f := residueGraphRawMap hC hD g hg
  let r : (elementaryActualExtension ambient.e laurentCoefficientEnumeration (rawResPoints C hC)).val :=
    ⟨rvValues x.val, x.property⟩
  have hval : rvValues (resMap hC hCT hD hDT g hg x).val =
      (f.extensionFun ambient.e laurentCoefficientEnumeration r).val :=
    rawGraphNativeMap_value ambient.hc (ambient.e ∘ laurentCoefficientEnumeration)
      (elementaryNativeRawExtension_sorted canonicalInterpret_isCanonical ambient.e
        laurentCoefficientEnumeration (concreteResPoints C hC))
      (elementaryNativeRawExtension_sorted canonicalInterpret_isCanonical ambient.e
        laurentCoefficientEnumeration (concreteResPoints D hD))
      (f.extension ambient.e laurentCoefficientEnumeration) x
  have hg' : f.graph =
      rawResPoints (residueGraphLocus g) (residueGraphLocus_constructible g) := by
    apply Subtype.ext
    exact (residueGraphRawFun_graph hC hD g hg).symm
  have happ : rvValues (Fin.append x.val y) = Fin.append (rvValues x.val) (rvValues y) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [rvValues, Fin.append_left, Fin.append_right]
  rw [← rvValues_injective.eq_iff, hval, f.extensionFun_eq_iff]
  change Fin.append (rvValues x.val) (rvValues y) ∈
      (elementaryActualExtension ambient.e laurentCoefficientEnumeration f.graph).val ↔
    rvValues (Fin.append x.val y) ∈
      (elementaryActualExtension ambient.e laurentCoefficientEnumeration
        (rawResPoints (residueGraphLocus g) (residueGraphLocus_constructible g))).val
  rw [hg', happ]

private theorem residueGraphLocus_scheme_point
    {e e' : ℕ} {C : Set (labelSpace e).scheme}
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C)
    {z : (labelSpace (e + e')).scheme} (hz : z ∈ residueGraphLocus g) :
    let p := labelMap (fun _ : Fin (e + e') => 0) (Fin.castAdd e') (fun _ => rfl)
    let q := labelMap (fun _ : Fin (e + e') => 0) (Fin.natAdd e) (fun _ => rfl)
    ∃ hp : p.hom z ∈ C, g.pointMap ⟨p.hom z, hp⟩ = q.hom z := by
  obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.mp hz
  let l := fun _ : Fin e => (0 : ℚ)
  let r := fun _ : Fin e' => (0 : ℚ)
  have hL : (labelMap (fun _ : Fin (e + e') => 0) (Fin.castAdd e') (fun _ => rfl)).hom
      (residueGraphPiece g i t) = (g.inclusion i).hom t :=
    congrArg (fun f => f t) (rationalAffinePairMap_fst l r (g.inclusion i) (g.map i))
  have hR : (labelMap (fun _ : Fin (e + e') => 0) (Fin.natAdd e) (fun _ => rfl)).hom
      (residueGraphPiece g i t) = (g.map i).hom t :=
    congrArg (fun f => f t) (rationalAffinePairMap_snd l r (g.inclusion i) (g.map i))
  refine ⟨g.contained i ⟨t, hL.symm⟩, ?_⟩
  dsimp only
  rw [hR]
  exact (congrArg g.pointMap (Subtype.ext hL)).trans (g.pointMap_inclusion i t)

end Graph

/-- Realization of a family relabelled by a piecewise morphism is its piecewise pushforward. -/
theorem realize_resMap {e e' : ℕ}
    {C : Set (labelSpace e).scheme} {D : Set (labelSpace e').scheme}
    (hC : IsConstructible C) (hCT : C ⊆ torusLocus e)
    (hD : IsConstructible D) (hDT : D ⊆ torusLocus e')
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C)
    (hg : ∀ x : C, g.pointMap x ∈ D) (X : LabelledRESSet (resPoints C hC hCT)) :
    RelRES.realize _ (RelRES.classOf (X.relabel (resMap hC hCT hD hDT g hg))) =
      g.push (RelRES.realize _ (RelRES.classOf X)) := by
  rw [RelRES.realize_classOf, RelRES.realize_classOf]
  let f := resMap hC hCT hD hDT g hg
  let Y := X.relabel f
  let G := residueGraphLocus g
  let hG := residueGraphLocus_constructible g
  let hGT := residueGraphLocus_torus hCT hDT g hg
  let pack := (gammaGroundRVPack (resPoints C hC hCT).toGammaGroundDefSet
    (resPoints D hD hDT).toGammaGroundDefSet).comp (X.label.pair Y.label)
  let Z : LabelledRESSet (resPoints G hG hGT) :=
    { arity := X.arity
      domain := X.domain
      label := pack.corestrict fun x =>
        (resMap_graph_iff hC hCT hD hDT g hg (X.label x) (Y.label x).val).mp rfl
      finite_values := X.finite_values }
  have hZ (x : Z.domain) : (Z.label x).val = Fin.append (X.label x).val (Y.label x).val := rfl
  let p := labelMap (fun _ : Fin (e + e') => 0) (Fin.castAdd e') (fun _ => rfl)
  let q := labelMap (fun _ : Fin (e + e') => 0) (Fin.natAdd e) (fun _ => rfl)
  have hX : realizeFamily X = K0.push p (realizeFamily Z) :=
    realizeFamily_eq_push_project Z X (Fin.castAdd e') (GammaGroundBijection.id X.domain)
      (fun x i => ((congrFun (hZ x) (Fin.castAdd e' i)).trans (Fin.append_left _ _ _)).symm)
  have hY : realizeFamily Y = K0.push q (realizeFamily Z) :=
    realizeFamily_eq_push_project Z Y (Fin.natAdd e) (GammaGroundBijection.id X.domain)
      (fun x i => ((congrFun (hZ x) (Fin.natAdd e i)).trans (Fin.append_right _ _ _)).symm)
  have hs : realizeFamily Z ∈ K0.supported (labelSpace (e + e')) G :=
    realizeFamily_mem_supported Z hG (fun x => (mem_resPoints_trace G hG hGT x).mp)
  have hp := piecewise_push_of_supported g p q (fun _ hz => residueGraphLocus_scheme_point g hz) hs
  exact hY.trans (hp.symm.trans (congrArg g.push hX.symm))

end MotivicDuality.Section2
