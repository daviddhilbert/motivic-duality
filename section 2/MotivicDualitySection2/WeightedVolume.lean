import MotivicDualitySection2.LabelledVolumeLaws
import FubiniTheorems.Prerequisites.Grothendieck.UnmeasuredTensorPositiveKernel
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundPointUniformization
import FubiniTheorems.Prerequisites.Euler.GammaOrdinarySpecialClasses
import FubiniTheorems.Prerequisites.Euler.GammaOrdinaryTranslations
import «section 8».SameType
import «section 8».TruncGood
import FubiniTheorems.Prerequisites.Euler.GammaOrdinaryFinitePartitions
import Mathlib.LinearAlgebra.TensorProduct.Basis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2.Labelled

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section7
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm (Rloc Lunit)
open scoped TensorProduct

-- Gamma descent

private def weightUnitLabels {e : ℕ} (Λ : ResidueLabels e) :
    GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) e) :=
  ⟨{u | (fun i => (u i : RV0U)) ∈ Λ.carrier},
    Λ.definable.preimage (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace e) S_base.real))⟩

private theorem weightUnitLabels_finite {e : ℕ} (Λ : ResidueLabels e) :
    (rvUnitTupleValues '' (weightUnitLabels Λ).carrier).Finite := by
  apply (Set.finite_singleton (fun _ : Fin e => (1 : GammaU))).subset
  rintro _ ⟨u, hu, rfl⟩
  apply Set.mem_singleton_iff.mpr
  funext i
  exact Subtype.ext (Λ.value_one _ hu i)

private def weightUnitLabel {e : ℕ} {Λ : ResidueLabels e} (r : Λ) : weightUnitLabels Λ := by
  have hn (i : Fin e) : r.val i ≠ 0 := by
    intro hz
    exact (1 : GammaU).property ((Λ.value_one r.val r.property i).symm.trans
      ((Values.vrv_eq_infinity_iff _).mpr
        ((congrArg Subtype.val hz).trans RVOperations.zero_val)))
  exact ⟨fun i => Units.mk0 (r.val i) (hn i), r.property⟩

/-- Adjoining a residue label preserves the definable subsets of each value group power. -/
theorem gammaGroundDefinableAtLabel {e n : ℕ} {Λ : ResidueLabels e} (r : Λ)
    {D : Set (Fin n → GammaU)}
    (hD : GammaGroundDefinable ambient.hc (Br r.val) ((volumeGammaSpace ambient.hc).power (Fin n)) D) :
    GammaGroundDefinable ambient.hc S_base ((volumeGammaSpace ambient.hc).power (Fin n)) D := by
  let Q := (volumeGammaSpace ambient.hc).power (Fin n)
  let P := rawRVUnitSpace (M := 𝕌) e
  let A := weightUnitLabels Λ
  let u := weightUnitLabel r
  obtain ⟨R, hR, hRx⟩ :=
    gammaGroundDefinable_realTuple_abstraction Q (rvValues r.val) hD
  let f := (rvUnitRealTupleMap S_base.real e).prodMap (Map.id (DefSet.univ Q S_base.real))
  let F := (f.restrict (A' := DefSet.univ (P.prod Q) S_base.real)
    (fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)).corestrict
      (B' := DefSet.univ _ S_base.real) (fun _ => Set.mem_univ _)
  let T : GammaGroundDefSet ambient.hc S_base (P.prod Q) :=
    ⟨{z | z.1 ∈ A.carrier ∧ (rvUnitValues z.1, z.2) ∈ R},
      (A.definable.preimage (Map.fst P Q S_base.real _)).inter (hR.preimage F)⟩
  obtain ⟨N, L, G, _, _, _, hcover, hrow⟩ :=
    residue_gamma_family_templates ambient.G.uncountable.le ambient.G.saturated
      ambient.G.model00 small_S.1 small_S.2 ambient.G.nontrivial_definable_gamma T A
      (weightUnitLabels_finite Λ) (fun _ _ h => h.1)
  obtain ⟨i, hi⟩ := (hcover u.val).mp u.property
  apply (G i).definable.congr
  intro γ
  exact (hrow i u.val hi γ).symm.trans
    ((and_iff_right u.property).trans (hRx γ))

/-- Regard a value group piece over a residue label as a piece over the original ground. -/
def descendGammaPiece {e n : ℕ} {Λ : ResidueLabels e} (r : Λ)
    (D : GammaGroundGammaPiece ambient.hc (Br r.val) n) : GammaGroundGammaPiece ambient.hc S_base n :=
  ⟨D.carrier, gammaGroundDefinableAtLabel r D.definable⟩

/-- A value definable using a residue label is already definable over the original ground. -/
theorem gammaDefinableClosureAtLabel {e : ℕ} {Λ : ResidueLabels e} (r : Λ) (γ : GammaU)
    (hγ : GammaDefinableClosureAtBase (Br r.val) γ) : GammaDefinableClosureAtBase S_base γ :=
  (gammaGroundRVUnit_residue_gamma_closure_iff ambient.G.uncountable.le ambient.G.saturated
    ambient.G.model00 small_S.1 (weightUnitLabels Λ) (weightUnitLabels_finite Λ)
    (weightUnitLabel r) γ).mp hγ

private theorem weightSortedRaw {B : Base (M := 𝕌)} {n : ℕ} {s : Fin n → SortTag}
    {A : Set (Fin n → 𝕌)} (hA : DefinableOverBase B s A)
    (hB : ∀ γ ∈ B.gamma, GammaDefinableClosureAtBase (EmptyGammaGround.base B.real) γ) :
    B.real.Definable LRV A := by
  have h : DefinableOverBase (EmptyGammaGround.base B.real) s A :=
    hA.eliminate_definable_params (fun b hb => by
      rcases TypedModelMap.sort_cover b with hv | hr
      · exact ⟨.vf, real_definableAtBase _ .vf {b} (definableClosureAt_of_mem hb hv)⟩
      · exact ⟨.rv, real_definableAtBase _ .rv {b} (definableClosureAt_of_mem hb hr)⟩) hB
  exact ((emptyGamma_sorted_definable_iff ambient.hc B.real s A).mp h).1

private theorem weightRawAtLabel {e n : ℕ} {Λ : ResidueLabels e} (r : Λ)
    {s : Fin n → SortTag} {A : Set (Fin n → 𝕌)} (hA : DefinableOverBase (Br r.val) s A) :
    (Br r.val).real.Definable LRV A :=
  weightSortedRaw hA (fun _ hγ => (ambient.hγ _ hγ).mono Set.subset_union_left (Set.Subset.refl _))

section ConcreteResiduePoint

open DiamondIntegral.Section5.PuiseuxOriginal

local instance weightConcreteStructure : LRV.Structure Carrier := canonicalInterpret
local instance weightConcreteModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

private theorem weightResiduePointInGround {e : ℕ} {A : Set (Fin e → 𝕌)}
    (hA : S_base.real.Definable LRV A) (hne : A.Nonempty)
    (hres : A ⊆ Section3RVCodeBridge.rawDomain (residueTorus e).toGammaGroundDefSet) :
    ∃ q ∈ A, ∀ i, q i ∈ S_base.real := by
  obtain ⟨c, hc⟩ := DiamondIntegral.Section8.Truncation.concrete_witness ambient hA hne
  obtain ⟨r, hr, he⟩ := hres hc
  refine ⟨ambient.e ∘ c, hc, fun i => ?_⟩
  have hei : (r i).val = ambient.e (c i) := congrFun he i
  have hrv : iRV (ambient.e (c i)) := hei ▸ (r i).property
  have hrv' : iRV (c i) := by
    have h := ambient.e.map_rel Rel.memRV ![c i]
    have he : (ambient.e ∘ (![c i] : Fin 1 → Carrier)) = ![ambient.e (c i)] := by
      funext j
      fin_cases j
      rfl
    rw [he] at h
    exact h.mp hrv
  let v : CanonicalRV.RVSort Carrier := ⟨c i, hrv'⟩
  have hm : elementaryRVMap ambient.e v = r i := Subtype.ext hei.symm
  have hv : Values.vrv v = (1 : Values.Gamma (M := Carrier)).val := by
    apply (elementaryGammaTopMap_injective ambient.e)
    rw [elementaryGammaTopMap_vrv, elementaryGammaTopMap_one, hm]
    exact (residueTorus e).value_one r hr i
  have hz := (gammaRational_vrv_iff 1 v).mp hv
  rw [gammaRational_one] at hz
  have hb : baseCarrier (c i) := by
    rw [← show Sum.inr (taggedRVEquiv v) = c i from rvSort_tag v]
    cases h : taggedRVEquiv v with
    | none => trivial
    | some u =>
      rw [h] at hz
      exact ⟨0, WithTop.coe_injective hz⟩
  rw [ambient.hB]
  exact ⟨⟨c i, hb⟩, rfl⟩

end ConcreteResiduePoint

section GammaChartDescent

open DiamondIntegral.Section8.SameType
open FiniteTupleBlocks GammaRVChartPresentation

private def weightDescendChart {e n : ℕ} {Λ : ResidueLabels e} (r : Λ)
    (a : GammaOrdinaryCharts.Chart (Br r.val) n) : GammaOrdinaryCharts.Chart S_base n :=
  Section3GammaChartBridge.chart
    (descendGammaPiece r (Section3GammaCodeBridge.native ambient.hc a.support a.support_definable))

private theorem weightGammaChartIso {e n : ℕ} {Λ : ResidueLabels e} (r : Λ)
    {a b : GammaOrdinaryCharts.Chart (Br r.val) n} (f : GammaOrdinaryCharts.Iso a b) :
    Nonempty (GammaOrdinaryCharts.Iso (weightDescendChart r a) (weightDescendChart r b)) := by
  let X := sharp a.support
  let Y := sharp b.support
  let H := sharp (GammaBijectiveRelations.graphOn a.support f.map)
  have hg : GammaOrderLogic.GammaDefinable S_base (GammaBijectiveRelations.graphOn a.support f.map) :=
    (weightDescendChart r ⟨_, f.graph_definable⟩).support_definable
  have hH : S_base.real.Definable LRV H := weightSortedRaw (sharp_definable _ hg) ambient.hγ
  have hX : S_base.real.Definable LRV X := weightSortedRaw
    (sharp_definable _ (weightDescendChart r a).support_definable) ambient.hγ
  have hY : S_base.real.Definable LRV Y := weightSortedRaw
    (sharp_definable _ (weightDescendChart r b).support_definable) ambient.hγ
  let p := rvValues r.val
  obtain ⟨R, hR, hrow⟩ := rawDefinable_realTuple_abstraction p (weightRawAtLabel r f.lift_definable)
  let i : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  have hhead (j : Fin n) : headIndex n n j = i (.inl j) := Fin.ext (headIndex_val n n j)
  have htail (j : Fin n) : tailIndex n n j = i (.inr j) := Fin.ext (tailIndex_val n n j)
  have hjoin (x y : Fin n → 𝕌) : (Sum.elim x y) ∘ i.symm = join n n x y := by
    rw [← join_reconstruct n n ((Sum.elim x y) ∘ i.symm)]
    congr 1 <;> funext j <;> simp [Function.comp_def, hhead, htail]
  have hmem (x y : Fin n → 𝕌) : join n n x y ∈ H ↔
      Proper x ∧ Proper y ∧ codeValues x ∈ a.support ∧ f.map (codeValues x) = codeValues y := by
    change (Proper (join n n x y) ∧ ((codeValues (join n n x y)) ∘ headIndex n n ∈ a.support ∧
      f.map ((codeValues (join n n x y)) ∘ headIndex n n) =
        (codeValues (join n n x y)) ∘ tailIndex n n)) ↔ _
    have hh : (codeValues (join n n x y)) ∘ headIndex n n = codeValues x := by
      funext j
      simp [codeValues]
    have ht : (codeValues (join n n x y)) ∘ tailIndex n n = codeValues y := by
      funext j
      simp [codeValues]
    rw [hh, ht, ← hjoin x y]
    have hp : Proper ((Sum.elim x y) ∘ i.symm) ↔ Proper x ∧ Proper y := by
      constructor
      · intro h
        exact ⟨fun j => by simpa using h (i (.inl j)), fun j => by simpa using h (i (.inr j))⟩
      · rintro ⟨hx, hy⟩ j
        change NonzeroRV (Sum.elim x y (i.symm j))
        cases he : i.symm j with
        | inl k => exact hx k
        | inr k => exact hy k
    rw [hp, and_assoc]
  let F : Set (Fin e ⊕ (Fin n ⊕ Fin n) → 𝕌) :=
    {v | v ∘ Sum.map id i.symm ∈ R ∧ v ∘ Sum.inr ∘ i.symm ∈ H}
  have hF : S_base.real.Definable LRV F :=
    (hR.preimage_comp (Sum.map id i.symm)).inter (hH.preimage_comp (Sum.inr ∘ i.symm))
  have hFmem (q : Fin e → 𝕌) (x y : Fin n → 𝕌) :
      Sum.elim x y ∈ fibre F q ↔ Sum.elim q (join n n x y) ∈ R ∧ join n n x y ∈ H := by
    change ((Sum.elim q (Sum.elim x y)) ∘ Sum.map id i.symm ∈ R ∧
      (Sum.elim q (Sum.elim x y)) ∘ Sum.inr ∘ i.symm ∈ H) ↔ _
    have hright : Sum.elim q (Sum.elim x y) ∘ Sum.inr ∘ i.symm = Sum.elim x y ∘ i.symm := rfl
    rw [Sum.elim_comp_map, hright, Function.comp_id, hjoin x y]
  have hp (x y : Fin n → 𝕌) : Sum.elim x y ∈ fibre F p ↔ x ∈ X ∧ y = f.lift x := by
    have hx : (join n n x y) ∘ headIndex n n = x := funext (join_head n n x y)
    have hy : (join n n x y) ∘ tailIndex n n = y := funext (join_tail n n x y)
    rw [hFmem, hrow, hmem]
    change ((((join n n x y) ∘ headIndex n n) ∈ X ∧
      (join n n x y) ∘ tailIndex n n = f.lift ((join n n x y) ∘ headIndex n n)) ∧ _) ↔ _
    rw [hx, hy]
    refine and_iff_left_of_imp ?_
    rintro ⟨hx', rfl⟩
    exact ⟨hx'.1, (f.lift_bijective.mapsTo hx').1, hx'.2, (f.contraction x hx').symm⟩
  let G : Set (Fin e → 𝕌) := {q | BijGraph X Y (fibre F q)}
  have hG : S_base.real.Definable LRV G := by
    exact bijGraph_definable (hX.preimage_comp (Sum.inr : Fin n → Fin e ⊕ Fin n))
      (hY.preimage_comp (Sum.inr : Fin n → Fin e ⊕ Fin n)) hF
  have hpG : p ∈ G := by
    apply bijGraph_iff.mpr
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y h
      obtain ⟨hx, rfl⟩ := (hp x y).mp h
      exact ⟨hx, f.lift_bijective.mapsTo hx⟩
    · exact fun x hx => ⟨f.lift x, (hp x _).mpr ⟨hx, rfl⟩⟩
    · exact fun x y z hy hz => ((hp x y).mp hy).2.trans ((hp x z).mp hz).2.symm
    · intro y hy
      obtain ⟨x, hx, he⟩ := f.lift_bijective.surjOn hy
      exact ⟨x, (hp x y).mpr ⟨hx, he.symm⟩⟩
    · intro x y z hx hy
      obtain ⟨hx, hxz⟩ := (hp x z).mp hx
      obtain ⟨hy, hyz⟩ := (hp y z).mp hy
      exact f.lift_bijective.injOn hx hy (hxz.symm.trans hyz)
  let D := Section3RVCodeBridge.rawDomain (residueTorus e).toGammaGroundDefSet
  have hD : S_base.real.Definable LRV D := weightSortedRaw
    (Section3RVCodeBridge.rawDomain_definable _) ambient.hγ
  have hpD : p ∈ D := ⟨r.val, fun j => Λ.value_one r.val r.property j, rfl⟩
  obtain ⟨q, hq, hqparam⟩ := weightResiduePointInGround (hG.inter hD) ⟨p, hpG, hpD⟩
    (fun _ h => h.2)
  obtain ⟨hdom, htot, hfun, hsurj, hinj⟩ := bijGraph_iff.mp hq.1
  let g (x : Fin n → 𝕌) : Fin n → 𝕌 := if hx : x ∈ X then (htot x hx).choose else fun _ => iRVZero
  have hgIn (x : Fin n → 𝕌) (hx : x ∈ X) : Sum.elim x (g x) ∈ fibre F q := by
    simpa only [g, dite_eq_left hx] using (htot x hx).choose_spec
  have hgraph (x y : Fin n → 𝕌) : Sum.elim x y ∈ fibre F q ↔ x ∈ X ∧ y = g x := by
    constructor
    · intro h
      exact ⟨(hdom _ _ h).1, hfun _ _ _ h (hgIn _ (hdom _ _ h).1)⟩
    · rintro ⟨hx, rfl⟩
      exact hgIn x hx
  have hlift : Set.BijOn g X Y := by
    refine ⟨fun x hx => (hdom _ _ (hgIn x hx)).2, ?_, ?_⟩
    · intro x hx y hy he
      exact hinj _ _ _ (hgIn x hx) ((hgraph y (g x)).mpr ⟨hy, he⟩)
    · intro y hy
      obtain ⟨x, hx⟩ := hsurj y hy
      exact ⟨x, (hgraph x y).mp hx |>.1, ((hgraph x y).mp hx).2.symm⟩
  refine ⟨⟨f.map, hg, f.bijective, g, ?_, hlift, ?_⟩⟩
  · let J (w : Fin (n + n) → 𝕌) := Sum.elim q (w ∘ i)
    have hJ : S_base.real.DefinableMap LRV J := by
      intro j
      rcases j with j | j
      · exact LRV.definableFun_const _ (hqparam j)
      · exact Set.DefinableFun.proj LRV
    have he : J ⁻¹' F = rawGraphOn a.support g := by
      ext w
      let x := w ∘ headIndex n n
      let y := w ∘ tailIndex n n
      have he : w ∘ i = Sum.elim x y := by
        funext k
        rcases k with j | j
        · exact congrArg w (hhead j).symm
        · exact congrArg w (htail j).symm
      change (Sum.elim q (w ∘ i) ∈ F) ↔ x ∈ X ∧ y = g x
      rw [he]
      exact hgraph x y
    have hraw := hF.preimage_map hJ
    rw [he] at hraw
    apply real_definableOverBase
    apply (definableOver_iff_normalized_raw _ _ _).mpr
    rw [SpecialTransformations.Section8.normalize_eq_of_isCanonical ambient.hc]
    refine ⟨hraw, fun w hw j => ?_⟩
    change w ∘ headIndex n n ∈ X ∧ w ∘ tailIndex n n = g (w ∘ headIndex n n) at hw
    have hz : w ∈ H := by
      rw [← join_reconstruct n n w]
      exact ((hFmem q _ _).mp ((hgraph _ _).mpr hw)).2
    exact (hz.1 j).1
  · intro x hx
    exact ((hmem x (g x)).mp ((hFmem q x (g x)).mp (hgIn x hx)).2).2.2.2.symm

/-- Descend value group classes and their contracted isomorphisms from a residue label. -/
def descendGammaRing {e : ℕ} {Λ : ResidueLabels e} (r : Λ) :
    GammaOrdinaryRing.Ring (Br r.val) →+* GammaOrdinaryRing.Ring S_base :=
  GammaOrdinaryRing.lift (Br r.val) {
    value := fun _ a => GammaOrdinaryRing.objectClass (weightDescendChart r a)
    unit := GammaOrdinaryRing.class_unit S_base
    product := fun _ _ a b => GammaOrdinaryRing.class_product
      (weightDescendChart r a) (weightDescendChart r b)
    iso := fun _ _ _ f => GammaOrdinaryRing.class_iso (weightGammaChartIso r f).some
    empty := fun _ a ha => GammaOrdinaryRing.class_empty (weightDescendChart r a) ha
    scissor := fun _ a b c d h => GammaOrdinaryRing.class_scissor
      (weightDescendChart r a) (weightDescendChart r b) (weightDescendChart r c)
        (weightDescendChart r d) h }

/-- The class of a piece over a residue label descends to the class of its original support. -/
theorem descendGammaRing_class {e n : ℕ} {Λ : ResidueLabels e} (r : Λ)
    (D : GammaGroundGammaPiece ambient.hc (Br r.val) n) :
    descendGammaRing r (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart D)) =
      GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart (descendGammaPiece r D)) :=
  GammaOrdinaryRing.lift_class _ _ _

/-- Value group classes with the same support agree after descending from any residue labels. -/
theorem descendGammaRing_congr {e e' n : ℕ} {Λ : ResidueLabels e} {Λ' : ResidueLabels e'}
    (r : Λ) (r' : Λ') (a : GammaOrdinaryCharts.Chart (Br r.val) n)
    (b : GammaOrdinaryCharts.Chart (Br r'.val) n) (h : a.support = b.support) :
    descendGammaRing r (GammaOrdinaryRing.objectClass a) =
      descendGammaRing r' (GammaOrdinaryRing.objectClass b) := by
  rw [descendGammaRing, GammaOrdinaryRing.lift_class, descendGammaRing, GammaOrdinaryRing.lift_class]
  exact GammaOrdinaryRing.class_iso (GammaOrdinaryCharts.sameSupportIso _ _ h)

end GammaChartDescent

-- Positive tensor descent

section AbsoluteTensor

open Algebra.GrothendieckAddGroup

variable {B : Base (M := 𝕌)} {D : Type*} [CommRing D]
variable (f : GammaGroundRESDirectSum ambient.hc B →+* D)
variable (g : GammaGroundGammaPositiveSemiring ambient.hc B →+* D)
variable (hfinite : f.comp gammaGroundFiniteGammaToRESSemiring =
  g.comp gammaGroundFiniteGammaToGammaSemiring)
variable (htranslate : ∀ {a b : GammaGroundUnmeasuredPositiveTensor ambient.hc B},
  gammaGroundUnmeasuredCoefficientPair a b →
  balancedSquareMap f g hfinite a = balancedSquareMap f g hfinite b)

include htranslate in
private theorem weightedTensor_congruence :
    gammaGroundUnmeasuredCoefficientCongruence (hc := ambient.hc) (B := B) ≤
      RingCon.ker (balancedSquareMap f g hfinite) := by
  apply RingCon.ringConGen_le.mpr
  intro a b hab
  exact htranslate hab

private def weightedTensorQuotient (hB : SmallBase B)
    (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B) :
    GammaGroundUnmeasuredCoefficientQuotient ambient.hc B ≃+*
      GammaGroundRVPositiveSemiring ambient.hc B :=
  gammaGroundUnmeasuredCoefficientQuotientEquiv ambient.G.uncountable.le ambient.G.saturated
    ambient.G.model00 hB.1 hB.2 hΓ

/-- Evaluate the absolute RV ring from balanced residue and value-group evaluations. -/
private def absoluteWeightedOfTensor (hB : SmallBase B)
    (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B) : KRVStar B →+* D :=
  liftRingHom (((gammaGroundUnmeasuredCoefficientCongruence (hc := ambient.hc) (B := B)).lift
    (balancedSquareMap f g hfinite) (weightedTensor_congruence f g hfinite htranslate)).comp
    (weightedTensorQuotient hB hΓ).symm.toRingHom)

/-- The absolute evaluation of the image of a pure tensor multiplies its two values. -/
private theorem absoluteWeightedOfTensor_tmul (hB : SmallBase B)
    (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B)
    (V : GammaGroundRESDirectSum ambient.hc B) (G : GammaGroundGammaPositiveSemiring ambient.hc B) :
    absoluteWeightedOfTensor f g hfinite htranslate hB hΓ (of (gammaGroundUnmeasuredTensorMap
      (V ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring ambient.hc B] G))) = f V * g G := by
  let a : GammaGroundUnmeasuredPositiveTensor ambient.hc B :=
    V ⊗ₜ[GammaGroundFiniteGammaPositiveSemiring ambient.hc B] G
  let c := gammaGroundUnmeasuredCoefficientCongruence (hc := ambient.hc) (B := B)
  have h : weightedTensorQuotient hB hΓ (c.mk' a) = gammaGroundUnmeasuredTensorMap a := rfl
  have he : (weightedTensorQuotient hB hΓ).symm.toRingHom
      (weightedTensorQuotient hB hΓ (c.mk' a)) = c.mk' a :=
    (weightedTensorQuotient hB hΓ).symm_apply_apply _
  rw [absoluteWeightedOfTensor, liftRingHom_apply_of, ← h, RingHom.comp_apply,
    he, RingCon.lift_mk']
  exact balancedSquareMap_tmul f g hfinite _ _

/-- The absolute evaluation of a residue object times a value-group lift multiplies their values. -/
private theorem absoluteWeightedOfTensor_product (hB : SmallBase B)
    (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B) {d n : ℕ}
    (V : GammaGroundRESObject ambient.hc B d) (G : GammaGroundGammaObject ambient.hc B n) :
    absoluteWeightedOfTensor f g hfinite htranslate hB hΓ (rvClass (V.obj.product G.rvLift)) =
      f (gammaGroundRESDirectSumClass V) * g (gammaGroundGammaSemiringClass G) := by
  have h := absoluteWeightedOfTensor_tmul f g hfinite htranslate hB hΓ
    (gammaGroundRESDirectSumClass V) (gammaGroundGammaSemiringClass G)
  rw [gammaGroundUnmeasuredTensorMap_objects] at h
  exact h

/-- The absolute evaluation on a residue object is the specified residue evaluation. -/
private theorem absoluteWeightedOfTensor_res (hB : SmallBase B)
    (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B) {d : ℕ}
    (V : GammaGroundRESObject ambient.hc B d) :
    absoluteWeightedOfTensor f g hfinite htranslate hB hΓ (rvClass V.obj) =
      f (gammaGroundRESDirectSumClass V) := by
  have h := absoluteWeightedOfTensor_tmul f g hfinite htranslate hB hΓ
    (gammaGroundRESDirectSumClass V) 1
  simpa only [rvClass, gammaGroundUnmeasuredTensorMap_tmul, map_one, mul_one,
    gammaGroundRESToRVSemiring_class] using h

/-- The absolute evaluation on a lifted value-group object is the specified value-group evaluation. -/
private theorem absoluteWeightedOfTensor_gamma (hB : SmallBase B)
    (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B) {n : ℕ}
    (G : GammaGroundGammaObject ambient.hc B n) :
    absoluteWeightedOfTensor f g hfinite htranslate hB hΓ (rvClass G.rvLift) =
      g (gammaGroundGammaSemiringClass G) := by
  have h := absoluteWeightedOfTensor_tmul f g hfinite htranslate hB hΓ
    1 (gammaGroundGammaSemiringClass G)
  simpa only [rvClass, gammaGroundUnmeasuredTensorMap_tmul, map_one, one_mul,
    gammaGroundGammaToRVSemiring_class] using h

end AbsoluteTensor

/-- Map the positive residue classes through the dimension-free residue ring. -/
private def absoluteWeightedRES {B : Base (M := 𝕌)} {D : Type*} [CommRing D]
    (hB : SmallBase B) (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B)
    (p : RESDimensionFreeReduction.Ring B →+* D) : GammaGroundRESDirectSum ambient.hc B →+* D :=
  (((p.comp (absoluteEuler B hB hΓ .bounded)).comp Algebra.GrothendieckAddGroup.ofRingHom).comp
    gammaGroundRESToRVSemiring)

/-- The residue evaluation sends each residue object to its dimension-free class. -/
private theorem absoluteWeightedRES_class {B : Base (M := 𝕌)} {D : Type*} [CommRing D]
    (hB : SmallBase B) (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B)
    (p : RESDimensionFreeReduction.Ring B →+* D) {n : ℕ} (V : GammaGroundRESObject ambient.hc B n) :
    absoluteWeightedRES hB hΓ p (gammaGroundRESDirectSumClass V) =
      p (RESDimensionFreeReduction.fromOrdinary B
        (RESOrdinaryRing.objectClass (Section3RVChartBridge.chartRES V))) := by
  change p (absoluteEuler B hB hΓ .bounded
    (Algebra.GrothendieckAddGroup.of (gammaGroundRESToRVSemiring (gammaGroundRESDirectSumClass V)))) = _
  rw [gammaGroundRESToRVSemiring_class]
  change p (absoluteEuler B hB hΓ .bounded (Section3RVClassCuts.ordinaryClass V.obj)) = _
  simp only [absoluteEuler, nativeGroundRVEvaluation_class]
  change p (nativeRVEvaluation _ _ _ _ ambient.hc B _ _ hΓ .bounded
    (RVOrdinaryRing.objectClass (Section3RVChartBridge.chartRES V).toChart)) = _
  rw [← RVOrdinaryMaps.ofRES_class B (Section3RVChartBridge.chartRES V), nativeRVEvaluation_res]

/-- The residue evaluation sends the degree-one point to one. -/
private theorem absoluteWeightedRES_point {B : Base (M := 𝕌)} {D : Type*} [CommRing D]
    (hB : SmallBase B) (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B)
    (p : RESDimensionFreeReduction.Ring B →+* D) :
    absoluteWeightedRES hB hΓ p
      (gammaGroundRESDirectSumClass (Section3RVChartBridge.nativeRES ambient.hc (RESPointTuples.res B 1))) = 1 := by
  let E := Section3RVRingEquivalences.ordinary ambient.hc B
  change p (absoluteEuler B hB hΓ .bounded (Algebra.GrothendieckAddGroup.of
    (gammaGroundRESToRVSemiring (gammaGroundRESDirectSumClass _)))) = 1
  rw [gammaGroundRESToRVSemiring_class]
  change p (absoluteEuler B hB hΓ .bounded (Section3RVClassCuts.ordinaryClass
    (Section3RVChartBridge.native ambient.hc (RESPointTuples.chart B 1)))) = 1
  rw [← Section3RVRingEquivalences.ordinary_class]
  change p (nativeRVEvaluation ambient.G.model00 GammaQE.gamma_piecewise_rational_affine
    ambient.G.uncountable.le ambient.G.saturated ambient.hc B hB.1 hB.2 hΓ .bounded
    (E.symm (E (RVOrdinaryRing.objectClass (RESPointTuples.chart B 1))))) = 1
  rw [RingEquiv.symm_apply_apply, nativeRVEvaluation_point, map_one]

/-- The absolute Euler evaluation of a lifted value-group piece is its Euler weight. -/
private theorem absoluteEuler_gammaPiece {B : Base (M := 𝕌)} (hB : SmallBase B)
    (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B) (kind : EulerKind)
    {n : ℕ} (G : GammaGroundGammaPiece ambient.hc B n) :
    absoluteEuler B hB hΓ kind (rvClass (GammaGroundGammaObject.single G).rvLift) =
      (gammaEuler hB kind G : RESDimensionFreeReduction.Ring B) * nativeTorusClass B ^ n := by
  let a := Section3GammaChartBridge.chart G
  let E := Section3RVRingEquivalences.ordinary ambient.hc B
  have he : E (GammaOrdinarySharpRingMap.sharp B (GammaOrdinaryRing.objectClass a)) =
      rvClass (GammaGroundGammaObject.single G).rvLift := by
    dsimp only [E]
    rw [GammaOrdinarySharpRingMap.sharp_class, Section3RVRingEquivalences.ordinary_class]
    exact Section3RVClassCuts.ordinary_iso (Section3GammaSharpBridge.ordinary a)
  rw [← he]
  change nativeRVEvaluation ambient.G.model00 GammaQE.gamma_piecewise_rational_affine
    ambient.G.uncountable.le ambient.G.saturated ambient.hc B hB.1 hB.2 hΓ kind
    (E.symm (E (GammaOrdinarySharpRingMap.sharp B (GammaOrdinaryRing.objectClass a)))) = _
  rw [RingEquiv.symm_apply_apply, nativeRVEvaluation_gamma]
  rfl

set_option maxHeartbeats 1000000 in
/-- Agreement with the weights of finite value-group pieces gives the balanced coefficient square. -/
private theorem absoluteWeightedRES_balance {B : Base (M := 𝕌)} {D : Type*} [CommRing D]
    (hB : SmallBase B) (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B)
    (p : RESDimensionFreeReduction.Ring B →+* D)
    (g : GammaGroundGammaPositiveSemiring ambient.hc B →+* D)
    (hf : ∀ {n : ℕ} (G : GammaGroundGammaPiece ambient.hc B n), G.carrier.Finite →
      g (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single G)) =
        p ((gammaEuler hB .bounded G : RESDimensionFreeReduction.Ring B) * nativeTorusClass B ^ n)) :
    (absoluteWeightedRES hB hΓ p).comp gammaGroundFiniteGammaToRESSemiring =
      g.comp gammaGroundFiniteGammaToGammaSemiring := by
  let a : GammaGroundGammaPositiveSemiring ambient.hc B →+* D :=
    (((p.comp (absoluteEuler B hB hΓ .bounded)).comp Algebra.GrothendieckAddGroup.ofRingHom).comp
      gammaGroundGammaToRVSemiring)
  have ha : (absoluteWeightedRES hB hΓ p).comp gammaGroundFiniteGammaToRESSemiring =
      a.comp gammaGroundFiniteGammaToGammaSemiring := by
    apply RingHom.ext
    intro x
    exact congrArg (fun y => p (absoluteEuler B hB hΓ .bounded (Algebra.GrothendieckAddGroup.of y)))
      (DFunLike.congr_fun (gammaGroundFiniteGamma_semiring_square (hc := ambient.hc)
        (ground := B)) x)
  rw [ha]
  apply PositiveGrothendieck.hom_ext (gammaGroundFiniteGammaSemiringPresentation ambient.hc B)
  rintro ⟨n, G⟩
  change a (gammaGroundFiniteGammaToGammaSemiring (gammaGroundFiniteGammaSemiringClass G)) =
    g (gammaGroundFiniteGammaToGammaSemiring (gammaGroundFiniteGammaSemiringClass G))
  let pieces (i : Fin G.obj.tags) := gammaGroundGammaSemiringClass (GammaGroundGammaObject.single (G.obj.piece i))
  rw [gammaGroundFiniteGammaToGammaSemiring_class G, gammaGroundGammaSemiringClass_tag_sum G.obj]
  change a.toAddMonoidHom (∑ i, pieces i) = g.toAddMonoidHom (∑ i, pieces i)
  rw [_root_.map_sum a.toAddMonoidHom pieces Finset.univ, _root_.map_sum g.toAddMonoidHom pieces Finset.univ]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let I := G.obj.piece i
  calc
    a (pieces i) = p (absoluteEuler B hB hΓ .bounded (rvClass (GammaGroundGammaObject.single I).rvLift)) :=
      congrArg (fun y => p (absoluteEuler B hB hΓ .bounded (Algebra.GrothendieckAddGroup.of y)))
        (gammaGroundGammaToRVSemiring_class (GammaGroundGammaObject.single I))
    _ = p ((gammaEuler hB .bounded I : RESDimensionFreeReduction.Ring B) * nativeTorusClass B ^ n) :=
      congrArg p (absoluteEuler_gammaPiece hB hΓ .bounded I)
    _ = g (pieces i) := (hf I (G.property i)).symm

/-- The Euler characteristic of a finite value-group piece is its cardinality. -/
private theorem gammaEuler_finite {B : Base (M := 𝕌)} (hB : SmallBase B)
    (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B) (kind : EulerKind)
    {n : ℕ} (I : GammaGroundGammaPiece ambient.hc B n) (hf : I.carrier.Finite) :
    gammaEuler hB kind I = I.carrier.ncard := by
  let a := Section3GammaChartBridge.chart I
  let f : GammaOrdinaryRing.Ring B →+* ℤ :=
    GammaOrdinaryEulerEvaluation.evaluation ambient.G.model00 GammaQE.gamma_piecewise_rational_affine
      ambient.G.uncountable.le ambient.G.saturated B hB.1 hB.2 hΓ 1 kind
  have he (c : GammaOrdinaryCharts.Chart B n) : f (GammaOrdinaryRing.objectClass c) =
      GammaIteratedIntegral.integrateAll ambient.G.model00 ambient.G.uncountable.le
        ambient.G.saturated B hB.1 hB.2 kind n
        (GammaIndicators.indicatorFamily B c.support c.support_definable) := by
    dsimp only [f]
    rw [GammaOrdinaryEulerEvaluation.evaluation_class, Int.cast_id, one_pow, mul_one]
  let S (x : I.carrier) : Set (Fin n → GammaU) := {x.val}
  have hS (x : I.carrier) : GammaOrderLogic.GammaDefinable B (S x) :=
    GammaTupleSingletonProfiles.singleton_definable B x.val
      (gammaGroundGamma_finite_tuple_point_definable I hf x.val x.property)
  let : Fintype I.carrier := hf.fintype
  have hpart := GammaOrdinaryFinitePartitions.class_partition (Finset.univ : Finset I.carrier) a S hS
    (fun x _ y _ hne => Set.disjoint_singleton.mpr (fun h => hne (Subtype.ext h)))
    (by
      ext y
      change y ∈ ⋃ x ∈ (Finset.univ : Finset I.carrier), S x ↔ y ∈ I.carrier
      simp only [Set.mem_iUnion, Finset.mem_univ, S, Set.mem_singleton_iff, exists_const]
      exact ⟨fun ⟨x, hx⟩ => hx.symm ▸ x.property, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩)
  have hpoint (x : I.carrier) : f (GammaOrdinaryRing.objectClass
      (GammaOrdinaryFinitePartitions.restrict a (S x) (hS x))) = 1 := by
    rw [he]
    apply GammaPointFamilies.integrateAll_singleton _ _ _ _ _ _ _ _ _ x.val 1
    intro y
    simp [GammaOrdinaryFinitePartitions.restrict, GammaOrdinaryCharts.ofSet,
      GammaIndicators.indicatorFamily, S]
  change GammaIteratedIntegral.integrateAll ambient.G.model00 ambient.G.uncountable.le
    ambient.G.saturated B hB.1 hB.2 kind n
    (GammaIndicators.indicatorFamily B a.support a.support_definable) = _
  rw [← he, hpart, map_sum]
  simp only [hpoint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Set.fintypeCard_eq_ncard]

/-- Multiply the value of a homogeneous absolute RV class by a power of the chosen factor. -/
private def rescaleAbsoluteWeighted {B : Base (M := 𝕌)} {D : Type*} [CommRing D]
    (f : KRVStar B →+* D) (u : D) : KRVStar B →+* D :=
  (Polynomial.evalRingHom u).comp
    ((Polynomial.mapRingHom (f.comp (Section3RVRingEquivalences.ordinary ambient.hc B).toRingHom)).comp
      ((RVOrdinaryGrading.coaction B).comp (Section3RVChartRingMaps.ordinary ambient.hc B)))

/-- Degree rescaling on an absolute RV object of degree `n` contributes the factor `u ^ n`. -/
private theorem rescaleAbsoluteWeighted_class {B : Base (M := 𝕌)} {D : Type*} [CommRing D]
    (f : KRVStar B →+* D) (u : D) {n : ℕ} (X : RVObjectOver B n) :
    rescaleAbsoluteWeighted f u (rvClass X) = u ^ n * f (rvClass X) := by
  change rescaleAbsoluteWeighted f u (Section3RVClassCuts.ordinaryClass X) =
    u ^ n * f (Section3RVClassCuts.ordinaryClass X)
  simp only [rescaleAbsoluteWeighted, RingHom.comp_apply,
    Section3RVChartRingMaps.ordinary_class, RVOrdinaryGrading.coaction_class,
    Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.coe_evalRingHom,
    Polynomial.eval_monomial]
  have h : (Section3RVRingEquivalences.ordinary ambient.hc B).toRingHom
      (RVOrdinaryRing.objectClass (Section3RVChartBridge.chart X)) =
      Section3RVClassCuts.ordinaryClass X := by
    rw [← Section3RVRingEquivalences.ordinary_symm_class ambient.hc B X]
    exact (Section3RVRingEquivalences.ordinary ambient.hc B).apply_symm_apply _
  rw [h, mul_comm]

-- Coefficient rings

open DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal (modifiedAffineLineClass)
open private ofAbsoluteLoc from MotivicDualitySection2.RelativeEvaluation
open private realizeLocalized_ofAbsoluteLoc_mul from MotivicDualitySection2.LabelledVolume

private def resFromVarietyLocalized : Rloc →+* RESAffineLocalization.Target S_base :=
  IsLocalization.Away.lift modifiedAffineLineClass
    (g := (algebraMap (RESDimensionFreeReduction.Ring S_base)
      (RESAffineLocalization.Target S_base)).comp resToVariety.symm.toRingHom)
    (by
      change IsUnit (algebraMap _ _ (resToVariety.symm modifiedAffineLineClass))
      rw [← resToVariety_affine, RingEquiv.symm_apply_apply]
      exact IsLocalization.Away.algebraMap_isUnit resAffine)

private theorem resFromVarietyLocalized_algebraMap (x : ModifiedRing) :
    resFromVarietyLocalized (algebraMap ModifiedRing Rloc x) =
      algebraMap _ (RESAffineLocalization.Target S_base) (resToVariety.symm x) :=
  IsLocalization.Away.lift_eq modifiedAffineLineClass _ x

private theorem resToVarietyLocalized_resFromVarietyLocalized (x : Rloc) :
    resToVarietyLocalized (resFromVarietyLocalized x) = x := by
  have h : resToVarietyLocalized.comp resFromVarietyLocalized = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers modifiedAffineLineClass)
    ext a
    simp only [RingHom.comp_apply, RingHom.id_apply, resFromVarietyLocalized_algebraMap,
      resToVarietyLocalized_algebraMap, RingEquiv.apply_symm_apply]
  exact DFunLike.congr_fun h x

variable {e : ℕ} {Λ : ResidueLabels e}

/-- The absolute coefficients act on localized relative residue classes. -/
instance weightedLocalizedAlgebra (Λ : ResidueLabels e) : Algebra Rloc (RelRES.Localized Λ) :=
  ((ofAbsoluteLoc Λ).comp resFromVarietyLocalized).toAlgebra

/-- Absolute coefficients act on localized germs by taking their germs. -/
instance weightedLocalizedGermAlgebra (r : Λ) : Algebra Rloc (RelRES.LocalizedGerm r) :=
  ((RelRES.localizedGerm r).comp (algebraMap Rloc (RelRES.Localized Λ))).toAlgebra

private def weightedLocalizedGermHom (r : Λ) :
    RelRES.Localized Λ →ₐ[Rloc] RelRES.LocalizedGerm r :=
  { RelRES.localizedGerm r with commutes' := fun _ => rfl }

open private localizedGerm_algebraMap from MotivicDualitySection2.LabelledVolume

private theorem weightedLocalized_algebraMap (a : RESDimensionFreeReduction.Ring S_base) :
    algebraMap Rloc (RelRES.Localized Λ) (algebraMap ModifiedRing Rloc (resToVariety a)) =
      algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.ofAbsolute Λ a) := by
  change ofAbsoluteLoc Λ (resFromVarietyLocalized
    (algebraMap ModifiedRing Rloc (resToVariety a))) = _
  rw [resFromVarietyLocalized_algebraMap, RingEquiv.symm_apply_apply]
  exact IsLocalization.Away.lift_eq resAffine _ a

private theorem weightedLocalizedGerm_algebraMap (r : Λ)
    (a : RESDimensionFreeReduction.Ring S_base) :
    algebraMap Rloc (RelRES.LocalizedGerm r) (algebraMap ModifiedRing Rloc (resToVariety a)) =
      algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r) (Theta r (extendRES r a)) := by
  change RelRES.localizedGerm r (algebraMap Rloc (RelRES.Localized Λ)
    (algebraMap ModifiedRing Rloc (resToVariety a))) = _
  rw [weightedLocalized_algebraMap, localizedGerm_algebraMap, Theta_ofAbsolute]

/-- Localized realization is linear over the localized absolute coefficients. -/
def RelRES.realizeLocalizedLinear (Λ : ResidueLabels e) :
    Localized Λ →ₗ[Rloc] RS (labelSpace e) where
  toFun := realizeLocalized Λ
  map_add' := (realizeLocalized Λ).map_add
  map_smul' a y := by
    change realizeLocalized Λ (ofAbsoluteLoc Λ (resFromVarietyLocalized a) * y) =
      a • realizeLocalized Λ y
    rw [realizeLocalized_ofAbsoluteLoc_mul, resToVarietyLocalized_resFromVarietyLocalized]

variable {C : Type*} [CommRing C] [Algebra Rloc C]

private def weightedResidueCoeff (Λ : ResidueLabels e) :
    RelRES Λ →+* C ⊗[Rloc] RelRES.Localized Λ :=
  Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap (RelRES Λ) (RelRES.Localized Λ))

/-- Take a localized residue germ with coefficients in the given algebra. -/
def weightedResidueGerm (r : Λ) :
    C ⊗[Rloc] RelRES.Localized Λ →ₐ[Rloc] C ⊗[Rloc] RelRES.LocalizedGerm r :=
  Algebra.TensorProduct.map (AlgHom.id Rloc C) (weightedLocalizedGermHom r)

private theorem weightedResidueGerm_detects_zero [Module.Free Rloc C]
    (x : C ⊗[Rloc] RelRES.Localized Λ)
    (hx : ∀ r : Λ, weightedResidueGerm r x = 0) : x = 0 := by
  let b := Module.Free.chooseBasis Rloc C
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  change TensorProduct.equivFinsuppOfBasisLeft b x i =
    TensorProduct.equivFinsuppOfBasisLeft b 0 i
  rw [map_zero, Finsupp.zero_apply]
  apply RelRES.localizedGerm_detects_zero
  intro r
  have h (z : C ⊗[Rloc] RelRES.Localized Λ) :
      RelRES.localizedGerm r (TensorProduct.equivFinsuppOfBasisLeft b z i) =
        TensorProduct.equivFinsuppOfBasisLeft b (weightedResidueGerm r z) i := by
    induction z using TensorProduct.inductionOn with
    | tmul c y =>
      rw [weightedResidueGerm, Algebra.TensorProduct.map_tmul]
      simp only [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, AlgHom.id_apply]
      exact (weightedLocalizedGermHom r).toLinearMap.map_smul _ _
    | add y z hy hz =>
      simp only [map_add, Finsupp.add_apply, hy, hz]
  rw [h, hx r, map_zero, Finsupp.zero_apply]

-- Gamma weights

private abbrev groundGammaClass {n : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base n) :=
  GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)

/-- A multiplicative weight on ground Gamma sets with a normalization for degree one.
The ring homomorphism encodes scissors, isomorphisms, products and the degree-zero unit. -/
structure GammaWeight (C : Type*) [CommRing C] [Algebra Rloc C] where
  weight : GammaOrdinaryRing.Ring S_base →+* C
  u : C
  translate : ∀ {n : ℕ} (a : GammaOrdinaryCharts.Chart S_base n)
    (d : Fin n → GammaU) (hd : ∀ i, GammaDefinableClosureAtBase S_base (d i)),
    weight (GammaOrdinaryRing.objectClass (GammaOrdinaryTranslations.translatedChart S_base d hd a)) =
      weight (GammaOrdinaryRing.objectClass a)
  points : ∀ {n : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base n), I.carrier.Finite →
    weight (groundGammaClass I) = (I.carrier.ncard : C) * (algebraMap Rloc C Lunit - 1) ^ n
  sigma : u - u * weight (groundGammaClass gammaGroundGammaPositiveTail) - 1 = 0

/-- The normalization `u · (1 - W((0, ∞))) = 1` makes `u` a unit. -/
theorem GammaWeight.u_unit {C : Type*} [CommRing C] [Algebra Rloc C] (W : GammaWeight C) : IsUnit W.u :=
  IsUnit.of_mul_eq_one (1 - W.weight (groundGammaClass gammaGroundGammaPositiveTail)) (by
    linear_combination W.sigma)

/-- The weight of a ground Gamma piece in its given degree. -/
def GammaWeight.w {C : Type*} [CommRing C] [Algebra Rloc C] (W : GammaWeight C)
    (n : ℕ) (I : GammaGroundGammaPiece ambient.hc S_base n) : C :=
  W.weight (groundGammaClass I)

private abbrev eulerWeightHom (kind : EulerKind) : GammaOrdinaryRing.Ring S_base →+* Rloc :=
  GammaOrdinaryEulerEvaluation.evaluation ambient.G.model00 GammaQE.gamma_piecewise_rational_affine
    ambient.G.uncountable.le ambient.G.saturated S_base small_S.1 small_S.2
    ambient.G.nontrivial_definable_gamma ((Lunit : Rloc) - 1) kind

private theorem eulerWeightHom_class (kind : EulerKind) {n : ℕ}
    (I : GammaGroundGammaPiece ambient.hc S_base n) :
    eulerWeightHom kind (groundGammaClass I) = (gammaEuler small_S kind I : Rloc) *
      ((Lunit : Rloc) - 1) ^ n :=
  GammaOrdinaryEulerEvaluation.evaluation_class _ _ _ _ _ _ _ _ _ _ _

private theorem eulerWeightHom_points (kind : EulerKind) {n : ℕ}
    (I : GammaGroundGammaPiece ambient.hc S_base n) (hf : I.carrier.Finite) :
    eulerWeightHom kind (groundGammaClass I) = (I.carrier.ncard : Rloc) *
      ((Lunit : Rloc) - 1) ^ n := by
  rw [eulerWeightHom_class, gammaEuler_finite small_S ambient.G.nontrivial_definable_gamma kind I hf,
    Int.cast_natCast]

private theorem eulerWeightHom_ray (kind : EulerKind) :
    eulerWeightHom kind (groundGammaClass gammaGroundGammaPositiveTail) =
      (kind.rayValue : Rloc) * ((Lunit : Rloc) - 1) := by
  rw [eulerWeightHom_class, pow_one]
  have he : gammaEuler small_S kind
      (gammaGroundGammaPositiveTail (hc := ambient.hc) (B := S_base)) = kind.rayValue :=
    GammaOrdinarySpecialClasses.positiveRay_integral ambient.G.model00
      GammaQE.gamma_piecewise_rational_affine ambient.G.uncountable.le ambient.G.saturated
      S_base small_S.1 small_S.2 ambient.G.nontrivial_definable_gamma kind
  rw [he]

private def eulerGammaWeight (kind : EulerKind) (v : Rlocˣ)
    (h : (v : Rloc) - (v : Rloc) * eulerWeightHom kind
      (groundGammaClass gammaGroundGammaPositiveTail) - 1 = 0) : GammaWeight Rloc where
  weight := eulerWeightHom kind
  u := v
  translate a d hd :=
    GammaOrdinaryTranslations.evaluation_translated ambient.G.model00
      GammaQE.gamma_piecewise_rational_affine ambient.G.uncountable.le ambient.G.saturated
      S_base small_S.1 small_S.2 ambient.G.nontrivial_definable_gamma _ kind d hd a
  points I hI := by simpa using eulerWeightHom_points kind I hI
  sigma := h

/-- The bounded Euler weight with degree-one value one. -/
def GammaWeight.bounded : GammaWeight Rloc := eulerGammaWeight .bounded 1 (by
  rw [eulerWeightHom_ray]
  simp [EulerKind.rayValue])

/-- The geometric Euler weight with degree-one value the inverse Lefschetz class. -/
def GammaWeight.geometric : GammaWeight Rloc := eulerGammaWeight .geometric Lunit⁻¹ (by
  rw [eulerWeightHom_ray]
  simp only [EulerKind.rayValue, Int.cast_neg, Int.cast_one, neg_one_mul]
  have h : ((Lunit⁻¹ : Rlocˣ) : Rloc) * (Lunit : Rloc) = 1 := Lunit.inv_mul
  linear_combination h)

/-- The bounded weight is the bounded Euler characteristic times the torus power. -/
theorem GammaWeight.bounded_w {n : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base n) :
    bounded.w n I = (gammaEuler small_S .bounded I : Rloc) * ((Lunit : Rloc) - 1) ^ n :=
  eulerWeightHom_class .bounded I

/-- The geometric weight is the geometric Euler characteristic times the torus power. -/
theorem GammaWeight.geometric_w {n : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base n) :
    geometric.w n I = (gammaEuler small_S .geometric I : Rloc) * ((Lunit : Rloc) - 1) ^ n :=
  eulerWeightHom_class .geometric I

-- Relative evaluation

section ForgetDegree

open DiamondIntegral.Section4.Section3RVClassCuts (ordinaryClass)

private theorem weighted_chart_bijection {B : Base (M := 𝕌)} {D : Type*} [CommRing D]
    (f : RVOrdinaryRing.Ring B →+* D)
    (hpoint : f (RVOrdinaryRing.objectClass (RESPointTuples.chart B 1)) = 1)
    {k l : ℕ} (U : RVMeasuredCharts.Chart B k) (V : RVMeasuredCharts.Chart B l)
    (F : RVUnderlyingIsomorphisms.Iso U V) :
    f (RVOrdinaryRing.objectClass U) = f (RVOrdinaryRing.objectClass V) := by
  simpa only [map_mul, map_pow, hpoint, one_pow, mul_one] using
    congrArg f (ordinary_RV_homogenization B U V F)

private theorem weighted_bijection {B : Base (M := 𝕌)} {D : Type*} [CommRing D]
    (f : KRVStar B →+* D)
    (hpoint : f ((Section3RVRingEquivalences.ordinary ambient.hc B)
      (RVOrdinaryRing.objectClass (RESPointTuples.chart B 1))) = 1)
    {k l : ℕ} (U : RVObjectOver B k) (V : RVObjectOver B l)
    (F : RVUnderlyingIsomorphisms.Iso (Section3RVChartBridge.chart U)
      (Section3RVChartBridge.chart V)) :
    f (ordinaryClass U) = f (ordinaryClass V) := by
  have hc {n : ℕ} (X : RVObjectOver B n) :
      Section3RVRingEquivalences.ordinary ambient.hc B
        (RVOrdinaryRing.objectClass (Section3RVChartBridge.chart X)) = ordinaryClass X := by
    rw [← Section3RVRingEquivalences.ordinary_symm_class, RingEquiv.apply_symm_apply]
  have h := weighted_chart_bijection
    (f.comp (Section3RVRingEquivalences.ordinary ambient.hc B).toRingHom) hpoint _ _ F
  change f (Section3RVRingEquivalences.ordinary ambient.hc B
      (RVOrdinaryRing.objectClass (Section3RVChartBridge.chart U))) =
    f (Section3RVRingEquivalences.ordinary ambient.hc B
      (RVOrdinaryRing.objectClass (Section3RVChartBridge.chart V))) at h
  simpa only [hc] using h

end ForgetDegree

section AbsoluteWeightedEvaluation

open Algebra.GrothendieckAddGroup
open DiamondIntegral.Section4.Section3RVClassCuts (ordinaryClass)

variable {B : Base (M := 𝕌)} {D : Type*} [CommRing D]

private def absoluteWeightedGamma (g : GammaOrdinaryRing.Ring B →+* D) :
    GammaGroundGammaPositiveSemiring ambient.hc B →+* D :=
  (g.comp (Section3GammaRingEquivalences.ordinary ambient.hc B).symm.toRingHom).comp ofRingHom

private theorem absoluteWeightedGamma_single (g : GammaOrdinaryRing.Ring B →+* D)
    {n : ℕ} (I : GammaGroundGammaPiece ambient.hc B n) :
    absoluteWeightedGamma g (gammaGroundGammaSemiringClass (GammaGroundGammaObject.single I)) =
      g (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) := by
  change g ((Section3GammaRingEquivalences.ordinary ambient.hc B).symm
    (Section3GammaNativeClassCuts.ordinaryClass (GammaGroundGammaObject.single I))) = _
  rw [Section3GammaRingEquivalences.ordinary_symm_class]
  change g (∑ _ : Fin 1, GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) = _
  rw [Fin.sum_univ_one]

variable (hB : SmallBase B) (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B)
variable (p : RESDimensionFreeReduction.Ring B →+* D) (g : GammaOrdinaryRing.Ring B →+* D)
variable (hfinite : ∀ {n : ℕ} (I : GammaGroundGammaPiece ambient.hc B n), I.carrier.Finite →
  g (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) =
    p ((gammaEuler hB .bounded I : RESDimensionFreeReduction.Ring B) * nativeTorusClass B ^ n))
variable (htranslate : ∀ {n : ℕ} (a : GammaOrdinaryCharts.Chart B n) (d : Fin n → GammaU)
    (hd : ∀ i, GammaDefinableClosureAtBase B (d i)),
    g (GammaOrdinaryRing.objectClass (GammaOrdinaryTranslations.translatedChart B d hd a)) =
      g (GammaOrdinaryRing.objectClass a))

include hfinite in
private theorem weightedFiniteBalance :
    (absoluteWeightedRES hB hΓ p).comp gammaGroundFiniteGammaToRESSemiring =
      (absoluteWeightedGamma g).comp gammaGroundFiniteGammaToGammaSemiring :=
  absoluteWeightedRES_balance hB hΓ p (absoluteWeightedGamma g)
    (fun I hI => (absoluteWeightedGamma_single g I).trans (hfinite I hI))

include hfinite htranslate in
private theorem weightedCoefficientPair {a b : GammaGroundUnmeasuredPositiveTensor ambient.hc B}
    (hab : gammaGroundUnmeasuredCoefficientPair a b) :
    balancedSquareMap (absoluteWeightedRES hB hΓ p) (absoluteWeightedGamma g)
      (weightedFiniteBalance hB hΓ p g hfinite) a =
    balancedSquareMap (absoluteWeightedRES hB hΓ p) (absoluteWeightedGamma g)
      (weightedFiniteBalance hB hΓ p g hfinite) b := by
  obtain ⟨r, n, i, V, I, J, d, _, hd, _, hIJ, rfl, rfl⟩ := hab
  rw [balancedSquareMap_tmul, balancedSquareMap_tmul, absoluteWeightedGamma_single,
    absoluteWeightedGamma_single]
  have h : GammaOrdinaryTranslations.translatedChart B d hd (Section3GammaChartBridge.chart I) =
      Section3GammaChartBridge.chart J := by
    have hs : GammaTranslation.translated d I.carrier = J.carrier := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hIJ x).mp hx
      · intro hy
        have he : GammaTranslation.shift d (fun j => (d j)⁻¹ * y j) = y := by
          funext j
          simp [GammaTranslation.shift]
        exact ⟨_, (hIJ _).mpr (show GammaTranslation.shift d _ ∈ J.carrier by rwa [he]), he⟩
    exact GammaOrdinaryCharts.Chart.mk.injEq .. |>.mpr hs
  rw [← h, htranslate]

private def absoluteWeightedRaw : KRVStar B →+* D :=
  absoluteWeightedOfTensor (absoluteWeightedRES hB hΓ p) (absoluteWeightedGamma g)
    (weightedFiniteBalance hB hΓ p g hfinite)
    (weightedCoefficientPair hB hΓ p g hfinite htranslate) hB hΓ

private theorem absoluteWeightedRaw_tensor {d n : ℕ}
    (V : GammaGroundRESObject ambient.hc B d) (I : GammaGroundGammaPiece ambient.hc B n) :
    absoluteWeightedRaw hB hΓ p g hfinite htranslate
      (rvClass (V.obj.product (GammaGroundGammaObject.single I).rvLift)) =
    p (RESDimensionFreeReduction.fromOrdinary B (RESOrdinaryRing.objectClass
      (Section3RVChartBridge.chartRES V))) *
      g (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) := by
  unfold absoluteWeightedRaw
  rw [absoluteWeightedOfTensor_product (htranslate :=
    weightedCoefficientPair hB hΓ p g hfinite htranslate),
    absoluteWeightedRES_class, absoluteWeightedGamma_single]

private theorem absoluteWeightedRaw_res {d : ℕ} (V : GammaGroundRESObject ambient.hc B d) :
    absoluteWeightedRaw hB hΓ p g hfinite htranslate (rvClass V.obj) =
      p (RESDimensionFreeReduction.fromOrdinary B
        (RESOrdinaryRing.objectClass (Section3RVChartBridge.chartRES V))) := by
  unfold absoluteWeightedRaw
  rw [absoluteWeightedOfTensor_res (htranslate := weightedCoefficientPair hB hΓ p g hfinite htranslate),
    absoluteWeightedRES_class]

private theorem absoluteWeightedRaw_gamma {n : ℕ} (I : GammaGroundGammaPiece ambient.hc B n) :
    absoluteWeightedRaw hB hΓ p g hfinite htranslate (rvClass (GammaGroundGammaObject.single I).rvLift) =
      g (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) := by
  unfold absoluteWeightedRaw
  rw [absoluteWeightedOfTensor_gamma (htranslate := weightedCoefficientPair hB hΓ p g hfinite htranslate),
    absoluteWeightedGamma_single]

private theorem absoluteWeightedRaw_point :
    absoluteWeightedRaw hB hΓ p g hfinite htranslate
      (Section3RVRingEquivalences.ordinary ambient.hc B
        (RVOrdinaryRing.objectClass (RESPointTuples.chart B 1))) = 1 := by
  rw [Section3RVRingEquivalences.ordinary_class]
  change absoluteWeightedRaw hB hΓ p g hfinite htranslate
    (rvClass (Section3RVChartBridge.nativeRES ambient.hc (RESPointTuples.res B 1)).obj) = _
  unfold absoluteWeightedRaw
  rw [absoluteWeightedOfTensor_res (htranslate := weightedCoefficientPair hB hΓ p g hfinite htranslate),
    absoluteWeightedRES_point]

private theorem absoluteWeightedRaw_monomial {k d n : ℕ}
    (U : RVObjectOver B k) (V : GammaGroundRESObject ambient.hc B d)
    (I : GammaGroundGammaPiece ambient.hc B n)
    (F : RVUnderlyingIsomorphisms.Iso (Section3RVChartBridge.chart U)
      (RVMeasuredProduct.product (Section3RVChartBridge.chartRES V).toChart
        (GammaOrdinaryCharts.sharpChart (Section3GammaChartBridge.chart I)))) :
    absoluteWeightedRaw hB hΓ p g hfinite htranslate (rvClass U) =
    p (RESDimensionFreeReduction.fromOrdinary B (RESOrdinaryRing.objectClass
      (Section3RVChartBridge.chartRES V))) *
      g (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) := by
  let f := (absoluteWeightedRaw hB hΓ p g hfinite htranslate).comp
    (Section3RVRingEquivalences.ordinary ambient.hc B).toRingHom
  have hp : f (RVOrdinaryRing.objectClass (RESPointTuples.chart B 1)) = 1 :=
    absoluteWeightedRaw_point hB hΓ p g hfinite htranslate
  have he := weighted_chart_bijection f hp _ _ F
  rw [RVOrdinaryRing.objectClass_product, map_mul] at he
  change _ = f (RVOrdinaryRing.objectClass (Section3RVChartBridge.chart V.obj)) * _ at he
  have hc {l : ℕ} (Z : RVObjectOver B l) :
      f (RVOrdinaryRing.objectClass (Section3RVChartBridge.chart Z)) =
        absoluteWeightedRaw hB hΓ p g hfinite htranslate (rvClass Z) := by
    unfold f
    rw [RingHom.comp_apply]
    change absoluteWeightedRaw hB hΓ p g hfinite htranslate
      (Section3RVRingEquivalences.ordinary ambient.hc B
        (RVOrdinaryRing.objectClass (Section3RVChartBridge.chart Z))) = _
    rw [← Section3RVRingEquivalences.ordinary_symm_class, RingEquiv.apply_symm_apply]
    rfl
  rw [hc, hc, absoluteWeightedRaw_res] at he
  rw [he]
  congr 1
  change absoluteWeightedRaw hB hΓ p g hfinite htranslate
    ((Section3RVRingEquivalences.ordinary ambient.hc B)
      (RVOrdinaryRing.objectClass (GammaOrdinaryCharts.sharpChart (Section3GammaChartBridge.chart I)))) = _
  rw [Section3RVRingEquivalences.ordinary_class,
    Section3RVClassCuts.ordinary_iso (Section3GammaSharpBridge.ordinary (hc := ambient.hc) _)]
  exact absoluteWeightedRaw_gamma hB hΓ p g hfinite htranslate I

end AbsoluteWeightedEvaluation

section GroundWeightedEvaluation

private theorem resAffine_eq_torus_add_one {B : Base (M := 𝕌)} :
    RESAffineLocalization.dimensionFreeAffine B = nativeTorusClass B + 1 := by
  unfold RESAffineLocalization.dimensionFreeAffine RESAffineLocalization.affineClass nativeTorusClass
  rw [map_add, RVOrdinaryDimensionFreeEvaluation.point_value_one]

private def weightedGroundCoeff : RESDimensionFreeReduction.Ring S_base →+* C :=
  (algebraMap Rloc C).comp ((algebraMap ModifiedRing Rloc).comp resToVariety.toRingHom)

private theorem weightedGroundCoeff_torus :
    weightedGroundCoeff (C := C) (nativeTorusClass S_base) = algebraMap Rloc C Lunit - 1 := by
  have h : weightedGroundCoeff (C := C) (resAffine) = algebraMap Rloc C Lunit := by
    change algebraMap Rloc C (algebraMap ModifiedRing Rloc (resToVariety resAffine)) = _
    rw [resToVariety_affine, DiamondIntegral.Section8.Hm.Lunit_val]
  change weightedGroundCoeff (RESAffineLocalization.dimensionFreeAffine S_base) = _ at h
  rw [resAffine_eq_torus_add_one, map_add, map_one] at h
  rw [← h, add_sub_cancel_right]

private theorem weightedGround_points (W : GammaWeight C)
    {n : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base n) (hI : I.carrier.Finite) :
    W.weight (groundGammaClass I) =
      weightedGroundCoeff ((gammaEuler small_S .bounded I : RESDimensionFreeReduction.Ring S_base) *
        nativeTorusClass S_base ^ n) := by
  rw [W.points I hI, map_mul, map_intCast, map_pow, weightedGroundCoeff_torus,
    gammaEuler_finite small_S ambient.G.nontrivial_definable_gamma .bounded I hI]
  simp

private def absoluteWeightedGroundRaw (W : GammaWeight C) : KRVStar S_base →+* C :=
  absoluteWeightedRaw small_S ambient.G.nontrivial_definable_gamma weightedGroundCoeff
    W.weight (weightedGround_points W) W.translate

/-- Evaluate absolute RV classes with the weight and its degree normalization. -/
def absoluteWeighted (W : GammaWeight C) : KRVStar S_base →+* C :=
  rescaleAbsoluteWeighted (absoluteWeightedGroundRaw W) W.u

/-- The absolute value of a residue factor times a Gamma piece includes the weight in total degree. -/
theorem absoluteWeighted_product (W : GammaWeight C) {d n : ℕ}
    (V : GammaGroundRESObject ambient.hc S_base d)
    (I : GammaGroundGammaPiece ambient.hc S_base n) :
    absoluteWeighted W (rvClass (V.obj.product (GammaGroundGammaObject.single I).rvLift)) =
      W.u ^ (d + n) * W.w n I *
        algebraMap Rloc C (algebraMap ModifiedRing Rloc
          (resToVariety (RESDimensionFreeReduction.fromOrdinary S_base
            (RESOrdinaryRing.objectClass (Section3RVChartBridge.chartRES V))))) := by
  rw [absoluteWeighted, rescaleAbsoluteWeighted_class, absoluteWeightedGroundRaw,
    absoluteWeightedRaw_tensor]
  let z := algebraMap Rloc C (algebraMap ModifiedRing Rloc
    (resToVariety (RESDimensionFreeReduction.fromOrdinary S_base
      (RESOrdinaryRing.objectClass (Section3RVChartBridge.chartRES V)))))
  change W.u ^ (d + n) * (z * W.w n I) = W.u ^ (d + n) * W.w n I * z
  rw [mul_comm z, mul_assoc]

/-- The normalized absolute evaluation annihilates the principal relation. -/
theorem absoluteWeighted_sigma (W : GammaWeight C) : absoluteWeighted W sigma = 0 := by
  let P := Section3RVChartBridge.nativeRES ambient.hc (RESPointTuples.res S_base 1)
  let G : GammaGroundGammaPiece ambient.hc S_base 1 := gammaGroundGammaPositiveTail
  let R := Section3RVRingEquivalences.ordinary ambient.hc S_base
  have hp : R (RVOrdinaryRing.objectClass (RESPointTuples.chart S_base 1)) = rvClass P.obj :=
    Section3RVRingEquivalences.ordinary_class ambient.hc S_base (RESPointTuples.chart S_base 1)
  have hg : R (RVOrdinaryRing.objectClass
      (RVSharpCharts.sharpChart (RVMeasuredSpecialClasses.rayChart S_base))) =
        rvClass (GammaGroundGammaObject.single G).rvLift := by
    dsimp only [R]
    rw [Section3RVRingEquivalences.ordinary_class]
    exact Section3RVClassCuts.ordinary_iso (Section3GammaSharpBridge.ordinary (Section3GammaChartBridge.chart G))
  have hprincipal : gammaGroundRVPrincipalElement ambient.hc S_base =
      rvClass P.obj - rvClass (GammaGroundGammaObject.single G).rvLift := by
    apply R.symm.injective
    rw [map_sub, ← hp, ← hg, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    change Section3RVChartRingMaps.ordinary ambient.hc S_base
      (gammaGroundRVPrincipalElement ambient.hc S_base) = _
    rw [nativePrincipal_chart_class, RVOrdinaryPNormalization.pClass,
      RVOrdinaryRing.objectClass_iso (RESPointIdentification.pointIso S_base)]
  have hpoint : absoluteWeighted W (rvClass P.obj) = W.u := by
    rw [absoluteWeighted, rescaleAbsoluteWeighted_class, pow_one, ← hp, absoluteWeightedGroundRaw,
      absoluteWeightedRaw_point, mul_one]
  have hgamma : absoluteWeighted W (rvClass (GammaGroundGammaObject.single G).rvLift) =
      W.u * W.w 1 G := by
    rw [absoluteWeighted, rescaleAbsoluteWeighted_class, absoluteWeightedGroundRaw,
      absoluteWeightedRaw_gamma, pow_one]
    rfl
  rw [sigma, hprincipal, map_sub, map_sub, hpoint, hgamma, map_one]
  exact W.sigma

end GroundWeightedEvaluation

section WeightedRow

open DiamondIntegral.Section4.Section3RVClassCuts (ordinaryClass)

private theorem weightedNontrivialRow (r : Λ) : DiamondIntegral.Section2.NontrivialDefinableGamma (Br r.val) :=
  ambient.G.nontrivial_definable_gamma.mono Set.subset_union_left (Set.Subset.refl _)

private def weightedRowCoeff (r : Λ) :
    RESDimensionFreeReduction.Ring (Br r.val) →+* C ⊗[Rloc] RelRES.LocalizedGerm r :=
  Algebra.TensorProduct.includeRight.toRingHom.comp
    ((algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r)).comp (Theta r))

private theorem weightedRowCoeff_torus (r : Λ) :
    weightedRowCoeff (C := C) r (nativeTorusClass (Br r.val)) =
      Algebra.TensorProduct.includeLeft (R := Rloc) (S := Rloc) (B := RelRES.LocalizedGerm r)
        ((algebraMap Rloc C) Lunit - 1) := by
  have h : weightedRowCoeff (C := C) r (RESAffineLocalization.dimensionFreeAffine (Br r.val)) =
      Algebra.TensorProduct.includeLeft (R := Rloc) (S := Rloc) (B := RelRES.LocalizedGerm r)
        (algebraMap Rloc C Lunit) := by
    change Algebra.TensorProduct.includeRight (R := Rloc) (A := C)
      (algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r)
        (Theta r (RESAffineLocalization.dimensionFreeAffine (Br r.val)))) = _
    rw [← extendRES_affine r, ← weightedLocalizedGerm_algebraMap r, resToVariety_affine,
      ← DiamondIntegral.Section8.Hm.Lunit_val, AlgHom.commutes, AlgHom.commutes]
  rw [resAffine_eq_torus_add_one, map_add, map_one] at h
  rw [map_sub, map_one, ← h, add_sub_cancel_right]

variable (W : GammaWeight C) (r : Λ)
variable (g : GammaOrdinaryRing.Ring (Br r.val) →+* C)
variable (hg : ∀ {n : ℕ} (I : GammaGroundGammaPiece ambient.hc (Br r.val) n),
  g (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) = W.w n (descendGammaPiece r I))

private def weightedRowGamma : GammaOrdinaryRing.Ring (Br r.val) →+* C ⊗[Rloc] RelRES.LocalizedGerm r :=
  (Algebra.TensorProduct.includeLeft (R := Rloc) (S := Rloc)
    (B := RelRES.LocalizedGerm r)).toRingHom.comp g

include hg in
private theorem weightedRow_points {n : ℕ} (I : GammaGroundGammaPiece ambient.hc (Br r.val) n)
    (hI : I.carrier.Finite) :
    weightedRowGamma r g (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) =
      weightedRowCoeff r ((gammaEuler (small_Br r.val) .bounded I :
        RESDimensionFreeReduction.Ring (Br r.val)) * nativeTorusClass (Br r.val) ^ n) := by
  rw [weightedRowGamma, RingHom.comp_apply, hg, GammaWeight.w, W.points (descendGammaPiece r I) hI]
  simp only [map_mul, map_pow, map_natCast, weightedRowCoeff_torus r,
    gammaEuler_finite (small_Br r.val) (weightedNontrivialRow r) .bounded I hI, Int.cast_natCast]
  rfl

include hg in
private theorem weightedRow_translate {n : ℕ} (a : GammaOrdinaryCharts.Chart (Br r.val) n)
    (d : Fin n → GammaU) (hd : ∀ i, GammaDefinableClosureAtBase (Br r.val) (d i)) :
    weightedRowGamma r g (GammaOrdinaryRing.objectClass
      (GammaOrdinaryTranslations.translatedChart (Br r.val) d hd a)) =
      weightedRowGamma r g (GammaOrdinaryRing.objectClass a) := by
  let I := Section3GammaCodeBridge.native ambient.hc a.support a.support_definable
  let b := GammaOrdinaryTranslations.translatedChart (Br r.val) d hd a
  let J := Section3GammaCodeBridge.native ambient.hc b.support b.support_definable
  have hI : Section3GammaChartBridge.chart I = a := rfl
  have hJ : Section3GammaChartBridge.chart J = b := rfl
  change Algebra.TensorProduct.includeLeft (R := Rloc) (S := Rloc) (B := RelRES.LocalizedGerm r)
      (g (GammaOrdinaryRing.objectClass b)) =
    Algebra.TensorProduct.includeLeft (S := Rloc) (g (GammaOrdinaryRing.objectClass a))
  rw [← hJ, ← hI, hg J, hg I]
  have hd' := fun i => gammaDefinableClosureAtLabel r (d i) (hd i)
  have h : Section3GammaChartBridge.chart (descendGammaPiece r J) =
      GammaOrdinaryTranslations.translatedChart S_base d hd'
        (Section3GammaChartBridge.chart (descendGammaPiece r I)) := rfl
  simp only [GammaWeight.w, groundGammaClass, h, W.translate]

private def weightedRowEval : KRVStar (Br r.val) →+* C ⊗[Rloc] RelRES.LocalizedGerm r :=
  absoluteWeightedRaw (small_Br r.val) (weightedNontrivialRow r) (weightedRowCoeff r)
    (weightedRowGamma r g) (weightedRow_points W r g hg) (weightedRow_translate W r g hg)

private theorem weightedRowEval_product {k d n : ℕ} (U : RVObjectOver (Br r.val) k)
    (V : GammaGroundRESObject ambient.hc (Br r.val) d)
    (I : GammaGroundGammaPiece ambient.hc (Br r.val) n)
    (F : RVUnderlyingIsomorphisms.Iso (Section3RVChartBridge.chart U)
      (RVMeasuredProduct.product (Section3RVChartBridge.chartRES V).toChart
        (GammaOrdinaryCharts.sharpChart (Section3GammaChartBridge.chart I)))) :
    weightedRowEval W r g hg (ordinaryClass U) =
      W.w n (descendGammaPiece r I) ⊗ₜ[Rloc]
        (algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r)
          (Theta r (RESDimensionFreeReduction.fromOrdinary (Br r.val)
            (RESOrdinaryRing.objectClass (Section3RVChartBridge.chartRES V))))) := by
  change weightedRowEval W r g hg (rvClass U) = _
  rw [weightedRowEval, absoluteWeightedRaw_monomial _ _ _ _ (weightedRow_points W r g hg)
    (weightedRow_translate W r g hg) U V I F]
  simp only [weightedRowGamma, RingHom.comp_apply, hg]
  change ((1 : C) ⊗ₜ[Rloc] _) * (W.w n (descendGammaPiece r I) ⊗ₜ[Rloc] 1) = _
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, RingHom.comp_apply]

end WeightedRow

section WeightedRowExtension

open DiamondIntegral.Section4.Section3RVClassCuts (ordinaryClass ordinary_iso)
open private definableOverBr extendRES_chart from MotivicDualitySection2.RESSpreading

private theorem weightedOrdinaryRetraction_ext {B : Base (M := 𝕌)} {D : Type*} [CommRing D]
    (p : ApprovedT001Presentation.Ordinary B) (f g : RVOrdinaryRing.Ring B →+* D)
    (hres : ∀ x, f (RVOrdinaryMaps.ofRES B x) = g (RVOrdinaryMaps.ofRES B x))
    (hgamma : ∀ n (a : GammaOrdinaryCharts.Chart B n),
      f (GammaOrdinarySharpRingMap.sharp B (GammaOrdinaryRing.objectClass a)) =
        g (GammaOrdinarySharpRingMap.sharp B (GammaOrdinaryRing.objectClass a))) : f = g := by
  have he : f.comp (GammaOrdinarySharpRingMap.sharp B) = g.comp (GammaOrdinarySharpRingMap.sharp B) :=
    GammaOrdinaryRing.hom_ext B _ _ hgamma
  apply RingHom.ext
  intro x
  obtain ⟨t, rfl⟩ := p.surjective x
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [RVOrdinaryBalancedTensor.comparison_tmul, map_mul, map_mul, hres]
    exact congrArg (fun z => g (RVOrdinaryMaps.ofRES B x) * z) (DFunLike.congr_fun he y)
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

private theorem absoluteWeightedRaw_chartRES {B : Base (M := 𝕌)} {D : Type*} [CommRing D]
    (hB : SmallBase B) (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B)
    (p : RESDimensionFreeReduction.Ring B →+* D) (g : GammaOrdinaryRing.Ring B →+* D)
    (hf : ∀ {n : ℕ} (I : GammaGroundGammaPiece ambient.hc B n), I.carrier.Finite →
      g (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) =
        p ((gammaEuler hB .bounded I : RESDimensionFreeReduction.Ring B) * nativeTorusClass B ^ n))
    (ht : ∀ {n : ℕ} (a : GammaOrdinaryCharts.Chart B n) (d : Fin n → GammaU)
      (hd : ∀ i, GammaDefinableClosureAtBase B (d i)),
      g (GammaOrdinaryRing.objectClass (GammaOrdinaryTranslations.translatedChart B d hd a)) =
        g (GammaOrdinaryRing.objectClass a))
    {n : ℕ} (a : RVMeasuredCharts.RESChart B n) :
    absoluteWeightedRaw hB hΓ p g hf ht
      (Section3RVRingEquivalences.ordinary ambient.hc B (RVOrdinaryRing.objectClass a.toChart)) =
        p (RESDimensionFreeReduction.fromOrdinary B (RESOrdinaryRing.objectClass a)) := by
  rw [Section3RVRingEquivalences.ordinary_class]
  let V := Section3RVChartBridge.nativeRES ambient.hc a
  change absoluteWeightedRaw hB hΓ p g hf ht (rvClass V.obj) = _
  rw [absoluteWeightedRaw_res hB hΓ p g hf ht V]
  exact congrArg (fun x => p (RESDimensionFreeReduction.fromOrdinary B x))
    (RESOrdinaryRing.objectClass_iso (Section3RVRoundtripBridge.chart_native (hc := ambient.hc) a.toChart))

private theorem absoluteWeightedRaw_chartGamma {B : Base (M := 𝕌)} {D : Type*} [CommRing D]
    (hB : SmallBase B) (hΓ : DiamondIntegral.Section2.NontrivialDefinableGamma B)
    (p : RESDimensionFreeReduction.Ring B →+* D) (g : GammaOrdinaryRing.Ring B →+* D)
    (hf : ∀ {n : ℕ} (I : GammaGroundGammaPiece ambient.hc B n), I.carrier.Finite →
      g (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) =
        p ((gammaEuler hB .bounded I : RESDimensionFreeReduction.Ring B) * nativeTorusClass B ^ n))
    (ht : ∀ {n : ℕ} (a : GammaOrdinaryCharts.Chart B n) (d : Fin n → GammaU)
      (hd : ∀ i, GammaDefinableClosureAtBase B (d i)),
      g (GammaOrdinaryRing.objectClass (GammaOrdinaryTranslations.translatedChart B d hd a)) =
        g (GammaOrdinaryRing.objectClass a))
    {n : ℕ} (a : GammaOrdinaryCharts.Chart B n) :
    absoluteWeightedRaw hB hΓ p g hf ht (Section3RVRingEquivalences.ordinary ambient.hc B
      (GammaOrdinarySharpRingMap.sharp B (GammaOrdinaryRing.objectClass a))) =
        g (GammaOrdinaryRing.objectClass a) := by
  rw [GammaOrdinarySharpRingMap.sharp_class, Section3RVRingEquivalences.ordinary_class,
    ordinary_iso (Section3GammaSharpBridge.ordinary (hc := ambient.hc) a)]
  let I := Section3GammaCodeBridge.native ambient.hc a.support a.support_definable
  exact absoluteWeightedRaw_gamma hB hΓ p g hf ht I

private theorem weightedRowCoeff_extend (r : Λ) (x : RESDimensionFreeReduction.Ring S_base) :
    weightedRowCoeff (C := C) r (extendRES r x) =
      Algebra.TensorProduct.includeLeft (R := Rloc) (S := Rloc) (A := C) (B := RelRES.LocalizedGerm r)
        (weightedGroundCoeff x) := by
  let y := algebraMap ModifiedRing Rloc (resToVariety x)
  change Algebra.TensorProduct.includeRight (R := Rloc) (A := C) (B := RelRES.LocalizedGerm r)
    (algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r) (Theta r (extendRES r x))) =
      Algebra.TensorProduct.includeLeft (R := Rloc) (S := Rloc) (A := C) (B := RelRES.LocalizedGerm r)
        (algebraMap Rloc C y)
  rw [← weightedLocalizedGerm_algebraMap r x, AlgHom.commutes, AlgHom.commutes]

private theorem weightedRowEval_extend (W : GammaWeight C) (r : Λ)
    (g : GammaOrdinaryRing.Ring (Br r.val) →+* C)
    (hg : ∀ {n : ℕ} (I : GammaGroundGammaPiece ambient.hc (Br r.val) n),
      g (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) = W.w n (descendGammaPiece r I))
    {n : ℕ} (V : RVObjectOver S_base n) :
    weightedRowEval W r g hg (ordinaryClass (extendRV r V)) =
      absoluteWeightedGroundRaw W (rvClass V) ⊗ₜ[Rloc] 1 := by
  let H {m : ℕ} := @definableOverBr _ Λ r m
  let R := Section3RVRingEquivalences.ordinary ambient.hc (Br r.val)
  let S := Section3RVRingEquivalences.ordinary ambient.hc S_base
  let inc : C →+* C ⊗[Rloc] RelRES.LocalizedGerm r :=
    (Algebra.TensorProduct.includeLeft (R := Rloc) (S := Rloc) (A := C) (B := RelRES.LocalizedGerm r)).toRingHom
  let f := (weightedRowEval W r g hg).comp (R.toRingHom.comp (rvGroundTransferOrdinary H))
  let a := inc.comp ((absoluteWeightedGroundRaw W).comp S.toRingHom)
  have hh : f = a := by
    apply weightedOrdinaryRetraction_ext (Section3T001Integration.ordinary (hc := ambient.hc)
      ambient.G.uncountable.le ambient.G.saturated ambient.G.model00 small_S.1 small_S.2
      ambient.G.nontrivial_definable_gamma) f a
    · suffices hh : f.comp (RVOrdinaryMaps.ofRES S_base) = a.comp (RVOrdinaryMaps.ofRES S_base) by
        intro x
        exact DFunLike.congr_fun hh x
      apply RESOrdinaryRing.hom_ext S_base
      intro m b
      change weightedRowEval W r g hg (R (rvGroundTransferOrdinary H
        (RVOrdinaryMaps.ofRES S_base (RESOrdinaryRing.objectClass b)))) =
        inc (absoluteWeightedGroundRaw W (S (RVOrdinaryMaps.ofRES S_base (RESOrdinaryRing.objectClass b))))
      rw [rvGroundTransferOrdinary_res, resGroundTransferOrdinary_class,
        RVOrdinaryMaps.ofRES_class, RVOrdinaryMaps.ofRES_class, weightedRowEval, absoluteWeightedGroundRaw,
        absoluteWeightedRaw_chartRES (small_Br r.val) (weightedNontrivialRow r) (weightedRowCoeff r)
          (weightedRowGamma r g) (weightedRow_points W r g hg) (weightedRow_translate W r g hg),
        absoluteWeightedRaw_chartRES small_S ambient.G.nontrivial_definable_gamma weightedGroundCoeff
          W.weight (weightedGround_points W) W.translate]
      change weightedRowCoeff r (RESDimensionFreeReduction.fromOrdinary (Br r.val)
        (RESOrdinaryRing.objectClass (resGroundTransferObject (definableOverBr r) b))) = _
      rw [← extendRES_chart r b]
      exact weightedRowCoeff_extend r _
    · intro m b
      change weightedRowEval W r g hg (R (rvGroundTransferOrdinary H
        (GammaOrdinarySharpRingMap.sharp S_base (GammaOrdinaryRing.objectClass b)))) =
        inc (absoluteWeightedGroundRaw W (S (GammaOrdinarySharpRingMap.sharp S_base (GammaOrdinaryRing.objectClass b))))
      rw [rvGroundTransferOrdinary_sharp_chart, weightedRowEval, absoluteWeightedGroundRaw,
        absoluteWeightedRaw_chartGamma (small_Br r.val) (weightedNontrivialRow r) (weightedRowCoeff r)
          (weightedRowGamma r g) (weightedRow_points W r g hg) (weightedRow_translate W r g hg),
        absoluteWeightedRaw_chartGamma small_S ambient.G.nontrivial_definable_gamma weightedGroundCoeff
          W.weight (weightedGround_points W) W.translate]
      let I := Section3GammaCodeBridge.native ambient.hc (gammaGroundTransferChart H b).support
        (gammaGroundTransferChart H b).support_definable
      change inc (g (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I))) = _
      rw [hg I]
      rfl
  have h := DFunLike.congr_fun hh (RVOrdinaryRing.objectClass (Section3RVChartBridge.chart V))
  change weightedRowEval W r g hg (R (rvGroundTransferOrdinary H
    (RVOrdinaryRing.objectClass (Section3RVChartBridge.chart V)))) =
    absoluteWeightedGroundRaw W (S (RVOrdinaryRing.objectClass (Section3RVChartBridge.chart V))) ⊗ₜ[Rloc] 1 at h
  rw [rvGroundTransferOrdinary_nativeChart H V,
    ← Section3RVRingEquivalences.ordinary_symm_class ambient.hc (Br r.val),
    ← Section3RVRingEquivalences.ordinary_symm_class ambient.hc S_base,
    RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at h
  rw [ordinary_iso (GammaGroundBijection.ofCarrierEq
    (hc := ambient.hc) rfl) (U := sortedTransferRVObject H V) (V := extendRV r V)] at h
  exact h

end WeightedRowExtension

section RelativeWeightedEvaluation

open DiamondIntegral.Section4.Section3RVClassCuts (ordinaryClass)
open private liftEvaluation augmentScaleIso evaluation_smul descendEvaluation
  from MotivicDualitySection2.LabelledVolume
open private kLabelledRV_lift_class from MotivicDualitySection2.LabelledRV
open private row_class_scale from MotivicDualitySection2.RelativeEvaluation

private def weightedSpreadCoeff (r : Λ) :
    RelRES.Germ r →+* C ⊗[Rloc] RelRES.LocalizedGerm r :=
  Algebra.TensorProduct.includeRight.toRingHom.comp
    (algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r))

private theorem weightedResidueGerm_coeff (r : Λ) :
    (weightedResidueGerm (C := C) r).toRingHom.comp (weightedResidueCoeff Λ) =
      (weightedSpreadCoeff r).comp (RelRES.germ r) := by
  ext x
  change weightedResidueGerm (C := C) r
    ((1 : C) ⊗ₜ[Rloc] algebraMap (RelRES Λ) (RelRES.Localized Λ) x) =
      (1 : C) ⊗ₜ[Rloc] algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r) (RelRES.germ r x)
  rw [weightedResidueGerm, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  rw [show weightedLocalizedGermHom r _ = RelRES.localizedGerm r _ from rfl,
    localizedGerm_algebraMap]

private abbrev WeightedRowProduct (W : GammaWeight C)
    (rowEval : ∀ r : Λ, KRVStar (Br r.val) →+* C ⊗[Rloc] RelRES.LocalizedGerm r) : Prop :=
  ∀ (r : Λ) {k d n : ℕ} (U : RVObjectOver (Br r.val) k)
    (V : GammaGroundRESObject ambient.hc (Br r.val) d)
    (I : GammaGroundGammaPiece ambient.hc (Br r.val) n),
    RVUnderlyingIsomorphisms.Iso (Section3RVChartBridge.chart U)
      (RVMeasuredProduct.product (Section3RVChartBridge.chartRES V).toChart
        (GammaOrdinaryCharts.sharpChart (Section3GammaChartBridge.chart I))) →
    rowEval r (ordinaryClass U) =
      W.w n (descendGammaPiece r I) ⊗ₜ[Rloc]
        (algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r)
          (Theta r (RESDimensionFreeReduction.fromOrdinary (Br r.val)
            (RESOrdinaryRing.objectClass (Section3RVChartBridge.chartRES V)))))

variable [Module.Free Rloc C]
variable (W : GammaWeight C)
variable (rowEval : ∀ r : Λ, KRVStar (Br r.val) →+* C ⊗[Rloc] RelRES.LocalizedGerm r)
variable (row_product : WeightedRowProduct W rowEval)

private def weightedEvaluationData :
    WeightedEvaluationData Λ (C ⊗[Rloc] RelRES.Localized Λ)
      (fun r => C ⊗[Rloc] RelRES.LocalizedGerm r) :=
  WeightedEvaluationData.ofAbsolute (weightedResidueCoeff Λ)
    (fun n I => W.w n I ⊗ₜ[Rloc] 1) (fun r => (weightedResidueGerm r).toRingHom)
    weightedResidueGerm_detects_zero weightedSpreadCoeff weightedResidueGerm_coeff
    (fun r n I => W.w n (descendGammaPiece r I) ⊗ₜ[Rloc] 1)
    (by
      intro r n I
      change weightedResidueGerm r (W.w n I ⊗ₜ[Rloc] (1 : RelRES.Localized Λ)) = _
      have hI : descendGammaPiece r (I.monoReal Set.subset_union_left) = I := by
        cases I
        rfl
      rw [hI, weightedResidueGerm, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one])
    (fun r => (rowEval r).toAddMonoidHom)
    (by
      intro r k d n U V I F
      change rowEval r (ordinaryClass U) =
        (W.w n (descendGammaPiece r I) ⊗ₜ[Rloc] (1 : RelRES.LocalizedGerm r)) * (1 ⊗ₜ[Rloc] _)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      exact row_product r U V I F)

private def evalWeightedFinite {k : ℕ} (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (hX : IsTotallyFinite X) : C ⊗[Rloc] RelRES.Localized Λ :=
  ((W.u ^ k) ⊗ₜ[Rloc] (1 : RelRES.Localized Λ)) *
    (weightedEvaluationData W rowEval row_product).eval X hX

private theorem evalWeightedFinite_eq {k : ℕ} {X : LabelledRVObject Λ.toGammaGroundDefSet k}
    (hX : IsTotallyFinite X) (D : RelativeDecomposition X) :
    evalWeightedFinite W rowEval row_product X hX = ∑ i : Fin D.size,
      (W.u ^ k * W.w _ (D.pieces i).gamma) ⊗ₜ[Rloc]
        algebraMap (RelRES Λ) (RelRES.Localized Λ)
          (RelRES.classOf (D.pieces i).residueFamily) := by
  rw [evalWeightedFinite, WeightedEvaluationData.eval_eq _ hX D]
  simp only [weightedSum, weightedEvaluationData, WeightedEvaluationData.ofAbsolute, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (_ ⊗ₜ[Rloc] _) * ((_ ⊗ₜ[Rloc] _) * (1 ⊗ₜ[Rloc] _)) = _
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem evalWeightedFinite_map
    {C' : Type*} [CommRing C'] [Algebra Rloc C'] [Module.Free Rloc C']
    (φ : C →ₐ[Rloc] C') (W' : GammaWeight C')
    (rowEval' : ∀ r : Λ, KRVStar (Br r.val) →+* C' ⊗[Rloc] RelRES.LocalizedGerm r)
    (row_product' : WeightedRowProduct W' rowEval')
    (hw : ∀ n I, W'.w n I = φ (W.w n I)) (hu : W'.u = φ W.u)
    {k : ℕ} (X : LabelledRVObject Λ.toGammaGroundDefSet k) (hX : IsTotallyFinite X) :
    evalWeightedFinite W' rowEval' row_product' X hX =
      Algebra.TensorProduct.map φ (AlgHom.id Rloc (RelRES.Localized Λ))
        (evalWeightedFinite W rowEval row_product X hX) := by
  let D := Classical.choice (exists_relativeDecomposition Λ X hX)
  rw [evalWeightedFinite_eq _ _ _ hX D, evalWeightedFinite_eq _ _ _ hX D, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hw, hu, map_mul, map_pow]

private theorem germ_evalWeightedFinite {k : ℕ} {X : LabelledRVObject Λ.toGammaGroundDefSet k}
    (hX : IsTotallyFinite X) (r : Λ) :
    weightedResidueGerm r (evalWeightedFinite W rowEval row_product X hX) =
      ((W.u ^ k) ⊗ₜ[Rloc] (1 : RelRES.LocalizedGerm r)) * rowEval r (ordinaryClass (row r X)) := by
  rw [evalWeightedFinite, map_mul]
  have h := (weightedEvaluationData W rowEval row_product).germ_eval hX r
  change weightedResidueGerm r ((weightedEvaluationData W rowEval row_product).eval X hX) = _ at h
  rw [h, weightedResidueGerm, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  rfl

private theorem evalWeightedFinite_iso {k : ℕ} {X Y : LabelledRVObject Λ.toGammaGroundDefSet k}
    (hX : IsTotallyFinite X) (hY : IsTotallyFinite Y) (F : LabelledRVIso X Y) :
    evalWeightedFinite W rowEval row_product X hX = evalWeightedFinite W rowEval row_product Y hY := by
  rw [evalWeightedFinite, evalWeightedFinite, (weightedEvaluationData W rowEval row_product).eval_iso hX hY F]

private theorem evalWeightedFinite_empty {k : ℕ} {X : LabelledRVObject Λ.toGammaGroundDefSet k}
    (hX : IsTotallyFinite X) (h : X.domain.carrier = ∅) :
    evalWeightedFinite W rowEval row_product X hX = 0 := by
  rw [evalWeightedFinite, (weightedEvaluationData W rowEval row_product).eval_empty hX h, mul_zero]

private theorem evalWeightedFinite_scissor {k : ℕ} {X : LabelledRVObject Λ.toGammaGroundDefSet k}
    (hX : IsTotallyFinite X) (D : Labels X.arity) (hD : D.carrier ⊆ X.domain.carrier) :
    evalWeightedFinite W rowEval row_product X hX =
      evalWeightedFinite W rowEval row_product (X.restrict D hD) (hX.restrict D hD) +
      evalWeightedFinite W rowEval row_product (X.restrict (X.domain.sdiff D) (fun _ h => h.1))
        (hX.restrict (X.domain.sdiff D) (fun _ h => h.1)) := by
  simp only [evalWeightedFinite]
  rw [(weightedEvaluationData W rowEval row_product).eval_scissor hX D hD, mul_add]

private def weightedInverseDegree : C ⊗[Rloc] RelRES.Localized Λ :=
  ((↑(W.u_unit.unit⁻¹) : C) ^ e) ⊗ₜ[Rloc] 1

private def evalWeightedAugmented :
    KLabelledRV Λ.toGammaGroundDefSet →+ C ⊗[Rloc] RelRES.Localized Λ :=
  (AddMonoidHom.mulLeft (weightedInverseDegree (Λ := Λ) W)).comp
    (liftEvaluation Λ
      (fun X => evalWeightedFinite W rowEval row_product (augment X) (augment_isTotallyFinite X))
      (fun F => evalWeightedFinite_iso W rowEval row_product _ _ ⟨F.bij, F.map_label⟩)
      (evalWeightedFinite_empty W rowEval row_product _ rfl)
      (fun X D hD => evalWeightedFinite_scissor W rowEval row_product (augment_isTotallyFinite X) D hD))

private theorem evalWeightedAugmented_class {k : ℕ} (X : LabelledRVObject Λ.toGammaGroundDefSet k) :
    evalWeightedAugmented W rowEval row_product (labelledClass₀ X) =
      weightedInverseDegree W *
        evalWeightedFinite W rowEval row_product (augment X) (augment_isTotallyFinite X) :=
  congrArg (fun z => weightedInverseDegree W * z) (kLabelledRV_lift_class _ X)

private theorem weighted_eq_of_germs {x y : C ⊗[Rloc] RelRES.Localized Λ}
    (h : ∀ r : Λ, weightedResidueGerm r x = weightedResidueGerm r y) : x = y := by
  apply sub_eq_zero.mp
  apply weightedResidueGerm_detects_zero
  intro r
  rw [map_sub, h, sub_self]

private theorem evalWeightedFinite_augment
    (hpoint : ∀ r : Λ, rowEval r (Section3RVRingEquivalences.ordinary ambient.hc (Br r.val)
      (RVOrdinaryRing.objectClass (RESPointTuples.chart (Br r.val) 1))) = 1)
    {k : ℕ} (X : LabelledRVObject Λ.toGammaGroundDefSet k) (hX : IsTotallyFinite X) :
    weightedInverseDegree W *
        evalWeightedFinite W rowEval row_product (augment X) (augment_isTotallyFinite X) =
      evalWeightedFinite W rowEval row_product X hX := by
  apply weighted_eq_of_germs
  intro r
  rw [map_mul, germ_evalWeightedFinite, germ_evalWeightedFinite]
  have h := weighted_bijection (rowEval r) (hpoint r) _ _
    (nativeRVObjectUnderlyingIso (GammaGroundBijection.ofCarrierEq rfl :
      GammaGroundBijection (row r (augment X)).domain (row r X).domain))
  rw [h, ← mul_assoc]
  congr 1
  unfold weightedInverseDegree
  rw [weightedResidueGerm, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, pow_add]
  congr 1
  have hu : (↑(W.u_unit.unit⁻¹) : C) * W.u = 1 := W.u_unit.unit.inv_mul
  rw [mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

section Quotient

variable (a : KRVStar S_base →+* C)
variable (hscale : ∀ (r : Λ) {l : ℕ} (V : RVObjectOver S_base l),
    ((W.u ^ l) ⊗ₜ[Rloc] (1 : RelRES.LocalizedGerm r)) *
        rowEval r (ordinaryClass (extendRV r V)) =
      a (rvClass V) ⊗ₜ[Rloc] (1 : RelRES.LocalizedGerm r))

private def weightedAbsoluteCoeff : KRVStar S_base →+* C ⊗[Rloc] RelRES.Localized Λ :=
  Algebra.TensorProduct.includeLeftRingHom.comp a

include hscale in
private theorem evalWeightedFinite_scale {k l : ℕ} (V : RVObjectOver S_base l)
    {X : LabelledRVObject Λ.toGammaGroundDefSet k} (hX : IsTotallyFinite X) :
    evalWeightedFinite W rowEval row_product (X.scale V) (hX.scale V) =
      weightedAbsoluteCoeff a (rvClass V) * evalWeightedFinite W rowEval row_product X hX := by
  apply weighted_eq_of_germs
  intro r
  rw [map_mul, germ_evalWeightedFinite, germ_evalWeightedFinite, row_class_scale, map_mul]
  have hs :
      weightedResidueGerm (C := C) r (weightedAbsoluteCoeff a (rvClass V)) =
        a (rvClass V) ⊗ₜ[Rloc] (1 : RelRES.LocalizedGerm r) := by
    change weightedResidueGerm r
      (a (rvClass V) ⊗ₜ[Rloc] (1 : RelRES.Localized Λ)) = _
    rw [weightedResidueGerm, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  rw [hs, ← hscale r V]
  have hp :
      (W.u ^ (l + k)) ⊗ₜ[Rloc] (1 : RelRES.LocalizedGerm r) =
        ((W.u ^ l) ⊗ₜ[Rloc] (1 : RelRES.LocalizedGerm r)) *
          ((W.u ^ k) ⊗ₜ[Rloc] (1 : RelRES.LocalizedGerm r)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_add]
  rw [hp]
  ac_rfl

private theorem evalWeightedFinite_iso_of_eq {k m : ℕ}
    {X : LabelledRVObject Λ.toGammaGroundDefSet k}
    {Y : LabelledRVObject Λ.toGammaGroundDefSet m} (h : k = m)
    (F : LabelledRVIso X Y) (hX : IsTotallyFinite X) (hY : IsTotallyFinite Y) :
    evalWeightedFinite W rowEval row_product X hX = evalWeightedFinite W rowEval row_product Y hY := by
  subst m
  exact evalWeightedFinite_iso W rowEval row_product hX hY F

include hscale in
private theorem evalWeightedAugmented_scale {l k : ℕ} (V : RVObjectOver S_base l)
    (X : LabelledRVObject Λ.toGammaGroundDefSet k) :
    evalWeightedAugmented W rowEval row_product (labelledClass₀ (X.scale V)) =
      weightedAbsoluteCoeff a (rvClass V) *
        evalWeightedAugmented W rowEval row_product (labelledClass₀ X) := by
  rw [evalWeightedAugmented_class, evalWeightedAugmented_class,
    evalWeightedFinite_iso_of_eq W rowEval row_product (Nat.add_assoc l k e)
      (augmentScaleIso V X) _ ((augment_isTotallyFinite X).scale V),
    evalWeightedFinite_scale W rowEval row_product a hscale V (augment_isTotallyFinite X)]
  ac_rfl

variable (hsigma : a sigma = 0)

private def evalWeightedMod :
    KLabelledRVModP Λ.toGammaGroundDefSet →+ C ⊗[Rloc] RelRES.Localized Λ :=
  descendEvaluation (evalWeightedAugmented W rowEval row_product) (weightedAbsoluteCoeff a)
    (evaluation_smul _ _ fun _ _ => evalWeightedAugmented_scale W rowEval row_product a hscale)
    (by rw [weightedAbsoluteCoeff, RingHom.comp_apply, hsigma, map_zero])

private theorem evalWeightedMod_labelledClass {k : ℕ} (X : LabelledRVObject Λ.toGammaGroundDefSet k) :
    evalWeightedMod W rowEval row_product a hscale hsigma (labelledClass X) =
      weightedInverseDegree W *
        evalWeightedFinite W rowEval row_product (augment X) (augment_isTotallyFinite X) :=
  evalWeightedAugmented_class W rowEval row_product X

private theorem evalWeightedMod_labelledClass_of_totallyFinite
    (hpoint : ∀ r : Λ, rowEval r (Section3RVRingEquivalences.ordinary ambient.hc (Br r.val)
      (RVOrdinaryRing.objectClass (RESPointTuples.chart (Br r.val) 1))) = 1)
    {k : ℕ} (X : LabelledRVObject Λ.toGammaGroundDefSet k) (hX : IsTotallyFinite X) :
    evalWeightedMod W rowEval row_product a hscale hsigma (labelledClass X) =
      evalWeightedFinite W rowEval row_product X hX :=
  (evalWeightedMod_labelledClass W rowEval row_product a hscale hsigma X).trans
    (evalWeightedFinite_augment W rowEval row_product hpoint X hX)

private theorem evalWeightedMod_smul (s : KRVStar S_base)
    (x : KLabelledRVModP Λ.toGammaGroundDefSet) :
    evalWeightedMod W rowEval row_product a hscale hsigma (s • x) =
      weightedAbsoluteCoeff a s * evalWeightedMod W rowEval row_product a hscale hsigma x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (pSubmodule Λ.toGammaGroundDefSet) x
  exact evaluation_smul _ _ (fun _ _ => evalWeightedAugmented_scale W rowEval row_product a hscale) s y

private def weightedVolume (A : LabelledVFObject Λ.toGammaGroundDefSet) :
    C ⊗[Rloc] RS (labelSpace e) :=
  LinearMap.lTensor C (RelRES.realizeLocalizedLinear Λ)
    (evalWeightedMod W rowEval row_product a hscale hsigma (integral A))

private def weightedVFAbsolute : KVFStar S_base →+* C :=
  (Ideal.Quotient.lift (Ideal.span ({sigma} : Set (KRVStar S_base))) a (Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hsigma)))).comp eq_2_3.toRingHom

private theorem weightedVolume_scale (V : VFStarObject S_base)
    (A : LabelledVFObject Λ.toGammaGroundDefSet) :
    weightedVolume W rowEval row_product a hscale hsigma (A.scale V) =
      weightedVFAbsolute a hsigma (vfClass V) • weightedVolume W rowEval row_product a hscale hsigma A := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span ({sigma} : Set (KRVStar S_base)))
    (eq_2_3 (vfClass V))
  have hv : weightedVFAbsolute a hsigma (vfClass V) = a s := by
    unfold weightedVFAbsolute
    rw [RingHom.comp_apply]
    change (Ideal.Quotient.lift (Ideal.span ({sigma} : Set (KRVStar S_base))) a _)
      (eq_2_3 (vfClass V)) = a s
    rw [← hs, Ideal.Quotient.lift_mk]
  rw [weightedVolume, integral_scale, ← hs]
  change (RelRES.realizeLocalizedLinear Λ).lTensor C
    (evalWeightedMod W rowEval row_product a hscale hsigma (s • integral A)) = _
  rw [evalWeightedMod_smul, hv, weightedVolume]
  generalize evalWeightedMod W rowEval row_product a hscale hsigma (integral A) = x
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    change (RelRES.realizeLocalizedLinear Λ).lTensor C
      ((a s ⊗ₜ[Rloc] (1 : RelRES.Localized Λ)) * (c ⊗ₜ[Rloc] y)) = _
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.lTensor_tmul,
      TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy => simp only [mul_add, map_add, smul_add, hx, hy]

open private kLabelledRVModP_addHom_ext from MotivicDualitySection2.LabelledGerms

section CoefficientNaturality

variable {C' : Type*} [CommRing C'] [Algebra Rloc C'] [Module.Free Rloc C']
variable (φ : C →ₐ[Rloc] C') (W' : GammaWeight C')
variable (rowEval' : ∀ r : Λ, KRVStar (Br r.val) →+* C' ⊗[Rloc] RelRES.LocalizedGerm r)
variable (row_product' : WeightedRowProduct W' rowEval')
variable (a' : KRVStar S_base →+* C')
variable (hscale' : ∀ (r : Λ) {l : ℕ} (V : RVObjectOver S_base l),
    ((W'.u ^ l) ⊗ₜ[Rloc] (1 : RelRES.LocalizedGerm r)) *
        rowEval' r (ordinaryClass (extendRV r V)) =
      a' (rvClass V) ⊗ₜ[Rloc] (1 : RelRES.LocalizedGerm r))
variable (hsigma' : a' sigma = 0)

omit [Module.Free Rloc C] [Module.Free Rloc C'] in
private theorem weightedInverseDegree_map (hu : W'.u = φ W.u) :
    Algebra.TensorProduct.map φ (AlgHom.id Rloc (RelRES.Localized Λ))
        (weightedInverseDegree W) = weightedInverseDegree W' := by
  have h : W'.u_unit.unit = Units.map φ.toMonoidHom' W.u_unit.unit := Units.ext hu
  have hi : φ (↑(W.u_unit.unit⁻¹) : C) = (↑(W'.u_unit.unit⁻¹) : C') :=
    (congrArg (fun u : C'ˣ => (↑u⁻¹ : C')) h).symm
  rw [weightedInverseDegree, weightedInverseDegree, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, map_pow, hi]

private theorem evalWeightedMod_map (hw : ∀ n I, W'.w n I = φ (W.w n I))
    (hu : W'.u = φ W.u) (x : KLabelledRVModP Λ.toGammaGroundDefSet) :
    evalWeightedMod W' rowEval' row_product' a' hscale' hsigma' x =
      Algebra.TensorProduct.map φ (AlgHom.id Rloc (RelRES.Localized Λ))
        (evalWeightedMod W rowEval row_product a hscale hsigma x) := by
  have h :
      evalWeightedMod W' rowEval' row_product' a' hscale' hsigma' =
        (Algebra.TensorProduct.map φ (AlgHom.id Rloc (RelRES.Localized Λ))).toAddMonoidHom.comp
          (evalWeightedMod W rowEval row_product a hscale hsigma) := by
    apply kLabelledRVModP_addHom_ext
    intro k X
    change evalWeightedMod W' rowEval' row_product' a' hscale' hsigma' (labelledClass X) =
      Algebra.TensorProduct.map φ (AlgHom.id Rloc (RelRES.Localized Λ))
        (evalWeightedMod W rowEval row_product a hscale hsigma (labelledClass X))
    simp only [evalWeightedMod_labelledClass, map_mul, weightedInverseDegree_map W φ W' hu]
    rw [evalWeightedFinite_map W rowEval row_product φ W' rowEval' row_product' hw hu]
  exact DFunLike.congr_fun h x

private theorem weightedVolume_map (hw : ∀ n I, W'.w n I = φ (W.w n I))
    (hu : W'.u = φ W.u) (A : LabelledVFObject Λ.toGammaGroundDefSet) :
    weightedVolume W' rowEval' row_product' a' hscale' hsigma' A =
      φ.toLinearMap.rTensor (RS (labelSpace e)) (weightedVolume W rowEval row_product a hscale hsigma A) := by
  simp only [weightedVolume]
  rw [evalWeightedMod_map W rowEval row_product a hscale hsigma φ W' rowEval' row_product'
    a' hscale' hsigma' hw hu]
  generalize evalWeightedMod W rowEval row_product a hscale hsigma (integral A) = z
  induction z using TensorProduct.inductionOn with
  | tmul c y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end CoefficientNaturality

end Quotient

end RelativeWeightedEvaluation

section LabelledWeightedEvaluation

open DiamondIntegral.Section4.Section3RVClassCuts (ordinaryClass)

private def weightedGammaAtRow (W : GammaWeight C) (r : Λ) :
    GammaOrdinaryRing.Ring (Br r.val) →+* C :=
  W.weight.comp (descendGammaRing r)

private theorem weightedGammaAtRow_class (W : GammaWeight C) (r : Λ)
    {n : ℕ} (I : GammaGroundGammaPiece ambient.hc (Br r.val) n) :
    weightedGammaAtRow W r (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) =
      W.w n (descendGammaPiece r I) := by
  rw [weightedGammaAtRow, RingHom.comp_apply, descendGammaRing_class]
  rfl

private def weightedAbsoluteAtRow (W : GammaWeight C) (r : Λ) :
    KRVStar (Br r.val) →+* C ⊗[Rloc] RelRES.LocalizedGerm r :=
  weightedRowEval W r (weightedGammaAtRow W r) (weightedGammaAtRow_class W r)

private theorem weightedAbsoluteAtRow_product (W : GammaWeight C) :
    WeightedRowProduct W (fun r : Λ => weightedAbsoluteAtRow W r) :=
  fun r _ _ _ U V I F =>
    weightedRowEval_product W r (weightedGammaAtRow W r) (weightedGammaAtRow_class W r) U V I F

/-- Evaluate the absolute RV ring over the ground with one residue label adjoined. -/
def absoluteWeightedAtRow (W : GammaWeight C) (r : Λ) :
    KRVStar (Br r.val) →+* C ⊗[Rloc] RelRES.LocalizedGerm r :=
  rescaleAbsoluteWeighted (weightedAbsoluteAtRow W r) (W.u ⊗ₜ[Rloc] 1)

/-- The absolute value of a row product includes the normalizing power in total degree. -/
theorem absoluteWeightedAtRow_product (W : GammaWeight C) (r : Λ) {d n : ℕ}
    (V : GammaGroundRESObject ambient.hc (Br r.val) d)
    (I : GammaGroundGammaPiece ambient.hc (Br r.val) n) :
    absoluteWeightedAtRow W r (rvClass (V.obj.product (GammaGroundGammaObject.single I).rvLift)) =
      (W.u ^ (d + n) * W.w n (descendGammaPiece r I)) ⊗ₜ[Rloc]
        algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r)
          (Theta r (RESDimensionFreeReduction.fromOrdinary (Br r.val)
            (RESOrdinaryRing.objectClass (Section3RVChartBridge.chartRES V)))) := by
  rw [absoluteWeightedAtRow, rescaleAbsoluteWeighted_class, Algebra.TensorProduct.tmul_pow, one_pow]
  unfold weightedAbsoluteAtRow weightedRowEval
  rw [absoluteWeightedRaw_tensor _ _ _ _
    (weightedRow_points W r _ (weightedGammaAtRow_class W r))
    (weightedRow_translate W r _ (weightedGammaAtRow_class W r))]
  change (_ ⊗ₜ[Rloc] _) * (((1 : C) ⊗ₜ[Rloc] _) *
    (weightedGammaAtRow W r (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) ⊗ₜ[Rloc] 1)) = _
  rw [weightedGammaAtRow_class]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, RingHom.comp_apply]

variable [Module.Free Rloc C]

/-- Evaluate a totally finite labelled RV object with a ground Gamma weight. -/
def evalW (W : GammaWeight C) {k : ℕ} (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (hX : IsTotallyFinite X) : C ⊗[Rloc] RelRES.Localized Λ :=
  evalWeightedFinite W (weightedAbsoluteAtRow W) (weightedAbsoluteAtRow_product W) X hX

/-- The germ of weighted evaluation is the absolute evaluation of that row. -/
theorem germ_evalW (W : GammaWeight C) {k : ℕ} {X : LabelledRVObject Λ.toGammaGroundDefSet k}
    (hX : IsTotallyFinite X) (r : Λ) :
    weightedResidueGerm r (evalW W X hX) = absoluteWeightedAtRow W r (ordinaryClass (row r X)) := by
  change weightedResidueGerm r (evalW W X hX) = absoluteWeightedAtRow W r (rvClass (row r X))
  rw [evalW, germ_evalWeightedFinite, absoluteWeightedAtRow, rescaleAbsoluteWeighted_class,
    Algebra.TensorProduct.tmul_pow, one_pow]
  rfl

/-- Each product piece contributes its Gamma weight times its localized residue class. -/
theorem evalW_eq (W : GammaWeight C) {k : ℕ} {X : LabelledRVObject Λ.toGammaGroundDefSet k}
    (hX : IsTotallyFinite X) (D : RelativeDecomposition X) :
    evalW W X hX = ∑ i : Fin D.size,
      (W.u ^ k * W.w _ (D.pieces i).gamma) ⊗ₜ[Rloc]
        algebraMap (RelRES Λ) (RelRES.Localized Λ)
          (RelRES.classOf (D.pieces i).residueFamily) :=
  evalWeightedFinite_eq W _ _ hX D

/-- The weighted evaluation is invariant under label-preserving isomorphisms in the same degree. -/
theorem evalW_iso (W : GammaWeight C) {k : ℕ} {X Y : LabelledRVObject Λ.toGammaGroundDefSet k}
    (hX : IsTotallyFinite X) (hY : IsTotallyFinite Y) (F : LabelledRVIso X Y) :
    evalW W X hX = evalW W Y hY :=
  evalWeightedFinite_iso W _ _ hX hY F

/-- The weighted evaluation of a totally finite empty object vanishes. -/
theorem evalW_empty (W : GammaWeight C) {k : ℕ} {X : LabelledRVObject Λ.toGammaGroundDefSet k}
    (hX : IsTotallyFinite X) (h : X.domain.carrier = ∅) : evalW W X hX = 0 :=
  evalWeightedFinite_empty W _ _ hX h

/-- The weighted evaluation adds across a cut of a totally finite object. -/
theorem evalW_scissor (W : GammaWeight C) {k : ℕ} {X : LabelledRVObject Λ.toGammaGroundDefSet k}
    (hX : IsTotallyFinite X) (D : Labels X.arity) (hD : D.carrier ⊆ X.domain.carrier) :
    evalW W X hX =
      evalW W (X.restrict D hD) (hX.restrict D hD) +
      evalW W (X.restrict (X.domain.sdiff D) (fun _ h => h.1))
        (hX.restrict (X.domain.sdiff D) (fun _ h => h.1)) :=
  evalWeightedFinite_scissor W _ _ hX D hD

/-- Change the coefficient algebra of the totally finite weighted evaluation. -/
theorem evalW_map (W : GammaWeight C) {C' : Type*} [CommRing C'] [Algebra Rloc C'] [Module.Free Rloc C']
    (φ : C →ₐ[Rloc] C') (W' : GammaWeight C')
    (hw : ∀ n I, W'.w n I = φ (W.w n I)) (hu : W'.u = φ W.u)
    {k : ℕ} {X : LabelledRVObject Λ.toGammaGroundDefSet k} (hX : IsTotallyFinite X) :
    evalW W' X hX =
      Algebra.TensorProduct.map φ (AlgHom.id Rloc (RelRES.Localized Λ)) (evalW W X hX) :=
  evalWeightedFinite_map W _ _ φ W' _ _ hw hu X hX

omit [Module.Free Rloc C] in
private theorem weightedAbsoluteAtRow_point (W : GammaWeight C) (r : Λ) :
    weightedAbsoluteAtRow W r (Section3RVRingEquivalences.ordinary ambient.hc (Br r.val)
      (RVOrdinaryRing.objectClass (RESPointTuples.chart (Br r.val) 1))) = 1 := by
  unfold weightedAbsoluteAtRow weightedRowEval
  exact absoluteWeightedRaw_point _ _ _ _
    (weightedRow_points W r _ (weightedGammaAtRow_class W r))
    (weightedRow_translate W r _ (weightedGammaAtRow_class W r))

omit [Module.Free Rloc C] in
private theorem weightedAbsoluteAtRow_scale (W : GammaWeight C) (r : Λ) {l : ℕ}
    (V : RVObjectOver S_base l) :
    ((W.u ^ l) ⊗ₜ[Rloc] (1 : RelRES.LocalizedGerm r)) *
      weightedAbsoluteAtRow W r (ordinaryClass (extendRV r V)) =
    absoluteWeighted W (rvClass V) ⊗ₜ[Rloc] (1 : RelRES.LocalizedGerm r) := by
  rw [weightedAbsoluteAtRow, weightedRowEval_extend, absoluteWeighted,
    rescaleAbsoluteWeighted_class, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Extend weighted evaluation through augmentation and the principal relation. -/
def evalWMod (W : GammaWeight C) :
    KLabelledRVModP Λ.toGammaGroundDefSet →+ C ⊗[Rloc] RelRES.Localized Λ :=
  evalWeightedMod W _ (weightedAbsoluteAtRow_product W) (absoluteWeighted W)
    (weightedAbsoluteAtRow_scale W) (absoluteWeighted_sigma W)

/-- Weighted quotient evaluation agrees with the totally finite evaluation. -/
theorem evalWMod_labelledClass_of_totallyFinite (W : GammaWeight C) {k : ℕ}
    (X : LabelledRVObject Λ.toGammaGroundDefSet k) (hX : IsTotallyFinite X) :
    evalWMod W (labelledClass X) = evalW W X hX :=
  evalWeightedMod_labelledClass_of_totallyFinite W _ _ _ _ _ (weightedAbsoluteAtRow_point W) X hX

/-- The weighted motivic volume of a VF object over its residue label space. -/
def labelledVolW (W : GammaWeight C) (A : LabelledVFObject Λ.toGammaGroundDefSet) :
    C ⊗[Rloc] RS (labelSpace e) :=
  LinearMap.lTensor C (RelRES.realizeLocalizedLinear Λ) (evalWMod W (integral A))

/-- The weighted volume is invariant under labelled VF isomorphisms. -/
theorem labelledVolW_iso (W : GammaWeight C) {A B : LabelledVFObject Λ.toGammaGroundDefSet}
    (F : LabelledVFIso A B) : labelledVolW W A = labelledVolW W B := by
  rw [labelledVolW, labelledVolW, integral_iso F]

/-- The weighted volume adds across a definable cut of a VF object. -/
theorem labelledVolW_scissors (W : GammaWeight C) (A : LabelledVFObject Λ.toGammaGroundDefSet)
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) A.A.vfArity A.A.rvArity))
    (hD : D.carrier ⊆ A.A.domain.carrier) :
    labelledVolW W A = labelledVolW W (A.restrict D hD) +
      labelledVolW W (A.restrict (A.A.domain.sdiff D) (fun _ h => h.1)) := by
  simp only [labelledVolW, integral_scissors A D hD, map_add]

/-- The weighted volume of the empty VF object vanishes. -/
theorem labelledVolW_empty (W : GammaWeight C) (Λ : ResidueLabels e) :
    labelledVolW W (LabelledVFObject.empty Λ.toGammaGroundDefSet) = 0 := by
  rw [labelledVolW, integral_empty, map_zero, map_zero]

/-- Change coefficients by applying the algebra homomorphism to the left tensor factor. -/
theorem labelledVolW_map (W : GammaWeight C) {C' : Type*} [CommRing C'] [Algebra Rloc C']
    [Module.Free Rloc C'] (φ : C →ₐ[Rloc] C') (W' : GammaWeight C')
    (hw : ∀ n I, W'.w n I = φ (W.w n I)) (hu : W'.u = φ W.u)
    (A : LabelledVFObject Λ.toGammaGroundDefSet) :
    labelledVolW W' A = φ.toLinearMap.rTensor (RS (labelSpace e)) (labelledVolW W A) :=
  weightedVolume_map W _ _ _ _ _ φ W' _ _ _ _ _ hw hu A

end LabelledWeightedEvaluation

/-- The absolute weighted VF volume is obtained by imposing the principal relation on RV. -/
def absoluteVolW (W : GammaWeight C) : KVFStar S_base →+* C :=
  weightedVFAbsolute (absoluteWeighted W) (absoluteWeighted_sigma W)

/-- External multiplication by an absolute VF object acts by its weighted volume. -/
theorem labelledVolW_scale [Module.Free Rloc C] (W : GammaWeight C) (V : VFStarObject S_base)
    (A : LabelledVFObject Λ.toGammaGroundDefSet) :
    labelledVolW W (A.scale V) = absoluteVolW W (vfClass V) • labelledVolW W A :=
  weightedVolume_scale W _ _ _ _ _ V A

section WeightedExternalProduct

/-- Take the external product of relative classes and multiply their weight coefficients. -/
def _root_.MotivicDuality.Section2.RS.weightedExtProd (S T : Object) :
    (C ⊗[Rloc] RS S) →ₗ[Rloc] (C ⊗[Rloc] RS T) →ₗ[Rloc] C ⊗[Rloc] RS (prodObj S T) :=
  TensorProduct.curry
    ((TensorProduct.map (LinearMap.mul' Rloc C) (TensorProduct.lift (RS.extProd S T))).comp
      (TensorProduct.tensorTensorTensorComm Rloc C (RS S) C (RS T)).toLinearMap)

/-- On pure tensors the external product multiplies the two coefficients. -/
@[simp] theorem _root_.MotivicDuality.Section2.RS.weightedExtProd_tmul
    (S T : Object) (a b : C) (x : RS S) (y : RS T) :
    RS.weightedExtProd S T (a ⊗ₜ[Rloc] x) (b ⊗ₜ[Rloc] y) =
      (a * b) ⊗ₜ[Rloc] RS.extProd S T x y :=
  rfl

end WeightedExternalProduct

section WeightedProductRowTransfer

open DiamondIntegral.Section4.Section3RVClassCuts (ordinaryClass ordinary_iso)
open private definableOverBr extendRES_chart from MotivicDualitySection2.RESSpreading
open private rowLocalizedGerm rowLocalizedGerm_ThetaLoc transferRESLoc transferRESLoc_algebraMap
  from MotivicDualitySection2.LabelledVolume

variable {e' : ℕ} {Λ' : ResidueLabels e'}
variable (r : Λ) (t : Λ')
variable (H : ∀ {m : ℕ} (sn : Fin m → SortTag) (A : Set (Fin m → 𝕌)),
  DefinableOverBase (Br r.val) sn A → DefinableOverBase (Br t.val) sn A)

private theorem weightedTransfer_extendRES (x : RESDimensionFreeReduction.Ring S_base) :
    resGroundTransferReduced H (extendRES r x) = extendRES t x := by
  have h : (resGroundTransferReduced H).comp (extendRES r) = extendRES t := by
    apply reducedRESRing_hom_ext S_base
    intro k a
    rw [RingHom.comp_apply, extendRES_chart, extendRES_chart, resGroundTransferReduced_objectClass]
    exact congrArg (RESDimensionFreeReduction.fromOrdinary (Br t.val))
      (RESOrdinaryRing.objectClass_iso (RVForgetScissors.ofMap _ _ id
        (RVSharpCharts.identity_graph_definable _ _ (definableOverBr t _ _ a.domain_definable))
        (Set.bijOn_id _)))
  exact DFunLike.congr_fun h x

private def weightedGermTransferRing : RelRES.LocalizedGerm r →+* RelRES.LocalizedGerm t :=
  (ThetaLoc t).comp ((transferRESLoc H).comp (rowLocalizedGerm r))

private theorem weightedGermTransferRing_coeff (x : RESDimensionFreeReduction.Ring (Br r.val)) :
    weightedGermTransferRing r t H (algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r) (Theta r x)) =
      algebraMap (RelRES.Germ t) (RelRES.LocalizedGerm t) (Theta t (resGroundTransferReduced H x)) := by
  rw [weightedGermTransferRing, ← ThetaLoc_algebraMap, RingHom.comp_apply, RingHom.comp_apply,
    rowLocalizedGerm_ThetaLoc, transferRESLoc_algebraMap, ThetaLoc_algebraMap]

private def weightedGermTransfer : RelRES.LocalizedGerm r →ₐ[Rloc] RelRES.LocalizedGerm t where
  toRingHom := weightedGermTransferRing r t H
  commutes' a := by
    have h : (weightedGermTransferRing r t H).comp (algebraMap Rloc (RelRES.LocalizedGerm r)) =
        algebraMap Rloc (RelRES.LocalizedGerm t) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers modifiedAffineLineClass)
      apply RingHom.ext
      intro z
      obtain ⟨x, rfl⟩ := resToVariety.surjective z
      simp only [RingHom.comp_apply]
      rw [weightedLocalizedGerm_algebraMap r x, weightedLocalizedGerm_algebraMap t x,
        weightedGermTransferRing_coeff, weightedTransfer_extendRES]
    exact DFunLike.congr_fun h a

private theorem weightedGermTransfer_coeff (x : RESDimensionFreeReduction.Ring (Br r.val)) :
    weightedGermTransfer r t H (algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r) (Theta r x)) =
      algebraMap (RelRES.Germ t) (RelRES.LocalizedGerm t) (Theta t (resGroundTransferReduced H x)) :=
  weightedGermTransferRing_coeff r t H x

private theorem weightedAbsoluteAtRow_transfer (W : GammaWeight C)
    (p : RelRES.LocalizedGerm r →ₐ[Rloc] RelRES.LocalizedGerm t)
    (hp : ∀ x, p (algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r) (Theta r x)) =
      algebraMap (RelRES.Germ t) (RelRES.LocalizedGerm t) (Theta t (resGroundTransferReduced H x)))
    {k : ℕ} (U : RVObjectOver (Br r.val) k) (V : RVObjectOver (Br t.val) k)
    (F : GammaGroundBijection (sortedTransferRVObject H U).domain V.domain) :
    weightedAbsoluteAtRow W t (ordinaryClass V) =
      Algebra.TensorProduct.map (AlgHom.id Rloc C) p (weightedAbsoluteAtRow W r (ordinaryClass U)) := by
  let R := Section3RVRingEquivalences.ordinary ambient.hc (Br r.val)
  let T := Section3RVRingEquivalences.ordinary ambient.hc (Br t.val)
  let P := (Algebra.TensorProduct.map (AlgHom.id Rloc C) p).toRingHom
  let f := (weightedAbsoluteAtRow W t).comp (T.toRingHom.comp (rvGroundTransferOrdinary H))
  let a := P.comp ((weightedAbsoluteAtRow W r).comp R.toRingHom)
  have hh : f = a := by
    apply weightedOrdinaryRetraction_ext (Section3T001Integration.ordinary (hc := ambient.hc)
      ambient.G.uncountable.le ambient.G.saturated ambient.G.model00 (small_Br r.val).1 (small_Br r.val).2
      (weightedNontrivialRow r)) f a
    · suffices h : f.comp (RVOrdinaryMaps.ofRES (Br r.val)) = a.comp (RVOrdinaryMaps.ofRES (Br r.val)) by
        intro x
        exact DFunLike.congr_fun h x
      apply RESOrdinaryRing.hom_ext (Br r.val)
      intro n b
      change weightedAbsoluteAtRow W t (T (rvGroundTransferOrdinary H
        (RVOrdinaryMaps.ofRES (Br r.val) (RESOrdinaryRing.objectClass b)))) =
        P (weightedAbsoluteAtRow W r (R (RVOrdinaryMaps.ofRES (Br r.val) (RESOrdinaryRing.objectClass b))))
      rw [rvGroundTransferOrdinary_res, resGroundTransferOrdinary_class,
        RVOrdinaryMaps.ofRES_class, RVOrdinaryMaps.ofRES_class, weightedAbsoluteAtRow, weightedAbsoluteAtRow,
        weightedRowEval, weightedRowEval,
        absoluteWeightedRaw_chartRES _ _ _ _ (weightedRow_points W t _ (weightedGammaAtRow_class W t))
          (weightedRow_translate W t _ (weightedGammaAtRow_class W t)),
        absoluteWeightedRaw_chartRES _ _ _ _ (weightedRow_points W r _ (weightedGammaAtRow_class W r))
          (weightedRow_translate W r _ (weightedGammaAtRow_class W r))]
      rw [← resGroundTransferReduced_objectClass H b]
      change ((1 : C) ⊗ₜ[Rloc] _) = (Algebra.TensorProduct.map (AlgHom.id Rloc C) p) ((1 : C) ⊗ₜ[Rloc] _)
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      exact congrArg (fun z : RelRES.LocalizedGerm t => (1 : C) ⊗ₜ[Rloc] z) (hp _).symm
    · intro n b
      change weightedAbsoluteAtRow W t (T (rvGroundTransferOrdinary H
        (GammaOrdinarySharpRingMap.sharp (Br r.val) (GammaOrdinaryRing.objectClass b)))) =
        P (weightedAbsoluteAtRow W r (R (GammaOrdinarySharpRingMap.sharp (Br r.val) (GammaOrdinaryRing.objectClass b))))
      rw [rvGroundTransferOrdinary_sharp_chart, weightedAbsoluteAtRow, weightedAbsoluteAtRow,
        weightedRowEval, weightedRowEval,
        absoluteWeightedRaw_chartGamma _ _ _ _ (weightedRow_points W t _ (weightedGammaAtRow_class W t))
          (weightedRow_translate W t _ (weightedGammaAtRow_class W t)),
        absoluteWeightedRaw_chartGamma _ _ _ _ (weightedRow_points W r _ (weightedGammaAtRow_class W r))
          (weightedRow_translate W r _ (weightedGammaAtRow_class W r))]
      let I := Section3GammaCodeBridge.native ambient.hc b.support b.support_definable
      let J := Section3GammaCodeBridge.native ambient.hc (gammaGroundTransferChart H b).support
        (gammaGroundTransferChart H b).support_definable
      change (weightedGammaAtRow W t (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart J)) ⊗ₜ[Rloc] 1) =
        (Algebra.TensorProduct.map (AlgHom.id Rloc C) p)
          (weightedGammaAtRow W r (GammaOrdinaryRing.objectClass (Section3GammaChartBridge.chart I)) ⊗ₜ[Rloc] 1)
      rw [weightedGammaAtRow_class W t J, weightedGammaAtRow_class W r I,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
      rfl
  have h := DFunLike.congr_fun hh (RVOrdinaryRing.objectClass (Section3RVChartBridge.chart U))
  change weightedAbsoluteAtRow W t (T (rvGroundTransferOrdinary H
    (RVOrdinaryRing.objectClass (Section3RVChartBridge.chart U)))) =
      P (weightedAbsoluteAtRow W r (R (RVOrdinaryRing.objectClass (Section3RVChartBridge.chart U)))) at h
  rw [rvGroundTransferOrdinary_nativeChart H U,
    ← Section3RVRingEquivalences.ordinary_symm_class ambient.hc (Br t.val),
    ← Section3RVRingEquivalences.ordinary_symm_class ambient.hc (Br r.val),
    RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, ordinary_iso F] at h
  exact h

end WeightedProductRowTransfer

section RestrictWeightedVolume

open Topology TopologicalSpace
open private row_class_cut germ_cut_unit augmentCutIso from MotivicDualitySection2.LabelledVolume
open private kLabelledRVModP_addHom_ext from MotivicDualitySection2.LabelledGerms

variable [Module.Free Rloc C]

private def localizedCutLinear (Λ : ResidueLabels e) (D : Labels e) :
    RelRES.Localized Λ →ₗ[Rloc] RelRES.Localized Λ where
  __ := RelRES.localizedCut Λ D
  map_smul' c z := by
    change _ * (c • z) = c • (_ * z)
    rw [Algebra.mul_smul_comm]

omit [Module.Free Rloc C] in
private theorem tensorCut_apply (D : Labels e) (x : C ⊗[Rloc] RelRES.Localized Λ) :
    LinearMap.lTensor C (localizedCutLinear Λ D) x = weightedResidueCoeff Λ (RelRES.cut Λ D 1) * x := by
  induction x using TensorProduct.inductionOn with
  | tmul c z =>
    change c ⊗ₜ[Rloc] (_ * z) = ((1 : C) ⊗ₜ[Rloc] _) * (c ⊗ₜ[Rloc] z)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add x y hx hy =>
    rw [map_add, hx, hy, mul_add]

private theorem evalW_cutObj (W : GammaWeight C) {k : ℕ}
    (X : LabelledRVObject Λ.toGammaGroundDefSet k) (D : Labels e) (hX : IsTotallyFinite X) :
    evalW W (cutObj D X) (hX.restrict _ _) =
      weightedResidueCoeff Λ (RelRES.cut Λ D 1) * evalW W X hX := by
  apply weighted_eq_of_germs
  intro r
  unfold evalW
  rw [map_mul, germ_evalWeightedFinite, germ_evalWeightedFinite, row_class_cut]
  have h := DFunLike.congr_fun (weightedResidueGerm_coeff (C := C) r) (RelRES.cut Λ D 1)
  change weightedResidueGerm r (weightedResidueCoeff Λ (RelRES.cut Λ D 1)) =
    weightedSpreadCoeff r (RelRES.germ r (RelRES.cut Λ D 1)) at h
  rw [h, germ_cut_unit]
  by_cases hm : r.val ∈ D.carrier <;> simp [hm]

/-- Restricting the labels commutes with the weighted quotient evaluation. -/
theorem evalWMod_cut (W : GammaWeight C) (D : Labels e) (x : KLabelledRVModP Λ.toGammaGroundDefSet) :
    evalWMod W (cut Λ.toGammaGroundDefSet D x) =
      weightedResidueCoeff Λ (RelRES.cut Λ D 1) * evalWMod W x := by
  have h : (evalWMod W).comp (cut Λ.toGammaGroundDefSet D).toAddMonoidHom =
      (AddMonoidHom.mulLeft (weightedResidueCoeff Λ (RelRES.cut Λ D 1))).comp (evalWMod W) := by
    apply kLabelledRVModP_addHom_ext
    intro k X
    simp only [AddMonoidHom.comp_apply]
    change evalWMod W (cut Λ.toGammaGroundDefSet D (labelledClass X)) = _
    rw [cut_class]
    unfold evalWMod
    rw [evalWeightedMod_labelledClass, evalWeightedMod_labelledClass]
    change weightedInverseDegree W * evalW W (augment (cutObj D X)) (augment_isTotallyFinite _) =
      _ * (weightedInverseDegree W * evalW W (augment X) (augment_isTotallyFinite X))
    rw [evalW_iso W (augment_isTotallyFinite (cutObj D X))
      ((augment_isTotallyFinite X).restrict _ _) (augmentCutIso X D)]
    change weightedInverseDegree W *
      evalW W (cutObj D (augment X)) ((augment_isTotallyFinite X).restrict _ _) = _
    rw [evalW_cutObj W (augment X) D (augment_isTotallyFinite X)]
    exact mul_left_comm _ _ _
  exact DFunLike.congr_fun h x

/-- Cutting the residue labels restricts weighted volume to the constructible locus. -/
theorem labelledVolW_cutObject (W : GammaWeight C) (A : LabelledVFObject Λ.toGammaGroundDefSet)
    (T : Set (labelSpace e).scheme) (hT : IsConstructible T) (hTor : T ⊆ torusLocus e) :
    labelledVolW W (A.cutObject (resPoints T hT hTor).toGammaGroundDefSet) =
      LinearMap.lTensor C (RS.restrictTo T hT ((labelSpace_trivial e).invariant T)) (labelledVolW W A) := by
  let D := (resPoints T hT hTor).toGammaGroundDefSet
  let F := RelRES.realizeLocalizedLinear Λ
  let G := RS.restrictTo T hT ((labelSpace_trivial e).invariant T)
  have h : F.comp (localizedCutLinear Λ D) = G.comp F := by
    ext z
    exact RelRES.realizeLocalized_cut_resPoints T hT hTor z
  change LinearMap.lTensor C F (evalWMod W (integral (A.cutObject D))) =
    LinearMap.lTensor C G (LinearMap.lTensor C F (evalWMod W (integral A)))
  rw [integral_cutObject, evalWMod_cut, ← tensorCut_apply]
  have he : (LinearMap.lTensor C F).comp (LinearMap.lTensor C (localizedCutLinear Λ D)) =
      (LinearMap.lTensor C G).comp (LinearMap.lTensor C F) := by
    rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, h]
  exact DFunLike.congr_fun he _

end RestrictWeightedVolume

section RelabelWeightedVolume

open Topology TopologicalSpace
open private RelRES.relabelLocalizedLinear from MotivicDualitySection2.LabelledVolumeLaws
open private relabelFinite relabelPresentation relabelDecomposition from MotivicDualitySection2.LabelledVolumeLaws

variable {e' : ℕ} {Λ' : ResidueLabels e'}

private def weightedRelabelLinear (f : GammaGroundMap Λ.toGammaGroundDefSet Λ'.toGammaGroundDefSet) :
    RelRES.Localized Λ →ₗ[Rloc] RelRES.Localized Λ' where
  __ := RelRES.relabelLocalized f
  map_smul' c z := by
    have hm (x : ModifiedRing) (y : RelRES.Localized Λ) :
        RelRES.relabelLocalized f ((algebraMap ModifiedRing Rloc x) • y) =
          (algebraMap ModifiedRing Rloc x) • RelRES.relabelLocalized f y := by
      have h {d : ℕ} (L : ResidueLabels d) (y' : RelRES.Localized L) :
          (algebraMap ModifiedRing Rloc x) • y' = resToVariety.symm x • y' := by
        have he := weightedLocalized_algebraMap (Λ := L) (resToVariety.symm x)
        rw [RingEquiv.apply_symm_apply] at he
        rw [Algebra.smul_def, he]
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply
          (RESDimensionFreeReduction.Ring S_base) (RelRES L) (RelRES.Localized L)]
        rfl
      rw [h Λ y, h Λ']
      exact (RelRES.relabelLocalizedLinear f).map_smul _ _
    change RelRES.relabelLocalized f (c • z) = c • RelRES.relabelLocalized f z
    obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj modifiedAffineLineClass c
    let s := algebraMap ModifiedRing Rloc (modifiedAffineLineClass ^ n)
    have hs : IsUnit s := by
      change IsUnit (algebraMap ModifiedRing Rloc (modifiedAffineLineClass ^ n))
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Rloc) modifiedAffineLineClass).pow n
    have hx' : s * c = algebraMap ModifiedRing Rloc x := by
      simpa only [s, map_pow, mul_comm] using hx
    apply hs.smul_bijective.injective
    change s • RelRES.relabelLocalized f (c • z) = s • (c • RelRES.relabelLocalized f z)
    rw [← hm (modifiedAffineLineClass ^ n), ← mul_smul, hx', hm, ← hx', mul_smul]

variable [Module.Free Rloc C]

private theorem evalW_relabelFinite (W : GammaWeight C)
    (f : GammaGroundMap Λ.toGammaGroundDefSet Λ'.toGammaGroundDefSet)
    {k : ℕ} (X : LabelledRVObject Λ.toGammaGroundDefSet k) (hX : IsTotallyFinite X) :
    evalW W (relabelFinite f X hX) hX =
      LinearMap.lTensor C (weightedRelabelLinear f) (evalW W X hX) := by
  obtain ⟨D⟩ := exists_relativeDecomposition Λ X hX
  rw [evalW_eq W (X := relabelFinite f X hX) hX (relabelDecomposition f D), evalW_eq W hX D, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.lTensor_tmul]
  change _ = (_ : C) ⊗ₜ[Rloc] RelRES.relabelLocalized f
    (algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.classOf (D.pieces i).residueFamily))
  rw [RelRES.relabelLocalized_algebraMap, RelRES.relabel_classOf]
  rfl

/-- The weighted evaluation of a VF integral commutes with relabelling. -/
theorem evalWMod_integral_relabel (W : GammaWeight C)
    (A : LabelledVFObject Λ.toGammaGroundDefSet)
    (f : GammaGroundMap Λ.toGammaGroundDefSet Λ'.toGammaGroundDefSet) :
    evalWMod W (integral (A.relabel f)) =
      LinearMap.lTensor C (weightedRelabelLinear f) (evalWMod W (integral A)) := by
  obtain ⟨P⟩ := presentation_exists A
  rw [integral_eq (relabelPresentation P f), integral_eq P]
  simp only [Presentation.cls, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalWMod_labelledClass_of_totallyFinite W _ ((relabelPresentation P f).p_finite i),
    evalWMod_labelledClass_of_totallyFinite W _ (P.p_finite i)]
  exact evalW_relabelFinite W f (P.obj i) (P.p_finite i)

/-- Relabelling by a piecewise morphism pushes forward weighted volume. -/
theorem labelledVolW_relabel_resMap (W : GammaWeight C)
    {S : Set (labelSpace e).scheme} {T : Set (labelSpace e').scheme}
    (hS : IsConstructible S) (hST : S ⊆ torusLocus e)
    (hT : IsConstructible T) (hTT : T ⊆ torusLocus e')
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') S)
    (hg : ∀ x : S, g.pointMap x ∈ T)
    (A : LabelledVFObject (resPoints S hS hST).toGammaGroundDefSet) :
    labelledVolW W (A.relabel (resMap hS hST hT hTT g hg)) =
      LinearMap.lTensor C g.pushLocalized (labelledVolW W A) := by
  let U := resPoints S hS hST
  let V := resPoints T hT hTT
  let f := resMap hS hST hT hTT g hg
  have h : (RelRES.realizeLocalizedLinear V).comp (weightedRelabelLinear f) =
      g.pushLocalized.comp (RelRES.realizeLocalizedLinear U) := by
    ext z
    exact RelRES.realizeLocalized_relabel_resMap hS hST hT hTT g hg z
  rw [labelledVolW, evalWMod_integral_relabel, labelledVolW]
  have he : (LinearMap.lTensor C (RelRES.realizeLocalizedLinear V)).comp
      (LinearMap.lTensor C (weightedRelabelLinear f)) =
      (LinearMap.lTensor C g.pushLocalized).comp
        (LinearMap.lTensor C (RelRES.realizeLocalizedLinear U)) := by
    rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, h]
  exact DFunLike.congr_fun he _

end RelabelWeightedVolume

section WeightedComparison

open DiamondIntegral.Section4.Section3RVCodeBridge
open DiamondIntegral.Section8.Hm (Lunit_val)
open private kLabelledRVModP_addHom_ext from MotivicDualitySection2.LabelledGerms

/-- The weight agrees with bounded Euler characteristic on bounded value group sets. -/
def GammaWeight.AgreesOnBounded {C : Type*} [CommRing C] [Algebra Rloc C] (W : GammaWeight C) : Prop :=
  ∀ {n : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base n),
    GammaBoundedProducts.DomainBounded I.carrier →
      W.w n I = algebraMap Rloc C (GammaWeight.bounded.w n I)

private theorem weightedPiece_bounded {n : ℕ} {X : LabelledRVObject Λ.toGammaGroundDefSet n}
    (P : RelativeProductPiece X) (hX : X.doublyBounded) (hP : P.residue.obj.domain.carrier.Nonempty) :
    GammaBoundedProducts.DomainBounded P.gamma.carrier := by
  let G := gammaGroundGammaRVCodeLift P.gamma
  let f := (GammaGroundMap.prodSnd P.residue.obj.domain G.domain).comp P.bij.map
  have hn : ∀ t ∈ rawDomain P.source, ∀ i, NonzeroRV (t i) := by
    rintro _ ⟨x, hx, rfl⟩ j
    exact ⟨(x j).property, fun h => hX.1.nonzero x (P.source_subset hx) j (Subtype.ext h)⟩
  have hb : ∃ β : GammaU, ∀ t ∈ rawDomain P.source, ∀ i,
      β⁻¹ ≤ codeValue (t i) ∧ codeValue (t i) ≤ β := by
    obtain ⟨β, hβ⟩ := hX.1
    refine ⟨β, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ j
    change (β⁻¹).val ≤ (codeValue (x j).val).val ∧ (codeValue (x j).val).val ≤ β.val
    rw [DiamondIntegral.Section2.nonzero_rv_codeValue_val (x j) (hX.1.nonzero x (P.source_subset hx) j)]
    exact hβ x (P.source_subset hx) j
  obtain ⟨β, hβ⟩ := RVBoundedDecomposition.map_bounded ambient.hc ambient.G.model00
    ambient.G.uncountable.le ambient.G.saturated small_S.1 small_S.2 ambient.G.nontrivial_definable_gamma
    (rawDomain P.source) hn hb (rawMap f) (rawMap_definable f)
  obtain ⟨a, ha⟩ := hP
  refine ⟨β, fun γ hγ j => ?_⟩
  let t (i : Fin P.freeArity) := (representative (γ i)).val
  have he (i : Fin P.freeArity) : (γ i).val = Values.vrv (t i) :=
    (congrArg Subtype.val (representative_value (γ i))).symm
  have ht : t ∈ G.domain.carrier := (gammaGroundGammaRVCodeLift_mem P.gamma t).mpr ⟨γ, hγ, he⟩
  obtain ⟨x, hx⟩ := P.bij.bijective.surjective ⟨(a, t), ha, ht⟩
  have hft : (f x).val = t := congrArg (fun z : P.residue.obj.domain.prod G.domain => z.val.2) hx
  have h := hβ (rvValues x.val) ⟨x.val, x.property, rfl⟩ j (by
    rw [rawMap_apply, hft]
    exact ⟨(t j).property, (representative (γ j)).property⟩)
  rw [rawMap_apply, hft] at h
  have hc : codeValue (t j).val = γ j := (codeValue_raw (representative (γ j))).trans (representative_value _)
  rw [show rvValues t j = (t j).val from rfl, hc] at h
  exact h

private theorem weightedEuler_torus :
    algebraMap Rloc (RelRES.Localized Λ) ((Lunit : Rloc) - 1) =
      algebraMap (RelRES Λ) (RelRES.Localized Λ) (relativeTorus Λ) := by
  have h := weightedLocalized_algebraMap (Λ := Λ) (nativeTorusClass S_base)
  have ht : algebraMap ModifiedRing Rloc (resToVariety (nativeTorusClass S_base)) = (Lunit : Rloc) - 1 := by
    have he := weightedGroundCoeff_torus (C := Rloc)
    change algebraMap Rloc Rloc (algebraMap ModifiedRing Rloc (resToVariety (nativeTorusClass S_base))) =
      algebraMap Rloc Rloc (Lunit : Rloc) - 1 at he
    simpa only [Algebra.algebraMap_self_apply] using he
  rw [ht] at h
  exact h

private theorem weightedEuler_affine :
    algebraMap Rloc (RelRES.Localized Λ) (Lunit : Rloc) =
      algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.affine Λ) := by
  have h := weightedLocalized_algebraMap (Λ := Λ) resAffine
  rw [resToVariety_affine, ← Lunit_val] at h
  exact h

private theorem weightedEuler_invAffine :
    algebraMap Rloc (RelRES.Localized Λ) (↑(Lunit⁻¹) : Rloc) =
      IsLocalization.Away.invSelf (RelRES.affine Λ) := by
  let l := algebraMap Rloc (RelRES.Localized Λ) (↑(Lunit⁻¹) : Rloc)
  let q := algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.affine Λ)
  let v : RelRES.Localized Λ := IsLocalization.Away.invSelf (RelRES.affine Λ)
  have hl : l * q = 1 := by
    dsimp only [l, q]
    rw [← weightedEuler_affine, ← map_mul, Lunit.inv_mul, map_one]
  have hv : q * v = 1 := IsLocalization.Away.mul_invSelf _
  calc
    l = l * (q * v) := by rw [hv, mul_one]
    _ = v := by rw [← mul_assoc, hl, one_mul]

private theorem weightedTmul_algebraMap {C : Type*} [CommRing C] [Algebra Rloc C]
    (u : C) (a : Rloc) (z : RelRES.Localized Λ) :
    (u * algebraMap Rloc C a) ⊗ₜ[Rloc] z = u ⊗ₜ[Rloc] (algebraMap Rloc (RelRES.Localized Λ) a * z) := by
  rw [mul_comm u, ← Algebra.smul_def, ← Algebra.smul_def,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul]

private theorem weightedTmul_euler {C : Type*} [CommRing C] [Algebra Rloc C]
    (u : C) (kind : EulerKind) {n : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base n) (x : RelRES Λ) :
    (u * algebraMap Rloc C ((gammaEuler small_S kind I : Rloc) * ((Lunit : Rloc) - 1) ^ n)) ⊗ₜ[Rloc]
      algebraMap (RelRES Λ) (RelRES.Localized Λ) x =
        u ⊗ₜ[Rloc] algebraMap (RelRES Λ) (RelRES.Localized Λ) (eulerWeight Λ kind n I * x) := by
  rw [weightedTmul_algebraMap, eulerWeight, map_mul, map_mul, map_mul, map_pow, map_pow, weightedEuler_torus]
  simp only [map_intCast]

/-- On a doubly bounded object, the weight contributes its degree power times the bounded evaluation. -/
theorem evalW_of_doublyBounded [Module.Free Rloc C] (W : GammaWeight C) (hW : W.AgreesOnBounded)
    {n : ℕ} (X : LabelledRVObject Λ.toGammaGroundDefSet n) (hX : IsTotallyFinite X) (hB : X.doublyBounded) :
    evalW W X hX = (W.u ^ n) ⊗ₜ[Rloc] algebraMap (RelRES Λ) (RelRES.Localized Λ) (evalB X hX) := by
  let D := (exists_relativeDecomposition Λ X hX).some
  rw [evalW_eq _ _ D, evalB_eq hX D, map_sum, TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let P := D.pieces i
  by_cases hP : P.residue.obj.domain.carrier.Nonempty
  · rw [show W.w _ P.gamma = algebraMap Rloc C (GammaWeight.bounded.w _ P.gamma) from
      hW _ (weightedPiece_bounded P hB hP), GammaWeight.bounded_w]
    exact weightedTmul_euler _ .bounded P.gamma _
  · have h : RelRES.classOf P.residueFamily = 0 :=
      RelRES.class_empty _ (Set.not_nonempty_iff_eq_empty.mp hP)
    rw [show RelRES.classOf (D.pieces i).residueFamily = 0 from h, mul_zero, map_zero,
      TensorProduct.tmul_zero, TensorProduct.tmul_zero]

/-- The bounded Gamma weight recovers the bounded evaluation in localized residue coefficients. -/
theorem evalW_bounded {n : ℕ} (X : LabelledRVObject Λ.toGammaGroundDefSet n) (hX : IsTotallyFinite X) :
    evalW GammaWeight.bounded X hX = (1 : Rloc) ⊗ₜ[Rloc]
      algebraMap (RelRES Λ) (RelRES.Localized Λ) (evalB X hX) := by
  let D := (exists_relativeDecomposition Λ X hX).some
  rw [evalW_eq _ _ D, evalB_eq hX D, map_sum, TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show GammaWeight.bounded.u = 1 from rfl, one_pow, GammaWeight.bounded_w]
  simpa only [Algebra.algebraMap_self_apply] using
    weightedTmul_euler (1 : Rloc) .bounded (D.pieces i).gamma (RelRES.classOf (D.pieces i).residueFamily)

/-- In degree zero every value group factor is finite and all weights give the same evaluation. -/
theorem evalW_degreeZero [Module.Free Rloc C] (W : GammaWeight C)
    (X : LabelledRVObject Λ.toGammaGroundDefSet 0) (hX : IsTotallyFinite X) :
    evalW W X hX = (1 : C) ⊗ₜ[Rloc] algebraMap (RelRES Λ) (RelRES.Localized Λ) (evalB X hX) := by
  let D := (exists_relativeDecomposition Λ X hX).some
  rw [evalW_eq _ _ D, evalB_eq hX D, map_sum, TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let P := D.pieces i
  have hzero : P.freeArity = 0 := Nat.eq_zero_of_le_zero P.freeArity_le
  have hf : P.gamma.carrier.Finite := Set.Subsingleton.finite
    (fun a _ b _ => funext (fun j => (Fin.cast hzero j).elim0))
  have hw : W.w _ P.gamma = algebraMap Rloc C (GammaWeight.bounded.w _ P.gamma) := by
    simp only [GammaWeight.w, W.points P.gamma hf, GammaWeight.bounded.points P.gamma hf,
      map_mul, map_natCast, map_pow, map_sub, map_one, Algebra.algebraMap_self_apply]
  rw [pow_zero, hw, GammaWeight.bounded_w]
  exact weightedTmul_euler (1 : C) .bounded P.gamma _

/-- The geometric Gamma weight recovers the geometric evaluation in localized residue coefficients. -/
theorem evalW_geometric {n : ℕ} (X : LabelledRVObject Λ.toGammaGroundDefSet n) (hX : IsTotallyFinite X) :
    evalW GammaWeight.geometric X hX = (1 : Rloc) ⊗ₜ[Rloc] evalG X hX := by
  let D := (exists_relativeDecomposition Λ X hX).some
  rw [evalW_eq _ _ D, evalG_eq hX D]
  let z := algebraMap (RelRES Λ) (RelRES.Localized Λ) (∑ i : Fin D.size,
    eulerWeight Λ .geometric _ (D.pieces i).gamma * RelRES.classOf (D.pieces i).residueFamily)
  calc
    _ = ((↑(Lunit⁻¹) : Rloc) ^ n) ⊗ₜ[Rloc] z := by
      dsimp only [z]
      rw [map_sum, TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show GammaWeight.geometric.u = (↑(Lunit⁻¹) : Rloc) from rfl, GammaWeight.geometric_w]
      simpa only [Algebra.algebraMap_self_apply] using
        weightedTmul_euler ((↑(Lunit⁻¹) : Rloc) ^ n) .geometric (D.pieces i).gamma
          (RelRES.classOf (D.pieces i).residueFamily)
    _ = _ := by
      rw [← weightedEuler_invAffine, ← map_pow]
      simpa only [Algebra.algebraMap_self_apply, one_mul] using
        weightedTmul_algebraMap (1 : Rloc) ((↑(Lunit⁻¹) : Rloc) ^ n) z

private theorem weightedInverseDegree_eq (W : GammaWeight Rloc) (v : Rlocˣ) (hv : W.u = v) :
    weightedInverseDegree (Λ := Λ) W = (↑(v⁻¹) ^ e : Rloc) ⊗ₜ[Rloc] (1 : RelRES.Localized Λ) := by
  have he : W.u_unit.unit = v := Units.ext (W.u_unit.unit_spec.trans hv)
  rw [weightedInverseDegree, he]

/-- The weighted quotient evaluation for the bounded weight is the localized bounded evaluation. -/
theorem evalWMod_bounded (x : KLabelledRVModP Λ.toGammaGroundDefSet) :
    evalWMod GammaWeight.bounded x = (1 : Rloc) ⊗ₜ[Rloc]
      algebraMap (RelRES Λ) (RelRES.Localized Λ) (evalBMod Λ x) := by
  have h : evalWMod GammaWeight.bounded =
      ((TensorProduct.mk Rloc Rloc (RelRES.Localized Λ) 1).toAddMonoidHom).comp
        ((algebraMap (RelRES Λ) (RelRES.Localized Λ)).toAddMonoidHom.comp (evalBMod Λ)) := by
    apply kLabelledRVModP_addHom_ext
    intro n X
    change evalWMod GammaWeight.bounded (labelledClass X) = (1 : Rloc) ⊗ₜ[Rloc]
      algebraMap (RelRES Λ) (RelRES.Localized Λ) (evalBMod Λ (labelledClass X))
    rw [evalWMod, evalWeightedMod_labelledClass, evalBMod_labelledClass,
      ← evalW, evalW_bounded, weightedInverseDegree_eq GammaWeight.bounded 1 rfl]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  exact DFunLike.congr_fun h x

/-- The weighted quotient evaluation for the geometric weight is the geometric evaluation. -/
theorem evalWMod_geometric (x : KLabelledRVModP Λ.toGammaGroundDefSet) :
    evalWMod GammaWeight.geometric x = (1 : Rloc) ⊗ₜ[Rloc] evalGMod Λ x := by
  have h : evalWMod GammaWeight.geometric =
      ((TensorProduct.mk Rloc Rloc (RelRES.Localized Λ) 1).toAddMonoidHom).comp (evalGMod Λ) := by
    apply kLabelledRVModP_addHom_ext
    intro n X
    change evalWMod GammaWeight.geometric (labelledClass X) = (1 : Rloc) ⊗ₜ[Rloc] evalGMod Λ (labelledClass X)
    rw [evalWMod, evalWeightedMod_labelledClass, evalGMod_labelledClass,
      ← evalW, evalW_geometric, weightedInverseDegree_eq GammaWeight.geometric Lunit⁻¹ rfl,
      inv_inv, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← weightedEuler_affine, ← map_pow]
    simpa only [Algebra.algebraMap_self_apply, one_mul] using
      weightedTmul_algebraMap (1 : Rloc) ((Lunit : Rloc) ^ e) (evalG (augment X) (augment_isTotallyFinite X))
  exact DFunLike.congr_fun h x

/-- A doubly bounded representative contributes its degree power times the bounded volume. -/
theorem labelledVolW_of_doublyBounded [Module.Free Rloc C] (W : GammaWeight C) (hW : W.AgreesOnBounded)
    (A : LabelledVFObject Λ.toGammaGroundDefSet) {n : ℕ} (X : LabelledRVObject Λ.toGammaGroundDefSet n)
    (hX : IsTotallyFinite X) (hB : X.doublyBounded) (hIntegral : integral A = labelledClass X) :
    labelledVolW W A = W.u ^ n • ((1 : C) ⊗ₜ[Rloc] RS.ofK0 (labelSpace e) (labelledVolB A)) := by
  rw [labelledVolW, labelledVolB, hIntegral, evalWMod_labelledClass_of_totallyFinite _ X hX,
    evalBMod_labelledClass_of_totallyFinite X hX, evalW_of_doublyBounded W hW X hX hB]
  change (W.u ^ n) ⊗ₜ[Rloc] RelRES.realizeLocalized Λ (algebraMap _ _ (evalB X hX)) =
    W.u ^ n • ((1 : C) ⊗ₜ[Rloc] RS.ofK0 (labelSpace e) (RelRES.realize Λ (evalB X hX)))
  rw [RelRES.realizeLocalized_algebraMap, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The bounded weight gives the localized bounded volume in the left unit tensor product. -/
theorem labelledVolW_bounded (A : LabelledVFObject Λ.toGammaGroundDefSet) :
    labelledVolW GammaWeight.bounded A = (1 : Rloc) ⊗ₜ[Rloc] RS.ofK0 (labelSpace e) (labelledVolB A) := by
  rw [labelledVolW, labelledVolB, evalWMod_bounded]
  change (1 : Rloc) ⊗ₜ[Rloc] RelRES.realizeLocalized Λ (algebraMap _ _ (evalBMod Λ (integral A))) = _
  rw [RelRES.realizeLocalized_algebraMap]

/-- The geometric weight gives the geometric volume in the left unit tensor product. -/
theorem labelledVolW_geometric (A : LabelledVFObject Λ.toGammaGroundDefSet) :
    labelledVolW GammaWeight.geometric A = (1 : Rloc) ⊗ₜ[Rloc] labelledVolG A := by
  rw [labelledVolW, labelledVolG, evalWMod_geometric]
  rfl

end WeightedComparison

section WeightedProductRealization

variable {e' : ℕ} {Λ' : ResidueLabels e'}

private theorem realizeWeightedProduct
    (f : RelRES.Localized Λ →ₐ[Rloc] RelRES.Localized (residueLabelProduct Λ Λ'))
    (g : RelRES.Localized Λ' →ₐ[Rloc] RelRES.Localized (residueLabelProduct Λ Λ'))
    (hfg : ∀ a b, f a * g b = RelRES.localizedExternalProduct a b)
    (x : C ⊗[Rloc] RelRES.Localized Λ) (y : C ⊗[Rloc] RelRES.Localized Λ') :
    (RelRES.realizeLocalizedLinear (residueLabelProduct Λ Λ')).lTensor C
      (Algebra.TensorProduct.map (AlgHom.id Rloc C) f x *
        Algebra.TensorProduct.map (AlgHom.id Rloc C) g y) =
      (RS.push (labelSpaceProductMap e e')).lTensor C
        (RS.weightedExtProd (labelSpace e) (labelSpace e')
          ((RelRES.realizeLocalizedLinear Λ).lTensor C x)
          ((RelRES.realizeLocalizedLinear Λ').lTensor C y)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | tmul b v =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, hfg]
      simp only [LinearMap.lTensor_tmul, RS.weightedExtProd_tmul]
      exact congrArg (fun z => (a * b) ⊗ₜ[Rloc] z) (RelRES.realizeLocalized_externalProduct u v)
    | add u v hu hv =>
      simp only [map_add, mul_add, hu, hv]
  | add u v hu hv =>
    simp only [map_add, add_mul, LinearMap.add_apply, hu, hv]

end WeightedProductRealization

section WeightedProductGerm

open DiamondIntegral.Section4.Section3RVClassCuts (ordinaryClass)

variable [Module.Free Rloc C]

private theorem germ_evalWMod_labelledClass (W : GammaWeight C) {k : ℕ}
    (X : LabelledRVObject Λ.toGammaGroundDefSet k) (r : Λ) :
    weightedResidueGerm r (evalWMod W (labelledClass X)) =
      ((W.u ^ k) ⊗ₜ[Rloc] (1 : RelRES.LocalizedGerm r)) *
        weightedAbsoluteAtRow W r (ordinaryClass (row r X)) := by
  rw [evalWMod, evalWeightedMod_labelledClass, map_mul, germ_evalWeightedFinite]
  have hb := weighted_bijection (weightedAbsoluteAtRow W r) (weightedAbsoluteAtRow_point W r) _ _
    (nativeRVObjectUnderlyingIso (GammaGroundBijection.ofCarrierEq rfl :
      GammaGroundBijection (row r (augment X)).domain (row r X).domain))
  rw [hb, ← mul_assoc]
  congr 1
  unfold weightedInverseDegree
  rw [weightedResidueGerm, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, pow_add]
  congr 1
  have hu : (↑(W.u_unit.unit⁻¹) : C) * W.u = 1 := W.u_unit.unit.inv_mul
  rw [mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

end WeightedProductGerm

section WeightedProductEvaluation

open DiamondIntegral.Section4.Section3RVClassCuts (ordinaryClass)
open private eq_of_pair_localizedGerms productLeftLoc productRightLoc productLeft_affine productRight_affine
  productLeft productRight leftRESDefinable rightRESDefinable localizedFactor_germ germ_productLeft
  germ_productRight productRowLeft productRowRight ordinaryClass_row_product
  packResidueLabels_surjective evaluation_externalProduct from MotivicDualitySection2.LabelledVolume

variable {e' : ℕ} {Λ' : ResidueLabels e'}

private def weightedProductLeft (Λ : ResidueLabels e) (Λ' : ResidueLabels e') :
    RelRES.Localized Λ →ₐ[Rloc] RelRES.Localized (residueLabelProduct Λ Λ') where
  __ := productLeftLoc Λ Λ'
  commutes' a := by
    apply eq_of_pair_localizedGerms
    intro r s
    let t := packResidueLabels r s
    let p := weightedGermTransfer r t (leftRESDefinable r s)
    change RelRES.localizedGerm t (productLeftLoc Λ Λ' (algebraMap Rloc _ a)) =
      RelRES.localizedGerm t (algebraMap Rloc _ a)
    rw [localizedFactor_germ r t (leftRESDefinable r s) productLeft (productLeft_affine Λ Λ')
      (germ_productLeft r s)]
    change p (algebraMap Rloc (RelRES.LocalizedGerm r) a) =
      algebraMap Rloc (RelRES.LocalizedGerm t) a
    exact p.commutes a

private def weightedProductRight (Λ : ResidueLabels e) (Λ' : ResidueLabels e') :
    RelRES.Localized Λ' →ₐ[Rloc] RelRES.Localized (residueLabelProduct Λ Λ') where
  __ := productRightLoc Λ Λ'
  commutes' a := by
    apply eq_of_pair_localizedGerms
    intro r s
    let t := packResidueLabels r s
    let p := weightedGermTransfer s t (rightRESDefinable r s)
    change RelRES.localizedGerm t (productRightLoc Λ Λ' (algebraMap Rloc _ a)) =
      RelRES.localizedGerm t (algebraMap Rloc _ a)
    rw [localizedFactor_germ s t (rightRESDefinable r s) productRight (productRight_affine Λ Λ')
      (germ_productRight r s)]
    change p (algebraMap Rloc (RelRES.LocalizedGerm s) a) =
      algebraMap Rloc (RelRES.LocalizedGerm t) a
    exact p.commutes a

private theorem weightedProductLeft_germ (r : Λ) (s : Λ') (x : C ⊗[Rloc] RelRES.Localized Λ) :
    weightedResidueGerm (packResidueLabels r s)
      (Algebra.TensorProduct.map (AlgHom.id Rloc C) (weightedProductLeft Λ Λ') x) =
      Algebra.TensorProduct.map (AlgHom.id Rloc C)
        (weightedGermTransfer r (packResidueLabels r s) (leftRESDefinable r s))
        (weightedResidueGerm r x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c z =>
    simp only [weightedResidueGerm, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    congr 1
    exact localizedFactor_germ r _ (leftRESDefinable r s) productLeft (productLeft_affine Λ Λ')
      (germ_productLeft r s) z
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem weightedProductRight_germ (r : Λ) (s : Λ') (x : C ⊗[Rloc] RelRES.Localized Λ') :
    weightedResidueGerm (packResidueLabels r s)
      (Algebra.TensorProduct.map (AlgHom.id Rloc C) (weightedProductRight Λ Λ') x) =
      Algebra.TensorProduct.map (AlgHom.id Rloc C)
        (weightedGermTransfer s (packResidueLabels r s) (rightRESDefinable r s))
        (weightedResidueGerm s x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c z =>
    simp only [weightedResidueGerm, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    congr 1
    exact localizedFactor_germ s _ (rightRESDefinable r s) productRight (productRight_affine Λ Λ')
      (germ_productRight r s) z
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable [Module.Free Rloc C]

set_option maxHeartbeats 800000 in
private theorem evalWMod_externalProduct (W : GammaWeight C)
    (x : KLabelledRVModP Λ.toGammaGroundDefSet) (y : KLabelledRVModP Λ'.toGammaGroundDefSet) :
    evalWMod W (Λ := residueLabelProduct Λ Λ') (externalProduct _ _ x y) =
      Algebra.TensorProduct.map (AlgHom.id Rloc C) (weightedProductLeft Λ Λ') (evalWMod W x) *
      Algebra.TensorProduct.map (AlgHom.id Rloc C) (weightedProductRight Λ Λ') (evalWMod W y) := by
  apply evaluation_externalProduct (evalWMod W (Λ := residueLabelProduct Λ Λ'))
    ((Algebra.TensorProduct.map (AlgHom.id Rloc C) (weightedProductLeft Λ Λ')).toAddMonoidHom.comp (evalWMod W))
    ((Algebra.TensorProduct.map (AlgHom.id Rloc C) (weightedProductRight Λ Λ')).toAddMonoidHom.comp (evalWMod W))
  intro n m X Y
  apply weighted_eq_of_germs
  intro t
  obtain ⟨r, s, rfl⟩ := packResidueLabels_surjective t
  rw [externalProduct_class]
  let Z : LabelledRVObject (residueLabelProduct Λ Λ').toGammaGroundDefSet (n + m) := X.product Y
  change weightedResidueGerm (packResidueLabels r s) (evalWMod W (labelledClass Z)) = _
  rw [germ_evalWMod_labelledClass W Z, show ordinaryClass (row (packResidueLabels r s) Z) = _ from
    ordinaryClass_row_product X Y r s]
  change _ = weightedResidueGerm (packResidueLabels r s)
    (Algebra.TensorProduct.map (AlgHom.id Rloc C) (weightedProductLeft Λ Λ') (evalWMod W (labelledClass X)) *
      Algebra.TensorProduct.map (AlgHom.id Rloc C) (weightedProductRight Λ Λ') (evalWMod W (labelledClass Y)))
  rw [map_mul, map_mul, weightedProductLeft_germ, weightedProductRight_germ,
    germ_evalWMod_labelledClass, germ_evalWMod_labelledClass,
    weightedAbsoluteAtRow_transfer r _ (leftRESDefinable r s) W _ (weightedGermTransfer_coeff r _ _)
      (row r X) (productRowLeft X r s) (GammaGroundBijection.ofCarrierEq rfl),
    weightedAbsoluteAtRow_transfer s _ (rightRESDefinable r s) W _ (weightedGermTransfer_coeff s _ _)
      (row s Y) (productRowRight Y r s) (GammaGroundBijection.ofCarrierEq rfl)]
  simp only [map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, pow_add]
  let E := RelRES.LocalizedGerm (packResidueLabels r s)
  have hp : ((W.u ^ n) ⊗ₜ[Rloc] (1 : E)) * ((W.u ^ m) ⊗ₜ[Rloc] (1 : E)) =
      (W.u ^ n * W.u ^ m) ⊗ₜ[Rloc] (1 : E) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [← hp]
  ac_rfl

/-- Weighted volume takes a product to the external product over the packed label space. -/
theorem labelledVolW_product (W : GammaWeight C)
    (A : LabelledVFObject Λ.toGammaGroundDefSet) (B : LabelledVFObject Λ'.toGammaGroundDefSet) :
    labelledVolW W (Λ := residueLabelProduct Λ Λ') (A.product B) =
      (RS.push (labelSpaceProductMap e e')).lTensor C
        (RS.weightedExtProd (labelSpace e) (labelSpace e') (labelledVolW W A) (labelledVolW W B)) := by
  rw [labelledVolW, integral_product, evalWMod_externalProduct]
  exact realizeWeightedProduct (weightedProductLeft Λ Λ') (weightedProductRight Λ Λ')
    (fun _ _ => rfl) _ _

end WeightedProductEvaluation

end MotivicDuality.Section2.Labelled
