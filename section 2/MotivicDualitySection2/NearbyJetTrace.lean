import MotivicDualitySection2.NearbyTubeStrata
import MotivicDualitySection2.NearbyArcsIndependence
import «section 8».MilnorSmoothJets
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Initial truncation of the strata of the nearby tube

The adapted coordinate projection identifies the initial trace with the labelled jet locus.
Henselian lifting compares these loci over the varying residue centre. Adding their relative
classes gives the arc class normalized by one inverse affine-line class per retained positive degree.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory
open FirstOrder FirstOrder.Language
open scoped AlgebraicGeometry BigOperators
open DiamondIntegral.Section2 (rv vfValue)
open DiamondIntegral.Section3 DiamondIntegral.Section5 EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Milnor (piV)
open DiamondIntegral.Section8.GammaCells (qpow)
open DiamondIntegral.Section8.PuiseuxValues (uniformizerValue)
open DiamondIntegral.Section8.Hm DiamondIntegral.Section8.Truncation
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section4
open Labelled

local instance nearbyJetTraceStructure : LRV.Structure Carrier := canonicalInterpret
local instance nearbyJetTraceModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

namespace NearbyTubeStratification

open private nearbyStratumPoint_coords nearbyStratumProjection_unit from MotivicDualitySection2.NearbyTube
open private domain_subset_integral from MotivicDualitySection2.NearbyTubeStrata
open private nearbyStrata_eRV_value_zero from MotivicDualitySection2.NearbyTubeStrata

variable {X : Object} {hX : TrivialAction X} {f : Γ(X.scheme, ⊤)}
variable {a : AffineCoordinates X} {c : ResidueChart (nearbyZero hX f)}
variable {hc : c.cover = nearbyZeroCoordinates hX f a} {d : ℕ} {j : c.pres.index}
variable (T : NearbyTubeStratification hX f a c hc d j)
variable (k : NearbyTubeStratumIndex hX f a c hc d j)

private abbrev trace := strace ambient 0 (T.diamond k).carrier

private theorem mem_trace (p : (Fin d → Ser) × (Fin (T.diamond k).labels → RV)) :
    p ∈ mixedSet (trace T k) ↔ ePoint ambient p ∈ (T.diamond k).carrier.carrier := by
  rw [mem_strace, unscaleP_zero]

/-- A concrete point of the initial trace records a tube point's selected coordinates and residues. -/
private theorem mem_jetTrace_iff (p : (Fin d → Ser) × (Fin (T.diamond k).labels → RV)) :
    p ∈ mixedSet (trace T k) ↔
      ∃ z : T.domain k, ePoint ambient p = ((T.toDiamond k).map z).val := by
  rw [mem_trace]
  constructor
  · intro hp
    obtain ⟨z, hz⟩ := (T.toDiamond k).bijective.surjective ⟨ePoint ambient p, hp⟩
    exact ⟨z, (congrArg Subtype.val hz).symm⟩
  · rintro ⟨z, hz⟩
    rw [hz]
    exact ((T.toDiamond k).map z).property

/-- The integral point of a stratum has the specified leading term of the function. -/
private theorem point_function_rv (z : T.domain k) :
    rv 𝕌 (nearbyFunctionValue f a _ (T.point k z).val (T.point k z).property : VFU) =
      rv 𝕌 twistUniformizer := by
  obtain ⟨x, hx, _, hf, he⟩ := (nearbyTube_mem_iff hX f a c hc j z.val).mp z.property.1
  have hp : T.point k z = ⟨x, hx⟩ :=
    (a.integralPointsEquiv _).symm_apply_eq.mpr (Subtype.ext he.symm)
  rw [hp]
  exact hf

/-- An integral chart point with the prescribed centre and leading term gives a member of the stratum. -/
private def domainOfPoint (x : X.Points 𝒪U) (hx : a.InChart (nearbyTubeChart hX f a c hc j) x)
    (hcentre : x.closedImage ∈ T.centres k)
    (hf : rv 𝕌 (nearbyFunctionValue f a _ x hx : VFU) = rv 𝕌 twistUniformizer) : T.domain k :=
  ⟨(a.integralPointsEquiv _ ⟨x, hx⟩).val, (nearbyTube_mem_iff hX f a c hc j _).mpr
    ⟨x, hx, (T.subset k hcentre).1.1, hf, rfl⟩,
    (a.integralPointsEquiv_mem_integralReductionPoints _ _ _ ⟨x, hx⟩).mpr hcentre⟩

/-- Passing from an integral point to its stratum tuple and back recovers the point. -/
private theorem point_domainOfPoint (x : X.Points 𝒪U) (hx : a.InChart (nearbyTubeChart hX f a c hc j) x)
    (hcentre : x.closedImage ∈ T.centres k)
    (hf : rv 𝕌 (nearbyFunctionValue f a _ x hx : VFU) = rv 𝕌 twistUniformizer) :
    T.point k (T.domainOfPoint k x hx hcentre hf) = ⟨x, hx⟩ :=
  (a.integralPointsEquiv _).symm_apply_apply _

/-- Truncating through order (m) preserves membership in the stratum at fixed centre and label. -/
private theorem jetTrace_invariant (m : ℕ+) :
    Invariant m (bOne (d := d) m) (mixedSet (trace T k)) := by
  apply invariant_strace
  intro p hp y hy
  apply (T.graph_congruent k p.2 p.1 y ?_).mp hp
  intro i
  have hi := hy i
  rw [show rad ambient m (bOne (d := d) m) 0 i = piV ambient by
    simp only [rad, bOne, lev_self, Nat.cast_zero, sub_zero, qpow_one'] ] at hi
  exact hi

/-- Both the centre block and the residue-label block have value zero. -/
private theorem jetTrace_values_zero (p : (Fin d → Ser) × (Fin (T.diamond k).labels → RV))
    (hp : p ∈ mixedSet (trace T k)) (l : Fin (T.diamond k).labels) :
    PuiseuxOriginal.value (p.2 l) = 0 := by
  have h := (mem_trace T k p).mp hp
  rw [T.diamond_carrier] at h
  obtain ⟨z, hz⟩ := h
  apply nearbyStrata_eRV_value_zero
  change Values.vrv ((ePoint ambient p).2 l) = 1
  rw [← congrArg Prod.snd hz]
  change Values.vrv (Fin.append (fun r => rv 𝕌 (z.val.1 (T.centreIndices k r).val))
    ((T.source k).h z).val l) = 1
  refine Fin.addCases (fun s => ?_) (fun s => ?_) l
  · rw [Fin.append_left]
    exact nearbyStratumProjection_unit a _ k.1 k.2 (T.domain k) (domain_subset_integral T k)
      (T.point_mem_zeroPattern k) z s
  · rw [Fin.append_right]
    exact (c.labels j).value_one _ ((T.source k).h z).property s

/-- The zero RV pattern covers the initial trace. -/
private theorem jetTrace_covers (m : ℕ+) :
    Covers m {0} (mixedSet (trace T k)) := by
  intro p hp _ _
  refine ⟨0, Finset.mem_singleton_self _, fun l => ?_⟩
  have hv := T.jetTrace_values_zero k p hp l
  rcases he : p.2 l with _ | u
  · exact Or.inl rfl
  · rw [he] at hv
    change ((Multiplicative.toAdd u.1 : ℚ) : WithTop ℚ) = (0 : WithTop ℚ) at hv
    have hu : u.1 = Multiplicative.ofAdd 0 := WithTop.coe_injective hv
    exact Or.inr ⟨u.2, by
      simp only [Pi.zero_apply, zlev, Int.cast_zero, zero_div]
      exact congrArg some (Prod.ext hu rfl)⟩

/-- All RV coordinates of the initial trace are nonzero. -/
private theorem jetTrace_labelsNonzero : LabelsNonzero (mixedSet (trace T k)) := by
  intro p hp l hl
  have hv := T.jetTrace_values_zero k p hp l
  rw [hl] at hv
  exact WithTop.top_ne_coe (α := ℚ) hv

/-- The valued-field coordinates of the initial trace are integral. -/
private theorem jetTrace_integral (m : ℕ+) : RationalIntegral m (mixedSet (trace T k)) := by
  intro p hp _ l
  have h := (mem_trace T k p).mp hp
  rw [T.diamond_carrier] at h
  obtain ⟨z, hz⟩ := h
  intro q hq
  have hv : (1 : Values.GammaTop (M := 𝕌)) ≤ Values.vfValueHom (eVF ambient (p.1 l)) := by
    change (1 : Values.GammaTop (M := 𝕌)) ≤ vfValue ((ePoint ambient p).1 l)
    rw [← congrFun (congrArg Prod.fst hz) l]
    change (1 : Values.GammaTop (M := 𝕌)) ≤ vfValue (z.val.1 (k.1 l))
    rw [← nearbyStratumPoint_coords a _ (T.domain k) (domain_subset_integral T k) z (k.1 l)]
    exact (mem_𝒪U_iff _).mp (a.coords _ (T.point k z).val (T.point k z).property (k.1 l)).property
  have hr : (qpow (uniformizerValue ambient) q).val < (1 : Values.GammaTop (M := 𝕌)) := by
    have hqv := (qpow_lt_iff ambient).mpr hq
    rw [qpow_zero'] at hqv
    exact hqv
  have hord := (lt_value_eVF_iff ambient q (p.1 l)).mp (hr.trans_le hv)
  exact (lt_ordS_iff _ q).mp hord q le_rfl

/-- The coefficient object of the initial trace with the centre and label blocks retained. -/
def jetTraceObject (m : ℕ+) : DiagonalConstructible.Object :=
  truncObject m (bOne (d := d) m) 0 (strace_definableOver ambient 0 (T.diamond k).carrier)
    (εt (bOne (d := d) m) (T.diamond k).labels)

/-- The residue labels in the coefficient object have trivial reparametrization weights. -/
private theorem jetTraceObject_label_weights (m : ℕ+) (l : Fin (c.dim j)) :
    (T.jetTraceObject k m).weights (εt (bOne (d := d) m) (T.diamond k).labels
      (Sum.inr (T.labelBlock k l))) = 0 :=
  truncObject_label_weights m (bOne (d := d) m) (strace_definableOver ambient 0 (T.diamond k).carrier)
    (label := Sum.inr ∘ T.labelBlock k)
    (stdWt_residueLabel m (bOne (d := d) m) (fun _ => rfl)) l

/-- Coefficient tuples represent the polynomial point through order `m` and its RV coordinates. -/
theorem mem_jetTraceObject_iff (m : ℕ+) (v : Fin (T.jetTraceObject k m).arity → ℂ) :
    v ∈ (T.jetTraceObject k m).domain ↔
      ∃ z : T.domain k,
        ePoint ambient
          (polyRep m (bOne (d := d) m) (v ∘ εt (bOne (d := d) m) (T.diamond k).labels ∘ Sum.inl),
           labelRep m 0 (v ∘ εt (bOne (d := d) m) (T.diamond k).labels ∘ Sum.inr)) =
        ((T.toDiamond k).map z).val := by
  unfold jetTraceObject
  rw [truncObject_domain]
  exact T.mem_jetTrace_iff k _

/-- The initial relative truncation is the coefficient class normalized by (md) affine lines. -/
theorem jetTrace_fullClassOver (m : ℕ+) :
    fullClassOver m (bOne (d := d) m) {0} (strace_definableOver ambient 0 (T.diamond k).carrier)
      (T.jetTrace_invariant k m) (T.jetTrace_covers k m) (Sum.inr ∘ T.labelBlock k) =
    Linv ((m : ℕ) * d) • RS.ofK0 (labelSpace (c.dim j))
      (labelCls (T.jetTraceObject k m)
        (εt (bOne (d := d) m) (T.diamond k).labels ∘ Sum.inr ∘ T.labelBlock k)
        (T.jetTraceObject_label_weights k m)) := by
  have hw : ∀ q ∈ ({0} : Finset (Fin (T.diamond k).labels → ℤ)), ∀ l,
      stdWt m (bOne (d := d) m) q ((Sum.inr ∘ T.labelBlock k) l) = 0 := by
    intro q hq
    rw [Finset.mem_singleton.mp hq]
    exact stdWt_residueLabel m (bOne (d := d) m) (fun _ => rfl)
  rw [fullClassOver_eq_sum _ _ _ _ _ _ (T.jetTrace_labelsNonzero k) _ hw]
  rw [Finset.sum_eq_single ⟨0, Finset.mem_singleton_self _⟩]
  · unfold truncClassOver jetTraceObject
    rw [show (∑ i : Fin d, bOne m i) = (m : ℕ) * d by simp [bOne, mul_comm] ]
  · intro q _ hq
    exact (hq (Subtype.ext (Finset.mem_singleton.mp q.property))).elim
  · simp

end NearbyTubeStratification

end MotivicDuality.Section2

namespace MotivicDuality.Section2

section NearbyJetArcPartition

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open scoped AlgebraicGeometry BigOperators

attribute [local instance] ImmersedPresentation.finite TubePresentation.fintype

open private ArcChartData ArcChartData.mk ArcChartData.ofPresentation ArcChartData.openImmersion ArcChartData.closedImmersion
  ArcChartData.relative ArcChartData.centre ArcChartData.relative_centre ArcChartData.transition
  centreClass centreClass_finset centreClass_refine centreClass_congr centreClass_overlap
  arcClass_eq_centreClass presentationCentres presentationCentres_constructible
  arcIndependence_constructibleCls_congr from MotivicDualitySection2.NearbyArcsIndependence
open private nearbyTubeCentres_subset nearbyFunctionPolynomial nearbyFunctionRestriction
  from MotivicDualitySection2.NearbyTube

attribute [local instance] ArcChartData.openImmersion ArcChartData.closedImmersion chartAlgebra

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))
variable (a : AffineCoordinates X)

private def nearbyJetArcChartObject (i : Fin a.m) : Object :=
  haveI _nearbyJetChartReduced : IsReduced X.scheme := X.reduced
  invariantImmersedObject X (a.affine i).fromSpec (hX.invariant _)

private def nearbyJetArcChartInclusion (i : Fin a.m) : Morphism (nearbyJetArcChartObject hX a i) X :=
  haveI _nearbyJetChartReduced : IsReduced X.scheme := X.reduced
  invariantImmersedInclusion X (a.affine i).fromSpec (hX.invariant _)

private def nearbyJetArcChartEmbedding (i : Fin a.m) :
    Morphism (nearbyJetArcChartObject hX a i) (labelSpace (a.n i)) where
  hom := Spec.map (CommRingCat.ofHom (a.polynomialMap i).toRingHom)
  overC := by
    change Spec.map (CommRingCat.ofHom (a.polynomialMap i).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin (a.n i)) ℂ))) =
      (a.affine i).fromSpec ≫ X.toC
    rw [← chartToC_spec X (a.affine i), ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact (a.polynomialMap i).comp_algebraMap
  equivariant η := by
    have h : TrivialAction (nearbyJetArcChartObject hX a i) := by
      intro ε
      apply Aut.ext
      apply CategoryTheory.Iso.ext
      let nearbyJetArcChartMono : Mono (nearbyJetArcChartInclusion hX a i).hom :=
        inferInstanceAs (Mono (a.affine i).fromSpec)
      apply (cancel_mono (nearbyJetArcChartInclusion hX a i).hom).mp
      rw [(nearbyJetArcChartInclusion hX a i).equivariant ε, hX ε]
      simp
    rw [h η, labelSpace_trivial _ η]
    simp

private theorem nearbyJetArcChartEmbedding_closed (i : Fin a.m) :
    IsClosedImmersion (nearbyJetArcChartEmbedding hX a i).hom :=
  IsClosedImmersion.spec_of_surjective _ (a.polynomialMap_surjective i)

private theorem nearbyJetArcChart_represents (i : Fin a.m) :
    arcPullback (nearbyJetArcChartEmbedding hX a i) (nearbyFunctionPolynomial f a i) =
      (nearbyJetArcChartInclusion hX a i).hom.appTop f := by
  change ((Scheme.ΓSpecIso _).inv ≫
      (Spec.map (CommRingCat.ofHom (a.polynomialMap i).toRingHom)).appTop)
      (nearbyFunctionPolynomial f a i) = (a.affine i).fromSpec.appTop f
  rw [← Scheme.ΓSpecIso_inv_naturality]
  have h := (a.polynomialMap_surjective i (nearbyFunctionRestriction f a i)).choose_spec
  change a.polynomialMap i (nearbyFunctionPolynomial f a i) = _ at h
  rw [CommRingCat.comp_apply]
  change (Scheme.ΓSpecIso _).inv (a.polynomialMap i (nearbyFunctionPolynomial f a i)) = _
  rw [h]
  have h' := congrArg Scheme.Hom.appTop ((a.affine i).fromSpec_toSpecΓ)
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop] at h'
  have he : (a.affine i).fromSpec.appTop =
      X.scheme.presheaf.map (homOfLE (le_top : a.U i ≤ ⊤)).op ≫ (Scheme.ΓSpecIso _).inv := by
    apply (cancel_mono (Scheme.ΓSpecIso _).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_epi (Scheme.ΓSpecIso _).hom).mp
    rw [← Category.assoc, h', Scheme.ΓSpecIso_naturality]
  rw [he]
  rfl

private def nearbyJetArcChart (i : Fin a.m) : ArcChartData X f :=
  @ArcChartData.mk X f (nearbyJetArcChartObject hX a i) (nearbyJetArcChartInclusion hX a i)
    (inferInstanceAs (IsOpenImmersion (a.affine i).fromSpec)) (a.n i)
    (nearbyJetArcChartEmbedding hX a i) (nearbyJetArcChartEmbedding_closed hX a i)
    (nearbyFunctionPolynomial f a i) (nearbyJetArcChart_represents hX f a i)

open private arcAffine_aeval_spec from MotivicDualitySection2.NearbyArcs

private theorem nearbyJetArc_inChart {R : Type} [CommRing R] [Algebra ℂ R]
    (i : Fin a.m) (x : (nearbyJetArcChartObject hX a i).Points R) :
    a.InChart i (x.map (nearbyJetArcChartInclusion hX a i)) := by
  rintro _ ⟨z, rfl⟩
  change (a.affine i).fromSpec (x.hom z) ∈ a.U i
  exact (IsAffineOpen.range_fromSpec (a.affine i)).le ⟨x.hom z, rfl⟩

private theorem nearbyJetArc_chartLift {R : Type} [CommRing R] [Algebra ℂ R]
    (i : Fin a.m) (x : X.Points R) (hx : a.InChart i x) :
    ∃ y : (nearbyJetArcChartObject hX a i).Points R, y.map (nearbyJetArcChartInclusion hX a i) = x := by
  let u := nearbyJetArcChartInclusion hX a i
  let y := Spec.map (CommRingCat.ofHom (a.eval i x hx).toRingHom)
  have hy : y ≫ u.hom = x.hom := a.eval_spec i x hx
  refine ⟨⟨y, ?_⟩, Object.Points.ext hy⟩
  rw [← u.overC, ← Category.assoc, hy, x.overC]

private theorem nearbyJetArc_chartCoords {R : Type} [CommRing R] [Algebra ℂ R]
    (i : Fin a.m) (y : (nearbyJetArcChartObject hX a i).Points R) :
    a.coords i (y.map (nearbyJetArcChartInclusion hX a i)) (nearbyJetArc_inChart hX a i y) =
      affinePointsEquiv 0 R (y.map (nearbyJetArcChartEmbedding hX a i)) := by
  let x := y.map (nearbyJetArcChartInclusion hX a i)
  have hx := nearbyJetArc_inChart hX a i y
  let e := nearbyJetArcChartEmbedding hX a i
  have hy : Spec.map (CommRingCat.ofHom (a.eval i x hx).toRingHom) = y.hom := by
    apply (cancel_mono (a.affine i).fromSpec).mp
    exact a.eval_spec i x hx
  have hmap := arcAffine_aeval_spec (y.map e)
  have he : MvPolynomial.aeval (R := ℂ) (affinePointsEquiv 0 R (y.map e)) =
      (a.eval i x hx).comp (a.polynomialMap i) := by
    apply specMapAlgHom_injective
    change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ)
      (affinePointsEquiv 0 R (y.map e))).toRingHom) = _
    refine hmap.trans ?_
    change y.hom ≫ e.hom = Spec.map (CommRingCat.ofHom
      (((a.eval i x hx).comp (a.polynomialMap i)).toRingHom))
    rw [specMapAlgHom_comp, hy]
    rfl
  funext l
  have h := AlgHom.congr_fun he (MvPolynomial.X l)
  rw [MvPolynomial.aeval_X, AlgHom.comp_apply, AffineCoordinates.polynomialMap, MvPolynomial.aeval_X] at h
  exact h.symm

variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a)
variable {d : ℕ}

private theorem nearbyJetArcChart_centre_subset (j : c.pres.index) :
    nearbyTubeCentres hX f c j ⊆ Set.range
      (nearbyJetArcChartInclusion hX a (nearbyTubeChart hX f a c hc j)).hom := by
  change nearbyTubeCentres hX f c j ⊆ Set.range (a.affine _).fromSpec
  rw [IsAffineOpen.range_fromSpec]
  exact nearbyTubeCentres_subset hX f a c hc j

/-- The arc class of one stratum, using the affine chart and function polynomial of its residue piece. -/
def nearbyJetArcStratumClass (T : ∀ j, NearbyTubeStratification hX f a c hc d j)
    (m : ℕ+) (j : c.pres.index) (k : NearbyTubeStratumIndex hX f a c hc d j) :
    K0 (nearbyZero hX f) :=
  let C := nearbyJetArcChart hX f a (nearbyTubeChart hX f a c hc j)
  centreClass (ArcChartData.relative C hX m) (ArcChartData.centre C m) ((T j).centres k)
    ((T j).constructible k) (hX.invariant _)

private theorem nearbyJetArcCentres_partition
    (T : ∀ j, NearbyTubeStratification hX f a c hc d j)
    (x : X.scheme) (hx : x ∉ X.scheme.basicOpen f) :
    ∃! p : Σ j, NearbyTubeStratumIndex hX f a c hc d j, x ∈ (T p.1).centres p.2 := by
  obtain ⟨j, hj, hj'⟩ := nearbyZero_existsUnique_piece hX f c x hx
  obtain ⟨k, hk, hk'⟩ := ((T j).partition x).mp hj
  refine ⟨⟨j, k⟩, hk, ?_⟩
  rintro ⟨l, t⟩ ht
  have e : l = j := hj' l ((T l).subset t ht).1.1
  subst l
  rw [hk' t ht]

private theorem nearbyJetArcCentre_zero (C : ArcChartData X f) (m : ℕ+)
    (z : (ArcChartData.relative C hX m).source.scheme) :
    (ArcChartData.centre C m).hom z ∉ X.scheme.basicOpen f := by
  change (ArcChartData.centre C m).hom z ∈ (↑(X.scheme.basicOpen f) : Set X.scheme)ᶜ
  rw [← nearbyZeroInclusion_range, ← ArcChartData.relative_centre C hX m, Scheme.Hom.comp_apply]
  exact Set.mem_range_self _

/-- The arc class is the sum of the arc classes with centres in the nearby tube strata. -/
theorem arcClass_eq_sum_nearbyJetArcStratumClass
    (T : ∀ j, NearbyTubeStratification hX f a c hc d j)
    (P : TubePresentation X) (hP : ∀ i j, P.b i j = 0) (g : ArcPolynomialRepresentatives P f)
    (m : ℕ+) :
    arcClass hX P hP f g m = ∑ j, ∑ k, nearbyJetArcStratumClass hX f a c hc T m j k := by
  let I := Σ j, NearbyTubeStratumIndex hX f a c hc d j
  let D (p : I) := (T p.1).centres p.2
  let hD (p : I) := (T p.1).constructible p.2
  let A := presentationCentres P
  let hA := presentationCentres_constructible P
  let C (i : P.ι) := ArcChartData.ofPresentation P hP g i
  let E (p : I) := nearbyJetArcChart hX f a (nearbyTubeChart hX f a c hc p.1)
  let B (i : P.ι) (p : I) := A i ∩ D p
  let hB (i : P.ι) (p : I) : IsConstructible (B i p) := (hA i).inter (hD p)
  let F (i : P.ι) (p : I) :=
    centreClass (ArcChartData.relative (C i) hX m) (ArcChartData.centre (C i) m) (B i p) (hB i p) (hX.invariant _)
  let G (i : P.ι) (p : I) :=
    centreClass (ArcChartData.relative (E p) hX m) (ArcChartData.centre (E p) m) (B i p) (hB i p) (hX.invariant _)
  calc
    arcClass hX P hP f g m =
        ∑ i, centreClass (ArcChartData.relative (C i) hX m) (ArcChartData.centre (C i) m) (A i) (hA i) (hX.invariant _) :=
      arcClass_eq_centreClass hX P hP g m
    _ = ∑ i, ∑ p, F i p := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine (arcIndependence_constructibleCls_congr (ArcChartData.relative (C i) hX m)
        (E := (ArcChartData.centre (C i) m).hom ⁻¹' (⋃ p ∈ (Finset.univ : Finset I), B i p)) ?_).trans
        (centreClass_finset (ArcChartData.relative (C i) hX m) (ArcChartData.centre (C i) m) Finset.univ (B i)
          (hB i) (fun _ => hX.invariant _) ?_)
      · ext z
        simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_univ, exists_const]
        change (ArcChartData.centre (C i) m).hom z ∈ A i ↔
          ∃ p : I, (ArcChartData.centre (C i) m).hom z ∈ A i ∩ D p
        constructor
        · intro hz
          obtain ⟨p, hp, _⟩ := nearbyJetArcCentres_partition hX f a c hc T _
            (nearbyJetArcCentre_zero hX f (C i) m z)
          exact ⟨p, hz, hp⟩
        · rintro ⟨p, hz, _⟩
          exact hz
      · intro p _ q _ hpq
        apply Set.disjoint_left.mpr
        intro z hz hq
        have hz' : z ∈ nearbyTubeCentres hX f c p.1 := ((T p.1).subset p.2 hz.2).1.1
        obtain ⟨w, hw⟩ := hz'
        have hzero : z ∉ X.scheme.basicOpen f := by
          have hr : z ∈ Set.range (nearbyZeroInclusion hX f).hom :=
            ⟨(c.pres.inclusion p.1).hom w, by simpa only [Scheme.Hom.comp_apply] using hw⟩
          rwa [nearbyZeroInclusion_range] at hr
        obtain ⟨r, _, hr⟩ := nearbyJetArcCentres_partition hX f a c hc T z hzero
        exact hpq ((hr p hz.2).trans (hr q hq.2).symm)
    _ = ∑ i, ∑ p, G i p := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
      exact centreClass_overlap hX (ArcChartData.transition (C i) (E p) m) (ArcChartData.transition (E p) (C i) m)
        (B i p) (hB i p)
        (fun _ hx => Set.image_subset_range _ _ hx.1)
        (fun _ hx => nearbyJetArcChart_centre_subset hX f a c hc p.1
          (((T p.1).subset p.2 hx.2).1.1))
    _ = ∑ p, ∑ i, G i p := Finset.sum_comm
    _ = ∑ p : I, nearbyJetArcStratumClass hX f a c hc T m p.1 p.2 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      refine (Finset.sum_congr rfl fun i _ => ?_).trans
        (centreClass_refine (ArcChartData.relative (E p) hX m) (ArcChartData.centre (E p) m)
          (D p) (hD p) (hX.invariant _) A hA (fun _ => hX.invariant _) P.partition).symm
      exact centreClass_congr (ArcChartData.relative (E p) hX m) (ArcChartData.centre (E p) m) (Set.inter_comm _ _)
    _ = _ := Fintype.sum_sigma ..

end NearbyJetArcPartition

section NearbyJetSeries

open AlgebraicGeometry CategoryTheory
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.PuiseuxValues (uniformizerValue)
open DiamondIntegral.Section8.GammaCells (qpow)
open DiamondIntegral.Section8.Hm DiamondIntegral.Section8.Truncation
open Labelled

local instance nearbyJetTraceSeriesStructure : LRV.Structure Carrier := canonicalInterpret
local instance nearbyJetTraceSeriesModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

/-- Truncate a complex power series through degree `m`. -/
def nearbyJetTraceTruncate (m : ℕ+) : PowerSeries ℂ →ₐ[ℂ] arcJetRing m where
  toFun p := AdjoinRoot.mk _ (PowerSeries.trunc ((m : ℕ) + 1) p)
  map_one' := by rw [PowerSeries.trunc_one, map_one]
  map_zero' := by rw [map_zero, map_zero]
  map_add' p q := by rw [map_add, map_add]
  map_mul' p q := by
    rw [← map_mul, AdjoinRoot.mk_eq_mk, Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hk,
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ hk, ← Polynomial.coe_mul,
      Polynomial.coeff_coe, sub_self]
  commutes' c := by
    change AdjoinRoot.mk _ (PowerSeries.trunc ((m : ℕ) + 1) (PowerSeries.C c)) = _
    rw [PowerSeries.trunc_C, AdjoinRoot.mk_C]
    rfl

private theorem nearbyJetTraceTruncate_coe (m : ℕ+) (p : Polynomial ℂ) :
    nearbyJetTraceTruncate m (p : PowerSeries ℂ) = AdjoinRoot.mk _ p := by
  change AdjoinRoot.mk _ (PowerSeries.trunc ((m : ℕ) + 1) (p : PowerSeries ℂ)) = _
  rw [AdjoinRoot.mk_eq_mk, Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hk,
    Polynomial.coeff_coe, sub_self]

/-- Every complex jet lifts to a complex power series. -/
private theorem nearbyJetTraceTruncate_surjective (m : ℕ+) :
    Function.Surjective (nearbyJetTraceTruncate m) := by
  intro q
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective q
  exact ⟨p, nearbyJetTraceTruncate_coe m p⟩

/-- The series parameter maps to the jet parameter. -/
@[simp] private theorem nearbyJetTraceTruncate_X (m : ℕ+) :
    nearbyJetTraceTruncate m PowerSeries.X = arcJetT m := by
  rw [← Polynomial.coe_X, nearbyJetTraceTruncate_coe, AdjoinRoot.mk_X, arcJetT]

/-- The constant term is preserved by truncation. -/
@[simp] private theorem nearbyJetTraceTruncate_atZero (m : ℕ+) (p : PowerSeries ℂ) :
    arcJetAtZero m (nearbyJetTraceTruncate m p) = PowerSeries.constantCoeff p := by
  change arcJetAtZero m (AdjoinRoot.mk _ (PowerSeries.trunc ((m : ℕ) + 1) p)) = _
  rw [arcJetAtZero, AdjoinRoot.liftAlgHom_mk]
  change (PowerSeries.trunc ((m : ℕ) + 1) p).eval 0 = _
  rw [← Polynomial.coeff_zero_eq_eval_zero,
    PowerSeries.coeff_trunc, ite_eq_left (Nat.zero_lt_succ _), PowerSeries.coeff_zero_eq_constantCoeff]


/-- Interpret a power series in the parameter `t^(1/m)` as a Puiseux series. -/
def nearbyJetTracePuiseux (m : ℕ+) : PowerSeries ℂ →+* Ser :=
  (laurentToPuiseux m.pos).comp (HahnSeries.ofPowerSeries ℤ ℂ)

private theorem nearbyJetTracePuiseux_coeff_int (m : ℕ+) (p : PowerSeries ℂ) (j : ℤ) :
    cf (nearbyJetTracePuiseux m p) (rationalExponentMap m j) =
      if j < 0 then 0 else PowerSeries.coeff j.natAbs p := by
  change (HahnSeries.embDomain _ (HahnSeries.ofPowerSeries ℤ ℂ p)).coeff
    (rationalExponentMap m j) = _
  rw [HahnSeries.embDomain_mk_coeff, PowerSeries.coeff_coe]

/-- Reading coefficients at exponents `j/m` recovers the coefficients of the power series. -/
@[simp] private theorem nearbyJetTracePuiseux_coeff (m : ℕ+) (p : PowerSeries ℂ) (j : ℕ) :
    cf (nearbyJetTracePuiseux m p) (lev m j) = PowerSeries.coeff j p := by
  change cf (nearbyJetTracePuiseux m p) (rationalExponentMap m (j : ℤ)) = _
  rw [nearbyJetTracePuiseux_coeff_int]
  simp

private theorem nearbyJetTracePuiseux_coeff_offGrid (m : ℕ+) (p : PowerSeries ℂ) {q : ℚ}
    (h : q ∉ Set.range (rationalExponentMap m)) :
    cf (nearbyJetTracePuiseux m p) q = 0 := by
  change (HahnSeries.embDomain _ (HahnSeries.ofPowerSeries ℤ ℂ p)).coeff q = 0
  exact HahnSeries.embDomain_of_notMem_range h

/-- The image consists precisely of integral Puiseux series with denominator dividing `m`. -/
theorem nearbyJetTracePuiseux_range (m : ℕ+) (x : Ser) :
    x ∈ Set.range (nearbyJetTracePuiseux m) ↔ IsRational m x ∧ IsIntegral x := by
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · by_contra! h
      exact hq (nearbyJetTracePuiseux_coeff_offGrid m p (by
        rintro ⟨j, hj⟩
        exact h j hj.symm))
    · by_cases h : q ∈ Set.range (rationalExponentMap m)
      · obtain ⟨j, rfl⟩ := h
        rw [nearbyJetTracePuiseux_coeff_int, ite_eq_left]
        change (j : ℚ) / ((m : ℕ) : ℚ) < 0 at hq
        exact lt_of_not_ge fun hj => hq.not_ge
          (div_nonneg (by exact_mod_cast hj) (by positivity))
      · exact nearbyJetTracePuiseux_coeff_offGrid m p h
  · rintro ⟨hr, hi⟩
    refine ⟨PowerSeries.mk (fun j => cf x (lev m j)), Subtype.ext ?_⟩
    ext q
    change cf (nearbyJetTracePuiseux m _) q = cf x q
    by_cases h : q ∈ Set.range (rationalExponentMap m)
    · obtain ⟨j, rfl⟩ := h
      rw [nearbyJetTracePuiseux_coeff_int]
      by_cases hj : j < 0
      · rw [ite_eq_left hj, hi]
        change (j : ℚ) / ((m : ℕ) : ℚ) < 0
        exact div_neg_of_neg_of_pos (by exact_mod_cast hj) (by exact_mod_cast m.pos)
      · rw [ite_eq_right hj, PowerSeries.coeff_mk]
        have hEq : (j.natAbs : ℤ) = j := Int.natAbs_of_nonneg (le_of_not_gt hj)
        change cf x (rationalExponentMap m (j.natAbs : ℤ)) = _
        rw [hEq]
    · rw [nearbyJetTracePuiseux_coeff_offGrid m _ h]
      by_contra! hn
      exact h (by
        obtain ⟨j, hj⟩ := hr q (Ne.symm hn)
        exact ⟨j, hj.symm⟩)

/-- Re-interpretation as a Puiseux series is injective. -/
private theorem nearbyJetTracePuiseux_injective (m : ℕ+) :
    Function.Injective (nearbyJetTracePuiseux m) := by
  intro p q h
  ext j
  simpa only [nearbyJetTracePuiseux_coeff] using congrArg (fun x => cf x (lev m j)) h

/-- The power series parameter is the chosen `m`-th root of the Puiseux parameter. -/
@[simp] private theorem nearbyJetTracePuiseux_X (m : ℕ+) :
    nearbyJetTracePuiseux m PowerSeries.X = puiseuxRoot m := by
  change laurentToPuiseux m.pos (HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X) = _
  rw [HahnSeries.ofPowerSeries_X, puiseuxRoot]

/-- The complex constants embed as the coefficients of degree zero. -/
@[simp] private theorem nearbyJetTracePuiseux_C (m : ℕ+) (c : ℂ) :
    nearbyJetTracePuiseux m (PowerSeries.C c) = puiseuxConstant c := by
  apply Subtype.ext
  change laurentToRational m.pos (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C c)) = _
  rw [HahnSeries.ofPowerSeries_C, puiseuxConstant_coe]
  exact HahnSeries.embDomainRingHom_C

/-- Evaluation at zero on complex power series. -/
def nearbyJetTraceAtZero : PowerSeries ℂ →ₐ[ℂ] ℂ where
  __ := PowerSeries.constantCoeff
  commutes' c := PowerSeries.constantCoeff_C c

local instance nearbyJetTracePowerSeriesHenselian : HenselianLocalRing (PowerSeries ℂ) where
  is_henselian f hf a₀ ha₀ hunit := by
    have nearbyJetTracePowerSeriesComplete :
        IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries ℂ)) (PowerSeries ℂ) := by
      rw [PowerSeries.maximalIdeal_eq_span_X]
      infer_instance
    exact HenselianRing.is_henselian f hf a₀ ha₀ (hunit.map (Ideal.Quotient.mk _))

local instance nearbyJetTraceArcJetNontrivial (m : ℕ+) : Nontrivial (arcJetRing m) :=
  (arcJetAtZero m).toRingHom.domain_nontrivial

local instance nearbyJetTraceArcJetLocal (m : ℕ+) : IsLocalRing (arcJetRing m) :=
  IsLocalRing.of_surjective' (nearbyJetTraceTruncate m).toRingHom (nearbyJetTraceTruncate_surjective m)


local instance nearbyJetTraceArcJetHenselian (m : ℕ+) : HenselianLocalRing (arcJetRing m) where
  is_henselian f hf a ha hunit := by
    let q := (nearbyJetTraceTruncate m).toRingHom
    have hq : Function.Surjective q := nearbyJetTraceTruncate_surjective m
    let nearbyJetTraceTruncateLocal : IsLocalHom q := IsLocalHom.of_surjective q hq
    have hlift : f ∈ Polynomial.lifts q := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      exact fun k => hq (f.coeff k)
    obtain ⟨g, hg, -, hmonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hf
    obtain ⟨a₀, rfl⟩ := hq a
    have hval : f.eval (q a₀) = q (g.eval a₀) := by
      rw [← hg, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    have hdr : f.derivative.eval (q a₀) = q (g.derivative.eval a₀) := by
      rw [← hg, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    obtain ⟨b, hb, hb₀⟩ := HenselianLocalRing.is_henselian g hmonic a₀
      (by
        rw [hval, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha
        exact (IsLocalRing.mem_maximalIdeal _).2 (fun h => ha (h.map q)))
      (IsUnit.of_map q _ (hdr ▸ hunit))
    refine ⟨q b, ?_, ?_⟩
    · change f.eval (q b) = 0
      rw [← hg, Polynomial.eval_map, Polynomial.eval₂_at_apply]
      change g.eval b = 0 at hb
      rw [hb, map_zero]
    · rw [← map_sub, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact fun h => (IsLocalRing.mem_maximalIdeal _).1 hb₀ (IsUnit.of_map q _ h)

/-- Equality after truncation is equality of the coefficients through degree `m`. -/
private theorem nearbyJetTraceTruncate_eq_iff (m : ℕ+) (p q : PowerSeries ℂ) :
    nearbyJetTraceTruncate m p = nearbyJetTraceTruncate m q ↔
      ∀ j ≤ (m : ℕ), PowerSeries.coeff j p = PowerSeries.coeff j q := by
  change AdjoinRoot.mk _ (PowerSeries.trunc ((m : ℕ) + 1) p) =
    AdjoinRoot.mk _ (PowerSeries.trunc ((m : ℕ) + 1) q) ↔ _
  rw [AdjoinRoot.mk_eq_mk, Polynomial.X_pow_dvd_iff]
  constructor <;> intro h j hj
  · have h' := h j (Nat.lt_succ_of_le hj)
    simpa [Polynomial.coeff_sub, PowerSeries.coeff_trunc, Nat.lt_succ_of_le hj, sub_eq_zero] using h'
  · simpa [Polynomial.coeff_sub, PowerSeries.coeff_trunc, hj, sub_eq_zero] using h j (Nat.le_of_lt_succ hj)

private theorem nearbyJetTracePuiseux_lev_le_one (m : ℕ+) (j : ℕ) :
    lev m j ≤ 1 ↔ j ≤ (m : ℕ) := by
  change (j : ℚ) / (m : ℕ) ≤ 1 ↔ _
  rw [div_le_iff₀ (show (0 : ℚ) < (m : ℕ) by exact_mod_cast m.pos), one_mul]
  exact Nat.cast_le

/-- Equality of integral series through degree `m` is Puiseux congruence through order one. -/
private theorem nearbyJetTraceTruncate_eq_iff_order (m : ℕ+) (p q : PowerSeries ℂ) :
    nearbyJetTraceTruncate m p = nearbyJetTraceTruncate m q ↔
      ((1 : ℚ) : WithTop ℚ) < ordS (nearbyJetTracePuiseux m (p - q)) := by
  rw [nearbyJetTraceTruncate_eq_iff, lt_ordS_iff]
  constructor
  · intro h γ hγ
    by_cases hgrid : γ ∈ Set.range (rationalExponentMap m)
    · obtain ⟨j, rfl⟩ := hgrid
      rcases lt_or_ge j 0 with hj | hj
      · rw [nearbyJetTracePuiseux_coeff_int, ite_eq_left hj]
      · have hEq : (j.natAbs : ℤ) = j := Int.natAbs_of_nonneg hj
        rw [← hEq] at hγ ⊢
        change lev m j.natAbs ≤ 1 at hγ
        change cf (nearbyJetTracePuiseux m (p - q)) (lev m j.natAbs) = 0
        rw [nearbyJetTracePuiseux_coeff, map_sub,
          h _ ((nearbyJetTracePuiseux_lev_le_one m _).mp hγ), sub_self]
    · exact nearbyJetTracePuiseux_coeff_offGrid m _ hgrid
  · intro h j hj
    have hz := h (lev m j) ((nearbyJetTracePuiseux_lev_le_one m j).mpr hj)
    rwa [nearbyJetTracePuiseux_coeff, map_sub, sub_eq_zero] at hz

/-- A power series has the prescribed Puiseux leading term exactly when its jet value is `t^m`. -/
private theorem nearbyJetTraceTruncate_rv_iff (m : ℕ+) (p : PowerSeries ℂ) :
    rvOfField (nearbyJetTracePuiseux m p) = rvOfField tS ↔
      nearbyJetTraceTruncate m p = arcJetT m ^ (m : ℕ) := by
  have ht : nearbyJetTracePuiseux m ((PowerSeries.X : PowerSeries ℂ) ^ (m : ℕ)) = tS := by
    rw [map_pow, nearbyJetTracePuiseux_X, puiseuxRoot_pow, tS_eq_tSeries]
    rfl
  rw [← nearbyJetTraceTruncate_X, ← map_pow, nearbyJetTraceTruncate_eq_iff_order,
    map_sub, ht, ← rv_add_tS_iff]
  rw [show tS + (nearbyJetTracePuiseux m p - tS) = nearbyJetTracePuiseux m p by abel]

private theorem nearbyJetTraceIntegral_order {x : Ser} (hx : IsIntegral x) :
    ((0 : ℚ) : WithTop ℚ) ≤ ordS x := by
  by_contra! h
  have hx' : (x : HahnSeries ℚ ℂ) ≠ 0 := by
    intro e
    have : x = 0 := Subtype.ext e
    simp [this, ordS_zero] at h
  rw [ordS, ← HahnSeries.order_eq_orderTop_of_ne_zero hx', WithTop.coe_lt_coe] at h
  exact coeff_order_ne hx' (hx _ h)

private theorem nearbyJetTraceIntegral_mem (m : ℕ+) (p : PowerSeries ℂ) :
    ambientPuiseuxFieldHom ambient.e (nearbyJetTracePuiseux m p) ∈ 𝒪U := by
  let x := nearbyJetTracePuiseux m p
  have hx : IsIntegral x := ((nearbyJetTracePuiseux_range m x).mp ⟨p, rfl⟩).2
  apply (mem_𝒪U_iff _).mpr
  rw [← eVF_eq]
  by_cases hzero : x = 0
  · change 1 ≤ Values.vfValueHom (eVF ambient x)
    rw [hzero, eVF_zero]
    exact (SpecialTransformations.Section9.gamma_lt_value_zero (1 : GammaU)).le
  · change 1 ≤ Values.vfValueHom (eVF ambient x)
    rw [value_eVF ambient x hzero]
    change (1 : GammaU) ≤ qpow (uniformizerValue ambient) _
    rw [← qpow_zero' ambient]
    apply (qpow_le_iff ambient).mpr
    have hx' : (x : HahnSeries ℚ ℂ) ≠ 0 := fun h => hzero (Subtype.ext h)
    have ho := nearbyJetTraceIntegral_order hx
    rwa [ordS, ← HahnSeries.order_eq_orderTop_of_ne_zero hx', WithTop.coe_le_coe] at ho

/-- Embed power series into the ambient valuation ring using the chosen root of the parameter. -/
def nearbyJetTraceIntegral (m : ℕ+) : PowerSeries ℂ →ₐ[ℂ] 𝒪U where
  __ := ((ambientPuiseuxFieldHom ambient.e).comp (nearbyJetTracePuiseux m)).codRestrict
    𝒪U.toSubring (nearbyJetTraceIntegral_mem m)
  commutes' c := by
    apply Subtype.ext
    change ambientPuiseuxFieldHom ambient.e (nearbyJetTracePuiseux m (PowerSeries.C c)) =
      ambientComplexFieldHom ambient.e c
    rw [nearbyJetTracePuiseux_C]
    rfl

/-- The ambient image is the concrete Puiseux series embedded in the field sort. -/
private theorem nearbyJetTraceIntegral_coe (m : ℕ+) (p : PowerSeries ℂ) :
    (nearbyJetTraceIntegral m p : VFU) = eVF ambient (nearbyJetTracePuiseux m p) := by
  rw [eVF_eq]
  rfl

/-- Ambient reduction of a power series is its constant term. -/
private theorem nearbyJetTraceIntegral_residue (m : ℕ+) (p : PowerSeries ℂ) :
    IsLocalRing.residue 𝒪U (nearbyJetTraceIntegral m p) =
      algebraMap ℂ (IsLocalRing.ResidueField 𝒪U) (PowerSeries.constantCoeff p) := by
  change IsLocalRing.residue 𝒪U (nearbyJetTraceIntegral m p) =
    IsLocalRing.residue 𝒪U (algebraMap ℂ 𝒪U (PowerSeries.constantCoeff p))
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_𝒪U_iff]
  rw [← (nearbyJetTraceIntegral m).commutes, ← map_sub, nearbyJetTraceIntegral_coe,
    one_lt_value_eVF_iff]
  let q := p - PowerSeries.C (PowerSeries.constantCoeff p)
  change 0 < ordS (nearbyJetTracePuiseux m q)
  rw [pos_ordS_iff]
  intro γ hγ
  rcases lt_or_eq_of_le hγ with h | rfl
  · exact ((nearbyJetTracePuiseux_range m _).mp ⟨q, rfl⟩).2 _ h
  · rw [← show lev m 0 = 0 by simp [lev], nearbyJetTracePuiseux_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff]
    simp [q]

/-- The ambient leading-term condition is the order-`m` jet equation. -/
theorem nearbyJetTraceIntegral_rv_iff (m : ℕ+) (p : PowerSeries ℂ) :
    rv 𝕌 (nearbyJetTraceIntegral m p : VFU) = rv 𝕌 twistUniformizer ↔
      nearbyJetTraceTruncate m p = arcJetT m ^ (m : ℕ) := by
  rw [nearbyJetTraceIntegral_coe,
    show twistUniformizer = DiamondIntegral.Section8.Milnor.tN ambient by rfl,
    tN_eq_eVF, rv_eVF_iff, nearbyJetTraceTruncate_rv_iff]

/-- Ambient reduction of a power-series point is the base change of its complex centre. -/
private theorem nearbyJetTraceIntegral_reducePoint {X : Object} (m : ℕ+) (y : X.Points (PowerSeries ℂ)) :
    reduceLocalPoint (y.baseChange (nearbyJetTraceIntegral m)) =
      (y.baseChange nearbyJetTraceAtZero).baseChange
        (Algebra.ofId ℂ (IsLocalRing.ResidueField 𝒪U)) := by
  unfold reduceLocalPoint
  rw [Object.Points.baseChange_comp, Object.Points.baseChange_comp]
  congr 1
  exact AlgHom.ext (nearbyJetTraceIntegral_residue m)

/-- Two power series give the same jet precisely when their ambient difference has value above the cutoff. -/
private theorem nearbyJetTraceIntegral_eq_iff (m : ℕ+) (p q : PowerSeries ℂ) :
    nearbyJetTraceTruncate m p = nearbyJetTraceTruncate m q ↔
      (DiamondIntegral.Section8.Milnor.piV ambient).val <
        Values.vfValueHom ((nearbyJetTraceIntegral m p : VFU) - (nearbyJetTraceIntegral m q : VFU)) := by
  rw [nearbyJetTraceTruncate_eq_iff_order, nearbyJetTraceIntegral_coe, nearbyJetTraceIntegral_coe,
    ← eVF_sub, ← map_sub, piV_lt_value_eVF_iff]

open private arcJetExpansion arcJetExpansion_eq_sum from MotivicDualitySection2.NearbyArcs

/-- Regard a coefficient tuple through degree `m` as a polynomial power series. -/
private def nearbyJetTracePolynomial (m : ℕ+) (c : Fin ((m : ℕ) + 1) → ℂ) : PowerSeries ℂ :=
  ∑ j, PowerSeries.C (c j) * PowerSeries.X ^ (j : ℕ)

/-- Polynomial power series give the chosen polynomial representatives in the Puiseux field. -/
private theorem nearbyJetTracePolynomial_puiseux {d : ℕ} (m : ℕ+)
    (c : Idx (bOne (d := d) m) → ℂ) (i : Fin d) :
    nearbyJetTracePuiseux m (nearbyJetTracePolynomial m (fun j => c ⟨i, j⟩)) =
      polyRep m (bOne m) c i := by
  rw [nearbyJetTracePolynomial, polyRep, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, nearbyJetTracePuiseux_C, nearbyJetTracePuiseux_X]
  rfl

/-- Truncating the polynomial power series gives the jet represented by the coefficient tuple. -/
private theorem nearbyJetTracePolynomial_truncate (m : ℕ+) (c : Fin ((m : ℕ) + 1) → ℂ) :
    nearbyJetTraceTruncate m (nearbyJetTracePolynomial m c) = arcJetExpansion m c := by
  rw [nearbyJetTracePolynomial, arcJetExpansion_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, nearbyJetTraceTruncate_X]
  congr 1
  exact (nearbyJetTraceTruncate m).commutes _

open DiamondIntegral.Section2 (vfValue rv_zero)
open DiamondIntegral.Section6 (rv_eq_iff_value_close rv_ne_zero_of_ne)
open private rv_ambientComplex from MotivicDualitySection2.ResidueCharts

/-- For a nonzero complex coefficient, the value-zero leading term is equivalent to the specified residue. -/
private theorem nearbyJetTrace_rv_residue_iff (x : 𝒪U) (a : ℂ) (ha : a ≠ 0) :
    eRV ambient (linePoint 0 a) = rv 𝕌 (x : VFU) ↔
      IsLocalRing.residue 𝒪U x = algebraMap ℂ (IsLocalRing.ResidueField 𝒪U) a := by
  let u : 𝒪U := algebraMap ℂ 𝒪U a
  have hu : IsUnit u := (Ne.isUnit ha).map (algebraMap ℂ 𝒪U)
  have hu' : (u : VFU) ≠ 0 := (hu.map ambientIntegralInclusion).ne_zero
  have hr : eRV ambient (linePoint 0 a) = rv 𝕌 (u : VFU) := by
    change eRV ambient (linePoint 0 a) = rv 𝕌 (ambientIntegralInclusion u)
    rw [show ambientIntegralInclusion u = algebraMap ℂ VFU a from ambientIntegralInclusion.commutes a,
      rv_ambientComplex]
    apply Subtype.ext
    rfl
  have hv : vfValue (u : VFU) = 1 := (isUnit_𝒪U_iff u).mp hu
  rw [hr, eq_comm, rv_eq_iff_value_close hu', hv]
  change 1 < Values.vfValueHom (↑(x - u) : VFU) ↔
    IsLocalRing.residue 𝒪U x = IsLocalRing.residue 𝒪U u
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_𝒪U_iff]

/-- A unit with the given value-zero leading term has the prescribed complex residue. -/
private theorem nearbyJetTrace_unit_rv_residue_iff (x : 𝒪U) (a : ℂ)
    (hx : IsLocalRing.residue 𝒪U x ≠ 0) :
    eRV ambient (linePoint 0 a) = rv 𝕌 (x : VFU) ↔
      IsLocalRing.residue 𝒪U x = algebraMap ℂ (IsLocalRing.ResidueField 𝒪U) a := by
  by_cases ha : a = 0
  · subst a
    have hx' : (x : VFU) ≠ 0 := by
      intro h
      exact hx (by rw [show x = 0 from Subtype.ext h, map_zero])
    have hr : eRV ambient (linePoint 0 0) = rv 𝕌 (0 : VFU) := by
      rw [← (algebraMap ℂ VFU).map_zero, rv_ambientComplex]
      apply Subtype.ext
      rfl
    rw [hr, (algebraMap ℂ _).map_zero]
    exact iff_of_false (fun h => (rv_ne_zero_of_ne hx') (h.symm.trans rv_zero)) hx
  · exact nearbyJetTrace_rv_residue_iff x a ha

private theorem nearbyJet_residue_algebra {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    (atZero : R →ₐ[ℂ] ℂ) (u : R) :
    IsLocalRing.residue R u = algebraMap ℂ (IsLocalRing.ResidueField R) (atZero u) := by
  let nearbyJetAtZeroLocal : IsLocalHom atZero.toRingHom :=
    IsLocalHom.of_surjective _ (fun t => ⟨algebraMap ℂ R t, atZero.commutes t⟩)
  let e := IsLocalRing.ResidueField.lift atZero.toRingHom
  apply e.injective
  rw [IsLocalRing.ResidueField.lift_residue_apply]
  change atZero u = e (IsLocalRing.residue R (algebraMap ℂ R (atZero u)))
  rw [IsLocalRing.ResidueField.lift_residue_apply]
  exact (atZero.commutes _).symm

private theorem nearbyJet_reduce_atZero {X : Object} {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    (atZero : R →ₐ[ℂ] ℂ) (x : X.Points R) :
    reduceLocalPoint x = (x.baseChange atZero).baseChange (Algebra.ofId ℂ _) := by
  rw [reduceLocalPoint, Object.Points.baseChange_comp]
  congr 1
  exact AlgHom.ext (nearbyJet_residue_algebra atZero)

open private smoothTubeVolume_closedImage_baseChange from MotivicDualitySection2.SmoothTubeVolume

private theorem nearbyJet_closedImage_atZero {X : Object} {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    (atZero : R →ₐ[ℂ] ℂ) (x : X.Points R) :
    (x.baseChange atZero).closedImage = x.closedImage := by
  have h := congrArg Object.Points.closedImage (nearbyJet_reduce_atZero atZero x)
  simpa only [reduceLocalPoint_closedImage, smoothTubeVolume_closedImage_baseChange] using h.symm

set_option maxHeartbeats 1000000 in
private theorem nearbyJet_complexCentre {X : Object} (a : AffineCoordinates X) (i : Fin a.m)
    (x : X.Points 𝒪U) (hx : a.InChart i x) (t : Fin (a.n i) → ℂ)
    (ht : ∀ l, IsLocalRing.residue 𝒪U (a.coords i x hx l) = algebraMap ℂ _ (t l)) :
    ∃ (y : X.Points ℂ) (hy : a.InChart i y), a.coords i y hy = t ∧
      y.baseChange (Algebra.ofId ℂ _) = reduceLocalPoint x := by
  let K := IsLocalRing.ResidueField 𝒪U
  let g : ℂ →ₐ[ℂ] K := Algebra.ofId ℂ K
  let hred := a.inChart_baseChange i x hx (IsScalarTower.toAlgHom ℂ 𝒪U K)
  have hr : a.coords i (reduceLocalPoint x) hred = g ∘ t :=
    funext fun l => (smoothTube_coords_reduce a i x hx hred l).trans (ht l)
  have hzero : t ∈ a.zeroSet i ℂ := by
    rw [AffineCoordinates.mem_zeroSet_iff]
    intro F hF
    apply g.injective
    change g (MvPolynomial.aeval t F) = g 0
    rw [map_zero, MvPolynomial.comp_aeval_apply]
    change MvPolynomial.aeval (g ∘ t) F = 0
    rw [← hr]
    have hz := (a.chartEquiv i K ⟨reduceLocalPoint x, hred⟩).property
    change a.coords i (reduceLocalPoint x) hred ∈ a.zeroSet i K at hz
    exact (a.mem_zeroSet_iff i _).mp hz F hF
  let y := (a.chartEquiv i ℂ).symm ⟨t, hzero⟩
  have hy : a.coords i y.val y.property = t := congrArg Subtype.val ((a.chartEquiv i ℂ).apply_symm_apply _)
  refine ⟨y.val, y.property, hy, ?_⟩
  have hcoords : a.coords i (y.val.baseChange g) (a.inChart_baseChange i y.val y.property g) =
      a.coords i (reduceLocalPoint x) hred := by
    rw [a.coords_baseChange i y.val y.property g, hy, hr]
    rfl
  have hsub : (⟨_, a.inChart_baseChange i y.val y.property g⟩ : {v : X.Points K // a.InChart i v}) =
      ⟨reduceLocalPoint x, hred⟩ := a.coords_injective i hcoords
  exact congrArg Subtype.val hsub

/-- In the étale locus a jet is determined by its centre and selected coordinate jets. -/
theorem nearbyJetTrace_jet_ext {X : Object} (a : AffineCoordinates X) (i : Fin a.m)
    {d : ℕ} (β : Fin d ↪ Fin (a.n i)) (m : ℕ+)
    {x y : X.Points (arcJetRing m)} (hx : a.InChart i x) (hy : a.InChart i y)
    (he : (x.baseChange (arcJetAtZero m)).closedImage ∈ a.etaleLocus i β)
    (hc : x.baseChange (arcJetAtZero m) = y.baseChange (arcJetAtZero m))
    (h : a.selectedCoords i β x hx = a.selectedCoords i β y hy) : x = y := by
  apply a.eq_of_selectedCoords_eq_of_reduction_eq i β hx hy
    ((nearbyJet_closedImage_atZero (arcJetAtZero m) x) ▸ he) _ h
  rw [nearbyJet_reduce_atZero (arcJetAtZero m) x, nearbyJet_reduce_atZero (arcJetAtZero m) y, hc]

/-- A jet in the étale locus lifts to a power series with prescribed lifts of its selected coordinates. -/
theorem nearbyJetTrace_lift_jet {X : Object} (a : AffineCoordinates X) (i : Fin a.m)
    {d : ℕ} (β : Fin d ↪ Fin (a.n i)) (m : ℕ+) (x : X.Points (arcJetRing m))
    (hx : a.InChart i x) (he : (x.baseChange (arcJetAtZero m)).closedImage ∈ a.etaleLocus i β)
    (s : Fin d → PowerSeries ℂ)
    (hs : a.selectedCoords i β x hx = nearbyJetTraceTruncate m ∘ s) :
    ∃ (y : X.Points (PowerSeries ℂ)) (hy : a.InChart i y),
      a.selectedCoords i β y hy = s ∧ y.baseChange nearbyJetTraceAtZero = x.baseChange (arcJetAtZero m) ∧
      y.baseChange (nearbyJetTraceTruncate m) = x := by
  let b := x.baseChange (arcJetAtZero m)
  let κ := IsLocalRing.ResidueField (PowerSeries ℂ)
  let b' := b.baseChange (Algebra.ofId ℂ κ)
  have hb' : b'.closedImage ∈ a.etaleLocus i β := by
    simpa only [b', smoothTubeVolume_closedImage_baseChange] using he
  have hbc (l : Fin d) : a.selectedCoords i β b (a.inChart_baseChange i x hx _) l =
      nearbyJetTraceAtZero (s l) := by
    change a.coords i b _ (β l) = _
    rw [congrFun (a.coords_baseChange i x hx (arcJetAtZero m)) (β l)]
    change arcJetAtZero m (a.selectedCoords i β x hx l) = _
    rw [congrFun hs l]
    exact nearbyJetTraceTruncate_atZero m (s l)
  obtain ⟨y, ⟨hy, hys, hyr⟩, _⟩ := a.existsUnique_selectedCoords_reduce i β s b' hb' (by
    funext l
    change a.coords i b' _ (β l) = IsLocalRing.residue (PowerSeries ℂ) (s l)
    rw [congrFun (a.coords_baseChange i b (a.inChart_baseChange i x hx (arcJetAtZero m)) _) (β l),
      nearbyJet_residue_algebra nearbyJetTraceAtZero (s l)]
    exact congrArg (algebraMap ℂ κ) (hbc l))
  have hyb : y.baseChange nearbyJetTraceAtZero = b := by
    let hy0 := a.inChart_baseChange i y hy nearbyJetTraceAtZero
    let hb := a.inChart_baseChange i x hx (arcJetAtZero m)
    have hred : (y.baseChange nearbyJetTraceAtZero).baseChange (Algebra.ofId ℂ κ) = b' := by
      rwa [← nearbyJet_reduce_atZero nearbyJetTraceAtZero y]
    have hcoord := congrArg (fun (u : {v : X.Points κ // a.InChart i v}) => a.coords i u.val u.property)
      (Subtype.ext hred :
        (⟨_, a.inChart_baseChange i _ hy0 (Algebra.ofId ℂ κ)⟩ :
          {v : X.Points κ // a.InChart i v}) =
        ⟨_, a.inChart_baseChange i b hb (Algebra.ofId ℂ κ)⟩)
    change a.coords i ((y.baseChange nearbyJetTraceAtZero).baseChange (Algebra.ofId ℂ κ)) _ =
      a.coords i (b.baseChange (Algebra.ofId ℂ κ)) _ at hcoord
    rw [a.coords_baseChange i _ hy0 _, a.coords_baseChange i b hb _] at hcoord
    have hcoords : a.coords i (y.baseChange nearbyJetTraceAtZero) hy0 = a.coords i b hb :=
      funext fun l => (algebraMap ℂ κ).injective (congrFun hcoord l)
    have hsub : (⟨_, hy0⟩ : {v : X.Points ℂ // a.InChart i v}) = ⟨b, hb⟩ :=
      a.coords_injective i hcoords
    exact congrArg Subtype.val hsub
  refine ⟨y, hy, hys, hyb, ?_⟩
  have hcentre : (y.baseChange (nearbyJetTraceTruncate m)).baseChange (arcJetAtZero m) = b := by
    rw [Object.Points.baseChange_comp]
    exact (congrArg y.baseChange (AlgHom.ext (nearbyJetTraceTruncate_atZero m))).trans hyb
  refine nearbyJetTrace_jet_ext a i β m (a.inChart_baseChange i y hy _) hx
    (hcentre.symm ▸ he) hcentre ?_
  funext l
  change a.coords i (y.baseChange (nearbyJetTraceTruncate m)) _ (β l) = _
  rw [congrFun (a.coords_baseChange i y hy (nearbyJetTraceTruncate m)) (β l)]
  change nearbyJetTraceTruncate m (a.selectedCoords i β y hy l) = a.selectedCoords i β x hx l
  rw [congrFun hys l, congrFun hs l]
  rfl

/-- An ambient point with complex centre and selected power series coordinates descends to power series. -/
theorem nearbyJetTrace_descend_ambient {X : Object} (a : AffineCoordinates X) (i : Fin a.m)
    {d : ℕ} (β : Fin d ↪ Fin (a.n i)) (m : ℕ+) (x : X.Points 𝒪U)
    (hx : a.InChart i x) (he : x.closedImage ∈ a.etaleLocus i β) (b : X.Points ℂ)
    (hb : b.baseChange (Algebra.ofId ℂ _) = reduceLocalPoint x)
    (s : Fin d → PowerSeries ℂ)
    (hs : a.selectedCoords i β x hx = nearbyJetTraceIntegral m ∘ s) :
    ∃ (y : X.Points (PowerSeries ℂ)) (hy : a.InChart i y),
      a.selectedCoords i β y hy = s ∧ y.baseChange nearbyJetTraceAtZero = b ∧
      y.baseChange (nearbyJetTraceIntegral m) = x := by
  let κ := IsLocalRing.ResidueField (PowerSeries ℂ)
  let K := IsLocalRing.ResidueField 𝒪U
  let b' := b.baseChange (Algebra.ofId ℂ κ)
  have hb0 : b.closedImage = x.closedImage := by
    have h := congrArg Object.Points.closedImage hb
    simpa only [smoothTubeVolume_closedImage_baseChange, reduceLocalPoint_closedImage] using h
  have hb' : b'.closedImage ∈ a.etaleLocus i β := by
    simpa only [b', smoothTubeVolume_closedImage_baseChange, hb0] using he
  have hx' := a.inChart_baseChange i x hx (IsScalarTower.toAlgHom ℂ 𝒪U K)
  have hbc := (a.inChart_iff_closedImage i b).mpr (hb0.symm ▸ (a.inChart_iff_closedImage i x).mp hx)
  have hcoord (l : Fin d) : a.coords i b hbc (β l) = nearbyJetTraceAtZero (s l) := by
    apply (algebraMap ℂ K).injective
    have hsub : (⟨_, a.inChart_baseChange i b hbc (Algebra.ofId ℂ K)⟩ :
        {y : X.Points K // a.InChart i y}) = ⟨reduceLocalPoint x, hx'⟩ := Subtype.ext hb
    have h := congrArg (fun (y : {y : X.Points K // a.InChart i y}) =>
      a.coords i y.val y.property (β l)) hsub
    change a.coords i (b.baseChange (Algebra.ofId ℂ K)) _ (β l) =
      a.coords i (reduceLocalPoint x) hx' (β l) at h
    rw [congrFun (a.coords_baseChange i b hbc (Algebra.ofId ℂ K)) (β l),
      smoothTube_coords_reduce a i x hx hx' (β l)] at h
    change algebraMap ℂ K (a.coords i b hbc (β l)) =
      IsLocalRing.residue 𝒪U (a.selectedCoords i β x hx l) at h
    rw [congrFun hs l, Function.comp_apply, nearbyJetTraceIntegral_residue] at h
    exact h
  obtain ⟨y, ⟨hy, hys, hyr⟩, _⟩ := a.existsUnique_selectedCoords_reduce i β s b' hb' (by
    funext l
    change a.coords i b' _ (β l) = IsLocalRing.residue (PowerSeries ℂ) (s l)
    rw [congrFun (a.coords_baseChange i b hbc _) (β l), nearbyJet_residue_algebra nearbyJetTraceAtZero]
    exact congrArg (algebraMap ℂ κ) (hcoord l))
  let hy0 := a.inChart_baseChange i y hy nearbyJetTraceAtZero
  have hyb : y.baseChange nearbyJetTraceAtZero = b := by
    have hred : (y.baseChange nearbyJetTraceAtZero).baseChange (Algebra.ofId ℂ κ) = b' := by
      rwa [← nearbyJet_reduce_atZero nearbyJetTraceAtZero y]
    have h := congrArg (fun (u : {v : X.Points κ // a.InChart i v}) => a.coords i u.val u.property)
      (Subtype.ext hred :
        (⟨_, a.inChart_baseChange i _ hy0 (Algebra.ofId ℂ κ)⟩ :
          {v : X.Points κ // a.InChart i v}) =
        ⟨_, a.inChart_baseChange i b hbc (Algebra.ofId ℂ κ)⟩)
    change a.coords i ((y.baseChange nearbyJetTraceAtZero).baseChange (Algebra.ofId ℂ κ)) _ =
      a.coords i (b.baseChange (Algebra.ofId ℂ κ)) _ at h
    rw [a.coords_baseChange i _ hy0 _, a.coords_baseChange i b hbc _] at h
    have hcoords : a.coords i (y.baseChange nearbyJetTraceAtZero) hy0 = a.coords i b hbc :=
      funext fun l => (algebraMap ℂ κ).injective (congrFun h l)
    have hsub : (⟨_, hy0⟩ : {v : X.Points ℂ // a.InChart i v}) = ⟨b, hbc⟩ :=
      a.coords_injective i hcoords
    exact congrArg Subtype.val hsub
  let hyU := a.inChart_baseChange i y hy (nearbyJetTraceIntegral m)
  refine ⟨y, hy, hys, hyb, ?_⟩
  have hred : reduceLocalPoint (y.baseChange (nearbyJetTraceIntegral m)) = reduceLocalPoint x := by
    rw [nearbyJetTraceIntegral_reducePoint, hyb, hb]
  have hclosed : (y.baseChange (nearbyJetTraceIntegral m)).closedImage = x.closedImage := by
    simpa only [reduceLocalPoint_closedImage] using congrArg Object.Points.closedImage hred
  apply a.eq_of_selectedCoords_eq_of_reduction_eq i β hyU hx (hclosed.symm ▸ he) hred
  funext l
  change a.coords i (y.baseChange (nearbyJetTraceIntegral m)) _ (β l) = _
  rw [congrFun (a.coords_baseChange i y hy (nearbyJetTraceIntegral m)) (β l)]
  change nearbyJetTraceIntegral m (a.selectedCoords i β y hy l) = a.selectedCoords i β x hx l
  rw [congrFun hys l, congrFun hs l]
  rfl

end NearbyJetSeries

section NearbyJetGeometry

open Classical AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section8.Closed (ambient)
open Labelled

open private nearbyFunctionRestriction from MotivicDualitySection2.NearbyTube
open private nearbyStratumPoint_coords from MotivicDualitySection2.NearbyTube
open private domain_subset_integral from MotivicDualitySection2.NearbyTubeStrata

attribute [local instance] chartAlgebra

private theorem nearbyJetTrace_global_eval {X : Object} {R : Type} [CommRing R] [Algebra ℂ R]
    (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X) (i : Fin a.m)
    (x : X.Points R) (hx : a.InChart i x) :
    a.eval i x hx (nearbyFunctionRestriction f a i) =
      (x.hom.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) f := by
  have he := RingHom.congr_fun (a.eval_toRingHom i x hx) (nearbyFunctionRestriction f a i)
  change a.eval i x hx (nearbyFunctionRestriction f a i) =
    (x.hom.appLE (a.U i) ⊤ (a.inChart_top i x hx) ≫
    (Scheme.ΓSpecIso (.of R)).hom)
      (X.scheme.presheaf.map (homOfLE (le_top : a.U i ≤ ⊤)).op f) at he
  rw [he, ← CommRingCat.comp_apply, ← Category.assoc, Scheme.Hom.map_appLE]
  rfl

private theorem nearbyJetTrace_function {X : Object} (f : Γ(X.scheme, ⊤))
    (a : AffineCoordinates X) (i : Fin a.m) (m : ℕ+) (y : X.Points (PowerSeries ℂ))
    (hy : a.InChart i y) :
    rv 𝕌 (nearbyFunctionValue f a i (y.baseChange (nearbyJetTraceIntegral m))
      (a.inChart_baseChange i y hy _) : VFU) = rv 𝕌 twistUniformizer ↔
    ((y.baseChange (nearbyJetTraceTruncate m)).hom.appTop ≫ (Scheme.ΓSpecIso (.of (arcJetRing m))).hom) f =
      arcJetT m ^ (m : ℕ) := by
  unfold nearbyFunctionValue
  rw [a.eval_baseChange i y hy (nearbyJetTraceIntegral m), AlgHom.comp_apply, nearbyJetTraceIntegral_rv_iff,
    ← nearbyJetTrace_global_eval f a i _ (a.inChart_baseChange i y hy (nearbyJetTraceTruncate m)),
    a.eval_baseChange i y hy (nearbyJetTraceTruncate m), AlgHom.comp_apply]

variable {X : Object} {hX : TrivialAction X} {f : Γ(X.scheme, ⊤)} {a : AffineCoordinates X}
variable {c : ResidueChart (nearbyZero hX f)} {hc : c.cover = nearbyZeroCoordinates hX f a}
variable {d : ℕ} {j : c.pres.index} (T : NearbyTubeStratification hX f a c hc d j)
variable (k : NearbyTubeStratumIndex hX f a c hc d j)

private theorem nearbyJetTrace_stratum_label (z : T.domain k) (v : (c.pres.piece j).Points ℂ)
    (hv : (((v.map (c.pres.inclusion j)).map (nearbyZeroInclusion hX f)).baseChange (Algebra.ofId ℂ _)) =
      reduceLocalPoint (T.point k z).val) (l : Fin (c.dim j)) :
    eRV ambient (linePoint 0 (labelSpaceCoords (v.map (c.emb j)) l)) = ((T.source k).h z).val l := by
  let x := T.point k z
  let K := IsLocalRing.ResidueField 𝒪U
  let η : ℂ →ₐ[ℂ] K := Algebra.ofId ℂ K
  let u := (nearbyZeroInclusion hX f).comp (c.pres.inclusion j)
  have hu : x.val.closedImage ∈ nearbyTubeCentres hX f c j :=
    (T.subset k (T.point_mem_centres k z)).1.1
  obtain ⟨w, hw, hr⟩ := nearbyTube_label_residue hX f a c hc j x.val x.property hu
  have e : w = v.baseChange η := by
    have hh : w.map u = (v.baseChange η).map u := by
      rw [← Object.Points.map_baseChange, ← Object.Points.map_comp, ← Object.Points.map_comp]
      exact hw.trans hv.symm
    let nearbyJetTraceResidueImmersion : IsImmersion (c.pres.inclusion j).hom := c.pres.immersion j
    let nearbyJetTraceZeroImmersion := nearbyZeroInclusion_isClosedImmersion hX f
    let nearbyJetTraceMono : Mono u.hom := by
      change Mono ((c.pres.inclusion j).hom ≫ (nearbyZeroInclusion hX f).hom)
      infer_instance
    exact Object.Points.ext ((cancel_mono u.hom).mp (congrArg Object.Points.hom hh))
  let P := nearbyTubePolynomials hX f a c hc j l
  have hz : IsLocalRing.residue 𝒪U (MvPolynomial.aeval (a.coords _ x.val x.property) P) ≠ 0 := by
    rw [ne_eq, IsLocalRing.residue_eq_zero_iff]
    exact IsLocalRing.notMem_maximalIdeal.mpr
      (nearbyTube_label_isUnit hX f a c hc j x.val x.property hu l)
  have hr' := congrFun (congrArg labelSpaceCoords hr) l
  unfold reduceLocalPoint at hr'
  rw [e, ← Object.Points.map_baseChange, labelSpaceCoords_baseChange] at hr'
  rw [labelSpaceCoords_baseChange, labelSpaceCoords_point] at hr'
  have hrv := (nearbyJetTrace_unit_rv_residue_iff
    (MvPolynomial.aeval (a.coords _ x.val x.property) P) (labelSpaceCoords (v.map (c.emb j)) l) hz).mpr hr'
  have hlabel := congrFun (nearbyTube_label hX f a c hc j ⟨z.val, z.property.1⟩) l
  change ((T.source k).h z).val l = _ at hlabel
  rw [hlabel]
  have ha : z.val.1 = fun s => ((a.coords _ x.val x.property s : 𝒪U) : VFU) :=
    funext fun s => (nearbyStratumPoint_coords a _ (T.domain k) (domain_subset_integral T k) z s).symm
  rw [ha]
  exact hrv.trans (congrArg (rv 𝕌)
    (MvPolynomial.comp_aeval_apply (a.coords _ x.val x.property) ambientIntegralInclusion P))

end NearbyJetGeometry

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology FirstOrder FirstOrder.Language
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal EquivariantVariety

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private def nearbyJetCoordinateIso (X Y : DiagonalConstructible.Object)
    (coord : Fin Y.arity → Fin X.arity)
    (hw : ∀ j, X.weights (coord j) = Y.weights j)
    (hmaps : ∀ x : X.domain, x.val ∘ coord ∈ Y.domain)
    (hb : Function.Bijective
      (fun x : X.domain => (⟨x.val ∘ coord, hmaps x⟩ : Y.domain))) :
    DiagonalConstructible.Iso X Y := by
  let F : X.domain ≃ Y.domain := Equiv.ofBijective _ hb
  have hF (x : X.domain) : (F x).val = x.val ∘ coord := rfl
  have hG : framedEquivGraph X.domain Y.domain F =
      ((fun z => z ∘ Fin.castAdd Y.arity) ⁻¹' X.domain) ∩
        ⋂ j : Fin Y.arity, {z | z (Fin.natAdd X.arity j) = z (Fin.castAdd Y.arity (coord j))} := by
    ext z
    simp only [framedEquivGraph, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter]
    constructor
    · rintro ⟨x, hx, hy⟩
      have hx' : z ∘ Fin.castAdd Y.arity = x.val := hx
      refine ⟨hx'.symm ▸ x.property, fun j => ?_⟩
      rw [congrFun hy j, hF, Function.comp_apply, ← congrFun hx (coord j)]
    · rintro ⟨hx, hy⟩
      refine ⟨⟨_, hx⟩, rfl, ?_⟩
      funext j
      exact hy j
  refine ⟨F, ?_, ?_⟩
  · rw [hG]
    exact (X.definable.preimage_comp (Fin.castAdd Y.arity)).inter
      (Set.definable_iInter_of_finite fun j =>
        (Set.DefinableFun.proj Language.ring (A := (Set.univ : Set ℂ))
          (i := Fin.natAdd X.arity j)).ofPred_eq
          (Set.DefinableFun.proj Language.ring (i := Fin.castAdd Y.arity (coord j))))
  · intro η z
    rw [hG]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
    have hL : rationalAction (Fin.append X.weights Y.weights) η z ∘ Fin.castAdd Y.arity =
        rationalAction X.weights η (z ∘ Fin.castAdd Y.arity) := by
      funext j
      simp only [Function.comp_apply, rationalAction, Fin.append_left]
    rw [hL, X.invariant]
    refine and_congr_right fun _ => forall_congr' fun j => ?_
    simp only [rationalAction, Fin.append_left, Fin.append_right, hw j]
    exact ⟨mul_left_cancel₀ (Units.ne_zero _), congrArg _⟩

open private tubeVolume_constructible_image tubeVolume_graphClass
    tubeVolume_pairCoords smoothTubeVolume_affine_closedImage smoothTubeVolume_point_lift
    smoothTubeVolume_restrict_constructibleCls tubeVolume_pullbackPairCoords
    from MotivicDualitySection2.SmoothTubeVolume
open private arcCentre_preimage_constructible arcCentre_preimage_invariant
    from MotivicDualitySection2.NearbyArcs

section LabelGraph

variable {U B P : Object} {n e : ℕ} {q : Fin n → ℚ}
variable (incl : Morphism U (rationalAffineObject q)) [IsImmersion incl.hom]
variable (p : Morphism U B) (i : Morphism P B) [IsImmersion i.hom]
variable (emb : Morphism P (labelSpace e))
variable (C : Set U.scheme) (hC : IsConstructible C) (hiC : U.Invariant C)

local notation "W" => commonImmersionObject p i
local notation "a" => commonImmersionLeft p i
local notation "k" => emb.comp (commonImmersionRight p i)
local notation "Q" => Fin.append q (fun _ : Fin e => (0 : ℚ))
local notation "F" => rationalAffinePair q (fun _ : Fin e => 0) (incl.comp a) k
local notation "E" => (Morphism.hom (a)) ⁻¹' C

private theorem nearbyJetGraph_immersion : IsImmersion (F).hom := by
  let nearbyJetGraphLeft : IsImmersion (a).hom := reducedPullbackFst_immersion p i
  let nearbyJetGraphIncl : IsImmersion (incl.comp a).hom := Morphism.comp_immersion incl a
  exact rationalAffinePair_immersion q _ _ _

include hC hiC in
private theorem nearbyJetGraph_constructible : IsConstructible ((F).hom '' E) := by
  let nearbyJetGraphClosed := nearbyJetGraph_immersion incl p i emb
  exact tubeVolume_constructible_image F E (arcCentre_preimage_constructible a hC)
    (arcCentre_preimage_invariant a hiC)

include hiC in
omit [IsImmersion incl.hom] in
private theorem nearbyJetGraph_invariant : (rationalAffineObject Q).Invariant ((F).hom '' E) := by
  have hE := arcCentre_preimage_invariant a hiC
  have h (η : CompatibleRoots ℂ) (x : (W).scheme) :
      (F).hom (schemePointAction (W).action η x) =
        schemePointAction (rationalAffineObject Q).action η ((F).hom x) :=
    congrArg (fun hom : (W).scheme ⟶ (rationalAffineObject Q).scheme => hom x) ((F).equivariant η)
  intro η z
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, hF⟩
    refine ⟨schemePointAction (W).action η⁻¹ x, (hE η⁻¹ x).mpr hx, ?_⟩
    rw [h, hF, ← schemePointAction_mul, inv_mul_cancel, schemePointAction_one]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨schemePointAction (W).action η x, (hE η x).mpr hx, h η x⟩

private def nearbyJetGraph : DiagonalConstructible.Object :=
  DiagonalConstructible.spectrumObject Q ((F).hom '' E) (nearbyJetGraph_constructible incl p i emb C hC hiC)
    (nearbyJetGraph_invariant incl p i emb C hiC)

private theorem nearbyJetGraph_mem (z : Fin (n + e) → ℂ) :
    z ∈ (nearbyJetGraph incl p i emb C hC hiC).domain ↔
      ∃ (x : U.Points ℂ) (v : P.Points ℂ), x.closedImage ∈ C ∧ v.map i = x.map p ∧
        z = Fin.append (affinePointsEquiv q ℂ (x.map incl)) (labelSpaceCoords (v.map emb)) := by
  change complexTupleSpectrumPoint z ∈ (F).hom '' E ↔ _
  rw [← tubeVolume_pullbackPairCoords incl p i emb C z]
  let nearbyJetGraphClosed := nearbyJetGraph_immersion incl p i emb
  constructor
  · rintro ⟨w, hw, hF⟩
    let b := (affinePointsEquiv Q ℂ).symm z
    have hb : b.closedImage = complexTupleSpectrumPoint z := by
      exact (smoothTubeVolume_affine_closedImage Q z)
    obtain ⟨x, hx⟩ := smoothTubeVolume_point_lift F b ⟨w, hF.trans hb.symm⟩
    refine ⟨x, ?_, ?_⟩
    · have he : x.closedImage = w := (F).hom.isEmbedding.injective
        ((congrArg Object.Points.closedImage hx).trans (hb.trans hF.symm))
      change (a).hom x.closedImage ∈ C
      rwa [he]
    · have he := congrArg (affinePointsEquiv Q ℂ) hx
      rw [tubeVolume_pairCoords] at he
      exact ((affinePointsEquiv Q ℂ).apply_symm_apply z).symm.trans he.symm
  · rintro ⟨x, hx, he⟩
    refine ⟨x.closedImage, hx, ?_⟩
    change (x.map F).closedImage = complexTupleSpectrumPoint z
    rw [← (affinePointsEquiv Q ℂ).symm_apply_apply (x.map F), smoothTubeVolume_affine_closedImage,
      tubeVolume_pairCoords, he]
    congr 2

private theorem nearbyJetGraph_class :
    labelCls (nearbyJetGraph incl p i emb C hC hiC) (Fin.natAdd n)
        (fun l => Fin.append_right q (fun _ : Fin e => 0) l) =
      K0.push emb (K0.restrict i (K0.constructibleCls ⟨U, p⟩ C hC hiC)) := by
  let nearbyJetGraphLeft : IsImmersion (a).hom := reducedPullbackFst_immersion p i
  let nearbyJetGraphIncl : IsImmersion (incl.comp a).hom := Morphism.comp_immersion incl a
  let D := complexSpectrumExtension (nearbyJetGraph incl p i emb C hC hiC).domain
    (nearbyJetGraph incl p i emb C hC hiC).definable
  let hD : IsConstructible D := complexSpectrumExtension_constructible _ _
  let hiD : (rationalAffineObject Q).Invariant D :=
    complexSpectrumExtension_invariant _ _ _ (nearbyJetGraph incl p i emb C hC hiC).invariant
  let hE := arcCentre_preimage_constructible a hC
  let hiE := arcCentre_preimage_invariant a hiC
  rw [smoothTubeVolume_restrict_constructibleCls ⟨U, p⟩ i C hC hiC hE hiE, K0.push_constructibleCls]
  change K0.constructibleCls ⟨_, labelMap Q (Fin.natAdd n) _⟩ D hD hiD =
    K0.constructibleCls ⟨W, k⟩ E hE hiE
  refine tubeVolume_graphClass (incl.comp a) k E hE hiE D hD hiD (fun z => ?_)
  rw [complexSpectrumExtension_point]
  exact (nearbyJetGraph_mem incl p i emb C hC hiC z).trans
    (tubeVolume_pullbackPairCoords incl p i emb C z).symm

end LabelGraph

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open scoped BigOperators

open private arcIndependence_mor_ext from MotivicDualitySection2.NearbyArcsIndependence

private theorem nearbyJetPushRestrictConstructible {B P : Object} (i : Morphism P B)
    [IsImmersion i.hom] (Y : Rel B) (D : Set Y.source.scheme) (hD : IsConstructible D)
    (hiD : Y.source.Invariant D) (h : Y.map.hom '' D ⊆ Set.range i.hom) :
    K0.push i (K0.restrict i (K0.constructibleCls Y D hD hiD)) =
      K0.constructibleCls Y D hD hiD := by
  let c := Classical.choice (invariant_constructible_immersed_presentation Y.source D hD hiD)
  let nearbyJetPresentationFinite : Fintype c.index := c.finite
  rw [K0.constructibleCls_eq Y D hD hiD c]
  change K0.push i (K0.restrict i (∑ j, K0.cls ⟨c.piece j, Y.map.comp (c.inclusion j)⟩)) =
    ∑ j, K0.cls ⟨c.piece j, Y.map.comp (c.inclusion j)⟩
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let p := Y.map.comp (c.inclusion j)
  let q := i.factorThrough p (by
    rintro _ ⟨x, rfl⟩
    exact h ⟨(c.inclusion j).hom x, c.contained j (Set.mem_range_self _), rfl⟩)
  have hp : i.comp q = p := by
    apply arcIndependence_mor_ext
    exact Morphism.factorThrough_fac i p _
  change K0.push i (K0.restrict i (K0.cls ⟨c.piece j, p⟩)) = K0.cls ⟨c.piece j, p⟩
  rw [← hp]
  let X : Rel P := ⟨c.piece j, q⟩
  change K0.push i (K0.restrict i (K0.cls (X.push i))) = K0.cls (X.push i)
  rw [← K0.push_cls, K0.restrict_push_self]

section JetArcSupport

open private ArcChartData ArcChartData.relative ArcChartData.centre ArcChartData.relative_centre
  ArcChartData.closedImmersion arcIndependence_mor_ext centreClass
  from MotivicDualitySection2.NearbyArcsIndependence

attribute [local instance] ArcChartData.closedImmersion

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))
    (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f))
    (hc : c.cover = nearbyZeroCoordinates hX f a) {d : ℕ}
    (T : ∀ j, NearbyTubeStratification hX f a c hc d j)
    (m : ℕ+) (j : c.pres.index) (k : NearbyTubeStratumIndex hX f a c hc d j)

local instance nearbyJetPieceImmersion : IsImmersion (c.pres.inclusion j).hom :=
  c.pres.immersion j

private theorem nearbyJetArcStratumClass_supported :
    K0.push (c.pres.inclusion j) (K0.restrict (c.pres.inclusion j)
      (nearbyJetArcStratumClass hX f a c hc T m j k)) =
    nearbyJetArcStratumClass hX f a c hc T m j k := by
  let C := nearbyJetArcChart hX f a (nearbyTubeChart hX f a c hc j)
  unfold nearbyJetArcStratumClass centreClass
  apply nearbyJetPushRestrictConstructible
  rintro _ ⟨z, hz, rfl⟩
  have hcentre : (ArcChartData.centre C m).hom z ∈ (T j).centres k := hz
  obtain ⟨w, hw⟩ := ((T j).subset k hcentre).1.1
  refine ⟨w, (nearbyZeroInclusion hX f).hom.isEmbedding.injective ?_⟩
  change ((c.pres.inclusion j).hom ≫ (nearbyZeroInclusion hX f).hom) w =
    ((ArcChartData.relative C hX m).map.hom ≫ (nearbyZeroInclusion hX f).hom) z
  rwa [ArcChartData.relative_centre]

end JetArcSupport

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Truncation

open private ArcChartData ArcChartData.emb ArcChartData.poly ArcChartData.relative ArcChartData.centre ArcChartData.closedImmersion centreClass
  from MotivicDualitySection2.NearbyArcsIndependence

open private arcCentre_preimage_constructible arcCentre_preimage_invariant
  from MotivicDualitySection2.NearbyArcs

attribute [local instance] ArcChartData.closedImmersion

section JetTraceProjection

set_option maxHeartbeats 1200000
variable {X : Object} {hX : TrivialAction X} {f : Γ(X.scheme, ⊤)}
    {a : AffineCoordinates X} {c : ResidueChart (nearbyZero hX f)}
    {hc : c.cover = nearbyZeroCoordinates hX f a} {d : ℕ} {j : c.pres.index}
    (T : NearbyTubeStratification hX f a c hc d j)
    (k : NearbyTubeStratumIndex hX f a c hc d j) (m : ℕ+)

local instance nearbyJetTraceProjectionPieceImmersion : IsImmersion (c.pres.inclusion j).hom :=
  c.pres.immersion j

local notation "i" => nearbyTubeChart hX f a c hc j
local notation "b" => bOne (d := d) m
local notation "J" => a.n (i) * ((m : ℕ) + 1)

/-- The jet coefficients together with the image of the centre in the label space. -/
def nearbyJetArcGraph : DiagonalConstructible.Object :=
  let C := nearbyJetArcChart hX f a i
  nearbyJetGraph (arcInclusion (ArcChartData.emb C) (ArcChartData.poly C) m) (ArcChartData.relative C hX m).map (c.pres.inclusion j)
    (c.emb j) ((ArcChartData.centre C m).hom ⁻¹' T.centres k)
    (arcCentre_preimage_constructible (ArcChartData.centre C m) (T.constructible k))
    (arcCentre_preimage_invariant (ArcChartData.centre C m) (hX.invariant _))

/-- The arc coefficient indices retained in the tube trace, including the centre and label blocks. -/
private def nearbyJetTraceArcIndices :
    Fin (T.jetTraceObject k m).arity → Fin (nearbyJetArcGraph T k m).arity :=
  fun x => Sum.elim
    (fun y : Idx b => Fin.castAdd (c.dim j) (jetIndex m (k.1 y.1) y.2))
    (Fin.addCases
      (fun y : Fin (T.graph k).A.rvArity =>
        Fin.castAdd (c.dim j) (jetIndex m (T.centreIndices k y).val 0))
      (Fin.natAdd J))
    ((εt b (T.diamond k).labels).symm x)

/-- Read the coefficients and labels retained by the tube trace. -/
def nearbyJetTraceArcProject (z : Fin (nearbyJetArcGraph T k m).arity → ℂ) :
    Fin (T.jetTraceObject k m).arity → ℂ :=
  z ∘ nearbyJetTraceArcIndices T k m

/-- The coefficient projection preserves the reparametrization weights. -/
private theorem nearbyJetTraceArcIndices_weight (x : Fin (T.jetTraceObject k m).arity) :
    (nearbyJetArcGraph T k m).weights (nearbyJetTraceArcIndices T k m x) =
      (T.jetTraceObject k m).weights x := by
  change Fin.append (jetWeights (a.n (i)) m) (fun _ : Fin (c.dim j) => (0 : ℚ))
    (nearbyJetTraceArcIndices T k m x) = stdWt m b 0 ((εt b (T.diamond k).labels).symm x)
  unfold nearbyJetTraceArcIndices
  rcases (εt b (T.diamond k).labels).symm x with vf | rv
  · simp only [Sum.elim_inl, Fin.append_left, jetWeights_jetIndex]
    rfl
  · change Fin ((T.graph k).A.rvArity + c.dim j) at rv
    induction rv using Fin.addCases with
    | left y => simp [stdWt, zlev]
    | right y => simp [stdWt, zlev]

/-- The coefficient projection reads the label coordinates from the arc label block. -/
private theorem nearbyJetTraceArcIndices_label (l : Fin (c.dim j)) :
    nearbyJetTraceArcIndices T k m
        (εt b (T.diamond k).labels (Sum.inr (T.labelBlock k l))) = Fin.natAdd J l := by
  unfold nearbyJetTraceArcIndices
  rw [Equiv.symm_apply_apply]
  simp only [Sum.elim_inr]
  have he : T.labelBlock k l = Fin.natAdd (T.graph k).A.rvArity l := by
    apply Fin.ext
    change (T.graph k).A.rvArity + c.dim j - c.dim j + l.val = (T.graph k).A.rvArity + l.val
    omega
  rw [he, Fin.addCases_right]

open DiamondIntegral.Section8.Closed (ambient)

variable (S : ∀ j, NearbyTubeStratification hX f a c hc d j)

local instance nearbyJetTraceProjectionEmbImmersion : IsImmersion (c.emb j).hom :=
  c.emb_immersion j

/-- The labelled arc graph class is the stratum arc class restricted to the selected residue piece. -/
private theorem nearbyJetArcGraph_class :
    labelCls (nearbyJetArcGraph (S j) k m) (Fin.natAdd J) (fun l =>
      Fin.append_right (jetWeights (a.n (i)) m) (fun _ : Fin (c.dim j) => 0) l) =
      K0.push (c.emb j) (K0.restrict (c.pres.inclusion j)
        (nearbyJetArcStratumClass hX f a c hc S m j k)) := by
  unfold nearbyJetArcGraph nearbyJetArcStratumClass centreClass
  exact nearbyJetGraph_class _ _ _ _ _ _ _

/-- The normalized coefficient class of a tube stratum transported to the zero locus. -/
def nearbyJetTraceStratumClass : RS (nearbyZero hX f) :=
  RS.push (c.pres.inclusion j) (RS.restrict (c.emb j)
    (fullClassOver m b {0} (strace_definableOver ambient 0 (T.diamond k).carrier)
      (T.jetTrace_invariant k m) (T.jetTrace_covers k m) (Sum.inr ∘ T.labelBlock k)))

/-- A bijective arc coefficient projection identifies the transported stratum trace with its arc class. -/
private theorem nearbyJetTraceStratumClass_eq_of_bijOn
    (hproj : Set.BijOn (nearbyJetTraceArcProject (S j) k m)
      (nearbyJetArcGraph (S j) k m).domain ((S j).jetTraceObject k m).domain) :
    nearbyJetTraceStratumClass (S j) k m =
      Linv ((m : ℕ) * d) • RS.ofK0 (nearbyZero hX f)
        (nearbyJetArcStratumClass hX f a c hc S m j k) := by
  let U := nearbyJetArcGraph (S j) k m
  let V := (S j).jetTraceObject k m
  let e := nearbyJetTraceArcIndices (S j) k m
  have hm (z : U.domain) : z.val ∘ e ∈ V.domain := hproj.mapsTo z.property
  let F := nearbyJetCoordinateIso U V e (nearbyJetTraceArcIndices_weight (S j) k m) hm
    ⟨fun x y h => Subtype.ext (hproj.injOn x.property y.property (congrArg Subtype.val h)),
      fun y => by
        obtain ⟨x, hx, he⟩ := hproj.surjOn y.property
        exact ⟨⟨x, hx⟩, Subtype.ext he⟩⟩
  have hlabel := labelCls_iso F (Fin.natAdd J)
    (εt b ((S j).diamond k).labels ∘ Sum.inr ∘ (S j).labelBlock k)
    (fun l => Fin.append_right (jetWeights (a.n (i)) m) (fun _ : Fin (c.dim j) => 0) l)
    ((S j).jetTraceObject_label_weights k m) (fun x l =>
      (congrArg x.val (nearbyJetTraceArcIndices_label (S j) k m l)).symm)
  unfold nearbyJetTraceStratumClass
  rw [(S j).jetTrace_fullClassOver k m, ← hlabel, nearbyJetArcGraph_class k m S,
    map_smul, map_smul, RS.restrict_ofK0, K0.restrict_push_self, RS.push_ofK0,
    nearbyJetArcStratumClass_supported hX f a c hc S m j k]

attribute [local instance] ImmersedPresentation.finite

/-- The transported traces on one residue piece add up to the normalized arc class on that piece when
the projections of its strata are bijective. -/
private theorem nearbyJetTracePieceClass_eq_of_bijOn
    (hproj : ∀ k, Set.BijOn (nearbyJetTraceArcProject (S j) k m)
      (nearbyJetArcGraph (S j) k m).domain ((S j).jetTraceObject k m).domain) :
    (∑ k, nearbyJetTraceStratumClass (S j) k m) =
      Linv ((m : ℕ) * d) • RS.ofK0 (nearbyZero hX f)
        (∑ k, nearbyJetArcStratumClass hX f a c hc S m j k) := by
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => nearbyJetTraceStratumClass_eq_of_bijOn k m S (hproj k)

/-- Bijective coefficient projections on the strata give the normalized arc class over the zero locus. -/
private theorem nearbyTube_jetTrace_of_bijOn
    (P : TubePresentation X) (hP : ∀ α β, P.b α β = 0) (g : ArcPolynomialRepresentatives P f)
    (hproj : ∀ j k, Set.BijOn (nearbyJetTraceArcProject (S j) k m)
      (nearbyJetArcGraph (S j) k m).domain ((S j).jetTraceObject k m).domain) :
    (∑ j, ∑ k, nearbyJetTraceStratumClass (S j) k m) =
      Linv ((m : ℕ) * d) • RS.ofK0 (nearbyZero hX f) (arcClass hX P hP f g m) := by
  rw [arcClass_eq_sum_nearbyJetArcStratumClass hX f a c hc S P hP g m, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => nearbyJetTracePieceClass_eq_of_bijOn m S (hproj j)

end JetTraceProjection
end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Truncation

open private ArcChartData ArcChartData.emb ArcChartData.poly ArcChartData.incl ArcChartData.relative
  ArcChartData.centre ArcChartData.relative_centre ArcChartData.closedImmersion ArcChartData.jet
  ArcChartData.jet_centre ArcChartData.jet_injective from MotivicDualitySection2.NearbyArcsIndependence
open private arcObject_points_coords arcJetTupleEquiv arcJetExpansion from MotivicDualitySection2.NearbyArcs

attribute [local instance] ArcChartData.closedImmersion

section

variable {X : Object} {hX : TrivialAction X} {f : Γ(X.scheme, ⊤)}
    {a : AffineCoordinates X} {c : ResidueChart (nearbyZero hX f)}
    {hc : c.cover = nearbyZeroCoordinates hX f a} {d : ℕ} {j : c.pres.index}
    (T : NearbyTubeStratification hX f a c hc d j)
    (k : NearbyTubeStratumIndex hX f a c hc d j) (m : ℕ+)

local instance nearbyJetTraceInjectPieceImmersion : IsImmersion (c.pres.inclusion j).hom :=
  c.pres.immersion j

set_option maxHeartbeats 1600000 in
/-- The retained label determines the centre, and the selected jet coordinates determine the jet there. -/
private theorem nearbyJetTraceArcProject_injOn :
    Set.InjOn (nearbyJetTraceArcProject T k m) (nearbyJetArcGraph T k m).domain := by
  let i := nearbyTubeChart hX f a c hc j
  let C := nearbyJetArcChart hX f a i
  let A := (ArcChartData.relative C hX m).source
  let p := (ArcChartData.relative C hX m).map
  let W := arcInclusion (ArcChartData.emb C) (ArcChartData.poly C) m
  have hmem (w : Fin (nearbyJetArcGraph T k m).arity → ℂ) (hw : w ∈ (nearbyJetArcGraph T k m).domain) :
      ∃ (x : A.Points ℂ) (v : (c.pres.piece j).Points ℂ),
        (ArcChartData.centre C m).hom x.closedImage ∈ T.centres k ∧
        v.map (c.pres.inclusion j) = x.map p ∧
        w = Fin.append (affinePointsEquiv (jetWeights (a.n i) m) ℂ (x.map W))
          (labelSpaceCoords (v.map (c.emb j))) := by
    unfold nearbyJetArcGraph at hw
    exact (nearbyJetGraph_mem _ _ _ _ _ _ _ _).mp hw
  intro u hu v hv huv
  obtain ⟨x, s, hx, hs, rfl⟩ := hmem u hu
  obtain ⟨y, t, _, ht, rfl⟩ := hmem v hv
  have hst : s = t := by
    have hl : labelSpaceCoords (s.map (c.emb j)) = labelSpaceCoords (t.map (c.emb j)) := by
      funext l
      have h := congrFun huv (εt (bOne (d := d) m) (T.diamond k).labels (Sum.inr (T.labelBlock k l)))
      have he : nearbyJetTraceArcIndices T k m
          (εt (bOne (d := d) m) (T.diamond k).labels (Sum.inr (T.labelBlock k l))) =
            Fin.natAdd (a.n i * ((m : ℕ) + 1)) l := nearbyJetTraceArcIndices_label T k m l
      simp only [nearbyJetTraceArcProject, Function.comp_apply, he] at h
      exact (Fin.append_right (affinePointsEquiv (jetWeights (a.n i) m) ℂ (x.map W))
        (labelSpaceCoords (s.map (c.emb j))) l).symm.trans
        (h.trans (Fin.append_right _ _ l))
    have hlabel : s.map (c.emb j) = t.map (c.emb j) := by
      simpa only [labelSpacePoint_coords] using congrArg labelSpacePoint hl
    let nearbyJetTraceInjectEmbImmersion : IsImmersion (c.emb j).hom := c.emb_immersion j
    exact Object.Points.ext ((cancel_mono (c.emb j).hom).mp (congrArg Object.Points.hom hlabel))
  subst t
  have hxy : x.map p = y.map p := hs.symm.trans ht
  have hcentre (z : A.Points ℂ) :
      (ArcChartData.jet C m z).baseChange (arcJetAtZero m) =
        (z.map p).map (nearbyZeroInclusion hX f) := by
    rw [ArcChartData.jet_centre]
    apply Object.Points.ext
    change z.hom ≫ (ArcChartData.centre C m).hom =
      (z.hom ≫ p.hom) ≫ (nearbyZeroInclusion hX f).hom
    rw [Category.assoc, ArcChartData.relative_centre]
  have hcentre' : (ArcChartData.jet C m x).baseChange (arcJetAtZero m) =
      (ArcChartData.jet C m y).baseChange (arcJetAtZero m) := by rw [hcentre, hcentre, hxy]
  have hlocus : ((ArcChartData.jet C m x).baseChange (arcJetAtZero m)).closedImage ∈
      a.etaleLocus i k.1 := by
    rw [ArcChartData.jet_centre]
    exact (T.subset k hx).1.2
  have hin (z : A.Points ℂ) : a.InChart i (ArcChartData.jet C m z) :=
    nearbyJetArc_inChart hX a i (arcObject_points (ArcChartData.emb C) (ArcChartData.poly C) m z).val
  have hcoord (z : A.Points ℂ) :
      a.coords i (ArcChartData.jet C m z) (hin z) =
        arcJetTupleEquiv (a.n i) m (affinePointsEquiv (jetWeights (a.n i) m) ℂ (z.map W)) := by
    refine (nearbyJetArc_chartCoords hX a i
      (arcObject_points (ArcChartData.emb C) (ArcChartData.poly C) m z).val).trans ?_
    exact arcObject_points_coords (ArcChartData.emb C) (ArcChartData.poly C) m z
  have hselected : a.selectedCoords i k.1 (ArcChartData.jet C m x) (hin x) =
      a.selectedCoords i k.1 (ArcChartData.jet C m y) (hin y) := by
    funext l
    change a.coords i (ArcChartData.jet C m x) (hin x) (k.1 l) =
      a.coords i (ArcChartData.jet C m y) (hin y) (k.1 l)
    rw [hcoord, hcoord]
    change arcJetExpansion m (fun n => affinePointsEquiv _ ℂ (x.map W) (jetIndex m (k.1 l) n)) =
      arcJetExpansion m (fun n => affinePointsEquiv _ ℂ (y.map W) (jetIndex m (k.1 l) n))
    congr 1
    funext n
    change affinePointsEquiv (jetWeights (a.n i) m) ℂ (x.map W) (jetIndex m (k.1 l) n) =
      affinePointsEquiv (jetWeights (a.n i) m) ℂ (y.map W) (jetIndex m (k.1 l) n)
    have h := congrFun huv (εt (bOne (d := d) m) (T.diamond k).labels (Sum.inl ⟨l, n⟩))
    simpa only [nearbyJetTraceArcProject, Function.comp_apply, nearbyJetTraceArcIndices,
      Equiv.symm_apply_apply, Sum.elim_inl, Fin.append_left] using h
  have hjets := nearbyJetTrace_jet_ext a i k.1 m (hin x) (hin y) hlocus hcentre' hselected
  rw [ArcChartData.jet_injective C m hjets]

end
end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Truncation

section
variable {X : Object} {hX : TrivialAction X} {f : Γ(X.scheme, ⊤)}
    {a : AffineCoordinates X} {c : ResidueChart (nearbyZero hX f)}
    {hc : c.cover = nearbyZeroCoordinates hX f a} {d : ℕ} {j : c.pres.index}
    (T : NearbyTubeStratification hX f a c hc d j)
    (k : NearbyTubeStratumIndex hX f a c hc d j) (m : ℕ+)

local notation "i" => nearbyTubeChart hX f a c hc j
local notation "J" => a.n (i) * ((m : ℕ) + 1)

/-- Equality to a projected jet tuple is determined by the selected jets, centre, and label coordinates. -/
private theorem nearbyJetTraceArcProject_eq_iff
    (z : Fin (nearbyJetArcGraph T k m).arity → ℂ) (w : Fin (T.jetTraceObject k m).arity → ℂ) :
    nearbyJetTraceArcProject T k m z = w ↔
      (∀ v : Idx (bOne (d := d) m),
        z (Fin.castAdd (c.dim j) (jetIndex m (k.1 v.1) v.2)) = w (εt (bOne (d := d) m) (T.diamond k).labels (Sum.inl v))) ∧
      (∀ v : Fin (T.graph k).A.rvArity,
        z (Fin.castAdd (c.dim j) (jetIndex m (T.centreIndices k v).val 0)) =
          w (εt (bOne (d := d) m) (T.diamond k).labels (Sum.inr (Fin.castAdd (c.dim j) v)))) ∧
      ∀ l, z (Fin.natAdd J l) = w (εt (bOne (d := d) m) (T.diamond k).labels (Sum.inr (T.labelBlock k l))) := by
  have hleft (v : Idx (bOne (d := d) m)) :
      nearbyJetTraceArcProject T k m z (εt (bOne (d := d) m) (T.diamond k).labels (Sum.inl v)) =
        z (Fin.castAdd (c.dim j) (jetIndex m (k.1 v.1) v.2)) := by
    simp only [nearbyJetTraceArcProject, Function.comp_apply, nearbyJetTraceArcIndices,
      Equiv.symm_apply_apply, Sum.elim_inl]
  have hcentre (v : Fin (T.graph k).A.rvArity) :
      nearbyJetTraceArcProject T k m z (εt (bOne (d := d) m) (T.diamond k).labels (Sum.inr (Fin.castAdd (c.dim j) v))) =
        z (Fin.castAdd (c.dim j) (jetIndex m (T.centreIndices k v).val 0)) := by
    simp only [nearbyJetTraceArcProject, Function.comp_apply, nearbyJetTraceArcIndices,
      Equiv.symm_apply_apply, Sum.elim_inr, Fin.addCases_left]
  have hlabel (l : Fin (c.dim j)) :
      nearbyJetTraceArcProject T k m z (εt (bOne (d := d) m) (T.diamond k).labels (Sum.inr (T.labelBlock k l))) =
        z (Fin.natAdd J l) := by
    simp only [nearbyJetTraceArcProject, Function.comp_apply, nearbyJetTraceArcIndices_label]
  constructor
  · rintro rfl
    exact ⟨fun v => (hleft v).symm, fun v => (hcentre v).symm, fun l => (hlabel l).symm⟩
  · rintro ⟨hVF, hCentre, hLabel⟩
    funext x
    obtain ⟨v, rfl⟩ := (εt (bOne (d := d) m) (T.diamond k).labels).surjective x
    rcases v with v | v
    · exact (hleft v).trans (hVF v)
    · change Fin ((T.graph k).A.rvArity + c.dim j) at v
      induction v using Fin.addCases with
      | left r => exact (hcentre r).trans (hCentre r)
      | right l =>
        have hl : T.labelBlock k l = Fin.natAdd (T.graph k).A.rvArity l := by
          apply Fin.ext
          change (T.graph k).A.rvArity + c.dim j - c.dim j + l.val = (T.graph k).A.rvArity + l.val
          omega
        rw [← hl]
        exact (hlabel l).trans (hLabel l)

end
end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Truncation
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open Labelled

local instance nearbyJetTraceArcMapStructure : LRV.Structure Carrier := canonicalInterpret
local instance nearbyJetTraceArcMapModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

open private ArcChartData ArcChartData.emb ArcChartData.poly ArcChartData.incl ArcChartData.represents
  ArcChartData.centre ArcChartData.relative ArcChartData.relative_centre ArcChartData.closedImmersion
  from MotivicDualitySection2.NearbyArcsIndependence
open private arcCentre_preimage_constructible arcCentre_preimage_invariant
  arcObject_points_coords arcJetTupleEquiv arcCentreU_coords from MotivicDualitySection2.NearbyArcs
open private nearbyStratumPoint_coords from MotivicDualitySection2.NearbyTube
open private domain_subset_integral from MotivicDualitySection2.NearbyTubeStrata
open private smoothTubeVolume_closedImage_baseChange from MotivicDualitySection2.SmoothTubeVolume

attribute [local instance] ArcChartData.closedImmersion

section JetTraceArcMaps

variable {X : Object} {hX : TrivialAction X} {f : Γ(X.scheme, ⊤)}
    {a : AffineCoordinates X} {c : ResidueChart (nearbyZero hX f)}
    {hc : c.cover = nearbyZeroCoordinates hX f a} {d : ℕ} {j : c.pres.index}
    (T : NearbyTubeStratification hX f a c hc d j)
    (k : NearbyTubeStratumIndex hX f a c hc d j) (m : ℕ+)

local instance nearbyJetTraceArcMapPieceImmersion : IsImmersion (c.pres.inclusion j).hom :=
  c.pres.immersion j

local notation "i" => nearbyTubeChart hX f a c hc j
local notation "b" => bOne (d := d) m

set_option maxHeartbeats 1500000 in
/-- Projecting a labelled arc gives a tuple in the initial tube trace. -/
private theorem nearbyJetTraceArcProject_mapsTo :
    Set.MapsTo (nearbyJetTraceArcProject T k m)
      (nearbyJetArcGraph T k m).domain (T.jetTraceObject k m).domain := by
  intro v hv
  let C := nearbyJetArcChart hX f a i
  let A := (ArcChartData.relative C hX m).source
  let p := (ArcChartData.relative C hX m).map
  let W := arcInclusion (ArcChartData.emb C) (ArcChartData.poly C) m
  have hmem : ∃ (x : A.Points ℂ) (w : (c.pres.piece j).Points ℂ),
      (ArcChartData.centre C m).hom x.closedImage ∈ T.centres k ∧
      w.map (c.pres.inclusion j) = x.map p ∧
      v = Fin.append (affinePointsEquiv (jetWeights (a.n (i)) m) ℂ (x.map W))
        (labelSpaceCoords (w.map (c.emb j))) := by
    unfold nearbyJetArcGraph at hv
    exact (nearbyJetGraph_mem _ _ _ _ _ _ _ _).mp hv
  obtain ⟨x, w, hxc, hw, rfl⟩ := hmem
  let coeff := affinePointsEquiv (jetWeights (a.n (i)) m) ℂ (x.map W)
  let coeffLabel := labelSpaceCoords (w.map (c.emb j))
  let r := (arcObject_points (ArcChartData.emb C) (ArcChartData.poly C) m x).val
  let xj := r.map (ArcChartData.incl C)
  let hxj : a.InChart i xj := nearbyJetArc_inChart hX a i r
  let s := fun p : Fin d => nearbyJetTracePolynomial m (fun e => coeff (jetIndex m (k.1 p) e))
  let x0 := xj.baseChange (arcJetAtZero m)
  have hx0 : x0 = x.map (ArcChartData.centre C m) := by
    change (r.map (ArcChartData.incl C)).baseChange (arcJetAtZero m) = _
    rw [Object.Points.map_baseChange, ← arcObject_points_centre (ArcChartData.emb C) (ArcChartData.poly C) m x]
    rfl
  have hcentre : x0.closedImage ∈ T.centres k := by
    rw [hx0]
    exact hxc
  have hcoords : a.selectedCoords i k.1 xj hxj = nearbyJetTraceTruncate m ∘ s := by
    have hct : a.coords i xj hxj = arcJetTupleEquiv (a.n (i)) m coeff :=
      (nearbyJetArc_chartCoords hX a i r).trans (arcObject_points_coords (ArcChartData.emb C) (ArcChartData.poly C) m x)
    funext l
    change a.coords i xj hxj (k.1 l) = nearbyJetTraceTruncate m (s l)
    rw [congrFun hct (k.1 l)]
    exact (nearbyJetTracePolynomial_truncate m (fun e => coeff (jetIndex m (k.1 l) e))).symm
  obtain ⟨y, hy, hys, hy0, hyj⟩ := nearbyJetTrace_lift_jet a i k.1 m xj hxj
    (T.subset k hcentre).1.2 s hcoords
  let yU := y.baseChange (nearbyJetTraceIntegral m)
  let hyU := a.inChart_baseChange i y hy (nearbyJetTraceIntegral m)
  have huCentre : yU.closedImage ∈ T.centres k := by
    rw [← reduceLocalPoint_closedImage yU, nearbyJetTraceIntegral_reducePoint, hy0,
      smoothTubeVolume_closedImage_baseChange]
    exact hcentre
  have huF : rv 𝕌 (nearbyFunctionValue f a i yU hyU : VFU) = rv 𝕌 twistUniformizer := by
    apply (nearbyJetTrace_function f a i m y hy).mpr
    rw [hyj]
    exact (arcObject_points_f (ArcChartData.emb C) (ArcChartData.poly C) m (ArcChartData.incl C) f (ArcChartData.represents C) x).property
  let z := T.domainOfPoint k yU hyU huCentre huF
  have hzpoint : T.point k z = ⟨yU, hyU⟩ := T.point_domainOfPoint k yU hyU huCentre huF
  have hzcoords (l : Fin (a.n (i))) : z.val.1 l = ((a.coords i yU hyU l : 𝒪U) : VFU) := by
    have hl := (nearbyStratumPoint_coords a i (T.domain k) (domain_subset_integral T k) z l).symm
    change z.val.1 l = ((a.coords i (T.point k z).val (T.point k z).property l : 𝒪U) : VFU) at hl
    rwa [hzpoint] at hl
  have hLabelRV (l : Fin (c.dim j)) :
      eRV ambient (linePoint 0 (coeffLabel l)) = ((T.source k).h z).val l := by
    apply nearbyJetTrace_stratum_label T k z w _ l
    rw [hzpoint, nearbyJetTraceIntegral_reducePoint, hy0]
    change _ = x0.baseChange _
    rw [hx0, hw]
    congr 1
    apply Object.Points.ext
    change (x.hom ≫ (ArcChartData.relative C hX m).map.hom) ≫
      (nearbyZeroInclusion hX f).hom = x.hom ≫ (ArcChartData.centre C m).hom
    rw [Category.assoc, ArcChartData.relative_centre]
  let v' := nearbyJetTraceArcProject T k m (Fin.append coeff coeffLabel)
  change v' ∈ (T.jetTraceObject k m).domain
  refine (T.mem_jetTraceObject_iff k m v').mpr ⟨z, ?_⟩
  rw [T.toDiamond_apply]
  refine Prod.ext (funext fun l => ?_) (funext fun l => ?_)
  · have hproj : v' ∘ εt b (T.diamond k).labels ∘ Sum.inl =
        fun e : Idx b => coeff (jetIndex m (k.1 e.1) e.2) := by
      funext e
      simp only [v', nearbyJetTraceArcProject, nearbyJetTraceArcIndices, Function.comp_apply,
        Equiv.symm_apply_apply, Sum.elim_inl, Fin.append_left]
    change eVF ambient (polyRep m b (v' ∘ εt b (T.diamond k).labels ∘ Sum.inl) l) =
      z.val.1 (k.1 l)
    rw [hproj, ← nearbyJetTracePolynomial_puiseux, ← nearbyJetTraceIntegral_coe]
    change (nearbyJetTraceIntegral m (s l) : VFU) = _
    rw [hzcoords, congrFun (a.coords_baseChange i y hy (nearbyJetTraceIntegral m)) (k.1 l)]
    change _ = (nearbyJetTraceIntegral m (a.selectedCoords i k.1 y hy l) : VFU)
    rw [congrFun hys l]
  · change Fin ((T.graph k).A.rvArity + c.dim j) at l
    induction l using Fin.addCases with
    | left l =>
      let l' := (T.centreIndices k l).val
      have hproj : v' (εt b (T.diamond k).labels (Sum.inr (Fin.castAdd (c.dim j) l))) =
          coeff (jetIndex m l' 0) := by
        simp only [v', nearbyJetTraceArcProject, nearbyJetTraceArcIndices, Function.comp_apply,
          Equiv.symm_apply_apply, Sum.elim_inr, Fin.addCases_left, Fin.append_left, l']
      simp only [ePoint, labelRep, Function.comp_apply, Pi.zero_apply, hproj, zlev,
        Int.cast_zero, zero_div, Fin.append_left]
      rw [hzcoords]
      have hne : IsLocalRing.residue 𝒪U (a.coords i yU hyU l') ≠ 0 := by
        intro habs
        exact (T.centreIndices k l).property
          ((smoothTube_integral_zeroPattern_iff a i yU hyU k.2).mp
            (T.subset k huCentre).2 l' |>.mpr habs)
      apply (nearbyJetTrace_unit_rv_residue_iff _ _ hne).mpr
      have hc0 : a.coords i (y.baseChange nearbyJetTraceAtZero)
          (a.inChart_baseChange i y hy nearbyJetTraceAtZero) l' = coeff (jetIndex m l' 0) := by
        have he : y.baseChange nearbyJetTraceAtZero = (x.map (arcCentreU (ArcChartData.emb C) (ArcChartData.poly C) m)).map (ArcChartData.incl C) :=
          hy0.trans hx0
        have he' := congrArg (fun z : {p : X.Points ℂ // a.InChart i p} => a.coords i z.val z.property l')
          (Subtype.ext he :
            (⟨_, a.inChart_baseChange i y hy nearbyJetTraceAtZero⟩ : {p : X.Points ℂ // a.InChart i p}) =
            ⟨_, nearbyJetArc_inChart hX a i (x.map (arcCentreU (ArcChartData.emb C) (ArcChartData.poly C) m))⟩)
        exact he'.trans ((congrFun (nearbyJetArc_chartCoords hX a i
          (x.map (arcCentreU (ArcChartData.emb C) (ArcChartData.poly C) m))) l').trans (arcCentreU_coords (ArcChartData.emb C) (ArcChartData.poly C) m x l'))
      rw [congrFun (a.coords_baseChange i y hy (nearbyJetTraceIntegral m)) l',
        nearbyJetTraceIntegral_residue]
      rw [congrFun (a.coords_baseChange i y hy nearbyJetTraceAtZero) l'] at hc0
      exact congrArg (algebraMap ℂ (IsLocalRing.ResidueField 𝒪U)) hc0
    | right l =>
      have hproj : v' (εt b (T.diamond k).labels
          (Sum.inr (Fin.natAdd (T.graph k).A.rvArity l))) = coeffLabel l := by
        simp only [v', nearbyJetTraceArcProject, nearbyJetTraceArcIndices, Function.comp_apply,
          Equiv.symm_apply_apply, Sum.elim_inr, Fin.addCases_right]
        exact Fin.append_right coeff coeffLabel l
      simp only [ePoint, labelRep, Function.comp_apply, Pi.zero_apply, hproj, zlev,
        Int.cast_zero, zero_div, Fin.append_right]
      exact hLabelRV l

end JetTraceArcMaps

end MotivicDuality.Section2

namespace MotivicDuality.Section2

section JetTraceSurjectivity

open Classical AlgebraicGeometry CategoryTheory FirstOrder FirstOrder.Language
open scoped AlgebraicGeometry
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Truncation
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open Labelled

local instance nearbyJetTraceSurjectivityStructure : LRV.Structure Carrier := canonicalInterpret
local instance nearbyJetTraceSurjectivityModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

open private ArcChartData.emb ArcChartData.poly ArcChartData.chart ArcChartData.incl
  ArcChartData.relative ArcChartData.relative_centre ArcChartData.centre ArcChartData.arcs
  ArcChartData.represents ArcChartData.closedImmersion ArcChartData.openImmersion
  arcIndependence_mor_ext from MotivicDualitySection2.NearbyArcsIndependence
open private arcObject_points_coords arcJetTupleEquiv arcJetCoeffs arcJetCoeffs_expansion arcJetExpansion
  arcJetAtZero_expansion from MotivicDualitySection2.NearbyArcs
open private nearbyStratumPoint_coords from MotivicDualitySection2.NearbyTube
open private domain_subset_integral from MotivicDualitySection2.NearbyTubeStrata
open private smoothTubeVolume_closedImage_baseChange smoothTubeVolume_point_lift
  from MotivicDualitySection2.SmoothTubeVolume

attribute [local instance] ArcChartData.closedImmersion ArcChartData.openImmersion

variable {X : Object} {hX : TrivialAction X} {f : Γ(X.scheme, ⊤)}
variable {a : AffineCoordinates X} {c : ResidueChart (nearbyZero hX f)}
variable {hc : c.cover = nearbyZeroCoordinates hX f a} {d : ℕ} {j : c.pres.index}
variable (T : NearbyTubeStratification hX f a c hc d j)
variable (k : NearbyTubeStratumIndex hX f a c hc d j) (m : ℕ+)

local notation "i" => nearbyTubeChart hX f a c hc j
local notation "C" => nearbyJetArcChart hX f a i
local notation "b" => bOne (d := d) m

set_option maxHeartbeats 2400000 in
/-- Every initial trace tuple is the projection of a labelled jet of the chart. -/
private theorem nearbyJetTraceArcProject_surjOn :
    Set.SurjOn (nearbyJetTraceArcProject T k m)
      (nearbyJetArcGraph T k m).domain (T.jetTraceObject k m).domain := by
  intro w hw
  let ε := εt b (T.diamond k).labels
  let s : Idx b → ℂ := w ∘ ε ∘ Sum.inl
  let r : Fin (T.diamond k).labels → ℂ := w ∘ ε ∘ Sum.inr
  let S (l : Fin d) := nearbyJetTracePolynomial m (fun j => s ⟨l, j⟩)
  obtain ⟨z, hz⟩ := (T.mem_jetTraceObject_iff k m w).mp hw
  let x := T.point k z
  have htuple := hz.trans (T.toDiamond_apply k z)
  have hxcoords (l : Fin (a.n i)) :
      ((a.coords i x.val x.property l : 𝒪U) : VFU) = z.val.1 l :=
    nearbyStratumPoint_coords a i (T.domain k) (domain_subset_integral T k) z l
  have hs : a.selectedCoords i k.1 x.val x.property = nearbyJetTraceIntegral m ∘ S := by
    funext l
    apply Subtype.ext
    change ((a.coords i x.val x.property (k.1 l) : 𝒪U) : VFU) = _
    rw [hxcoords, Function.comp_apply, nearbyJetTraceIntegral_coe, nearbyJetTracePolynomial_puiseux]
    exact (congrFun (congrArg Prod.fst htuple) l).symm
  have hr (l : Fin (T.graph k).A.rvArity) :
      eRV ambient (linePoint 0 (r (Fin.castAdd (c.dim j) l))) =
        rv 𝕌 ((a.coords i x.val x.property (T.centreIndices k l).val : 𝒪U) : VFU) := by
    rw [hxcoords]
    have h := congrFun (congrArg Prod.snd htuple) (Fin.castAdd (c.dim j) l)
    change eRV ambient (labelRep m 0 r (Fin.castAdd (c.dim j) l)) =
      Fin.append (fun s => rv 𝕌 (z.val.1 (T.centreIndices k s).val))
        ((T.source k).h z).val (Fin.castAdd (c.dim j) l) at h
    rw [Fin.append_left] at h
    simpa only [labelRep, Pi.zero_apply, zlev, Int.cast_zero, zero_div] using h
  let t (l : Fin (a.n i)) :=
    if hl : l ∈ k.2 then 0 else r (Fin.castAdd (c.dim j) ((T.centreIndices k).symm ⟨l, hl⟩))
  have hzero := (smoothTube_integral_zeroPattern_iff a i x.val x.property k.2).mp
    (T.point_mem_zeroPattern k z)
  obtain ⟨x₀, hx₀, ht₀, hred⟩ := nearbyJet_complexCentre a i x.val x.property t (by
    intro l
    by_cases hl : l ∈ k.2
    · rw [show t l = 0 from dite_eq_left hl, map_zero]
      exact (hzero l).mp hl
    · let u := (T.centreIndices k).symm ⟨l, hl⟩
      have hu : (T.centreIndices k u).val = l :=
        congrArg Subtype.val ((T.centreIndices k).apply_symm_apply ⟨l, hl⟩)
      rw [show t l = r (Fin.castAdd (c.dim j) u) from dite_eq_right hl]
      apply (nearbyJetTrace_unit_rv_residue_iff _ _ (fun he => hl ((hzero l).mpr he))).mp
      simpa only [hu] using hr u)
  have hx₀' : x₀.closedImage = x.val.closedImage := by
    simpa only [smoothTubeVolume_closedImage_baseChange, reduceLocalPoint_closedImage] using
      congrArg Object.Points.closedImage hred
  obtain ⟨y, hy, hys, hyc, hyx⟩ := nearbyJetTrace_descend_ambient a i k.1 m x.val x.property
    (T.point_mem_etale k z) x₀ hred S hs
  let yj := y.baseChange (nearbyJetTraceTruncate m)
  obtain ⟨u, hu⟩ := nearbyJetArc_chartLift hX a i yj (a.inChart_baseChange i y hy _)
  have hut : ((u.map (ArcChartData.incl C)).hom.appTop ≫ (Scheme.ΓSpecIso (.of (arcJetRing m))).hom) f =
      arcJetT m ^ (m : ℕ) := by
    change ((u.map (nearbyJetArcChartInclusion hX a i)).hom.appTop ≫
      (Scheme.ΓSpecIso (.of (arcJetRing m))).hom) f = _
    rw [hu]
    apply (nearbyJetTrace_function f a i m y hy).mp
    simpa only [hyx] using T.point_function_rv k z
  let F := arcObject_points_f (ArcChartData.emb C) (ArcChartData.poly C) m
    (ArcChartData.incl C) f (ArcChartData.represents C)
  let v := F.symm ⟨u, hut⟩
  have hv : (F v).val = u := congrArg Subtype.val (F.apply_symm_apply _)
  let p := (ArcChartData.relative C hX m).map
  let incl := c.pres.inclusion j
  have hp : (nearbyZeroInclusion hX f).comp p = ArcChartData.centre C m :=
    arcIndependence_mor_ext (ArcChartData.relative_centre C hX m)
  have hcenter : yj.baseChange (arcJetAtZero m) = x₀ := by
    rw [Object.Points.baseChange_comp,
      show (arcJetAtZero m).comp (nearbyJetTraceTruncate m) = nearbyJetTraceAtZero from
        AlgHom.ext (nearbyJetTraceTruncate_atZero m), hyc]
  have hv_c : v.map (ArcChartData.centre C m) = x₀ := by
    have h := arcObject_points_centre_f (ArcChartData.emb C) (ArcChartData.poly C) m hX
      (ArcChartData.incl C) f (ArcChartData.represents C) v
    change (v.map p).map (nearbyZeroInclusion hX f) =
      ((F v).val.baseChange (arcJetAtZero m)).map (ArcChartData.incl C) at h
    rw [hv, Object.Points.map_comp, hp] at h
    change _ = (u.baseChange (arcJetAtZero m)).map (nearbyJetArcChartInclusion hX a i) at h
    rwa [← Object.Points.map_baseChange, hu, hcenter] at h
  have hcent : (v.map (ArcChartData.centre C m)).closedImage ∈ T.centres k := by
    rw [hv_c, hx₀']
    exact T.point_mem_centres k z
  let nearbyJetTraceSurjPieceImmersion : IsImmersion incl.hom := c.pres.immersion j
  have hcp : (v.map p).closedImage ∈ Set.range incl.hom := by
    obtain ⟨q, hq⟩ := (T.subset k hcent).1.1
    refine ⟨q, (nearbyZeroInclusion hX f).hom.isEmbedding.injective ?_⟩
    change ((incl.hom ≫ (nearbyZeroInclusion hX f).hom) q) =
      ((p.hom ≫ (nearbyZeroInclusion hX f).hom) v.closedImage)
    rw [ArcChartData.relative_centre]
    exact hq
  obtain ⟨q, hq⟩ := smoothTubeVolume_point_lift incl (v.map p) hcp
  let V := affinePointsEquiv (jetWeights (a.n i) m) ℂ
    (v.map (arcInclusion (ArcChartData.emb C) (ArcChartData.poly C) m))
  let U := labelSpaceCoords (q.map (c.emb j))
  refine ⟨Fin.append V U, ?_, ?_⟩
  · unfold nearbyJetArcGraph
    rw [nearbyJetGraph_mem]
    exact ⟨v, q, hcent, hq, rfl⟩
  have hcoord (l : Fin (a.n i)) :
      a.coords i yj (a.inChart_baseChange i y hy _) l =
        arcJetExpansion m (fun s => V (jetIndex m l s)) := by
    have he := nearbyJetArc_chartCoords hX a i u
    have he' := arcObject_points_coords (ArcChartData.emb C) (ArcChartData.poly C) m v
    change affinePointsEquiv 0 (arcJetRing m) ((F v).val.map (ArcChartData.emb C)) =
      arcJetTupleEquiv (a.n i) m V at he'
    rw [hv] at he'
    change a.coords i (u.map (nearbyJetArcChartInclusion hX a i)) _ =
      affinePointsEquiv 0 (arcJetRing m) (u.map (ArcChartData.emb C)) at he
    have hsub : (⟨_, nearbyJetArc_inChart hX a i u⟩ :
          {x : X.Points (arcJetRing m) // a.InChart i x}) =
        ⟨yj, a.inChart_baseChange i y hy _⟩ := Subtype.ext hu
    have hh := congrArg (fun x : {x : X.Points (arcJetRing m) // a.InChart i x} =>
      a.coords i x.val x.property l) hsub
    exact hh.symm.trans (congrFun (he.trans he') l)
  refine (nearbyJetTraceArcProject_eq_iff T k m _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨l, j'⟩
    rw [Fin.append_left]
    have he := hcoord (k.1 l)
    rw [congrFun (a.coords_baseChange i y hy (nearbyJetTraceTruncate m)) (k.1 l)] at he
    change nearbyJetTraceTruncate m (a.selectedCoords i k.1 y hy l) = _ at he
    rw [congrFun hys l, nearbyJetTracePolynomial_truncate] at he
    have hh := congrArg (arcJetCoeffs m) he
    rw [arcJetCoeffs_expansion, arcJetCoeffs_expansion] at hh
    exact (congrFun hh j').symm
  · intro l
    rw [Fin.append_left]
    let L := (T.centreIndices k l).val
    have h := congrFun (a.coords_baseChange i yj (a.inChart_baseChange i y hy _)
      (arcJetAtZero m)) L
    have hsub : (⟨_, a.inChart_baseChange i yj (a.inChart_baseChange i y hy _) (arcJetAtZero m)⟩ :
          {x : X.Points ℂ // a.InChart i x}) = ⟨x₀, hx₀⟩ := Subtype.ext hcenter
    have hh := congrArg (fun x : {x : X.Points ℂ // a.InChart i x} =>
      a.coords i x.val x.property L) hsub
    have hv' : V (jetIndex m L 0) = t L :=
      (arcJetAtZero_expansion m _).symm.trans ((congrArg (arcJetAtZero m) (hcoord L)).symm.trans
        (h.symm.trans (hh.trans (congrFun ht₀ L))))
    exact hv'.trans (by
      dsimp [t, L]
      rw [dite_eq_right (T.centreIndices k l).property, Equiv.symm_apply_apply]
      rfl)
  · intro l
    refine (Fin.append_right V U l).trans ?_
    have hh : (((q.map incl).map (nearbyZeroInclusion hX f)).baseChange (Algebra.ofId ℂ _)) =
        reduceLocalPoint x.val := by
      rw [hq, Object.Points.map_comp, hp, hv_c]
      exact hred
    have he := nearbyJetTrace_stratum_label T k z q hh l
    have ht := congrFun (congrArg Prod.snd hz) (T.labelBlock k l)
    change eRV ambient (labelRep m 0 r (T.labelBlock k l)) =
      ((T.toDiamond k).map z).val.2 (T.labelBlock k l) at ht
    rw [T.toDiamond_label] at ht
    simp only [labelRep, Pi.zero_apply, zlev, Int.cast_zero, zero_div] at ht
    have heq : linePoint 0 (U l) = linePoint 0 (r (T.labelBlock k l)) :=
      Sum.inr_injective (ambient.e.injective (congrArg Subtype.val (he.trans ht.symm)))
    change U l = r (T.labelBlock k l)
    simpa only [← coeffRV_eq_linePoint, lineCoeff_coeffRV] using congrArg lineCoeff heq

end JetTraceSurjectivity

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry
open scoped AlgebraicGeometry BigOperators
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6
open DiamondIntegral.Section7.ChartOfMeasured
open DiamondIntegral.Section8.Closed (ambient ValueGroup compatible)
open DiamondIntegral.Section8.Hm DiamondIntegral.Section8.Truncation
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section4
open Labelled

local instance nearbyJetTraceComparisonStructure : LRV.Structure Carrier := canonicalInterpret
local instance nearbyJetTraceComparisonModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

section JetTraceComparison

set_option maxHeartbeats 1200000

attribute [local instance] ImmersedPresentation.finite

variable {X : Object} {hX : TrivialAction X} {f : Γ(X.scheme, ⊤)}
variable {a : AffineCoordinates X} {c : ResidueChart (nearbyZero hX f)}
variable {hc : c.cover = nearbyZeroCoordinates hX f a} {d : ℕ}

/-- On each stratum the projection of the labelled jet coefficients is bijective. -/
theorem nearbyJetTraceArcProject_bijOn {j : c.pres.index}
    (T : NearbyTubeStratification hX f a c hc d j)
    (k : NearbyTubeStratumIndex hX f a c hc d j) (m : ℕ+) :
    Set.BijOn (nearbyJetTraceArcProject T k m)
      (nearbyJetArcGraph T k m).domain (T.jetTraceObject k m).domain :=
  ⟨nearbyJetTraceArcProject_mapsTo T k m, nearbyJetTraceArcProject_injOn T k m,
    nearbyJetTraceArcProject_surjOn T k m⟩

variable (m : ℕ+) (T : ∀ j, NearbyTubeStratification hX f a c hc d j)

/-- The normalized trace of one stratum is the normalized arc class of that stratum. -/
theorem nearbyJetTraceStratumClass_eq {j : c.pres.index}
    (k : NearbyTubeStratumIndex hX f a c hc d j) :
    nearbyJetTraceStratumClass (T j) k m = Linv ((m : ℕ) * d) •
      RS.ofK0 (nearbyZero hX f) (nearbyJetArcStratumClass hX f a c hc T m j k) :=
  nearbyJetTraceStratumClass_eq_of_bijOn k m T (nearbyJetTraceArcProject_bijOn (T j) k m)

/-- The normalized traces on one residue piece add up to its normalized arc class. -/
theorem nearbyJetTracePieceClass_eq (j : c.pres.index) :
    (∑ k, nearbyJetTraceStratumClass (T j) k m) = Linv ((m : ℕ) * d) •
      RS.ofK0 (nearbyZero hX f) (∑ k, nearbyJetArcStratumClass hX f a c hc T m j k) :=
  nearbyJetTracePieceClass_eq_of_bijOn m T (nearbyJetTraceArcProject_bijOn (T j) · m)

local instance nearbyJetTraceComparisonLabelImmersion (j : c.pres.index) :
    IsImmersion (c.emb j).hom := c.emb_immersion j

/-- A form-one measured lift computes the initial trace class with its retained residue labels. -/
theorem nearbyJetTraceStratumClass_measuredLift {j : c.pres.index}
    (U : NearbyTubeStratification hX f a c hc (d + 1) j)
    (k : NearbyTubeStratumIndex hX f a c hc (d + 1) j)
    {ω : Map (U.diamond k).carrier
      (DefSet.univ (rawGammaPresentation (M := 𝕌)) (ambient.G.real : Set 𝕌))}
    (hω : ∀ p, (ω p).val = ((U.diamond k).form p).val)
    (L : MeasuredRVLiftData (G := ValueGroup) (U.diamond k).carrier ω) :
    nearbyJetTraceStratumClass U k m =
      RS.push (c.pres.inclusion j) (RS.restrict (c.emb j)
        (hmOver ambient (chartOf ambient.hc (DiamondSurjectivity.liftDataObject L))
          (chartOf_bounded ambient.hc _ (DiamondSurjectivity.liftDataObject_doublyBounded L)) m
          (rvTailIndex (chain_rv_le ambient ValueGroup L.special) ∘ U.labelBlock k))) := by
  unfold nearbyJetTraceStratumClass
  rw [form_one_coeff_over ambient ValueGroup compatible (U.diamond k) (U.diamond_form k) hω L
    m (U.labelBlock k) (nearbyStratum_hval U k) _ _ (U.jetTrace_invariant k m)
    (U.jetTrace_covers k m) (U.jetTrace_labelsNonzero k) (U.jetTrace_integral k m)]

/-- The initial relative truncation classes give the normalized arc class for any adapted stratification. -/
theorem nearbyTube_jetTrace_of_stratification
    (P : TubePresentation X) (hP : ∀ α β, P.b α β = 0) (g : ArcPolynomialRepresentatives P f) :
    (∑ j, ∑ k, nearbyJetTraceStratumClass (T j) k m) =
      Linv ((m : ℕ) * d) • RS.ofK0 (nearbyZero hX f) (arcClass hX P hP f g m) :=
  nearbyTube_jetTrace_of_bijOn m T P hP g (fun j k => nearbyJetTraceArcProject_bijOn (T j) k m)

set_option maxHeartbeats 3600000 in
/-- The initial relative truncation classes of the nearby tube of a smooth variety give the normalized arc class. -/
theorem nearbyTube_jetTrace [nearbyJetTraceSmooth : SmoothOfRelativeDimension d X.toC]
    (P : TubePresentation X) (hP : ∀ α β, P.b α β = 0) (g : ArcPolynomialRepresentatives P f) :
    (∑ j : c.pres.index, ∑ k : NearbyTubeStratumIndex hX f a c hc d j,
      nearbyJetTraceStratumClass (nearbyTubeStratification hX f a c hc d j) k m) =
      Linv ((m : ℕ) * d) • RS.ofK0 (nearbyZero hX f) (arcClass hX P hP f g m) :=
  nearbyTube_jetTrace_of_stratification (hX := hX) (a := a) (c := c) (hc := hc)
    m (fun j => nearbyTubeStratification hX f a c hc d j) P hP g

end JetTraceComparison

end MotivicDuality.Section2
