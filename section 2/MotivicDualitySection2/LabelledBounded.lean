import MotivicDualitySection2.LabelledIntegralOps
import MotivicDualitySection2.BoundedContraction
import «section 3».GammaGroundRealNamesElimination
import Integration7.MixedRVMapGraphs

/-! # Bounded contraction with residue labels -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2.Labelled

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 (RVValueDoublyBounded)
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section6
open DiamondIntegral.Section7
open DiamondIntegral.Section8.Closed (ambient)
open IntegrationInACVF.Section7

private abbrev boundedBase := (ambient.G.real : Set 𝕌)

private def realLabel {e : ℕ} {Λ : Labels e} (X : LabelledVFObject Λ) :
    Map (X.A.domain.toRealNames ambient.hγ) (DefSet.univ (rawRVSpace (M := 𝕌) e) boundedBase) :=
  (X.h.toRealNames ambient.hγ).toUniv

/-- The total graph appends the label to the RV coordinates of the domain. -/
def LabelledVFObject.totalGraph {e : ℕ} {Λ : Labels e} (X : LabelledVFObject Λ) :
    DefSet (rawMixedSpace (M := 𝕌) X.A.vfArity (X.A.rvArity + e)) boundedBase :=
  mixedRVMapGraph (realLabel X)

private def toTotalGraph {e : ℕ} {Λ : Labels e} (X : LabelledVFObject Λ) :
    GammaGroundBijection X.A.domain (GammaGroundDefSet.ofReal X.totalGraph) where
  map := GammaGroundMap.ofReal (appendMixedRVMap (realLabel X)).toImage
  bijective := append_mixed_rv_map_to_image_bijective (realLabel X)

private theorem totalGraph_finite {e : ℕ} {Λ : Labels e} (X : LabelledVFObject Λ)
    (x : Fin X.A.vfArity → VFU) :
    {t | (x, t) ∈ X.totalGraph.carrier}.Finite := by
  let points : Set X.A.domain := {a | a.val.1 = x}
  have hpoints : points.Finite := by
    refine (X.A.finite x).of_injOn (f := fun a : X.A.domain => a.val.2) ?_ ?_
    · intro a ha
      change a.val.1 = x at ha
      change (x, a.val.2) ∈ X.A.domain.carrier
      rw [← ha]
      exact a.property
    · intro a ha b hb h
      exact Subtype.ext (Prod.ext (ha.trans hb.symm) h)
  refine (hpoints.image (fun a => Fin.append a.val.2 (X.h a).val)).subset ?_
  rintro t ⟨a, ha⟩
  change (a.val.1, Fin.append a.val.2 (X.h a).val) = (x, t) at ha
  exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩

/-- A labelled RV object is doubly bounded when its domain and structural image are. -/
def LabelledRVObject.doublyBounded {e n : ℕ} {Λ : Labels e} (U : LabelledRVObject Λ n) : Prop :=
  RVValueDoublyBounded U.domain.carrier ∧
    RVValueDoublyBounded (Set.range fun u : U.domain => (U.p u).val)

private abbrev nativeObject {n : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject boundedBase n) :
    RVObjectOver S_base n :=
  Section3RVChartBridge.native ambient.hc
    (BaseExtension.chartExt (Corollary727.transfer ambient.G) (ChartOfMeasured.chartOf ambient.hc U))

private theorem nativeObject_domain {n : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject boundedBase n) :
    (nativeObject U).domain.carrier = U.object.domain.carrier := by
  ext t
  change rvValues t ∈ rvValues '' U.object.domain.carrier ↔ t ∈ U.object.domain.carrier
  constructor
  · rintro ⟨v, hv, he⟩
    exact rvValues_injective he ▸ hv
  · intro ht
    exact ⟨t, ht, rfl⟩

private theorem nativeObject_volume {n : ℕ} (U : DiamondIntegral.Section6.MeasuredRVObject boundedBase n)
    (u : (nativeObject U).domain) (hu : u.val ∈ U.object.domain.carrier) :
    ((nativeObject U).volume u).val = U.object.value ⟨u.val, hu⟩ := by
  apply rvValues_injective
  change ChartOfMeasured.rawCoord U (rvValues u.val) = rvValues (U.object.value ⟨u.val, hu⟩)
  exact ChartOfMeasured.rawCoord_of U ⟨u.val, hu⟩

private def labelNativeObject {e n : ℕ} {Λ : Labels e}
    (U : DiamondIntegral.Section6.MeasuredRVObject boundedBase n)
    (tail : Fin e → Fin U.object.arity)
    (hTail : ∀ u : (nativeObject U).domain, u.val ∘ tail ∈ Λ.carrier) : LabelledRVObject Λ n where
  arity := (nativeObject U).arity
  domain := (nativeObject U).domain
  p := (nativeObject U).volume
  label := GammaGroundMap.ofGlobal _ _
    (rvSelectCoordinates tail (DefSet.univ (rawRVSpace U.object.arity) boundedBase)) hTail
  nonzero := (nativeObject U).nonzero
  fibre_finite _ y := ((nativeObject U).finite ⟨y, Set.mem_univ _⟩).subset
    fun _ h => Subtype.ext h.2

private theorem labelledLift_nativeObject {e n : ℕ} {Λ : Labels e}
    (U : DiamondIntegral.Section6.MeasuredRVObject boundedBase n) (tail : Fin e → Fin U.object.arity)
    (hTail : ∀ u : (nativeObject U).domain, u.val ∘ tail ∈ Λ.carrier) :
    (labelledLift (labelNativeObject U tail hTail)).carrier =
      (SpecialTransformations.Section4.rvLift U.object).carrier := by
  ext q
  change (∃ hq : q.2 ∈ (nativeObject U).domain.carrier,
    DiamondIntegral.Section2.tupleRV 𝕌 q.1 = ((nativeObject U).volume ⟨q.2, hq⟩).val) ↔
      ∃ u : U.object.domain, u.val = q.2 ∧ U.object.value u = tupleRV q.1
  constructor
  · rintro ⟨hq, hv⟩
    have hq' := (nativeObject_domain U).le hq
    exact ⟨⟨q.2, hq'⟩, rfl, (nativeObject_volume U ⟨q.2, hq⟩ hq').symm.trans hv.symm⟩
  · rintro ⟨⟨_, ht⟩, rfl, hv⟩
    have ht' := (nativeObject_domain U).ge ht
    exact ⟨ht', hv.symm.trans (nativeObject_volume U ⟨q.2, ht'⟩ ht).symm⟩

private theorem labelNativeObject_doublyBounded {e n : ℕ} {Λ : Labels e}
    {U : DiamondIntegral.Section6.MeasuredRVObject boundedBase n} (hU : U.doublyBounded)
    (tail : Fin e → Fin U.object.arity)
    (hTail : ∀ u : (nativeObject U).domain, u.val ∘ tail ∈ Λ.carrier) :
    (labelNativeObject U tail hTail).doublyBounded := by
  change RVValueDoublyBounded (nativeObject U).domain.carrier ∧
    RVValueDoublyBounded (Set.range fun u : (nativeObject U).domain => ((nativeObject U).volume u).val)
  refine ⟨(nativeObject_domain U).symm ▸ hU.1, ?_⟩
  obtain ⟨β, hβ⟩ := hU.2
  refine ⟨β, ?_⟩
  rintro _ ⟨u, rfl⟩
  let v : U.object.domain := ⟨u.val, (nativeObject_domain U).le u.property⟩
  exact hβ _ ⟨v, (nativeObject_volume U u v.property).symm⟩

private def singlePresentation {e n : ℕ} {Λ : Labels e} (X : LabelledVFObject Λ)
    (U : LabelledRVObject Λ n) (hU : IsTotallyFinite U)
    (b : GammaGroundBijection X.A.domain (labelledLift U))
    (hb : ∀ x : X.A.domain, U.label (labelledLiftProjection U (b.map x)) = X.h x) :
    Presentation X where
  N := 1
  deg := fun _ => n
  obj := fun _ => U
  p_finite := fun _ => hU
  part := fun _ => X.A.domain
  part_subset := fun _ => Set.Subset.rfl
  disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim
  cover := by
    ext q
    exact ⟨fun hq => (Set.mem_iUnion.mp hq).choose_spec, fun hq => Set.mem_iUnion.mpr ⟨0, hq⟩⟩
  bij := fun _ => b
  label := fun _ => hb

/-- A proper invariant total graph has a one-piece bounded contraction in its VF degree,
with its residue label given by the last RV coordinates. -/
theorem integral_eq_doublyBounded {e : ℕ} {Λ : ResidueLabels e}
    (X : LabelledVFObject Λ.toGammaGroundDefSet) (proper : ProperInvariant boundedBase X.totalGraph.carrier) :
    ∃ U : LabelledRVObject Λ.toGammaGroundDefSet X.A.vfArity,
      IsTotallyFinite U ∧ U.doublyBounded ∧
      (∃ h : e ≤ U.arity, ∀ u : U.domain, (U.label u).val = u.val ∘ rvTailIndex h) ∧
      (∃ b : GammaGroundBijection X.A.domain (labelledLift U),
        ∀ x : X.A.domain, U.label (labelledLiftProjection U (b.map x)) = X.h x) ∧
      integral X = labelledClass U := by
  obtain ⟨V, hV, ⟨f, hf, h, hRetain⟩, _, _⟩ :=
    proposition_2_1_paper X.totalGraph proper (totalGraph_finite X)
  have hSuffix : e ≤ X.A.rvArity + e := Nat.le_add_left e X.A.rvArity
  have he : e ≤ V.object.arity := hSuffix.trans h
  have retainsLabel (a : X.A.domain) :
      (f ((toTotalGraph X).map a)).val.2 ∘ rvTailIndex he = (X.h a).val := by
    funext i
    change (f ((toTotalGraph X).map a)).val.2 (rvTailIndex he i) = (X.h a).val i
    rw [← rvTailIndex_comp hSuffix h i]
    exact (hRetain ((toTotalGraph X).map a) (rvTailIndex hSuffix i)).trans
      (append_rvTailIndex a.val.2 (X.h a).val hSuffix i)
  have tail_mem (u : (nativeObject V).domain) : u.val ∘ rvTailIndex he ∈ Λ.carrier := by
    let v : V.object.domain := ⟨u.val, (nativeObject_domain V).le u.property⟩
    obtain ⟨z, hz⟩ := tupleRV_surjective (V.object.value v)
    let q : SpecialTransformations.Section4.rvLift V.object := ⟨(z, u.val), v, rfl, hz.symm⟩
    obtain ⟨p, hp⟩ := hf.surjective q
    obtain ⟨a, ha⟩ := (toTotalGraph X).bijective.surjective p
    have hq := retainsLabel a
    rw [ha, hp] at hq
    change u.val ∘ rvTailIndex he = (X.h a).val at hq
    rw [hq]
    exact (X.h a).property
  let U := labelNativeObject V (rvTailIndex he) tail_mem
  let liftEq : GammaGroundBijection (GammaGroundDefSet.ofReal
      (SpecialTransformations.Section4.rvLift V.object)) (labelledLift U) :=
    GammaGroundBijection.ofCarrierEq (labelledLift_nativeObject V (rvTailIndex he) tail_mem).symm
  let contractionMap := GammaGroundMap.ofReal (hc := ambient.hc) (ground := S_base) f
  have contraction_bijective : Function.Bijective contractionMap := hf
  let contraction := GammaGroundBijection.mk contractionMap contraction_bijective
  let b := liftEq.comp (contraction.comp (toTotalGraph X))
  have hb (a : X.A.domain) : U.label (labelledLiftProjection U (b.map a)) = X.h a :=
    Subtype.ext (retainsLabel a)
  have hU : IsTotallyFinite U := (nativeObject V).finite
  refine ⟨U, hU, labelNativeObject_doublyBounded hV (rvTailIndex he) tail_mem,
    ⟨he, fun _ => rfl⟩, ⟨b, hb⟩, ?_⟩
  rw [integral_eq (singlePresentation X U hU b hb)]
  simp [Presentation.cls, singlePresentation]

end MotivicDuality.Section2.Labelled
