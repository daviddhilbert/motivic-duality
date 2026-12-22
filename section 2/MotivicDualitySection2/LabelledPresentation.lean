import MotivicDualitySection2.LabelledRV
import «section 3».GammaGroundVFDimensionMaps
import «section 3».GammaGroundZeroRVLift
import IntegrationSection5.GammaPartialContraction
import IntegrationSection6.PartialFamilyParameterPreservation
import IntegrationSection6.FiniteGammaLiftGluing
import Section5.GammaInvariantLogic
import Section4.VFAppend
import Section4.RVAppend
import FubiniTheorems.Fubini.Completed18VFObjects
import FubiniTheorems.Prerequisites.Grothendieck.RVZeroStrata
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMapPreimages

/-! # Labelled VF presentations -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace MotivicDuality.Section2.Labelled

section FamilyLifting

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8 DiamondIntegral.Section8.Milnor
open DiamondIntegral.Section8.Closed (ambient)

/-- The space `VF^p × RV₀^m` of pairs `(a, u)`. -/
abbrev paramRVSpace (p m : ℕ) : Space LRV 𝕌 := (rawVFSpace (M := 𝕌) p).prod (rawRVSpace (M := 𝕌) m)

/-- The space `VF^p × (VF^n × RV₀^r)` of pairs `(a, x)`. -/
abbrev paramMixedSpace (p n r : ℕ) : Space LRV 𝕌 := (rawVFSpace (M := 𝕌) p).prod (rawMixedSpace (M := 𝕌) n r)

/-- A definable family of finite-to-one RV objects with RV labels. -/
structure RVFamily (B : Base (M := 𝕌)) (p e : ℕ) where
  /-- The degree `k`: each `(U_a, p_a)` is an object of `RV[k]`. -/
  k : ℕ
  /-- `U_a ⊆ RV₀^arity`. -/
  arity : ℕ
  /-- The total space `{(a, u) : u ∈ U_a}`. -/
  domain : GammaGroundDefSet ambient.hc B (paramRVSpace p arity)
  /-- The designated maps `p_a`. -/
  volume : (Fin p → VFU) × (Fin arity → RV0U) → (Fin k → RV0U)
  volume_definable : GammaGroundDefinable ambient.hc B ((paramRVSpace p arity).prod (rawRVSpace k))
    {z | z.1 ∈ domain.carrier ∧ volume z.1 = z.2}
  volume_ne_zero : ∀ z ∈ domain.carrier, ∀ i, (volume z i).val ≠ iRVZero
  volume_finite : ∀ (a : Fin p → VFU) (c : Fin k → RV0U),
    {u : Fin arity → RV0U | (a, u) ∈ domain.carrier ∧ volume (a, u) = c}.Finite
  /-- The maps `ρ_a : U_a → RV₀^e`. -/
  label : (Fin p → VFU) × (Fin arity → RV0U) → (Fin e → RV0U)
  label_definable : GammaGroundDefinable ambient.hc B ((paramRVSpace p arity).prod (rawRVSpace e))
    {z | z.1 ∈ domain.carrier ∧ label z.1 = z.2}

/-- The family of VF lifts retaining the original RV coordinates. -/
def RVFamily.liftCarrier {B : Base (M := 𝕌)} {p e : ℕ} (U : RVFamily B p e) :
    Set ((Fin p → VFU) × ((Fin U.k → VFU) × (Fin U.arity → RV0U))) :=
  {q | (q.1, q.2.2) ∈ U.domain.carrier ∧
    U.volume (q.1, q.2.2) = DiamondIntegral.Section2.tupleRV 𝕌 q.2.1}

/-- A definable piece with a label-preserving bijection to a family of VF lifts. -/
structure LabelledLiftPiece (B : Base (M := 𝕌)) {p n r e : ℕ}
    (A : GammaGroundDefSet ambient.hc B (paramMixedSpace p n r))
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc B (rawRVSpace (M := 𝕌) e))) where
  /-- The family of objects of `RV[*]` and their labels. -/
  family : RVFamily B p e
  /-- The part `A'` of `A`. -/
  piece : GammaGroundDefSet ambient.hc B (paramMixedSpace p n r)
  piece_subset : piece.carrier ⊆ A.carrier
  /-- The family of bijections `A'_a → 𝕃 U_a`. -/
  map : (Fin p → VFU) × ((Fin n → VFU) × (Fin r → RV0U)) →
    (Fin p → VFU) × ((Fin family.k → VFU) × (Fin family.arity → RV0U))
  map_definable : GammaGroundDefinable ambient.hc B
    ((paramMixedSpace p n r).prod (paramMixedSpace p family.k family.arity))
    {z | z.1 ∈ piece.carrier ∧ map z.1 = z.2}
  map_injOn : Set.InjOn map piece.carrier
  map_image : map '' piece.carrier = family.liftCarrier
  /-- The bijections are fiberwise: they preserve the parameters `a`. -/
  map_fst : ∀ x ∈ piece.carrier, (map x).1 = x.1
  /-- The bijections transform `ρ_a` into `ρ_{U, a} ∘ pr_{U_a}`. -/
  map_label : ∀ x (hx : x ∈ piece.carrier),
    (ρ ⟨x, piece_subset hx⟩).val = family.label ((map x).1, (map x).2.2)

private def vfSelectCoordinates (S : Set 𝕌) {m k : ℕ} (e : Fin k → Fin m) :
    Map (DefSet.univ (rawVFSpace (M := 𝕌) m) S) (DefSet.univ (rawVFSpace (M := 𝕌) k) S) := by
  let F (z : Fin m → 𝕌) : Fin k → 𝕌 := z ∘ e
  have hd (c : (rawVFSpace (M := 𝕌) m).domain) :
      vfValues ((rawVFSpace m).decode c ∘ e) = F c.val := by
    funext i
    exact congrFun (vfValues_decode (M := 𝕌) c) (e i)
  refine Map.ofCodes (DefSet.univ (rawVFSpace m) S) (fun t => t ∘ e) F
    (fun _ => Set.DefinableFun.proj LRV)
    (fun c => ⟨(rawVFSpace m).decode c ∘ e, hd c⟩) ?_
  intro c
  apply vfValues_injective
  exact (vfValues_decode (M := 𝕌) _).trans (hd c).symm

private def rvProjFromMixed (S : Set 𝕌) {p l k : ℕ} (e : Fin k → Fin l) :
    Map (DefSet.univ (rawMixedSpace (M := 𝕌) p l) S) (DefSet.univ (rawRVSpace (M := 𝕌) k) S) :=
  (rvSelectCoordinates e (DefSet.univ (rawRVSpace l) S)).comp
    (universalProductSnd (rawVFSpace p) (rawRVSpace l) S)

private def packParamMixedLabel (S : Set 𝕌) (p n r e : ℕ) :
    Map (DefSet.univ ((paramMixedSpace p n r).prod (rawRVSpace e)) S)
      (DefSet.univ (rawMixedSpace (M := 𝕌) (p + n) (r + e)) S) :=
  let fstP := universalProductFst (paramMixedSpace p n r) (rawRVSpace e) S
  let sndP := universalProductSnd (paramMixedSpace p n r) (rawRVSpace e) S
  let aMap := (universalProductFst (rawVFSpace p) (rawMixedSpace n r) S).comp fstP
  let xwMap := (universalProductSnd (rawVFSpace p) (rawMixedSpace n r) S).comp fstP
  let xMap := (universalProductFst (rawVFSpace n) (rawRVSpace r) S).comp xwMap
  let wMap := (universalProductSnd (rawVFSpace n) (rawRVSpace r) S).comp xwMap
  let axMap := (vfAppendMap S p n).comp ((aMap.pair xMap).corestrict (fun _ => Set.mem_univ _))
  let wvMap := (rvAppendMap S r e).comp ((wMap.pair sndP).corestrict (fun _ => Set.mem_univ _))
  (axMap.pair wvMap).corestrict (fun _ => Set.mem_univ _)

private def unpackParamMixedLabel (S : Set 𝕌) (p n r e : ℕ) :
    Map (DefSet.univ (rawMixedSpace (M := 𝕌) (p + n) (r + e)) S)
      (DefSet.univ ((paramMixedSpace p n r).prod (rawRVSpace e)) S) :=
  let vfMap := universalProductFst (rawVFSpace (p + n)) (rawRVSpace (r + e)) S
  let rvMap := universalProductSnd (rawVFSpace (p + n)) (rawRVSpace (r + e)) S
  let aMap := (vfSelectCoordinates S (Fin.castAdd n)).comp vfMap
  let xMap := (vfSelectCoordinates S (Fin.natAdd p)).comp vfMap
  let wMap := (rvSelectCoordinates (Fin.castAdd e) (DefSet.univ (rawRVSpace (r + e)) S)).comp rvMap
  let vMap := (rvSelectCoordinates (Fin.natAdd r) (DefSet.univ (rawRVSpace (r + e)) S)).comp rvMap
  let xwMap : Map _ (DefSet.univ (rawMixedSpace (M := 𝕌) n r) S) :=
    (xMap.pair wMap).corestrict (fun _ => Set.mem_univ _)
  let axwMap : Map _ (DefSet.univ (paramMixedSpace p n r) S) :=
    (aMap.pair xwMap).corestrict (fun _ => Set.mem_univ _)
  (axwMap.pair vMap).corestrict (fun _ => Set.mem_univ _)

private def dropZeroMapGlobal (S : Set 𝕌) {p n l k : ℕ} (idx : Fin k → Fin n) :
    Map (DefSet.univ (rawMixedSpace (M := 𝕌) (p + n) l) S)
      (DefSet.univ (paramMixedSpace p k l) S) :=
  let vfMap := universalProductFst (rawVFSpace (p + n)) (rawRVSpace l) S
  let rvMap := universalProductSnd (rawVFSpace (p + n)) (rawRVSpace l) S
  let aMap := (vfSelectCoordinates S (Fin.castAdd n)).comp vfMap
  let yMap := (vfSelectCoordinates S (Fin.natAdd p ∘ idx)).comp vfMap
  let yuMap : Map _ (DefSet.univ (rawMixedSpace (M := 𝕌) k l) S) :=
    (yMap.pair rvMap).corestrict (fun _ => Set.mem_univ _)
  (aMap.pair yuMap).corestrict (fun _ => Set.mem_univ _)

private theorem gamma_mixed_set_real_specialize {B : Base (M := 𝕌)} {m a : ℕ}
    (D : Set (SpecialTransformations.Section5.Point (M := 𝕌) m a))
    (hD : SpecialTransformations.Section5.GammaSetDefinable B D) :
    ∃ d, ∃ t : Fin d → Code (M := 𝕌),
      SpecialTransformations.Section5.SetDefinable
        (SpecialTransformations.Section5.pointSpace (M := 𝕌) m a)
        (B.real ∪ Set.range (rawTuple t)) D := by
  let e := IntegrationInACVF.Section6.gammaIso_reflexive D hD
  obtain ⟨d, t, hg⟩ := e.graph.real_specialize
  have h := @Space.RelationDefinable.exists_right LRV 𝕌
    (@CanonicalStructure.normalize 𝕌 _)
    (SpecialTransformations.Section5.pointSpace (M := 𝕌) m a)
    (SpecialTransformations.Section5.pointSpace (M := 𝕌) m a) _ _ hg
  refine ⟨d, t, ?_⟩
  convert h using 1
  ext p
  constructor
  · intro hp
    exact ⟨(e.equiv ⟨p, hp⟩).val, ⟨p, hp⟩, rfl, rfl⟩
  · rintro ⟨_, x, hx, _⟩
    exact hx ▸ x.property

private def gammaMixedUniversalDefSet {B : Base (M := 𝕌)} {m a : ℕ}
    (D : Set (SpecialTransformations.Section5.Point (M := 𝕌) m a))
    (hD : SpecialTransformations.Section5.GammaSetDefinable B D) :
    SpecialTransformations.Section5.DefSet (M := 𝕌) (Set.univ : Set 𝕌) m a := by
  let h := Classical.choose_spec (gamma_mixed_set_real_specialize D hD)
  let t := Classical.choose h
  let ht := Classical.choose_spec h
  exact SpecialTransformations.Section5.PresentedSet.mk D
    (SpecialTransformations.Section5.SetDefinable.mono
      (SpecialTransformations.Section5.pointSpace (M := 𝕌) m a) ht (Set.subset_univ _))

private theorem gammaPartialFamilyLiftIso_rv {B : Base (M := 𝕌)} {S : Set 𝕌} {p n a l : ℕ}
    {U : SpecialTransformations.Section5.DefSet (M := 𝕌) S (p + n) a}
    {V : SpecialTransformations.Section5.DefSet (M := 𝕌) S p l}
    (hBS : B.real ⊆ S)
    (hU : SpecialTransformations.Section5.GammaSetDefinable B (SpecialTransformations.Section5.carrier U))
    (A : Set (SpecialTransformations.Section5.Point (M := 𝕌) p 0))
    (T : IntegrationInACVF.Section5.PartialContractionProgram S p (n := n) U V)
    (hT : IntegrationInACVF.Section5.GammaPartialProgramDefinable B T)
    (hUA : ∀ u : U, (fun j => SpecialTransformations.Section5.vfAt u.val
      (IntegrationInACVF.Section5.frozenIndex p n j), Fin.elim0) ∈ A)
    (u : U) :
    ((IntegrationInACVF.Section6.gammaPartialFamilyLiftIso hBS hU A T hT hUA).equiv u).val.2 =
      (T.toMap u).val.2 := by
  unfold IntegrationInACVF.Section6.gammaPartialFamilyLiftIso
  rw [IntegrationInACVF.Section6.gammaIsoCongrTarget_value]
  change ((IntegrationInACVF.Section6.gammaVFCoordinateIso
      (SpecialTransformations.Section5.carrier T.naturalImage)
      ((IntegrationInACVF.Section6.gammaPartialNaturalIso hBS T hT).target_definable
        (SpecialTransformations.Section5.gammaLogicInput B))
      (IntegrationInACVF.Section6.activeFrozenShuffle p n).symm).equiv
      ((IntegrationInACVF.Section6.gammaPartialNaturalIso hBS T hT).equiv u)).val.2 = _
  rw [IntegrationInACVF.Section6.gammaVFCoordinateIso_value]
  exact T.naturalMap_labels u

/-- A finite-fiber family partitions into finitely many lifts preserving parameters and labels. -/
theorem lemma_3_2_finite_fibres_params (B : Base (M := 𝕌))
    (FBase : VFFieldBase B.real) (hsmall : SmallBase B)
    {p n r e : ℕ}
    (A : GammaGroundDefSet ambient.hc B (paramMixedSpace p n r))
    (hA : ∀ (a : Fin p → VFU) (x : Fin n → VFU), {w : Fin r → RV0U | (a, (x, w)) ∈ A.carrier}.Finite)
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc B (rawRVSpace (M := 𝕌) e))) :
    ∃ (N : ℕ) (P : Fin N → LabelledLiftPiece B A ρ),
      (∀ i j, i ≠ j → Disjoint (P i).piece.carrier (P j).piece.carrier) ∧
      (⋃ i, (P i).piece.carrier) = A.carrier := by
  -- Adjoin the labels as RV coordinates.
  let ρGraph : GammaGroundDefSet ambient.hc B ((paramMixedSpace p n r).prod (rawRVSpace e)) :=
    ⟨{z | ∃ a : A, a.val = z.1 ∧ (ρ a).val = z.2}, ρ.graph_definable⟩
  let W_ground : GammaGroundDefSet ambient.hc B (rawMixedSpace (M := 𝕌) (p + n) (r + e)) :=
    ⟨{q | (unpackParamMixedLabel B.real p n r e ⟨q, Set.mem_univ _⟩).val ∈ ρGraph.carrier},
      ρGraph.definable.preimage (unpackParamMixedLabel B.real p n r e)⟩
  have hW_mem (q : (Fin (p + n) → VFU) × (Fin (r + e) → RV0U)) :
      q ∈ W_ground.carrier ↔
        ∃ a : A, a.val = (q.1 ∘ Fin.castAdd n, (q.1 ∘ Fin.natAdd p, q.2 ∘ Fin.castAdd e)) ∧
          (ρ a).val = q.2 ∘ Fin.natAdd r := Iff.rfl
  let pairρ : GammaGroundMap A
      (GammaGroundDefSet.univ ambient.hc B ((paramMixedSpace p n r).prod (rawRVSpace e))) :=
    ((GammaGroundMap.id A).pair ρ).toUniv
  let adjoinLabel : GammaGroundMap A W_ground :=
    ((GammaGroundMap.ofGlobal
        (GammaGroundDefSet.univ ambient.hc B ((paramMixedSpace p n r).prod (rawRVSpace e)))
        (GammaGroundDefSet.univ ambient.hc B (rawMixedSpace (M := 𝕌) (p + n) (r + e)))
        (packParamMixedLabel B.real p n r e) (fun _ => Set.mem_univ _)).comp pairρ).corestrict (by
      intro a
      refine ⟨a, ?_, ?_⟩
      · apply Prod.ext
        · funext j; exact (Fin.append_left a.val.1 a.val.2.1 j).symm
        · apply Prod.ext
          · funext j; exact (Fin.append_right a.val.1 a.val.2.1 j).symm
          · funext j; exact (Fin.append_left a.val.2.2 (ρ a).val j).symm
      · funext j; exact (Fin.append_right a.val.2.2 (ρ a).val j).symm)
  have hadjoin_val (a : A) :
      (adjoinLabel a).val = (vfAppend a.val.1 a.val.2.1, rvAppend a.val.2.2 (ρ a).val) := rfl
  have hadjoin_bij : Function.Bijective adjoinLabel := by
    constructor
    · intro a b hab
      have hval : (vfAppend a.val.1 a.val.2.1, rvAppend a.val.2.2 (ρ a).val) =
          (vfAppend b.val.1 b.val.2.1, rvAppend b.val.2.2 (ρ b).val) :=
        congrArg Subtype.val hab
      have hvf : (a.val.1, a.val.2.1) = (b.val.1, b.val.2.1) :=
        vfAppend_injective (congrArg Prod.fst hval)
      have hrv : (a.val.2.2, (ρ a).val) = (b.val.2.2, (ρ b).val) :=
        rvAppend_injective (congrArg Prod.snd hval)
      exact Subtype.ext (Prod.ext (Prod.mk.inj hvf).1
        (Prod.ext (Prod.mk.inj hvf).2 (Prod.mk.inj hrv).1))
    · intro q
      obtain ⟨a, ha, hρa⟩ := (hW_mem q.val).mp q.property
      refine ⟨a, Subtype.ext ?_⟩
      rw [hadjoin_val, ha, hρa]
      exact Prod.ext Fin.append_castAdd_natAdd Fin.append_castAdd_natAdd
  have hWfin : ∀ y : Fin (p + n) → VFU,
      {t : Fin (r + e) → RV0U | (y, t) ∈ W_ground.carrier}.Finite := by
    intro y
    let a := y ∘ Fin.castAdd n
    let x := y ∘ Fin.natAdd p
    let extW (w : Fin r → RV0U) : Fin (r + e) → RV0U :=
      if hw : (a, (x, w)) ∈ A.carrier then rvAppend w (ρ ⟨(a, (x, w)), hw⟩).val
      else fun _ => DiamondIntegral.Section2.rvZero 𝕌
    apply ((hA a x).image extW).subset
    intro t ht
    obtain ⟨u, hu, hρu⟩ := (hW_mem (y, t)).mp ht
    let w := t ∘ Fin.castAdd e
    have hw : (a, (x, w)) ∈ A.carrier := hu ▸ u.property
    refine ⟨w, hw, ?_⟩
    simp only [extW, hw, ↓reduceDIte]
    have hueq : (⟨(a, (x, w)), hw⟩ : A) = u := Subtype.ext hu.symm
    rw [hueq, hρu]
    exact Fin.append_castAdd_natAdd
  -- Contract the active VF coordinates while preserving the parameters.
  have hW : SpecialTransformations.Section5.GammaSetDefinable B W_ground.carrier :=
    DiamondIntegral.Section5.groundMixed_gamma_set W_ground
  let eShuffle := IntegrationInACVF.Section6.gammaVFCoordinateIso W_ground.carrier hW
    (IntegrationInACVF.Section6.activeFrozenShuffle p n)
  let D : Set (SpecialTransformations.Section5.Point (M := 𝕌) (p + n) (r + e)) :=
    {q | (q.1 ∘ (IntegrationInACVF.Section6.activeFrozenShuffle p n).symm, q.2) ∈ W_ground.carrier}
  have hD : SpecialTransformations.Section5.GammaSetDefinable B D :=
    eShuffle.target_definable (SpecialTransformations.Section5.gammaLogicInput B)
  have hDfin : ∀ y : Fin (p + n) → SpecialTransformations.Section5.VF (M := 𝕌),
      {t : Fin (r + e) → SpecialTransformations.Section5.RV (M := 𝕌) | (y, t) ∈ D}.Finite :=
    fun y => hWfin (y ∘ (IntegrationInACVF.Section6.activeFrozenShuffle p n).symm)
  let X := gammaMixedUniversalDefSet D hD
  have hr : Cardinal.mk B.real < ambient.G.κ := hsmall.1
  obtain ⟨l, V, T, hT⟩ :=
    IntegrationInACVF.Section5.gamma_partial_contraction_program
      ambient.G.saturated ambient.G.model00 B hr FBase (Set.subset_univ _) p n X hD
  have hV : SpecialTransformations.Section5.GammaSetDefinable B
      (SpecialTransformations.Section5.carrier V) :=
    IntegrationInACVF.Section5.gamma_partial_program_final_set T hT
  have hVolFin : ∀ (a : Fin p → VFU) (t : Fin n → RV0U),
      {u : Fin l → RV0U | (a, u) ∈ SpecialTransformations.Section5.carrier V ∧
        u ∘ T.volumeIndex = t}.Finite :=
    IntegrationInACVF.Section6.partial_volume_fibres_finite
      ambient.G.uncountable.le ambient.G.saturated hr T hT hDfin
  -- Form the family lift with the original parameters and labels.
  let A_univ : Set (SpecialTransformations.Section5.Point (M := 𝕌) p 0) := Set.univ
  let gLift := IntegrationInACVF.Section6.gammaPartialFamilyLiftIso
    (Set.subset_univ _) hD A_univ T hT (fun _ => Set.mem_univ _)
  let φ := eShuffle.trans (SpecialTransformations.Section5.gammaLogicInput B) gLift
  let L := IntegrationInACVF.Section6.familyLiftDomain A_univ
    (IntegrationInACVF.Section6.partialContractionSchema T hT)
  have hL : SpecialTransformations.Section5.GammaSetDefinable B L :=
    φ.target_definable (SpecialTransformations.Section5.gammaLogicInput B)
  have hL_iff (q : SpecialTransformations.Section5.Point (M := 𝕌) (p + n) l) :
      q ∈ L ↔ (q.1 ∘ Fin.castAdd n, q.2) ∈ SpecialTransformations.Section5.carrier V ∧
        q.2 ∘ T.volumeIndex = DiamondIntegral.Section2.tupleRV 𝕌 (q.1 ∘ Fin.natAdd p) := by
    change ((q.1 ∘ Fin.castAdd n, Fin.elim0) ∈ Set.univ ∧
      (IntegrationInACVF.Section6.partialContractionSchema T hT).rowVolume
        (fun j => (q.1 (Fin.castAdd n j)).val) q.2
        (SpecialTransformations.Section4.tupleRV (q.1 ∘ Fin.natAdd p))) ↔ _
    rw [IntegrationInACVF.Section6.partialContractionSchema,
        IntegrationInACVF.Section6.coordinateRVFamilySchema_volume]
    simp only [Set.mem_univ, true_and]
    rfl
  have hφ_fst (w : W_ground.carrier) (j : Fin p) :
      (φ.equiv w).val.1 (Fin.castAdd n j) = w.val.1 (Fin.castAdd n j) := by
    change SpecialTransformations.Section5.vfAt (gLift.equiv (eShuffle.equiv w)).val
      (Fin.castAdd n j) = _
    rw [IntegrationInACVF.Section6.gammaPartialFamilyLiftIso_frozen]
    change SpecialTransformations.Section5.vfAt (eShuffle.equiv w).val
      (IntegrationInACVF.Section5.frozenIndex p n j) = _
    rw [IntegrationInACVF.Section6.gammaVFCoordinateIso_value]
    change w.val.1 (IntegrationInACVF.Section6.activeFrozenShuffle p n
      (IntegrationInACVF.Section5.frozenIndex p n j)) = _
    rw [IntegrationInACVF.Section6.activeFrozenShuffle_frozen]
  let labelIdx (i : Fin e) : Fin l :=
    IntegrationInACVF.Section5.suffixIndex T.rvArity_le (Fin.natAdd r i)
  have hφ_label (w : W_ground.carrier) (i : Fin e) :
      (φ.equiv w).val.2 (labelIdx i) = w.val.2 (Fin.natAdd r i) := by
    change (gLift.equiv (eShuffle.equiv w)).val.2
      (IntegrationInACVF.Section5.suffixIndex T.rvArity_le (Fin.natAdd r i)) = _
    rw [gammaPartialFamilyLiftIso_rv]
    refine (T.oldLabels (eShuffle.equiv w) (Fin.natAdd r i)).trans ?_
    rw [IntegrationInACVF.Section6.gammaVFCoordinateIso_value]
  -- Move `φ` and `V` to the `GammaGround` interface.
  let φ_ground := DiamondIntegral.Section5.nativeGammaPointBijection (hc := ambient.hc) hW hL φ
  let W_native := DiamondIntegral.Section5.nativeGammaPointDomain (hc := ambient.hc) W_ground.carrier hW
  let L_ground := DiamondIntegral.Section5.nativeGammaPointDomain (hc := ambient.hc) L hL
  let adjoinNative : GammaGroundMap A W_native :=
    adjoinLabel.corestrict (fun a => (adjoinLabel a).property)
  have hadjoinNative_bij : Function.Bijective adjoinNative := by
    constructor
    · intro a b hab
      exact hadjoin_bij.1 (Subtype.ext (congrArg Subtype.val hab))
    · intro w
      obtain ⟨a, ha⟩ := hadjoin_bij.2 ⟨w.val, w.property⟩
      exact ⟨a, Subtype.ext (congrArg Subtype.val ha)⟩
  let Ψ : GammaGroundMap A L_ground := φ_ground.map.comp adjoinNative
  have hΨ_val (a : A) : (Ψ a).val = (φ.equiv ⟨(adjoinLabel a).val, (adjoinLabel a).property⟩).val :=
    DiamondIntegral.Section5.nativeGammaPointBijection_apply (hc := ambient.hc) hW hL φ (adjoinNative a)
  have hΨ_bij : Function.Bijective Ψ := φ_ground.bijective.comp hadjoinNative_bij
  have hΨ_fst (a : A) : (Ψ a).val.1 ∘ Fin.castAdd n = a.val.1 := by
    funext j
    change (Ψ a).val.1 (Fin.castAdd n j) = a.val.1 j
    rw [hΨ_val, hφ_fst, hadjoin_val]
    exact Fin.append_left a.val.1 a.val.2.1 j
  have hΨ_label (a : A) : (Ψ a).val.2 ∘ labelIdx = (ρ a).val := by
    funext i
    change (Ψ a).val.2 (labelIdx i) = (ρ a).val i
    rw [hΨ_val, hφ_label, hadjoin_val]
    exact Fin.append_right a.val.2.2 (ρ a).val i
  -- Stratify by the set of vanishing volume coordinates.
  let V_ground : GammaGroundDefSet ambient.hc B (paramRVSpace p l) :=
    DiamondIntegral.Section5.nativeGammaPointDomain (hc := ambient.hc)
      (SpecialTransformations.Section5.carrier V) hV
  let pieceOf (Z : Set (Fin n)) : LabelledLiftPiece B A ρ := by
    let C := DiamondIntegral.Section2.zeroFaceChart Z
    let patV : GammaGroundDefSet ambient.hc B (paramRVSpace p l) :=
      ⟨{z | (rvProjFromMixed B.real T.volumeIndex ⟨z, Set.mem_univ _⟩).val ∈
          (rvZeroPattern (M := 𝕌) B.real Z).carrier},
        (GammaGroundDefinable.of_real (rvZeroPattern (M := 𝕌) B.real Z).definable).preimage
          (rvProjFromMixed B.real T.volumeIndex)⟩
    let domZ : GammaGroundDefSet ambient.hc B (paramRVSpace p l) := V_ground.inter patV
    have hdomZ_mem (z : (Fin p → VFU) × (Fin l → RV0U)) :
        z ∈ domZ.carrier ↔ z ∈ SpecialTransformations.Section5.carrier V ∧
          ∀ i : Fin n, (z.2 (T.volumeIndex i)).val = iRVZero ↔ i ∈ Z := Iff.rfl
    let volZ (z : (Fin p → VFU) × (Fin l → RV0U)) : Fin C.freeArity → RV0U :=
      z.2 ∘ (T.volumeIndex ∘ C.freeIndex)
    let labZ (z : (Fin p → VFU) × (Fin l → RV0U)) : Fin e → RV0U :=
      z.2 ∘ labelIdx
    let volMapZ : GammaGroundMap domZ (GammaGroundDefSet.univ ambient.hc B (rawRVSpace C.freeArity)) :=
      GammaGroundMap.ofGlobal domZ _ (rvProjFromMixed B.real (T.volumeIndex ∘ C.freeIndex))
        (fun _ => Set.mem_univ _)
    let labMapZ : GammaGroundMap domZ (GammaGroundDefSet.univ ambient.hc B (rawRVSpace e)) :=
      GammaGroundMap.ofGlobal domZ _ (rvProjFromMixed B.real labelIdx) (fun _ => Set.mem_univ _)
    let famZ : RVFamily B p e := {
      k := C.freeArity
      arity := l
      domain := domZ
      volume := volZ
      volume_definable := by
        apply volMapZ.graph_definable.congr
        intro z
        constructor
        · rintro ⟨u, hu, hv⟩
          exact ⟨hu ▸ u.property, hu ▸ hv⟩
        · rintro ⟨hz, hv⟩
          exact ⟨⟨z.1, hz⟩, rfl, hv⟩
      volume_ne_zero := by
        intro z hz i h0
        exact C.free_not_mem i (((hdomZ_mem z).mp hz).2 (C.freeIndex i) |>.mp h0)
      volume_finite := by
        intro a c
        let t : Fin n → RV0U := C.insert (DiamondIntegral.Section2.rvZero 𝕌) c
        apply (hVolFin a t).subset
        rintro u ⟨hu, huc⟩
        obtain ⟨huV, huZ⟩ := (hdomZ_mem (a, u)).mp hu
        refine ⟨huV, ?_⟩
        funext j
        rcases C.coordinate_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · dsimp only [t]
          rw [C.insert_zero]
          exact Subtype.ext ((huZ (C.zeroIndex i)).mpr (C.zero_mem i))
        · dsimp only [t]
          rw [C.insert_free]
          exact congrFun huc i
      label := labZ
      label_definable := by
        apply labMapZ.graph_definable.congr
        intro z
        constructor
        · rintro ⟨u, hu, hv⟩
          exact ⟨hu ▸ u.property, hu ▸ hv⟩
        · rintro ⟨hz, hv⟩
          exact ⟨⟨z.1, hz⟩, rfl, hv⟩
    }
    let patL : GammaGroundDefSet ambient.hc B (rawMixedSpace (M := 𝕌) (p + n) l) :=
      ⟨{q | (rvProjFromMixed B.real T.volumeIndex ⟨q, Set.mem_univ _⟩).val ∈
          (rvZeroPattern (M := 𝕌) B.real Z).carrier},
        (GammaGroundDefinable.of_real (rvZeroPattern (M := 𝕌) B.real Z).definable).preimage
          (rvProjFromMixed B.real T.volumeIndex)⟩
    let LZ : GammaGroundDefSet ambient.hc B (rawMixedSpace (M := 𝕌) (p + n) l) :=
      L_ground.inter patL
    let pieceZ : GammaGroundDefSet ambient.hc B (paramMixedSpace p n r) := Ψ.preimage LZ
    have hpieceZ_sub : pieceZ.carrier ⊆ A.carrier := Ψ.preimage_subset LZ
    let dropMapZ : GammaGroundMap L_ground
        (GammaGroundDefSet.univ ambient.hc B (paramMixedSpace p C.freeArity l)) :=
      GammaGroundMap.ofGlobal L_ground _ (dropZeroMapGlobal B.real C.freeIndex)
        (fun _ => Set.mem_univ _)
    let fullMapZ : GammaGroundMap pieceZ
        (GammaGroundDefSet.univ ambient.hc B (paramMixedSpace p C.freeArity l)) :=
      dropMapZ.comp (Ψ.restrict hpieceZ_sub)
    let mapZ (x : (Fin p → VFU) × ((Fin n → VFU) × (Fin r → RV0U))) :
        (Fin p → VFU) × ((Fin C.freeArity → VFU) × (Fin l → RV0U)) :=
      if hx : x ∈ pieceZ.carrier then (fullMapZ ⟨x, hx⟩).val
      else (x.1, (fun _ => 0, fun _ => DiamondIntegral.Section2.rvZero 𝕌))
    have hmapZ_eq (x : (Fin p → VFU) × ((Fin n → VFU) × (Fin r → RV0U))) (hx : x ∈ pieceZ.carrier) :
        mapZ x =
          ((Ψ ⟨x, hpieceZ_sub hx⟩).val.1 ∘ Fin.castAdd n,
            ((Ψ ⟨x, hpieceZ_sub hx⟩).val.1 ∘ (Fin.natAdd p ∘ C.freeIndex),
              (Ψ ⟨x, hpieceZ_sub hx⟩).val.2)) := by
      simp only [mapZ, hx, ↓reduceDIte]
      rfl
    have hLZ_of_piece (x : (Fin p → VFU) × ((Fin n → VFU) × (Fin r → RV0U)))
        (hx : x ∈ pieceZ.carrier) :
        (Ψ ⟨x, hpieceZ_sub hx⟩).val ∈ LZ.carrier := by
      have hAx := hpieceZ_sub hx
      obtain ⟨a, ha, hmem⟩ := hx
      have he : (⟨x, hAx⟩ : A) = a := Subtype.ext ha.symm
      rw [he]
      exact hmem
    refine {
      family := famZ
      piece := pieceZ
      piece_subset := hpieceZ_sub
      map := mapZ
      map_definable := by
        apply fullMapZ.graph_definable.congr
        intro z
        constructor
        · rintro ⟨a, ha, hfa⟩
          have hz : z.1 ∈ pieceZ.carrier := ha ▸ a.property
          refine ⟨hz, ?_⟩
          simp only [mapZ, hz, ↓reduceDIte]
          have he : (⟨z.1, hz⟩ : pieceZ) = a := Subtype.ext ha.symm
          exact he ▸ hfa
        · rintro ⟨hz, hfz⟩
          refine ⟨⟨z.1, hz⟩, rfl, ?_⟩
          simpa only [mapZ, hz, ↓reduceDIte] using hfz
      map_injOn := by
        intro x₁ hx₁ x₂ hx₂ hEq
        rw [hmapZ_eq x₁ hx₁, hmapZ_eq x₂ hx₂] at hEq
        set a₁ : A := ⟨x₁, hpieceZ_sub hx₁⟩
        set a₂ : A := ⟨x₂, hpieceZ_sub hx₂⟩
        have h1L := hLZ_of_piece x₁ hx₁
        have h2L := hLZ_of_piece x₂ hx₂
        have hfst : (Ψ a₁).val.1 ∘ Fin.castAdd n = (Ψ a₂).val.1 ∘ Fin.castAdd n :=
          congrArg Prod.fst hEq
        have hproj : C.project ((Ψ a₁).val.1 ∘ Fin.natAdd p) =
            C.project ((Ψ a₂).val.1 ∘ Fin.natAdd p) :=
          congrArg (fun q => q.2.1) hEq
        have hrv : (Ψ a₁).val.2 = (Ψ a₂).val.2 := congrArg (fun q => q.2.2) hEq
        have hzero₁ (i : Fin C.zeroArity) :
            ((Ψ a₁).val.1 ∘ Fin.natAdd p) (C.zeroIndex i) = 0 := by
          have hrv_eq := congrFun ((hL_iff (Ψ a₁).val).mp h1L.1).2 (C.zeroIndex i)
          have hrv_zero : ((Ψ a₁).val.2 (T.volumeIndex (C.zeroIndex i))).val = iRVZero :=
            (h1L.2 (C.zeroIndex i)).mpr (C.zero_mem i)
          have hr0 : DiamondIntegral.Section2.rv 𝕌 (((Ψ a₁).val.1 ∘ Fin.natAdd p) (C.zeroIndex i)) =
              DiamondIntegral.Section2.rvZero 𝕌 :=
            hrv_eq.symm.trans (Subtype.ext hrv_zero)
          exact (DiamondIntegral.Section2.rv_eq_zero_iff _).mp hr0
        have hzero₂ (i : Fin C.zeroArity) :
            ((Ψ a₂).val.1 ∘ Fin.natAdd p) (C.zeroIndex i) = 0 := by
          have hrv_eq := congrFun ((hL_iff (Ψ a₂).val).mp h2L.1).2 (C.zeroIndex i)
          have hrv_zero : ((Ψ a₂).val.2 (T.volumeIndex (C.zeroIndex i))).val = iRVZero :=
            (h2L.2 (C.zeroIndex i)).mpr (C.zero_mem i)
          have hr0 : DiamondIntegral.Section2.rv 𝕌 (((Ψ a₂).val.1 ∘ Fin.natAdd p) (C.zeroIndex i)) =
              DiamondIntegral.Section2.rvZero 𝕌 :=
            hrv_eq.symm.trans (Subtype.ext hrv_zero)
          exact (DiamondIntegral.Section2.rv_eq_zero_iff _).mp hr0
        have hsnd : (Ψ a₁).val.1 ∘ Fin.natAdd p = (Ψ a₂).val.1 ∘ Fin.natAdd p := by
          rw [← C.insert_project 0 ((Ψ a₁).val.1 ∘ Fin.natAdd p) hzero₁,
              ← C.insert_project 0 ((Ψ a₂).val.1 ∘ Fin.natAdd p) hzero₂, hproj]
        have hvf : (Ψ a₁).val.1 = (Ψ a₂).val.1 := by
          funext j
          exact Fin.addCases (fun i => congrFun hfst i) (fun i => congrFun hsnd i) j
        have hΨeq : Ψ a₁ = Ψ a₂ := Subtype.ext (Prod.ext hvf hrv)
        exact congrArg Subtype.val (hΨ_bij.1 hΨeq)
      map_image := by
        ext q
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [hmapZ_eq x hx]
          set a : A := ⟨x, hpieceZ_sub hx⟩
          have hLZa := hLZ_of_piece x hx
          obtain ⟨hVa, hvol⟩ := (hL_iff (Ψ a).val).mp hLZa.1
          refine ⟨⟨hVa, hLZa.2⟩, ?_⟩
          funext i
          exact congrFun hvol (C.freeIndex i)
        · rintro ⟨hqdom, hqvol⟩
          obtain ⟨hqV, hqZ⟩ := (hdomZ_mem (q.1, q.2.2)).mp hqdom
          let v : Fin (p + n) → VFU := vfAppend q.1 (C.insert (0 : VFU) q.2.1)
          let z : (Fin (p + n) → VFU) × (Fin l → RV0U) := (v, q.2.2)
          have hv_left : v ∘ Fin.castAdd n = q.1 := by
            funext j; exact Fin.append_left q.1 (C.insert 0 q.2.1) j
          have hv_right : v ∘ Fin.natAdd p = C.insert (0 : VFU) q.2.1 := by
            funext j; exact Fin.append_right q.1 (C.insert 0 q.2.1) j
          have hzL : z ∈ L := by
            apply (hL_iff z).mpr
            refine ⟨?_, ?_⟩
            · simpa only [z, hv_left] using hqV
            · funext j
              change q.2.2 (T.volumeIndex j) =
                DiamondIntegral.Section2.rv 𝕌 ((v ∘ Fin.natAdd p) j)
              rw [hv_right]
              rcases C.coordinate_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
              · rw [C.insert_zero, DiamondIntegral.Section2.rv_zero]
                exact Subtype.ext ((hqZ (C.zeroIndex i)).mpr (C.zero_mem i))
              · rw [C.insert_free]
                exact congrFun hqvol i
          obtain ⟨a, ha⟩ := hΨ_bij.2 ⟨z, hzL⟩
          have ha_piece : a.val ∈ pieceZ.carrier := by
            refine ⟨a, rfl, ?_⟩
            have hval : (Ψ a).val = z := congrArg Subtype.val ha
            rw [hval]
            exact ⟨hzL, hqZ⟩
          refine ⟨a.val, ha_piece, ?_⟩
          rw [hmapZ_eq a.val ha_piece]
          have ha_eq : (⟨a.val, hpieceZ_sub ha_piece⟩ : A) = a := Subtype.ext rfl
          have hval : (Ψ ⟨a.val, hpieceZ_sub ha_piece⟩).val = z := by
            rw [ha_eq]
            exact congrArg Subtype.val ha
          rw [hval]
          refine Prod.ext hv_left (Prod.ext ?_ rfl)
          funext i
          change (v ∘ Fin.natAdd p) (C.freeIndex i) = q.2.1 i
          rw [hv_right, C.insert_free]
      map_fst := by
        intro x hx
        rw [hmapZ_eq x hx]
        exact hΨ_fst ⟨x, hpieceZ_sub hx⟩
      map_label := by
        intro x hx
        rw [hmapZ_eq x hx]
        exact (hΨ_label ⟨x, hpieceZ_sub hx⟩).symm
    }
  -- Assemble the partition over all zero patterns.
  let N := Fintype.card (Set (Fin n))
  let eZ : Fin N ≃ Set (Fin n) := (Fintype.equivFin (Set (Fin n))).symm
  refine ⟨N, fun ν => pieceOf (eZ ν), ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨a₁, ha₁, hmem₁⟩ := hxi
    obtain ⟨a₂, ha₂, hmem₂⟩ := hxj
    have ha : a₁ = a₂ := Subtype.ext (ha₁.trans ha₂.symm)
    subst ha
    have heqZ : eZ i = eZ j := by
      ext k
      exact (hmem₁.2 k).symm.trans (hmem₂.2 k)
    exact hij (eZ.injective heqZ)
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨ν, hν⟩
      exact (pieceOf (eZ ν)).piece_subset hν
    · intro hx
      let a : A := ⟨x, hx⟩
      let Z : Set (Fin n) := {k : Fin n | ((Ψ a).val.2 (T.volumeIndex k)).val = iRVZero}
      refine ⟨eZ.symm Z, a, rfl, ?_⟩
      change (Ψ a).val ∈ L ∧ ∀ k : Fin n, ((Ψ a).val.2 (T.volumeIndex k)).val = iRVZero ↔ k ∈ eZ (eZ.symm Z)
      rw [eZ.apply_symm_apply]
      exact ⟨(Ψ a).property, fun _ => Iff.rfl⟩

/-- A finite-fiber family over the ground has a finite partition into label-preserving lifts. -/
theorem lemma_3_2_finite_fibres {p n r e : ℕ}
    (A : GammaGroundDefSet ambient.hc S_base (paramMixedSpace p n r))
    (hA : ∀ (a : Fin p → VFU) (x : Fin n → VFU),
      {w : Fin r → RV0U | (a, (x, w)) ∈ A.carrier}.Finite)
    (ρ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) e))) :
    ∃ (N : ℕ) (P : Fin N → LabelledLiftPiece S_base A ρ),
      (∀ i j, i ≠ j → Disjoint (P i).piece.carrier (P j).piece.carrier) ∧
      (⋃ i, (P i).piece.carrier) = A.carrier :=
  lemma_3_2_finite_fibres_params S_base ambient.G.fieldBase.toVFFieldBase small_S A hA ρ

end FamilyLifting

section Presentations

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)

variable {e : ℕ}
variable {Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)}

/-- A finite-fibre VF object with a definable label map. -/
structure LabelledVFObject
    (Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)) where
  A : VFStarObject S_base
  h : GammaGroundMap A.domain Λ

/-- A definable bijection preserving the labels of two VF objects. -/
structure LabelledVFIso (X Y : LabelledVFObject Λ) where
  bij : GammaGroundBijection X.A.domain Y.A.domain
  map_label : ∀ x : X.A.domain, Y.h (bij.map x) = X.h x

/-- The lift of a labelled RV object, retaining its RV coordinates. -/
def labelledLift {k : ℕ} (U : LabelledRVObject Λ k) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) k U.arity) where
  carrier := {q | ∃ hq : q.2 ∈ U.domain.carrier,
    DiamondIntegral.Section2.tupleRV 𝕌 q.1 = (U.p ⟨q.2, hq⟩).val}
  definable := by
    apply (U.p.graph_definable.preimage (universalLiftGraphMap S_base.real k U.arity)).congr
    intro q
    change (∃ u : U.domain, u.val = q.2 ∧
      (U.p u).val = DiamondIntegral.Section2.tupleRV 𝕌 q.1) ↔ _
    constructor
    · rintro ⟨⟨u, hu⟩, rfl, heq⟩
      exact ⟨hu, heq.symm⟩
    · rintro ⟨hu, heq⟩
      exact ⟨⟨q.2, hu⟩, rfl, heq.symm⟩

/-- The projection of the lift to the RV object. -/
def labelledLiftProjection {k : ℕ} (U : LabelledRVObject Λ k) :
    GammaGroundMap (labelledLift U) U.domain :=
  GammaGroundMap.ofGlobal (labelledLift U) U.domain
    (universalProductSnd (rawVFSpace (M := 𝕌) k) (rawRVSpace U.arity) S_base.real)
    (fun q => q.property.choose)

/-- A partition of a labelled VF object into definable lifts preserving the labels. -/
structure Presentation (X : LabelledVFObject Λ) where
  N : ℕ
  deg : Fin N → ℕ
  obj : ∀ ν, LabelledRVObject Λ (deg ν)
  p_finite : ∀ ν, IsTotallyFinite (obj ν)
  part : Fin N → GammaGroundDefSet ambient.hc S_base
    (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity)
  part_subset : ∀ ν, (part ν).carrier ⊆ X.A.domain.carrier
  disjoint : ∀ ν μ, ν ≠ μ → Disjoint (part ν).carrier (part μ).carrier
  cover : (⋃ ν, (part ν).carrier) = X.A.domain.carrier
  bij : ∀ ν, GammaGroundBijection (part ν) (labelledLift (obj ν))
  label : ∀ ν (x : part ν),
    (obj ν).label (labelledLiftProjection (obj ν) ((bij ν).map x)) =
      X.h ⟨x.val, part_subset ν x.property⟩

/-- The sum of the classes of the RV objects of a presentation. -/
def Presentation.cls {X : LabelledVFObject Λ} (P : Presentation X) : KLabelledRVModP Λ :=
  ∑ ν, labelledClass (P.obj ν)

private def prependEmptyVF (Q : Space LRV 𝕌) :
    Map (DefSet.univ Q S_base.real)
      (DefSet.univ ((rawVFSpace (M := 𝕌) 0).prod Q) S_base.real) :=
  ((universalEmptyVFMap Q S_base.real).pair (Map.id (DefSet.univ Q S_base.real))).toUniv

private theorem emptyVF_prod_eta {T : Type} (q : (Fin 0 → VFU) × T) :
    (Fin.elim0, q.2) = q :=
  Prod.ext (Subsingleton.elim _ _) rfl

private def emptyVFSlice {Q : Space LRV 𝕌}
    (D : GammaGroundDefSet ambient.hc S_base ((rawVFSpace (M := 𝕌) 0).prod Q)) :
    GammaGroundDefSet ambient.hc S_base Q :=
  ⟨{q | (Fin.elim0, q) ∈ D.carrier}, D.definable.preimage (prependEmptyVF Q)⟩

private def emptyVFSliceMap {Q R : Space LRV 𝕌}
    (D : GammaGroundDefSet ambient.hc S_base ((rawVFSpace (M := 𝕌) 0).prod Q))
    (f : ((rawVFSpace (M := 𝕌) 0).prod Q).Carrier → R.Carrier)
    (hf : GammaGroundDefinable ambient.hc S_base (((rawVFSpace (M := 𝕌) 0).prod Q).prod R)
      {z | z.1 ∈ D.carrier ∧ f z.1 = z.2}) :
    GammaGroundMap (emptyVFSlice D) (GammaGroundDefSet.univ ambient.hc S_base R) where
  toFun u := ⟨f (Fin.elim0, u.val), Set.mem_univ _⟩
  graph_definable := by
    apply (hf.preimage (Map.prodUnivMap (prependEmptyVF Q) (Map.id (DefSet.univ R S_base.real)))).congr
    intro z
    change ((Fin.elim0, z.1) ∈ D.carrier ∧ f (Fin.elim0, z.1) = z.2) ↔ _
    constructor
    · rintro ⟨hz, he⟩
      exact ⟨⟨z.1, hz⟩, rfl, he⟩
    · rintro ⟨u, hu, he⟩
      exact ⟨hu ▸ u.property, hu ▸ he⟩

/-- Every labelled VF object has a presentation. -/
theorem presentation_exists (X : LabelledVFObject Λ) : Nonempty (Presentation X) := by
  let Q := rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity
  let sourceProj := universalProductSnd (rawVFSpace (M := 𝕌) 0) Q S_base.real
  let paramA : GammaGroundDefSet ambient.hc S_base (paramMixedSpace 0 X.A.vfArity X.A.rvArity) :=
    ⟨{x | x.2 ∈ X.A.domain.carrier}, X.A.domain.definable.preimage sourceProj⟩
  let forgetParam : GammaGroundMap paramA X.A.domain :=
    GammaGroundMap.ofGlobal paramA X.A.domain sourceProj (fun x => x.property)
  let ρ := X.h.toUniv.comp forgetParam
  obtain ⟨N, pieces, hdisjoint, hcover⟩ :=
    lemma_3_2_finite_fibres paramA (fun _ x => X.A.finite x) ρ
  let U (ν : Fin N) := (pieces ν).family
  let part (ν : Fin N) := emptyVFSlice (pieces ν).piece
  have hpart (ν : Fin N) : (part ν).carrier ⊆ X.A.domain.carrier :=
    fun _ hx => (pieces ν).piece_subset hx
  let volume (ν : Fin N) :=
    emptyVFSliceMap (R := rawRVSpace (U ν).k) (U ν).domain (U ν).volume (U ν).volume_definable
  have hfinite (ν : Fin N) (y : Fin (U ν).k → RV0U) :
      {u : emptyVFSlice (U ν).domain | (volume ν u).val = y}.Finite := by
    apply (((U ν).volume_finite Fin.elim0 y).preimage Subtype.val_injective.injOn).subset
    intro u hu
    exact ⟨u.property, hu⟩
  have hlabel (ν : Fin N) (u : emptyVFSlice (U ν).domain) :
      (U ν).label (Fin.elim0, u.val) ∈ Λ.carrier := by
    obtain ⟨y, hy⟩ :=
      DiamondIntegral.Section2.tupleRV_surjective (M := 𝕌) ((U ν).volume (Fin.elim0, u.val))
    have hlift : (Fin.elim0, (y, u.val)) ∈ (U ν).liftCarrier := ⟨u.property, hy.symm⟩
    have himage : (Fin.elim0, (y, u.val)) ∈ (pieces ν).map '' (pieces ν).piece.carrier :=
      (pieces ν).map_image.symm ▸ hlift
    obtain ⟨x, hx, hmap⟩ := himage
    have he := (pieces ν).map_label x hx
    rw [hmap] at he
    exact he ▸ (X.h (forgetParam ⟨x, (pieces ν).piece_subset hx⟩)).property
  let obj (ν : Fin N) : LabelledRVObject Λ (U ν).k :=
    { arity := (U ν).arity
      domain := emptyVFSlice (U ν).domain
      p := volume ν
      label := (emptyVFSliceMap (R := rawRVSpace e) (U ν).domain (U ν).label
        (U ν).label_definable).corestrict (hlabel ν)
      nonzero := fun u i => (U ν).volume_ne_zero _ u.property i
      fibre_finite := fun _ y => (hfinite ν y).subset (fun _ hu => hu.2) }
  have hlift (ν : Fin N) (q : (rawMixedSpace (M := 𝕌) (U ν).k (U ν).arity).Carrier) :
      q ∈ (labelledLift (obj ν)).carrier ↔ (Fin.elim0, q) ∈ (U ν).liftCarrier := by
    constructor
    · rintro ⟨hu, he⟩
      exact ⟨hu, he.symm⟩
    · rintro ⟨hu, he⟩
      exact ⟨hu, he.symm⟩
  let liftMap (ν : Fin N) : GammaGroundMap (part ν) (labelledLift (obj ν)) := by
    let Q' := rawMixedSpace (M := 𝕌) (U ν).k (U ν).arity
    let R := (rawVFSpace (M := 𝕌) 0).prod Q'
    let f := emptyVFSliceMap (R := R) (pieces ν).piece (pieces ν).map (pieces ν).map_definable
    let proj := GammaGroundMap.ofGlobal (GammaGroundDefSet.univ ambient.hc S_base R)
      (GammaGroundDefSet.univ ambient.hc S_base Q')
      (universalProductSnd (rawVFSpace (M := 𝕌) 0) Q' S_base.real) (fun _ => Set.mem_univ _)
    refine (proj.comp f).corestrict ?_
    intro x
    apply (hlift ν _).mpr
    change (Fin.elim0, ((pieces ν).map (Fin.elim0, x.val)).2) ∈ (U ν).liftCarrier
    rw [emptyVF_prod_eta, ← (pieces ν).map_image]
    exact ⟨(Fin.elim0, x.val), x.property, rfl⟩
  have liftMap_val (ν : Fin N) (x : part ν) :
      (liftMap ν x).val = ((pieces ν).map (Fin.elim0, x.val)).2 := rfl
  let bij (ν : Fin N) : GammaGroundBijection (part ν) (labelledLift (obj ν)) :=
    { map := liftMap ν
      bijective := by
        constructor
        · intro x x' hx
          have hs := congrArg Subtype.val hx
          rw [liftMap_val, liftMap_val] at hs
          have hmap := Prod.ext (Subsingleton.elim _ _) hs
          exact Subtype.ext (congrArg Prod.snd ((pieces ν).map_injOn x.property x'.property hmap))
        · intro q
          have hq := (hlift ν q.val).mp q.property
          rw [← (pieces ν).map_image] at hq
          obtain ⟨x, hx, hmap⟩ := hq
          have hx' : (Fin.elim0, x.2) ∈ (pieces ν).piece.carrier := by
            rwa [emptyVF_prod_eta]
          refine ⟨⟨x.2, hx'⟩, Subtype.ext ?_⟩
          rw [liftMap_val]
          change ((pieces ν).map (Fin.elim0, x.2)).2 = q.val
          rw [emptyVF_prod_eta, hmap] }
  refine ⟨{ N := N
            deg := fun ν => (U ν).k
            obj := obj
            p_finite := ?_
            part := part
            part_subset := hpart
            disjoint := ?_
            cover := ?_
            bij := bij
            label := ?_ }⟩
  · intro ν y
    exact (hfinite ν y.val).subset (fun _ hu => congrArg Subtype.val hu)
  · intro ν μ hne
    rw [Set.disjoint_left]
    intro x hxν hxμ
    exact (Set.disjoint_left.mp (hdisjoint ν μ hne)) hxν hxμ
  · ext x
    simp only [Set.mem_iUnion]
    change (∃ ν, (Fin.elim0, x) ∈ (pieces ν).piece.carrier) ↔ x ∈ X.A.domain.carrier
    rw [← Set.mem_iUnion, hcover]
    rfl
  · intro ν x
    apply Subtype.ext
    have he := ((pieces ν).map_label (Fin.elim0, x.val) x.property).symm
    have hparam := emptyVF_prod_eta ((pieces ν).map (Fin.elim0, x.val))
    change (U ν).label (Fin.elim0, (liftMap ν x).val.2) = _
    rw [liftMap_val]
    exact (congrArg (fun q => (U ν).label (q.1, q.2.2)) hparam).trans he

end Presentations

section DegreeBound

open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3
open SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient compatible ValueGroup)

variable {e : ℕ}
variable {Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)}

private theorem labelledLift_vfDimension {d : ℕ}
    (Y : LabelledRVObject Λ d) (u : Y.domain) :
    DiamondIntegral.Section2.vfDimension (labelledLift Y).carrier = (d : WithBot ℕ) := by
  let t := (Y.p u).val
  obtain ⟨c, hc⟩ := DiamondIntegral.Section2.tupleRV_surjective t
  have hc0 (i : Fin d) : c i ≠ 0 := by
    intro hz
    apply Y.nonzero u i
    exact (congrArg Subtype.val (congrFun hc i)).symm.trans
      ((CanonicalRV.encodedRv_zero_iff _).mpr hz)
  let D : ValuedPolydisc (Valued.v : Valuation VFU ValueGroup) d := ⟨c, c, hc0⟩
  refine (DiamondIntegral.Section2.lemma_2_17 (labelledLift Y).carrier).mpr ⟨u.val, D, ?_⟩
  intro x hx
  refine ⟨u.property, ?_⟩
  change DiamondIntegral.Section2.tupleRV 𝕌 x = t
  apply Eq.trans _ hc
  funext i
  apply Subtype.ext
  apply (CanonicalRV.encoded_eq_iff_close (x i).property (c i).property
    (fun h => hc0 i (Subtype.ext h))).mpr
  change ¬ VFValued.predV (c i) (x i - c i)
  rw [compatible, not_le]
  exact hx i

/-- A labelled VF object has a presentation of degrees at most its VF dimension bound. -/
theorem presentation_exists_degree_le {n : ℕ} (X : LabelledVFObject Λ)
    (hdim : DiamondIntegral.Section2.vfDimension X.A.domain.carrier ≤ (n : WithBot ℕ)) :
    ∃ P : Presentation X, ∀ ν, P.deg ν ≤ n := by
  classical
  obtain ⟨P⟩ := presentation_exists X
  have hdeg (ν : Fin P.N) (x : P.part ν) : P.deg ν ≤ n := by
    have hLift := labelledLift_vfDimension (P.obj ν)
      (labelledLiftProjection (P.obj ν) ((P.bij ν).map x))
    have hPart := gammaGroundVFDimension_eq_of_bijection (P.bij ν)
      ambient.G.uncountable.le ambient.G.saturated small_S.1 compatible
    rw [hLift] at hPart
    apply WithBot.coe_le_coe.mp
    exact hPart.symm.le.trans ((vf_dimension_mono (P.part_subset ν)).trans hdim)
  let I := {ν : Fin P.N // P.deg ν ≤ n}
  let f : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨{
    N := Fintype.card I
    deg := fun ν => P.deg (f ν).val
    obj := fun ν => P.obj (f ν).val
    p_finite := fun ν => P.p_finite (f ν).val
    part := fun ν => P.part (f ν).val
    part_subset := fun ν => P.part_subset (f ν).val
    disjoint := fun ν μ h => P.disjoint (f ν).val (f μ).val
      (fun he => h (f.injective (Subtype.ext he)))
    cover := ?_
    bij := fun ν => P.bij (f ν).val
    label := fun ν => P.label (f ν).val
  }, fun ν => (f ν).property⟩
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨ν, hx⟩
    exact P.part_subset (f ν).val hx
  · intro hx
    rw [← P.cover] at hx
    obtain ⟨ν, hν⟩ := Set.mem_iUnion.mp hx
    let i : I := ⟨ν, hdeg ν ⟨x, hν⟩⟩
    refine ⟨f.symm i, ?_⟩
    rw [f.apply_symm_apply]
    exact hν

end DegreeBound

end MotivicDuality.Section2.Labelled
