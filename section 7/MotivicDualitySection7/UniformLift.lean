import MotivicDualitySection7.SmallBaseLift
import MotivicDualitySection7.PositiveType

/-!
# Uniform lifts for the strata of the nearby tubes

A lift chosen over `ℂ ∪ {t}` gives definable families over `ℂ` by replacing `t` with a variable.
The RV domain and structural map descend to the leading term of that variable on positive
valuation fibres. The mixed graph gives the bijections on the same fibres.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

noncomputable section

namespace MotivicDuality.Section7

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open FirstOrder FirstOrder.Language
open DiamondIntegral.Section2 (rv vfValue)
open DiamondIntegral.Section3 DiamondIntegral.Section5 EquivariantVariety
open DiamondIntegral.Section6
open DiamondIntegral.Section8.Closed (ambient ValueGroup)
open DiamondIntegral.Section8.Milnor (piV fN tN)
open DiamondIntegral.Section8.SameType
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open CanonicalRV (RVSort)
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4

section Family

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a) {d : ℕ}
variable (j : c.pres.index) (T : NearbyTubeStratification hX f a c hc d j)
variable (k : NearbyTubeStratumIndex hX f a c hc d j)

/-- The form-one map for the chosen lift over `ℂ ∪ {t}`. -/
def liftOmega : Map (stratumS0 hX f a c hc j T k).carrier
    (DefSet.univ (rawGammaPresentation (M := 𝕌)) S0s) :=
  Classical.choose (exists_liftData_S0 hX f a c hc j T k)

/-- A single choice of bounded lift data over `ℂ ∪ {t}` for the stratum at `t`. -/
def baseLiftData : MeasuredRVLiftData (G := ValueGroup) (stratumS0 hX f a c hc j T k).carrier
    (liftOmega hX f a c hc j T k) :=
  Classical.choice (Classical.choose_spec (exists_liftData_S0 hX f a c hc j T k)).2

/-- The chosen lift has room for all original leading-term coordinates. -/
theorem baseLiftArity_le :
    stratumLabels hX f a c hc j T k ≤ (baseLiftData hX f a c hc j T k).object.arity := by
  obtain ⟨hle, _⟩ := (baseLiftData hX f a c hc j T k).special.retainsRV
  exact hle

/-- The positions of the residue labels in the chosen lift. -/
def baseLiftLabelBlock : Fin (c.dim j) → Fin (baseLiftData hX f a c hc j T k).object.arity :=
  rvTailIndex (baseLiftArity_le hX f a c hc j T k) ∘
    nearbyStrataLabelBlock (T.graph k)

/-- The chosen lift preserves each original leading-term coordinate. -/
theorem baseLiftData_retains (p : (stratumS0 hX f a c hc j T k).carrier)
    (i : Fin (stratumLabels hX f a c hc j T k)) :
    ((baseLiftData hX f a c hc j T k).map p).val.2
      (rvTailIndex (baseLiftArity_le hX f a c hc j T k) i) = p.val.2 i := by
  obtain ⟨_, h⟩ := (baseLiftData hX f a c hc j T k).special.retainsRV
  exact h p i

/-- At the uniformizer the sorted codes are those of the chosen stratum. -/
theorem mem_stratumCodes_t_of_code (z : Fin d ⊕ Fin (stratumLabels hX f a c hc j T k) → 𝕌)
    (hz : z ∈ (rawMixedSpace (M := 𝕌) d (stratumLabels hX f a c hc j T k)).domain) :
    Sum.elim (fun _ => (tN ambient).val) z ∈ stratumCodes hX f a c hc j T k ↔
      z ∈ (rawMixedSpace (M := 𝕌) d (stratumLabels hX f a c hc j T k)).preimage
        (stratumS0 hX f a c hc j T k).carrier.carrier := by
  let p := (rawMixedSpace (M := 𝕌) d (stratumLabels hX f a c hc j T k)).decode ⟨z, hz⟩
  have hz' : mixedValues p = z := mixedValues_decode ⟨z, hz⟩
  have hp : z ∈ (rawMixedSpace (M := 𝕌) d (stratumLabels hX f a c hc j T k)).preimage
      (stratumS0 hX f a c hc j T k).carrier.carrier ↔
      p ∈ (stratumS0 hX f a c hc j T k).carrier.carrier :=
    Space.preimage_decode (rawMixedSpace (M := 𝕌) d (stratumLabels hX f a c hc j T k))
      (stratumS0 hX f a c hc j T k).carrier.carrier ⟨z, hz⟩
  apply Iff.trans _ hp.symm
  rw [← hz']
  exact mem_stratumCodes_t hX f a c hc j T k p

/-- The RV arity of the chosen lift. -/
abbrev LiftArity : ℕ := (baseLiftData hX f a c hc j T k).object.arity

abbrev SourceIndices := Fin d ⊕ Fin (stratumLabels hX f a c hc j T k)
abbrev TargetIndices := Fin d ⊕ Fin (LiftArity hX f a c hc j T k)

end Family

section Parameters

variable {ι : Type}

/-- Move the uniformizer from the parameters of a definable set into a coordinate. -/
private def fieldParamFamily {D : Set (ι → 𝕌)} (hD : S0s.Definable LRV D) :
    Set (Unit ⊕ ι → 𝕌) :=
  Classical.choose (definable_extract_param (DiamondIntegral.Section8.Remark815.S0_insert ambient) hD)

private theorem fieldParamFamily_definable {D : Set (ι → 𝕌)} (hD : S0s.Definable LRV D) :
    CCs.Definable LRV (fieldParamFamily hD) :=
  (Classical.choose_spec
    (definable_extract_param (DiamondIntegral.Section8.Remark815.S0_insert ambient) hD)).1

private theorem mem_fieldParamFamily_t {D : Set (ι → 𝕌)} (hD : S0s.Definable LRV D) (x : ι → 𝕌) :
    Sum.elim (fun _ => (tN ambient).val) x ∈ fieldParamFamily hD ↔ x ∈ D :=
  ((Classical.choose_spec
    (definable_extract_param (DiamondIntegral.Section8.Remark815.S0_insert ambient) hD)).2 x).symm

/-- Under the leading term map, project the field parameter of a family of RV tuples. -/
private def rvParamFamily (F : Set (Unit ⊕ ι → 𝕌)) : Set (Unit ⊕ ι → 𝕌) :=
  {z | (∀ i, iRV (z (.inr i))) ∧
    ∃ τ : VFU, iRv τ.val = z (.inl ()) ∧ Sum.elim (fun _ => τ.val) (z ∘ Sum.inr) ∈ F}

private theorem rvParamFamily_definable [indexFinite : Finite ι] {F : Set (Unit ⊕ ι → 𝕌)}
    (hF : CCs.Definable LRV F) : CCs.Definable LRV (rvParamFamily F) := by
  let I := Unit ⊕ ι
  let q : I → I ⊕ Unit := Sum.elim (fun _ => .inr ()) (fun i => .inl (.inr i))
  have hsort (i : ι) : CCs.Definable LRV {z : I → 𝕌 | iRV (z (.inr i))} :=
    ((definableAt_sort CCs .rv).raw_definable).preimage_comp (fun _ : Fin 1 => Sum.inr i)
  have hsorted : CCs.Definable LRV {z : I → 𝕌 | ∀ i : ι, iRV (z (.inr i))} := by
    convert Set.definable_iInter_of_finite hsort using 1
    ext z
    simp
  have hvf : CCs.Definable LRV {z : I ⊕ Unit → 𝕌 | iVF (z (.inr ()))} :=
    ((definableAt_sort CCs .vf).raw_definable).preimage_comp (fun _ : Fin 1 => Sum.inr ())
  have heq : CCs.Definable LRV {z : I ⊕ Unit → 𝕌 | iRv (z (.inr ())) = z (.inl (.inl ()))} :=
    (rvCoord_definableFun CCs _).ofPred_eq (Set.DefinableFun.proj LRV)
  have h := hsorted.inter ((hvf.inter (heq.inter (hF.preimage_comp q))).exists_of_finite)
  convert h using 1
  ext z
  constructor
  · rintro ⟨hz, τ, hτ, hτF⟩
    refine ⟨hz, fun _ => τ.val, τ.property, hτ, ?_⟩
    have hcode : Sum.elim z (fun _ : Unit => τ.val) ∘ q =
        Sum.elim (fun _ : Unit => τ.val) (z ∘ Sum.inr) := by
      funext i
      cases i <;> rfl
    rwa [Set.mem_preimage, hcode]
  · rintro ⟨hz, τ, hτ, hτr, hτF⟩
    refine ⟨hz, ⟨τ (), hτ⟩, hτr, ?_⟩
    have hcode : Sum.elim z τ ∘ q = Sum.elim (fun _ : Unit => τ ()) (z ∘ Sum.inr) := by
      funext i
      cases i <;> rfl
    exact hcode ▸ hτF

private theorem mem_rvParamFamily [indexFinite : Finite ι] {F : Set (Unit ⊕ ι → 𝕌)}
    (hF : CCs.Definable LRV F) {τ : VFU} (hτ : 1 < Values.vfValueHom τ)
    (x : ι → 𝕌) :
    Sum.elim (fun _ => (rv 𝕌 τ).val) x ∈ rvParamFamily F ↔
      (∀ i, iRV (x i)) ∧ Sum.elim (fun _ => τ.val) x ∈ F := by
  constructor
  · rintro ⟨hx, σ, hσ, hσF⟩
    have hr : rv 𝕌 τ = rv 𝕌 σ := Subtype.ext hσ.symm
    exact ⟨hx, (same_type_sum (DiamondIntegral.Section8.Remark815.EE ambient) (DiamondIntegral.Section8.Remark815.EE_value ambient)
      ambient.hc (DiamondIntegral.Section8.Remark815.CC_mem ambient) F hF hτ hr x hx).mpr hσF⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, τ, rfl, h⟩

end Parameters

section LiftFamilies

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a) {d : ℕ}
variable (j : c.pres.index) (T : NearbyTubeStratification hX f a c hc d j)
variable (k : NearbyTubeStratumIndex hX f a c hc d j)

local notation "L" => baseLiftData hX f a c hc j T k
local notation "r" => LiftArity hX f a c hc j T k
local notation "s" => stratumLabels hX f a c hc j T k

/-- The codes `(u, v)` of the lifted RV domains, indexed by the leading term `u`. -/
def domainFamily : Set (Unit ⊕ Fin r → 𝕌) :=
  rvParamFamily (fieldParamFamily (L).object.domain.definable)

/-- The codes `(u, v, p)` of the lifted structural maps, indexed by the leading term `u`. -/
def valueFamily : Set (Unit ⊕ (Fin r ⊕ Fin d) → 𝕌) :=
  rvParamFamily (fieldParamFamily (L).object.volume.graph_definable)

/-- The codes `(τ, (y, ρ), (z, v))` of the lifted bijections. -/
def mapFamily : Set (Unit ⊕ (SourceIndices hX f a c hc j T k ⊕ TargetIndices hX f a c hc j T k) → 𝕌) :=
  fieldParamFamily (L).map.graph_definable

theorem domainFamily_definable : CCs.Definable LRV (domainFamily hX f a c hc j T k) :=
  rvParamFamily_definable (fieldParamFamily_definable _)

theorem valueFamily_definable : CCs.Definable LRV (valueFamily hX f a c hc j T k) :=
  rvParamFamily_definable (fieldParamFamily_definable _)

theorem mapFamily_definable : CCs.Definable LRV (mapFamily hX f a c hc j T k) :=
  fieldParamFamily_definable _

/-- The mixed graph indexed by the leading term, with its field representative retained
as the first coordinate of the fibre. -/
def mapRVFamily :
    Set (Unit ⊕ (Unit ⊕ (SourceIndices hX f a c hc j T k ⊕ TargetIndices hX f a c hc j T k)) → 𝕌) :=
  {w | iVF (w (.inr (.inl ()))) ∧ w (.inl ()) = iRv (w (.inr (.inl ()))) ∧
    w ∘ Sum.inr ∈ mapFamily hX f a c hc j T k}

theorem mapRVFamily_definable : CCs.Definable LRV (mapRVFamily hX f a c hc j T k) := by
  let I := Unit ⊕ (Unit ⊕ (SourceIndices hX f a c hc j T k ⊕ TargetIndices hX f a c hc j T k))
  have hvf : CCs.Definable LRV {w : I → 𝕌 | iVF (w (.inr (.inl ())))} :=
    ((definableAt_sort CCs .vf).raw_definable).preimage_comp (fun _ : Fin 1 => (.inr (.inl ()) : I))
  have hrv : CCs.Definable LRV {w : I → 𝕌 | w (.inl ()) = iRv (w (.inr (.inl ())))} :=
    (Set.DefinableFun.proj LRV).ofPred_eq (rvCoord_definableFun CCs _)
  exact hvf.inter (hrv.inter ((mapFamily_definable hX f a c hc j T k).preimage_comp Sum.inr))

theorem mem_mapRVFamily (τ : VFU)
    (q : SourceIndices hX f a c hc j T k ⊕ TargetIndices hX f a c hc j T k → 𝕌) :
    Sum.elim (fun _ => (rv 𝕌 τ).val) (Sum.elim (fun _ => τ.val) q) ∈ mapRVFamily hX f a c hc j T k ↔
      Sum.elim (fun _ => τ.val) q ∈ mapFamily hX f a c hc j T k :=
  ⟨fun h => h.2.2, fun h => ⟨τ.property, rfl, h⟩⟩

theorem domainFamily_t_codes (v : Fin r → 𝕌) :
    Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) v ∈ domainFamily hX f a c hc j T k ↔
      ∃ p ∈ (L).object.domain.carrier, rvValues p = v := by
  rw [domainFamily, mem_rvParamFamily (fieldParamFamily_definable _) (DiamondIntegral.Section8.Remark815.one_lt_tN ambient),
    mem_fieldParamFamily_t]
  change ((∀ i, iRV (v i)) ∧ ∃ h : v ∈ (rawRVSpace r).domain,
      (rawRVSpace r).decode ⟨v, h⟩ ∈ (L).object.domain.carrier) ↔ _
  constructor
  · rintro ⟨_, h, hp⟩
    exact ⟨_, hp, SpecialTransformations.Section4.rvValues_decode ⟨v, h⟩⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨fun i => (p i).property, Set.mem_range_self p, by rwa [decode_rvValues]⟩

theorem domainFamily_t (v : Fin r → RVSort 𝕌) :
    Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (rvValues v) ∈ domainFamily hX f a c hc j T k ↔
      v ∈ (L).object.domain.carrier := by
  rw [domainFamily_t_codes]
  exact ⟨fun ⟨p, hp, he⟩ => rvValues_injective he ▸ hp, fun hv => ⟨v, hv, rfl⟩⟩

theorem valueFamily_t_codes (v : Fin r → 𝕌) (p : Fin d → 𝕌) :
    Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (Sum.elim v p) ∈ valueFamily hX f a c hc j T k ↔
      ∃ u : (L).object.domain, rvValues u.val = v ∧ rvValues ((L).object.value u) = p := by
  rw [valueFamily, mem_rvParamFamily (fieldParamFamily_definable _) (DiamondIntegral.Section8.Remark815.one_lt_tN ambient),
    mem_fieldParamFamily_t]
  change ((∀ i, iRV (Sum.elim v p i)) ∧ ∃ (hv : v ∈ (rawRVSpace r).domain) (hp : p ∈ (rawRVSpace d).domain),
      ∃ u : (L).object.domain, u.val = (rawRVSpace r).decode ⟨v, hv⟩ ∧
        (L).object.value u = (rawRVSpace d).decode ⟨p, hp⟩) ↔ _
  constructor
  · rintro ⟨_, hv, hp, u, huv, hup⟩
    exact ⟨u, (congrArg rvValues huv).trans (SpecialTransformations.Section4.rvValues_decode ⟨v, hv⟩),
      (congrArg rvValues hup).trans (SpecialTransformations.Section4.rvValues_decode ⟨p, hp⟩)⟩
  · rintro ⟨u, rfl, rfl⟩
    refine ⟨?_, Set.mem_range_self u.val, Set.mem_range_self ((L).object.value u),
      u, (decode_rvValues u.val).symm, (decode_rvValues ((L).object.value u)).symm⟩
    rintro (i | i)
    · exact (u.val i).property
    · exact ((L).object.value u i).property

theorem valueFamily_t (v : Fin r → RVSort 𝕌) (p : Fin d → RVSort 𝕌) :
    Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (Sum.elim (rvValues v) (rvValues p)) ∈
      valueFamily hX f a c hc j T k ↔
      ∃ hv : v ∈ (L).object.domain.carrier, (L).object.value ⟨v, hv⟩ = p := by
  rw [valueFamily_t_codes]
  constructor
  · rintro ⟨⟨u, hu⟩, huv, hp⟩
    obtain rfl := rvValues_injective huv
    exact ⟨hu, rvValues_injective hp⟩
  · rintro ⟨hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl, rfl⟩

theorem mapFamily_t_codes (x : SourceIndices hX f a c hc j T k → 𝕌)
    (y : TargetIndices hX f a c hc j T k → 𝕌) :
    Sum.elim (fun _ => (tN ambient).val) (Sum.elim x y) ∈ mapFamily hX f a c hc j T k ↔
      ∃ p : (stratumS0 hX f a c hc j T k).carrier,
        mixedValues p.val = x ∧ mixedValues ((L).map p).val = y := by
  rw [mapFamily, mem_fieldParamFamily_t]
  change (∃ (hx : x ∈ (rawMixedSpace d s).domain) (hy : y ∈ (rawMixedSpace d r).domain),
      ∃ p : (stratumS0 hX f a c hc j T k).carrier,
        p.val = (rawMixedSpace d s).decode ⟨x, hx⟩ ∧
          ((L).map p).val = (rawMixedSpace d r).decode ⟨y, hy⟩) ↔ _
  constructor
  · rintro ⟨hx, hy, p, hpx, hpy⟩
    exact ⟨p, (congrArg mixedValues hpx).trans (mixedValues_decode ⟨x, hx⟩),
      (congrArg mixedValues hpy).trans (mixedValues_decode ⟨y, hy⟩)⟩
  · rintro ⟨p, rfl, rfl⟩
    exact ⟨mixedValues_mem_domain _, mixedValues_mem_domain _, p,
      (decode_mixedValues _).symm, (decode_mixedValues _).symm⟩

theorem mapFamily_t (x : (rawMixedSpace (M := 𝕌) d s).Carrier)
    (y : (rawMixedSpace (M := 𝕌) d r).Carrier) :
    Sum.elim (fun _ => (tN ambient).val) (Sum.elim (mixedValues x) (mixedValues y)) ∈
      mapFamily hX f a c hc j T k ↔
      ∃ hx : x ∈ (stratumS0 hX f a c hc j T k).carrier.carrier, ((L).map ⟨x, hx⟩).val = y := by
  rw [mapFamily_t_codes]
  constructor
  · rintro ⟨⟨p, hp⟩, hx, hy⟩
    obtain rfl := mixedValues_injective hx
    exact ⟨hp, mixedValues_injective hy⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl, rfl⟩

end LiftFamilies

section BaseObject

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a) {d : ℕ}
variable (j : c.pres.index) (T : NearbyTubeStratification hX f a c hc d j)
variable (k : NearbyTubeStratumIndex hX f a c hc d j)

open private toTotalGraph nativeObject nativeObject_domain nativeObject_volume
  labelNativeObject labelledLift_nativeObject labelNativeObject_doublyBounded singlePresentation
  from MotivicDualitySection2.LabelledBounded

private abbrev liftGroundInclusion : S0s ⊆ (ambient.G.real : Set 𝕌) :=
  DiamondIntegral.Section8.Remark815.S0_sub_real ambient

private def baseMeasuredObject : DiamondIntegral.Section6.MeasuredRVObject (ambient.G.real : Set 𝕌) d :=
  (DiamondSurjectivity.liftDataObject (baseLiftData hX f a c hc j T k)).extend liftGroundInclusion

private theorem baseLift_retainsLabel (p : (T.graph k).A.domain) :
    ((baseLiftData hX f a c hc j T k).map ((toTotalGraph (T.graph k)).map p)).val.2 ∘
      baseLiftLabelBlock hX f a c hc j T k = ((T.graph k).h p).val := by
  funext i
  exact (baseLiftData_retains hX f a c hc j T k _ (nearbyStrataLabelBlock (T.graph k) i)).trans
    (append_rvTailIndex p.val.2 ((T.graph k).h p).val (Nat.le_add_left (c.dim j) (T.graph k).A.rvArity) i)

private theorem baseLift_labelMem (u : (nativeObject (baseMeasuredObject hX f a c hc j T k)).domain) :
    u.val ∘ baseLiftLabelBlock hX f a c hc j T k ∈ (c.labels j).carrier := by
  let L := baseLiftData hX f a c hc j T k
  let v : L.object.domain := ⟨u.val, (nativeObject_domain (baseMeasuredObject hX f a c hc j T k)).le u.property⟩
  obtain ⟨z, hz⟩ := SpecialTransformations.Section4.tupleRV_surjective (L.object.value v)
  let q : SpecialTransformations.Section4.rvLift L.object := ⟨(z, u.val), v, rfl, hz.symm⟩
  obtain ⟨b, hb⟩ := (L.special.bijective ambient.G.model00).surjective q
  obtain ⟨p, hp⟩ := (toTotalGraph (T.graph k)).bijective.surjective b
  have h := baseLift_retainsLabel hX f a c hc j T k p
  rw [hp, hb] at h
  change u.val ∘ baseLiftLabelBlock hX f a c hc j T k = ((T.graph k).h p).val at h
  exact h ▸ ((T.graph k).h p).property

/-- The labelled RV object obtained from the chosen lift of the stratum at `t`. -/
def baseObject : LabelledRVObject (c.labels j).toGammaGroundDefSet d :=
  labelNativeObject (baseMeasuredObject hX f a c hc j T k) (baseLiftLabelBlock hX f a c hc j T k)
    (baseLift_labelMem hX f a c hc j T k)

/-- The base object has the domain of the chosen lift. -/
theorem baseObject_domain :
    (baseObject hX f a c hc j T k).domain.carrier = (baseLiftData hX f a c hc j T k).object.domain.carrier :=
  nativeObject_domain (baseMeasuredObject hX f a c hc j T k)

/-- The base object uses the structural map of the chosen lift and the retained residue block. -/
theorem baseObject_coordinates (u : (baseObject hX f a c hc j T k).domain) :
    ((baseObject hX f a c hc j T k).p u).val =
      (baseLiftData hX f a c hc j T k).object.value
        ⟨u.val, (baseObject_domain hX f a c hc j T k).le u.property⟩ ∧
    ((baseObject hX f a c hc j T k).label u).val = u.val ∘ baseLiftLabelBlock hX f a c hc j T k :=
  ⟨nativeObject_volume (baseMeasuredObject hX f a c hc j T k) u _, rfl⟩

/-- Every structural fibre of the base object is finite. -/
theorem baseObject_totallyFinite : IsTotallyFinite (baseObject hX f a c hc j T k) :=
  (nativeObject (baseMeasuredObject hX f a c hc j T k)).finite

/-- The domain and structural image of the base object are doubly bounded. -/
theorem baseObject_doublyBounded : (baseObject hX f a c hc j T k).doublyBounded :=
  labelNativeObject_doublyBounded
    (DiamondSurjectivity.liftDataObject_doublyBounded (baseLiftData hX f a c hc j T k)) _ _

/-- The labelled integral of the stratum at `t` is the class of its chosen lift. -/
theorem integral_graph : integral (T.graph k) = labelledClass (baseObject hX f a c hc j T k) := by
  let L := baseLiftData hX f a c hc j T k
  let Y := baseObject hX f a c hc j T k
  let D := extendDefSetBase liftGroundInclusion (SpecialTransformations.Section4.rvLift L.object)
  let liftEq : GammaGroundBijection (GammaGroundDefSet.ofReal D) (labelledLift Y) :=
    GammaGroundBijection.ofCarrierEq
      (labelledLift_nativeObject (baseMeasuredObject hX f a c hc j T k)
        (baseLiftLabelBlock hX f a c hc j T k) (baseLift_labelMem hX f a c hc j T k)).symm
  let f' : Map (T.graph k).totalGraph D := extendMapBase liftGroundInclusion L.map
  let g := GammaGroundMap.ofReal (hc := ambient.hc) (ground := S_base) f'
  have hg : Function.Bijective g := L.special.bijective ambient.G.model00
  let contraction := GammaGroundBijection.mk g hg
  let b := liftEq.comp (contraction.comp (toTotalGraph (T.graph k)))
  have hb (p : (T.graph k).A.domain) : Y.label (labelledLiftProjection Y (b.map p)) = (T.graph k).h p :=
    Subtype.ext (baseLift_retainsLabel hX f a c hc j T k p)
  let P := singlePresentation (T.graph k) Y (baseObject_totallyFinite hX f a c hc j T k) b hb
  rw [integral_eq P]
  simp [P, Y, Presentation.cls, singlePresentation]

/-- The domain of the base object is the RV-domain fibre at the leading term of the uniformizer. -/
theorem mem_baseObject (v : Fin (LiftArity hX f a c hc j T k) → RV0U) :
    v ∈ (baseObject hX f a c hc j T k).domain.carrier ↔
      Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (rvValues v) ∈ domainFamily hX f a c hc j T k := by
  rw [baseObject_domain]
  exact (domainFamily_t hX f a c hc j T k v).symm

/-- The structural map of the base object is the value-map fibre at the leading term of the uniformizer. -/
theorem baseObject_value_iff (v : (baseObject hX f a c hc j T k).domain) (p : Fin d → RV0U) :
    ((baseObject hX f a c hc j T k).p v).val = p ↔
      Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (Sum.elim (rvValues v.val) (rvValues p)) ∈
        valueFamily hX f a c hc j T k := by
  rw [valueFamily_t, (baseObject_coordinates hX f a c hc j T k v).1]
  exact ⟨fun he => ⟨_, he⟩, fun ⟨_, he⟩ => he⟩

/-- The base object's label is the retained residue block of its leading-term tuple. -/
theorem baseObject_label (v : (baseObject hX f a c hc j T k).domain) :
    ((baseObject hX f a c hc j T k).label v).val = v.val ∘ baseLiftLabelBlock hX f a c hc j T k :=
  (baseObject_coordinates hX f a c hc j T k v).2

end BaseObject


private theorem transferFromUniformizer {D : Set (Unit → 𝕌)}
    (hD : CCs.Definable LRV D) (ht : (fun _ => (tN ambient).val) ∈ D)
    (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ) :
    (fun _ => τ.val) ∈ D := by
  let E := DiamondIntegral.Section8.Remark815.EE ambient
  have h0 : tN ambient ≠ 0 := fun ht0 =>
    DiamondIntegral.Section8.Remark815.rvt_ne_zero ambient
      ((CanonicalRV.encodedRv_zero_iff _).mpr ht0)
  have hD' : CCs.Definable₁ LRV {x : 𝕌 | (fun _ => x) ∈ D} :=
    hD.preimage_comp (fun _ : Unit => (0 : Fin 1))
  exact (positive_type_set E (DiamondIntegral.Section8.Remark815.EE_value ambient) ambient.hc
    (fun x hx => ⟨S0s_vf x (CCs_sub_S0s hx),
      DiamondIntegral.Section8.Remark815.CC_mem ambient x hx _⟩)
    _ hD' (tN ambient) τ h0 hτ0 (DiamondIntegral.Section8.Remark815.one_lt_tN ambient) hτ).mp ht

private theorem finiteRows_bound {κ : Cardinal} (hs : Saturated 𝕌 κ)
    {S : Set 𝕌} {n m : ℕ} (hsmall : Cardinal.mk S < κ)
    {F : Set (Fin n ⊕ Fin m → 𝕌)} (hF : S.Definable LRV F)
    (hf : ∀ p : Fin n → 𝕌, (fibre F p).Finite) :
    ∃ N : ℕ, ∀ p : Fin n → 𝕌, (fibre F p).ncard ≤ N := by
  let R (i : Fin m) : Set ((Fin n → 𝕌) × 𝕌) :=
    {q | ∃ v ∈ fibre F q.1, v i = q.2}
  have hd (i : Fin m) : RawClosure.Tuple.RelationDefinable S (R i) := by
    change S.Definable LRV {z : Fin n ⊕ Fin 1 → 𝕌 | (z ∘ Sum.inl, z (.inr 0)) ∈ R i}
    convert hF.image_comp (Sum.map id (fun _ : Fin 1 => i)) using 1
    ext z
    constructor
    · rintro ⟨v, hv, hei⟩
      refine ⟨Sum.elim (z ∘ Sum.inl) v, hv, ?_⟩
      funext j
      rcases j with j | j
      · rfl
      · rw [Subsingleton.elim j 0]
        exact hei
    · rintro ⟨w, hw, he⟩
      have h1 : w ∘ Sum.inl = z ∘ Sum.inl := funext fun j => congrFun he (.inl j)
      refine ⟨w ∘ Sum.inr, ?_, congrFun he (.inr 0)⟩
      simpa only [fibre, Set.mem_ofPred_eq, ← h1, Sum.elim_comp_inl_inr] using hw
  have hp (i : Fin m) (p : Fin n → 𝕌) : {x | (p, x) ∈ R i}.Finite :=
    (hf p).image (fun v : Fin m → 𝕌 => v i)
  choose b hb using fun i : Fin m =>
    uniform_finite_fibre_bound hs S hsmall (R i) (hd i) (hp i)
  refine ⟨∏ i, b i, fun p => ?_⟩
  apply (IntegrationInACVF.Section6.finite_tuple_ncard_le_coordinate_product _ (hf p)).trans
  exact Finset.prod_le_prod (fun i _ => hb i p)

private theorem boundedRows_definable {α β : Type} [finiteβ : Finite β]
    {S : Set 𝕌} {F : Set (α ⊕ β → 𝕌)} (hF : S.Definable LRV F) (N : ℕ) :
    S.Definable LRV {a : α → 𝕌 | (fibre F a).Finite ∧ (fibre F a).ncard ≤ N} := by
  let ι := Fin (N + 1)
  let Z := α ⊕ (ι × β)
  have hm (i : ι) : S.Definable LRV {w : Z → 𝕌 |
      w ∘ Sum.map id (fun b => (i, b)) ∈ F} :=
    hF.preimage_comp (Sum.map id (fun b => (i, b)))
  have hmem : S.Definable LRV {w : Z → 𝕌 | ∀ i : ι,
      w ∘ Sum.map id (fun b => (i, b)) ∈ F} := by
    convert Set.definable_iInter_of_finite hm using 1
    ext w
    simp
  have hdiff (i j : ι) : S.Definable LRV {w : Z → 𝕌 |
      (fun b => w (.inr (i, b))) = (fun b => w (.inr (j, b)))} := by
    convert Set.definable_iInter_of_finite (fun b : β =>
      definable_coord_eq (L := LRV) S (.inr (i, b) : Z) (.inr (j, b))) using 1
    ext w
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, funext_iff]
    rfl
  have hinj : S.Definable LRV {w : Z → 𝕌 |
      Function.Injective (fun i : ι => fun b => w (.inr (i, b)))} := by
    have hd (ij : ι × ι) : S.Definable LRV {w : Z → 𝕌 |
        (fun b => w (.inr (ij.1, b))) = (fun b => w (.inr (ij.2, b))) → ij.1 = ij.2} := by
      by_cases h : ij.1 = ij.2
      · simp [h]
      · convert (hdiff ij.1 ij.2).compl using 1
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, h, imp_false]
    convert Set.definable_iInter_of_finite hd using 1
    ext w
    simp [Function.Injective]
  convert (hmem.inter hinj).exists_of_finite.compl using 1
  ext a
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_inter_iff]
  have he (u : ι × β → 𝕌) (i : ι) : Sum.elim a u ∘ Sum.map id (fun b => (i, b)) =
      Sum.elim a (fun b => u (i, b)) := by
    funext x
    cases x <;> rfl

  rw [← Set.encard_le_coe_iff_finite_ncard_le, ← ENat.lt_add_one_iff (ENat.natCast_ne_top N),
    ← Nat.cast_one, ← Nat.cast_add, ← not_le, Set.le_encard_iff_exists_fin_injective]
  apply not_congr
  constructor
  · rintro ⟨u, hm, hu⟩
    refine ⟨fun p => u p.1 p.2, ?_, hu⟩
    intro i
    rw [he]
    exact hm i
  · rintro ⟨u, hm, hu⟩
    refine ⟨fun i b => u (i, b), ?_, hu⟩
    intro i
    have h := hm i
    rw [he] at h
    exact h

private theorem transportFiniteRows {n m : ℕ} {Q : Set (Unit ⊕ (Fin n ⊕ Fin m) → 𝕌)}
    (hQ : CCs.Definable LRV Q)
    (hfin : ∀ p : Fin n → 𝕌,
      {v : Fin m → 𝕌 | Sum.elim (fun _ => (tN ambient).val) (Sum.elim p v) ∈ Q}.Finite) :
    ∃ N : ℕ, ∀ (τ : VFU), τ ≠ 0 → 1 < Values.vfValueHom τ → ∀ p : Fin n → 𝕌,
      {v : Fin m → 𝕌 | Sum.elim (fun _ => τ.val) (Sum.elim p v) ∈ Q}.Finite ∧
      {v : Fin m → 𝕌 | Sum.elim (fun _ => τ.val) (Sum.elim p v) ∈ Q}.ncard ≤ N := by
  let Z := Fin n ⊕ Fin m
  let F := fibre Q (fun _ => (tN ambient).val)
  have hF : S0s.Definable LRV F :=
    (hQ.mono CCs_sub_S0s).preimage_map (fun i : Unit ⊕ Z => by
      cases i
      · exact LRV.definableFun_const _ tN_mem_S0s
      · exact Set.DefinableFun.proj LRV)
  obtain ⟨N, hN⟩ := finiteRows_bound ambient.G.saturated
    (DiamondIntegral.Section8.Remark815.S0_small ambient) hF hfin
  have hb := boundedRows_definable
    (hQ.preimage_comp (Equiv.sumAssoc Unit (Fin n) (Fin m)).symm) N
  have hd := hb.forall_of_finite
  have ht : (fun _ => (tN ambient).val) ∈ {u : Unit → 𝕌 | ∀ p : Fin n → 𝕌,
      (fibre ((fun x => x ∘ (Equiv.sumAssoc Unit (Fin n) (Fin m)).symm) ⁻¹' Q)
        (Sum.elim u p)).Finite ∧
      (fibre ((fun x => x ∘ (Equiv.sumAssoc Unit (Fin n) (Fin m)).symm) ⁻¹' Q)
        (Sum.elim u p)).ncard ≤ N} := by
    intro p
    have he : fibre ((fun x => x ∘ (Equiv.sumAssoc Unit (Fin n) (Fin m)).symm) ⁻¹' Q)
        (Sum.elim (fun _ => (tN ambient).val) p) = fibre F p := by
      ext v
      show Sum.elim (Sum.elim (fun _ => (tN ambient).val) p) v ∘
        (Equiv.sumAssoc Unit (Fin n) (Fin m)).symm ∈ Q ↔ Sum.elim (fun _ => (tN ambient).val) (Sum.elim p v) ∈ Q
      apply iff_of_eq
      congr 1
      funext i
      rcases i with i | i | i <;> rfl
    rw [he]
    exact ⟨hfin p, hN p⟩
  refine ⟨N, fun τ hτ0 hτ p => ?_⟩
  have h := transferFromUniformizer hd ht τ hτ0 hτ p
  have he : fibre ((fun x => x ∘ (Equiv.sumAssoc Unit (Fin n) (Fin m)).symm) ⁻¹' Q)
      (Sum.elim (fun _ => τ.val) p) = {v : Fin m → 𝕌 | Sum.elim (fun _ => τ.val) (Sum.elim p v) ∈ Q} := by
    ext v
    show Sum.elim (Sum.elim (fun _ => τ.val) p) v ∘
      (Equiv.sumAssoc Unit (Fin n) (Fin m)).symm ∈ Q ↔ Sum.elim (fun _ => τ.val) (Sum.elim p v) ∈ Q
    apply iff_of_eq
    congr 1
    funext i
    rcases i with i | i | i <;> rfl
  rw [← he]
  exact h

section Transport

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a) {d : ℕ}
variable (j : c.pres.index) (T : NearbyTubeStratification hX f a c hc d j)
variable (k : NearbyTubeStratumIndex hX f a c hc d j)

local notation "ℒ" => baseLiftData hX f a c hc j T k
local notation "r" => LiftArity hX f a c hc j T k
local notation "s" => stratumLabels hX f a c hc j T k
local notation "D" => domainFamily hX f a c hc j T k
local notation "V" => valueFamily hX f a c hc j T k
local notation "F" => mapFamily hX f a c hc j T k
local notation "A" => stratumCodes hX f a c hc j T k
local notation "t" => tN ambient

local notation "SCode" => (Fin d ⊕ Fin s)
local notation "TCode" => (Fin d ⊕ Fin r)

/-- The value graph and domain pulled back from the leading term of the parameter. -/
private def fieldValuedFamily {ι : Type} (Q : Set (Unit ⊕ ι → 𝕌)) :
    Set (Unit ⊕ ι → 𝕌) :=
  {w | Sum.elim (fun _ : Unit => iRv (w (.inl ()))) (w ∘ Sum.inr) ∈ Q}

private theorem fieldValuedFamily_definable {ι : Type} [finiteIndex : Finite ι]
    {Q : Set (Unit ⊕ ι → 𝕌)} (hQ : CCs.Definable LRV Q) :
    CCs.Definable LRV (fieldValuedFamily Q) :=
  hQ.preimage_map (fun i => by
    cases i
    · exact rvCoord_definableFun CCs _
    · exact Set.DefinableFun.proj LRV)

/-- Codes of the literal lift of the value graph at a field parameter. -/
def liftFamily : Set (Unit ⊕ TCode → 𝕌) :=
  {w | w ∘ Sum.inr ∈ (rawMixedSpace (M := 𝕌) d r).domain ∧
    Sum.elim (fun _ : Unit => iRv (w (.inl ())))
      (Sum.elim (fun i : Fin r => w (.inr (.inr i))) (fun i : Fin d => iRv (w (.inr (.inl i))))) ∈ V}

theorem liftFamily_definable : CCs.Definable LRV (liftFamily hX f a c hc j T k) := by
  refine (((rawMixedSpace (M := 𝕌) d r).definable_domain CCs).preimage_comp Sum.inr).inter ?_
  exact (valueFamily_definable hX f a c hc j T k).preimage_map (fun i => by
    rcases i with _ | i | i
    · exact rvCoord_definableFun CCs _
    · exact Set.DefinableFun.proj LRV
    · exact rvCoord_definableFun CCs _)

theorem mem_liftFamily (τ : VFU) (z : Fin d → VFU) (v : Fin r → RVSort 𝕌) :
    Sum.elim (fun _ => τ.val) (mixedValues (z, v)) ∈ liftFamily hX f a c hc j T k ↔
      Sum.elim (fun _ => (rv 𝕌 τ).val)
        (Sum.elim (rvValues v) (rvValues (SpecialTransformations.Section4.tupleRV z))) ∈ V := by
  exact and_iff_right (mixedValues_mem_domain (z, v))

private theorem liftFamily_t :
    fibre (liftFamily hX f a c hc j T k) (fun _ => (t).val) =
      mixedValues '' (rvLift (ℒ).object).carrier := by
  ext y
  constructor
  · intro hy
    obtain ⟨hs, hV⟩ := hy
    obtain ⟨p, hp⟩ : ∃ p : (rawMixedSpace (M := 𝕌) d r).Carrier, mixedValues p = y :=
      ⟨_, mixedValues_decode ⟨y, hs⟩⟩
    subst y
    have hv := (mem_liftFamily hX f a c hc j T k t p.1 p.2).mp ⟨hs, hV⟩
    obtain ⟨hu, he⟩ := (valueFamily_t hX f a c hc j T k _ _).mp hv
    exact ⟨p, ⟨⟨p.2, hu⟩, rfl, he⟩, rfl⟩
  · rintro ⟨p, ⟨u, hu, hv⟩, rfl⟩
    exact (mem_liftFamily hX f a c hc j T k t p.1 p.2).mpr
      ((valueFamily_t hX f a c hc j T k _ _).mpr ⟨hu ▸ u.property, by
        have hEq : u = ⟨p.2, hu ▸ u.property⟩ := Subtype.ext hu
        exact (congrArg (ℒ).object.value hEq).symm.trans hv⟩)

theorem stratumCodes_sorted {w : Unit ⊕ SCode → 𝕌} (hw : w ∈ A) :
    w ∘ Sum.inr ∈ (rawMixedSpace (M := 𝕌) d s).domain := by
  obtain ⟨z, hz, _, hy, hρc, hρl⟩ := hw
  obtain ⟨p, _, rfl⟩ := (DiamondIntegral.Section8.Remark815.mem_preimage_iff ambient _ z).mp hz
  have hρ : ∀ i : Fin s, iRV (w (.inr (.inr i))) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · rw [hρc i]
      exact (rv 𝕌 (p.1 (T.centreIndices k i).val)).property
    · rw [hρl i, polyCode_eq Sum.inl _ _ p.1 (fun _ => rfl)]
      exact (rv 𝕌 (MvPolynomial.aeval p.1 _)).property
  let q : (rawMixedSpace (M := 𝕌) d s).Carrier :=
    (fun i => p.1 (k.1 i), fun i => ⟨w (.inr (.inr i)), hρ i⟩)
  have hq : mixedValues q = w ∘ Sum.inr := by
    funext i
    rcases i with i | i
    · exact (hy i).symm
    · rfl
  exact hq ▸ mixedValues_mem_domain q

private theorem stratumCodes_fibre_t :
    fibre A (fun _ => (t).val) =
      mixedValues '' (stratumS0 hX f a c hc j T k).carrier.carrier := by
  ext x
  constructor
  · intro hx
    have hs := stratumCodes_sorted hX f a c hc j T k hx
    obtain ⟨p, hp⟩ : ∃ p : (rawMixedSpace (M := 𝕌) d s).Carrier, mixedValues p = x :=
      ⟨_, mixedValues_decode ⟨x, hs⟩⟩
    subst x
    exact ⟨p, (mem_stratumCodes_t hX f a c hc j T k p).mp hx, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (mem_stratumCodes_t hX f a c hc j T k p).mpr hp

/-- The transported graph is a bijection of the stratum codes onto the lift codes. -/
theorem transport_bijGraph (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ) :
    BijGraph (fibre A (fun _ => τ.val)) (fibre (liftFamily hX f a c hc j T k) (fun _ => τ.val))
      (fibre F (fun _ => τ.val)) := by
  apply transferFromUniformizer
    (bijGraph_definable (stratumCodes_definable hX f a c hc j T k)
      (liftFamily_definable hX f a c hc j T k) (mapFamily_definable hX f a c hc j T k)) _ τ hτ0 hτ
  change BijGraph (fibre A (fun _ => (t).val)) (fibre (liftFamily hX f a c hc j T k) (fun _ => (t).val))
    (fibre F (fun _ => (t).val))
  rw [stratumCodes_fibre_t, liftFamily_t, bijGraph_iff]
  have hgraph (x : SCode → 𝕌) (y : TCode → 𝕌) :
      Sum.elim x y ∈ fibre F (fun _ => (t).val) ↔
        ∃ p : (stratumS0 hX f a c hc j T k).carrier,
          mixedValues p.val = x ∧ mixedValues ((ℒ).map p).val = y :=
    mapFamily_t_codes hX f a c hc j T k x y
  simp only [hgraph]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨p, rfl, rfl⟩
    exact ⟨Set.mem_image_of_mem _ p.property, Set.mem_image_of_mem _ ((ℒ).map p).property⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, ⟨⟨p, hp⟩, rfl, rfl⟩⟩
  · rintro _ _ _ ⟨p, rfl, rfl⟩ ⟨p', hp', rfl⟩
    obtain rfl : p' = p := Subtype.ext (mixedValues_injective hp')
    rfl
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp⟩ := ((ℒ).special.bijective ambient.G.model00).surjective ⟨q, hq⟩
    exact ⟨_, p, rfl, congrArg (fun u : rvLift (ℒ).object => mixedValues u.val) hp⟩
  · rintro _ _ _ ⟨p, rfl, rfl⟩ ⟨p', rfl, hp'⟩
    obtain rfl : p' = p := ((ℒ).special.bijective ambient.G.model00).injective
      (Subtype.ext (mixedValues_injective hp'))
    rfl

private def retainedGraphRows : Set (Unit → 𝕌) :=
  {u | ∀ x : SCode ⊕ TCode → 𝕌, Sum.elim u x ∈ F →
    ∀ i : Fin (c.dim j), x (.inr (.inr (baseLiftLabelBlock hX f a c hc j T k i))) =
      x (.inl (.inr (Fin.natAdd (T.graph k).A.rvArity i)))}

private theorem retainedGraphRows_definable :
    CCs.Definable LRV (retainedGraphRows hX f a c hc j T k) := by
  have hEq := Set.definable_iInter_of_finite (fun i : Fin (c.dim j) =>
    definable_coord_eq (L := LRV) CCs
      (.inr (.inr (.inr (baseLiftLabelBlock hX f a c hc j T k i))) : Unit ⊕ (SCode ⊕ TCode))
      (.inr (.inl (.inr (Fin.natAdd (T.graph k).A.rvArity i)))))
  have hd : CCs.Definable LRV {x : Unit ⊕ (SCode ⊕ TCode) → 𝕌 |
      ∀ i : Fin (c.dim j), x (.inr (.inr (.inr (baseLiftLabelBlock hX f a c hc j T k i)))) =
        x (.inr (.inl (.inr (Fin.natAdd (T.graph k).A.rvArity i))))} := by
    convert hEq using 1
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  exact (definable_imp (mapFamily_definable hX f a c hc j T k) hd).forall_of_finite

/-- The transported map retains the residue-label block. -/
theorem transport_retains (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ)
    {x : (rawMixedSpace (M := 𝕌) d s).Carrier} {y : (rawMixedSpace (M := 𝕌) d r).Carrier}
    (h : Sum.elim (fun _ => τ.val) (Sum.elim (mixedValues x) (mixedValues y)) ∈ F) :
    y.2 ∘ baseLiftLabelBlock hX f a c hc j T k = x.2 ∘ Fin.natAdd (T.graph k).A.rvArity := by
  have ht : (fun _ => (t).val) ∈ retainedGraphRows hX f a c hc j T k := by
    intro w hw i
    rw [← Sum.elim_comp_inl_inr w] at hw
    obtain ⟨p, hx, hy⟩ := (mapFamily_t_codes hX f a c hc j T k _ _).mp hw
    have he := congrArg Subtype.val (baseLiftData_retains hX f a c hc j T k p
      (Fin.natAdd (T.graph k).A.rvArity i))
    change (w ∘ Sum.inr) (.inr (baseLiftLabelBlock hX f a c hc j T k i)) =
      (w ∘ Sum.inl) (.inr (Fin.natAdd (T.graph k).A.rvArity i))
    rw [← hy, ← hx]
    have hi : nearbyStrataLabelBlock (T.graph k) i = Fin.natAdd (T.graph k).A.rvArity i := by
      apply Fin.ext
      change (T.graph k).A.rvArity + c.dim j - c.dim j + i.val = (T.graph k).A.rvArity + i.val
      omega
    change (((ℒ).map p).val.2 (baseLiftLabelBlock hX f a c hc j T k i)).val = _
    rw [baseLiftLabelBlock, Function.comp_apply, hi]
    exact he
  have hh := transferFromUniformizer (retainedGraphRows_definable hX f a c hc j T k) ht τ hτ0 hτ
  funext i
  exact Subtype.ext (hh _ h i)

/-- The graph of the value family at a field parameter has the given domain and
takes values in the nonzero RV tuples. -/
private def valueRowsValid : Set (Unit → 𝕌) :=
  {u | ∀ x : Fin r ⊕ Fin d → 𝕌, Sum.elim u x ∈ fieldValuedFamily V →
    Sum.elim u (x ∘ Sum.inl) ∈ fieldValuedFamily D ∧
      ∀ i : Fin d, iRV (x (.inr i)) ∧ x (.inr i) ≠ iRVZero}

private theorem valueRowsValid_definable :
    CCs.Definable LRV (valueRowsValid hX f a c hc j T k) := by
  let Z := Unit ⊕ (Fin r ⊕ Fin d)
  have hd := (fieldValuedFamily_definable (domainFamily_definable hX f a c hc j T k)).preimage_comp
    (Sum.map id Sum.inl : Unit ⊕ Fin r → Z)
  have hn (i : Fin d) : CCs.Definable LRV {w : Z → 𝕌 |
      iRV (w (.inr (.inr i))) ∧ w (.inr (.inr i)) ≠ iRVZero} :=
    GammaParameters.nonzero_rv_definable CCs |>.preimage_comp (fun _ : Fin 1 => (.inr (.inr i) : Z))
  have hnonzero : CCs.Definable LRV {w : Z → 𝕌 |
      ∀ i : Fin d, iRV (w (.inr (.inr i))) ∧ w (.inr (.inr i)) ≠ iRVZero} := by
    convert Set.definable_iInter_of_finite hn using 1
    ext w
    simp
  convert (definable_imp (fieldValuedFamily_definable (valueFamily_definable hX f a c hc j T k))
    (hd.inter hnonzero)).forall_of_finite using 1
  ext u
  simp only [valueRowsValid, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff]
  refine forall_congr' fun x => imp_congr Iff.rfl (and_congr ?_ Iff.rfl)
  have he : Sum.elim u x ∘ (Sum.map id Sum.inl : Unit ⊕ Fin r → Z) =
      Sum.elim u (x ∘ Sum.inl) := by
    funext i
    cases i <;> rfl
  rw [he]

private theorem transport_value_valid (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ) :
    (fun _ => τ.val) ∈ valueRowsValid hX f a c hc j T k := by
  apply transferFromUniformizer (valueRowsValid_definable hX f a c hc j T k) _ τ hτ0 hτ
  intro x hx
  rw [← Sum.elim_comp_inl_inr x] at hx
  obtain ⟨u, hu, hp⟩ := (valueFamily_t_codes hX f a c hc j T k _ _).mp hx
  refine ⟨(domainFamily_t_codes hX f a c hc j T k _).mpr ⟨u.val, u.property, hu⟩, fun i => ?_⟩
  have he : (rvValues ((ℒ).object.value u)) i = x (.inr i) := congrFun hp i
  rw [← he]
  exact ⟨((ℒ).object.value u i).property, fun he =>
    DiamondIntegral.Section2.RVValueDoublyBounded.nonzero (ℒ).valueBounded _
      (Set.mem_range_self u) i (Subtype.ext he)⟩

theorem transport_value_domain (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ)
    (v : Fin r → RVSort 𝕌) (p : Fin d → RVSort 𝕌)
    (hvp : Sum.elim (fun _ => (rv 𝕌 τ).val) (Sum.elim (rvValues v) (rvValues p)) ∈ V) :
    Sum.elim (fun _ => (rv 𝕌 τ).val) (rvValues v) ∈ D :=
  (transport_value_valid hX f a c hc j T k τ hτ0 hτ _ hvp).1

theorem transport_value_nonzero (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ)
    (v : Fin r → RVSort 𝕌) (p : Fin d → RVSort 𝕌)
    (hvp : Sum.elim (fun _ => (rv 𝕌 τ).val) (Sum.elim (rvValues v) (rvValues p)) ∈ V)
    (i : Fin d) : p i ≠ 0 :=
  fun h => ((transport_value_valid hX f a c hc j T k τ hτ0 hτ _ hvp).2 i).2
    ((congrArg Subtype.val h).trans RVOperations.zero_val)

/-- The graph representing the association of an RV tuple with its pair
consisting of that tuple and its structural value. -/
private def pairValueFamily : Set (Unit ⊕ (Fin r ⊕ (Fin r ⊕ Fin d)) → 𝕌) :=
  {w | Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr ∘ Sum.inr) ∈ fieldValuedFamily V ∧
    ∀ i : Fin r, w (.inr (.inl i)) = w (.inr (.inr (.inl i)))}

private theorem pairValueFamily_definable :
    CCs.Definable LRV (pairValueFamily hX f a c hc j T k) := by
  let Z := Unit ⊕ (Fin r ⊕ (Fin r ⊕ Fin d))
  have hE : CCs.Definable LRV {w : Z → 𝕌 |
      ∀ i : Fin r, w (.inr (.inl i)) = w (.inr (.inr (.inl i)))} := by
    convert Set.definable_iInter_of_finite (fun i : Fin r => definable_coord_eq (L := LRV) CCs
      (.inr (.inl i) : Z) (.inr (.inr (.inl i)))) using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rfl
  exact ((fieldValuedFamily_definable (valueFamily_definable hX f a c hc j T k)).preimage_comp
    (Sum.map id Sum.inr : Unit ⊕ (Fin r ⊕ Fin d) → Z)).inter hE

private theorem transport_value_bijGraph (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ) :
    BijGraph (fibre (fieldValuedFamily D) (fun _ => τ.val))
      (fibre (fieldValuedFamily V) (fun _ => τ.val))
      (fibre (pairValueFamily hX f a c hc j T k) (fun _ => τ.val)) := by
  apply transferFromUniformizer (bijGraph_definable
    (fieldValuedFamily_definable (domainFamily_definable hX f a c hc j T k))
    (fieldValuedFamily_definable (valueFamily_definable hX f a c hc j T k))
    (pairValueFamily_definable hX f a c hc j T k)) _ τ hτ0 hτ
  change BijGraph (fibre (fieldValuedFamily D) (fun _ => (t).val))
    (fibre (fieldValuedFamily V) (fun _ => (t).val))
    (fibre (pairValueFamily hX f a c hc j T k) (fun _ => (t).val))
  rw [bijGraph_iff]
  have hd (v : Fin r → 𝕌) :
      v ∈ fibre (fieldValuedFamily D) (fun _ => (t).val) ↔
        ∃ z ∈ (ℒ).object.domain.carrier, rvValues z = v :=
    domainFamily_t_codes hX f a c hc j T k v
  have hv (p : Fin r ⊕ Fin d → 𝕌) :
      p ∈ fibre (fieldValuedFamily V) (fun _ => (t).val) ↔
        ∃ u : (ℒ).object.domain, rvValues u.val = p ∘ Sum.inl ∧
          rvValues ((ℒ).object.value u) = p ∘ Sum.inr := by
    change Sum.elim (fun _ => (rv 𝕌 t).val) p ∈ V ↔ _
    simpa only [Sum.elim_comp_inl_inr] using
      valueFamily_t_codes hX f a c hc j T k (p ∘ Sum.inl) (p ∘ Sum.inr)
  have hp (v : Fin r → 𝕌) (p : Fin r ⊕ Fin d → 𝕌) :
      Sum.elim v p ∈ fibre (pairValueFamily hX f a c hc j T k) (fun _ => (t).val) ↔
        p ∈ fibre (fieldValuedFamily V) (fun _ => (t).val) ∧ v = p ∘ Sum.inl :=
    and_congr Iff.rfl funext_iff.symm
  simp only [hp, hv, hd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro v p ⟨⟨u, hu, hval⟩, rfl⟩
    exact ⟨⟨u.val, u.property, hu⟩, u, hu, hval⟩
  · rintro v ⟨z, hz, rfl⟩
    exact ⟨Sum.elim (rvValues z) (rvValues ((ℒ).object.value ⟨z, hz⟩)),
      ⟨⟨z, hz⟩, rfl, rfl⟩, rfl⟩
  · rintro v p p' ⟨⟨u, hu, hvu⟩, hp⟩ ⟨⟨u', hu', hvu'⟩, hp'⟩
    obtain rfl : u' = u := Subtype.ext (rvValues_injective (hu'.trans (hp'.symm.trans (hp.trans hu.symm))))
    exact ((Sum.elim_comp_inl_inr p).symm.trans
      (congrArg₂ Sum.elim (hu.symm.trans hu') (hvu.symm.trans hvu'))).trans (Sum.elim_comp_inl_inr p')
  · rintro p ⟨u, hu, hvu⟩
    exact ⟨p ∘ Sum.inl, ⟨u, hu, hvu⟩, rfl⟩
  · rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩
    rfl

/-- The transported value graph gives a unique structural value at every point
of the transported domain. -/
theorem transport_value (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ)
    (v : Fin r → RVSort 𝕌) (hv : Sum.elim (fun _ => (rv 𝕌 τ).val) (rvValues v) ∈ D) :
    ∃! p : Fin d → RVSort 𝕌,
      Sum.elim (fun _ => (rv 𝕌 τ).val) (Sum.elim (rvValues v) (rvValues p)) ∈ V := by
  have hb := bijGraph_iff.mp (transport_value_bijGraph hX f a c hc j T k τ hτ0 hτ)
  obtain ⟨w, hw⟩ := hb.2.1 (rvValues v) hv
  obtain ⟨hV, he⟩ := hw
  have hsort i := ((transport_value_valid hX f a c hc j T k τ hτ0 hτ) w hV).2 i
  let p (i : Fin d) : RVSort 𝕌 := ⟨w (.inr i), (hsort i).1⟩
  have hw' : Sum.elim (rvValues v) (rvValues p) = w := by
    have he' : rvValues v = w ∘ Sum.inl := funext he
    rw [he']
    exact Sum.elim_comp_inl_inr w
  have hp : Sum.elim (fun _ => (rv 𝕌 τ).val) (Sum.elim (rvValues v) (rvValues p)) ∈ V := by
    rw [hw']
    exact hV
  refine ⟨p, hp, fun p' hp' => ?_⟩
  have heq := hb.2.2.1 (rvValues v) (Sum.elim (rvValues v) (rvValues p'))
    (Sum.elim (rvValues v) (rvValues p)) ⟨hp', fun _ => rfl⟩ ⟨hp, fun _ => rfl⟩
  exact rvValues_injective (congrArg (fun z => z ∘ Sum.inr) heq)

/-- A uniform cardinality bound for the transported structural fibres, obtained
from the finite fibres of the chosen lift at the uniformizer. -/
theorem transport_fibre_bound :
    ∃ N : ℕ, ∀ (τ : VFU), τ ≠ 0 → 1 < Values.vfValueHom τ →
      ∀ p : Fin d → RVSort 𝕌,
        {v : Fin r → RVSort 𝕌 | Sum.elim (fun _ => (rv 𝕌 τ).val)
          (Sum.elim (rvValues v) (rvValues p)) ∈ V}.Finite ∧
        {v : Fin r → RVSort 𝕌 | Sum.elim (fun _ => (rv 𝕌 τ).val)
          (Sum.elim (rvValues v) (rvValues p)) ∈ V}.ncard ≤ N := by
  let Q := (fun w : Unit ⊕ (Fin d ⊕ Fin r) → 𝕌 =>
    w ∘ Sum.map id (Equiv.sumComm (Fin r) (Fin d))) ⁻¹' fieldValuedFamily V
  have hQ : CCs.Definable LRV Q :=
    (fieldValuedFamily_definable (valueFamily_definable hX f a c hc j T k)).preimage_comp _
  have hQmem (τ : VFU) (p : Fin d → 𝕌) (v : Fin r → 𝕌) :
      Sum.elim (fun _ => τ.val) (Sum.elim p v) ∈ Q ↔
        Sum.elim (fun _ => (rv 𝕌 τ).val) (Sum.elim v p) ∈ V := by
    have he : Sum.elim (fun _ : Unit => τ.val) (Sum.elim p v) ∘
        Sum.map id (Equiv.sumComm (Fin r) (Fin d)) =
          Sum.elim (fun _ : Unit => τ.val) (Sum.elim v p) := by
      funext i
      rcases i with i | i | i <;> rfl
    change _ ∘ _ ∈ fieldValuedFamily V ↔ _
    rw [he]
    rfl
  have hfin (p : Fin d → 𝕌) :
      {v : Fin r → 𝕌 | Sum.elim (fun _ => (t).val) (Sum.elim p v) ∈ Q}.Finite := by
    let E := {v : Fin r → 𝕌 | Sum.elim (fun _ => (t).val) (Sum.elim p v) ∈ Q}
    by_cases hE : E.Nonempty
    · obtain ⟨v, hv⟩ := hE
      obtain ⟨u, _, hu⟩ := (valueFamily_t_codes hX f a c hc j T k v p).mp ((hQmem t p v).mp hv)
      apply (((ℒ).finiteVolume ((ℒ).object.volume u)).image (fun u => rvValues u.val)).subset
      intro v' hv'
      obtain ⟨u', hv'u, hv'p⟩ := (valueFamily_t_codes hX f a c hc j T k v' p).mp ((hQmem t p v').mp hv')
      exact ⟨u', Subtype.ext (rvValues_injective (hv'p.trans hu.symm)), hv'u⟩
    · have he : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
      change E.Finite
      rw [he]
      exact Set.finite_empty
  obtain ⟨N, hN⟩ := transportFiniteRows hQ hfin
  refine ⟨N, fun τ hτ0 hτ p => ?_⟩
  obtain ⟨hf, hb⟩ := hN τ hτ0 hτ (rvValues p)
  refine ⟨(hf.preimage rvValues_injective.injOn).subset (fun v hv => (hQmem τ _ _).mpr hv), ?_⟩
  exact (Set.ncard_le_ncard_of_injOn rvValues
    (fun v hv => (hQmem τ _ _).mpr hv) rvValues_injective.injOn hf).trans hb

theorem transport_finite (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ)
    (p : Fin d → RVSort 𝕌) :
    {v : Fin r → RVSort 𝕌 | Sum.elim (fun _ => (rv 𝕌 τ).val) (Sum.elim (rvValues v) (rvValues p)) ∈ V}.Finite :=
  ((transport_fibre_bound hX f a c hc j T k).choose_spec τ hτ0 hτ p).1

theorem transport_stratum_finite (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ)
    (z : Fin d → VFU) :
    {v : Fin s → RVSort 𝕌 | Sum.elim (fun _ => τ.val) (mixedValues (z, v)) ∈ A}.Finite := by
  have hfin (y : Fin d → 𝕌) :
      {v : Fin s → 𝕌 | Sum.elim (fun _ => (t).val) (Sum.elim y v) ∈ A}.Finite := by
    let E := {v : Fin s → 𝕌 | Sum.elim (fun _ => (t).val) (Sum.elim y v) ∈ A}
    by_cases hE : E.Nonempty
    · obtain ⟨v, hv⟩ := hE
      obtain ⟨p, _, hp⟩ := (Set.ext_iff.mp (stratumCodes_fibre_t hX f a c hc j T k)
        (Sum.elim y v)).mp hv
      have hy : vfValues p.1 = y := congrArg (fun z => z ∘ Sum.inl) hp
      apply (((T.diamond k).finiteRV p.1).image rvValues).subset
      intro v' hv'
      obtain ⟨p', hp', he⟩ := (Set.ext_iff.mp (stratumCodes_fibre_t hX f a c hc j T k)
        (Sum.elim y v')).mp hv'
      have he' : vfValues p'.1 = y := congrArg (fun z => z ∘ Sum.inl) he
      have hy' : p'.1 = p.1 := vfValues_injective (he'.trans hy.symm)
      refine ⟨p'.2, ?_, congrArg (fun z => z ∘ Sum.inr) he⟩
      change (p'.1, p'.2) ∈ (T.diamond k).carrier.carrier at hp'
      change (p.1, p'.2) ∈ (T.diamond k).carrier.carrier
      rwa [← hy']
    · have he : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
      change E.Finite
      rw [he]
      exact Set.finite_empty
  obtain ⟨N, hN⟩ := transportFiniteRows (stratumCodes_definable hX f a c hc j T k) hfin
  exact ((hN τ hτ0 hτ (vfValues z)).1).preimage (f := rvValues) rvValues_injective.injOn

end Transport


/-- Double boundedness of a family of RV sets can be expressed by two nonzero leading terms
whose values are lower and upper bounds for every coordinate of every point in a fibre. -/
private theorem rvFibre_doublyBounded_definable {α : Type} {n : ℕ} {A : Set 𝕌}
    {F : Set (α ⊕ Fin n → 𝕌)} (hF : A.Definable LRV F) :
    A.Definable LRV {a : α → 𝕌 | DiamondIntegral.Section2.RVValueDoublyBounded
      {v : Fin n → RV0U | Sum.elim a (rvValues v) ∈ F}} := by
  let I := α ⊕ Fin 2
  let J := I ⊕ Fin n
  let lower : J := .inl (.inr 0)
  let upper : J := .inl (.inr 1)
  let q : α ⊕ Fin n → J := Sum.elim (fun a => .inl (.inl a)) Sum.inr
  have hs : A.Definable LRV {z : J → 𝕌 | ∀ i : Fin n, iRV (z (.inr i))} := by
    convert Set.definable_iInter_of_finite (fun i : Fin n =>
      ((definableAt_sort A .rv).raw_definable).preimage_comp (fun _ : Fin 1 => (Sum.inr i : J))) using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Function.comp_apply]
    rfl
  have hr (i : Fin n) : A.Definable LRV {z : J → 𝕌 |
      iLe (z lower) (z (.inr i)) ∧ iLe (z (.inr i)) (z upper)} := by
    have hl := (raw_le_definable A).preimage_comp (![lower, Sum.inr i] : Fin 2 → J)
    have hu := (raw_le_definable A).preimage_comp (![Sum.inr i, upper] : Fin 2 → J)
    exact hl.inter hu
  have hR : A.Definable LRV {z : J → 𝕌 | ∀ i : Fin n,
      iLe (z lower) (z (.inr i)) ∧ iLe (z (.inr i)) (z upper)} := by
    convert Set.definable_iInter_of_finite hr using 1
    ext z
    simp
  have hnz (i : Fin 2) : A.Definable LRV {z : I → 𝕌 | NonzeroRV (z (.inr i))} :=
    (DiamondIntegral.Section2.GammaStable.unaryNonzeroRV_definable A).preimage_comp
      (fun _ : Fin 1 => Sum.inr i)
  have h := (((hnz 0).inter (hnz 1)).inter ((hs.inter ((hF.preimage_comp q).inter hR.compl)).exists_of_finite).compl).exists_of_finite
  convert h using 1
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage]
  have hq (b : Fin 2 → 𝕌) (w : Fin n → 𝕌) :
      Sum.elim (Sum.elim a b) w ∘ q = Sum.elim a w := by
    ext i
    cases i <;> rfl
  constructor
  · rintro ⟨γ, hγ⟩
    obtain ⟨l, hl, hγl⟩ := DiamondIntegral.Section2.GammaStable.exists_code γ⁻¹
    obtain ⟨u, hu, hγu⟩ := DiamondIntegral.Section2.GammaStable.exists_code γ
    refine ⟨![l.val, u.val], ⟨⟨l.property, fun e => hl (Subtype.ext (by simpa only [Sum.elim_inr, Matrix.cons_val_zero, RVOperations.zero_val] using e))⟩,
      ⟨u.property, fun e => hu (Subtype.ext (by simpa only [Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_zero, RVOperations.zero_val] using e))⟩⟩, ?_⟩
    rintro ⟨w, hw, hwF, hwBound⟩
    rw [hq] at hwF
    let v : Fin n → RV0U := fun i => ⟨w i, hw i⟩
    apply hwBound
    intro i
    have hi := hγ v hwF i
    rw [← hγl, ← hγu] at hi
    exact ⟨(Values.vrv_le_iff l (v i)).mp hi.1, (Values.vrv_le_iff (v i) u).mp hi.2⟩
  · rintro ⟨b, ⟨hl, hu⟩, h⟩
    let l : RV0U := ⟨b 0, hl.1⟩
    let u : RV0U := ⟨b 1, hu.1⟩
    let γl := codeValue (b 0)
    let γu := codeValue (b 1)
    have heL : γl.val = Values.vrv l :=
      DiamondIntegral.Section2.nonzero_rv_codeValue_val l (fun e => hl.2 (congrArg Subtype.val e))
    have heU : γu.val = Values.vrv u :=
      DiamondIntegral.Section2.nonzero_rv_codeValue_val u (fun e => hu.2 (congrArg Subtype.val e))
    refine ⟨max γl⁻¹ γu, fun v hv i => ?_⟩
    have hb : ∀ i : Fin n, iLe l.val (v i).val ∧ iLe (v i).val u.val := by
      by_contra hb
      exact h ⟨rvValues v, fun i => (v i).property, (hq b (rvValues v)).symm ▸ hv, hb⟩
    have hleL : (max γl⁻¹ γu)⁻¹ ≤ γl := by
      simpa only [inv_inv] using
        (inv_le_inv' (le_max_left γl⁻¹ γu) : (max γl⁻¹ γu)⁻¹ ≤ (γl⁻¹)⁻¹)
    have hleU : γu ≤ max γl⁻¹ γu := le_max_right γl⁻¹ γu
    have hlv := (Values.vrv_le_iff l (v i)).mpr (hb i).1
    have huv := (Values.vrv_le_iff (v i) u).mpr (hb i).2
    exact ⟨(show ((max γl⁻¹ γu)⁻¹).val ≤ γl.val from hleL).trans (heL ▸ hlv),
      (heU ▸ huv).trans (show γu.val ≤ (max γl⁻¹ γu).val from hleU)⟩


/-- Double boundedness of a leading-term fibre at the uniformizer holds at every
nonzero field parameter of positive valuation. -/
private theorem rvFibre_doublyBounded_transport {n : ℕ}
    {F : Set (Unit ⊕ Fin n → 𝕌)} (hF : CCs.Definable LRV F)
    (ht : DiamondIntegral.Section2.RVValueDoublyBounded
      {v : Fin n → RV0U | Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (rvValues v) ∈ F})
    (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ) :
    DiamondIntegral.Section2.RVValueDoublyBounded
      {v : Fin n → RV0U | Sum.elim (fun _ => (rv 𝕌 τ).val) (rvValues v) ∈ F} := by
  let D : Set (Unit → 𝕌) := {b | DiamondIntegral.Section2.RVValueDoublyBounded
    {v : Fin n → RV0U | Sum.elim (fun _ => iRv (b ())) (rvValues v) ∈ F}}
  have hD : CCs.Definable LRV D :=
    (rvFibre_doublyBounded_definable hF).preimage_map (fun _ => rvCoord_definableFun CCs ())
  exact transferFromUniformizer hD ht τ hτ0 hτ

section FibreBounds

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a) {d : ℕ}
variable (j : c.pres.index) (T : NearbyTubeStratification hX f a c hc d j)
variable (k : NearbyTubeStratumIndex hX f a c hc d j)

local notation "L" => baseLiftData hX f a c hc j T k
local notation "r" => LiftArity hX f a c hc j T k

/-- The domain of each transported lift is doubly bounded. -/
theorem domainFamily_doublyBounded (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ) :
    DiamondIntegral.Section2.RVValueDoublyBounded
      {v : Fin r → RV0U | Sum.elim (fun _ => (rv 𝕌 τ).val) (rvValues v) ∈ domainFamily hX f a c hc j T k} := by
  apply rvFibre_doublyBounded_transport (domainFamily_definable hX f a c hc j T k) _ τ hτ0 hτ
  convert (L).domainBounded using 1
  ext v
  exact domainFamily_t hX f a c hc j T k v

private def valueOutputFamily : Set (Unit ⊕ Fin d → 𝕌) :=
  {z | ∃ v : Fin r → 𝕌, Sum.elim (z ∘ Sum.inl) (Sum.elim v (z ∘ Sum.inr)) ∈ valueFamily hX f a c hc j T k}

private theorem valueOutputFamily_definable : CCs.Definable LRV (valueOutputFamily hX f a c hc j T k) := by
  let q : Unit ⊕ (Fin r ⊕ Fin d) → (Unit ⊕ Fin d) ⊕ Fin r :=
    Sum.elim (fun i => .inl (.inl i)) (Sum.elim Sum.inr (fun i => .inl (.inr i)))
  convert ((valueFamily_definable hX f a c hc j T k).preimage_comp q).exists_of_finite using 1
  ext z
  have h (v : Fin r → 𝕌) : (Sum.elim z v) ∘ q =
      Sum.elim (z ∘ Sum.inl) (Sum.elim v (z ∘ Sum.inr)) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  simp only [valueOutputFamily, Set.mem_ofPred_eq, Set.mem_preimage, h]

private theorem mem_valueOutputFamily (u : RV0U) (p : Fin d → RV0U) :
    Sum.elim (fun _ => u.val) (rvValues p) ∈ valueOutputFamily hX f a c hc j T k ↔
      ∃ v : Fin r → RV0U, Sum.elim (fun _ => u.val) (Sum.elim (rvValues v) (rvValues p)) ∈
        valueFamily hX f a c hc j T k := by
  constructor
  · rintro ⟨v, hv⟩
    have hs (i : Fin r) : iRV (v i) :=
      hv.1 (.inl i)
    exact ⟨fun i => ⟨v i, hs i⟩, hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨rvValues v, hv⟩

/-- The structural image of each transported lift is doubly bounded. -/
theorem valueFamily_doublyBounded (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ) :
    DiamondIntegral.Section2.RVValueDoublyBounded
      {p : Fin d → RV0U | ∃ v : Fin r → RV0U,
        Sum.elim (fun _ => (rv 𝕌 τ).val) (Sum.elim (rvValues v) (rvValues p)) ∈ valueFamily hX f a c hc j T k} := by
  have ht : DiamondIntegral.Section2.RVValueDoublyBounded
      {p : Fin d → RV0U | Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (rvValues p) ∈
        valueOutputFamily hX f a c hc j T k} := by
    convert (L).valueBounded using 1
    ext p
    rw [Set.mem_ofPred_eq, mem_valueOutputFamily]
    simp only [valueFamily_t, Set.mem_range]
    constructor
    · rintro ⟨v, hv, he⟩
      exact ⟨⟨v, hv⟩, he⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v.val, v.property, rfl⟩
  convert rvFibre_doublyBounded_transport (valueOutputFamily_definable hX f a c hc j T k) ht τ hτ0 hτ using 1
  ext p
  exact (mem_valueOutputFamily hX f a c hc j T k (rv 𝕌 τ) p).symm

end FibreBounds


section FibreObjects

private theorem slice_definable {ι : Type} [finiteIndex : Finite ι] {F : Set (Unit ⊕ ι → 𝕌)}
    (hF : CCs.Definable LRV F) (τ : VFU) {q : 𝕌}
    (hq : (insert τ.val CCs).DefinableFun LRV (fun _ : ι → 𝕌 => q)) :
    (insert τ.val CCs).Definable LRV (fibre F (fun _ => q)) :=
  (hF.mono (Set.subset_insert _ _)).preimage_map (fun i => by
    rcases i with _ | i
    · exact hq
    · exact Set.DefinableFun.proj LRV)

private theorem relationFromCodes_definable {S : Set 𝕌} (P Q : Space LRV 𝕌)
    (pCode : P.Carrier → P.Index → 𝕌) (qCode : Q.Carrier → Q.Index → 𝕌)
    (hp : ∀ p : P.domain, pCode (P.decode p) = p.val)
    (hq : ∀ q : Q.domain, qCode (Q.decode q) = q.val)
    {F : Set (P.Index ⊕ Q.Index → 𝕌)} (hF : S.Definable LRV F) :
    P.RelationDefinable Q S (fun p q => Sum.elim (pCode p) (qCode q) ∈ F) := by
  change S.Definable LRV (P.relation Q fun p q => Sum.elim (pCode p) (qCode q) ∈ F)
  convert (((P.definable_domain S).preimage_comp Sum.inl).inter
    ((Q.definable_domain S).preimage_comp Sum.inr)).inter hF using 1
  ext z
  constructor
  · rintro ⟨h1, h2, h⟩
    rw [hp ⟨_, h1⟩, hq ⟨_, h2⟩, Sum.elim_comp_inl_inr] at h
    exact ⟨⟨h1, h2⟩, h⟩
  · rintro ⟨⟨h1, h2⟩, h⟩
    refine ⟨h1, h2, ?_⟩
    change Sum.elim (pCode (P.decode ⟨z ∘ Sum.inl, h1⟩))
      (qCode (Q.decode ⟨z ∘ Sum.inr, h2⟩)) ∈ F
    rwa [hp ⟨_, h1⟩, hq ⟨_, h2⟩, Sum.elim_comp_inl_inr]

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a) {d : ℕ}
variable (j : c.pres.index) (T : NearbyTubeStratification hX f a c hc d j)
variable (k : NearbyTubeStratumIndex hX f a c hc d j)

local notation "r" => LiftArity hX f a c hc j T k
local notation "s" => stratumLabels hX f a c hc j T k

/-- The stratum of the tube with leading term `rv τ`, over `ℂ ∪ {τ}`. -/
def stratumFibre (τ : VFU) : DefSet (rawMixedSpace (M := 𝕌) d s) (insert τ.val CCs) :=
  ⟨{p | Sum.elim (fun _ => τ.val) (mixedValues p) ∈ stratumCodes hX f a c hc j T k},
    mixedValues_preimage_definable _
      (slice_definable (stratumCodes_definable hX f a c hc j T k) τ
        (LRV.definableFun_const _ (Set.mem_insert _ _)))⟩

/-- The RV-domain fibre at `rv τ`, viewed over `ℂ ∪ {τ}`. -/
def transportedDomain (τ : VFU) : DefSet (rawRVSpace (M := 𝕌) r) (insert τ.val CCs) :=
  ⟨{v | Sum.elim (fun _ => (rv 𝕌 τ).val) (rvValues v) ∈ domainFamily hX f a c hc j T k},
    rvValues_preimage_definable _
      (slice_definable (domainFamily_definable hX f a c hc j T k) τ
        (rvFun_definableFun (LRV.definableFun_const _ (Set.mem_insert _ _))))⟩

private def transportedValueGraph (τ : VFU) (v : Fin r → RVSort 𝕌) (p : Fin d → RVSort 𝕌) : Prop :=
  Sum.elim (fun _ => (rv 𝕌 τ).val) (Sum.elim (rvValues v) (rvValues p)) ∈ valueFamily hX f a c hc j T k

private theorem transportedValueGraph_definable (τ : VFU) :
    (rawRVSpace (M := 𝕌) r).RelationDefinable (rawRVSpace d) (insert τ.val CCs)
      (transportedValueGraph hX f a c hc j T k τ) := by
  unfold transportedValueGraph
  exact relationFromCodes_definable (rawRVSpace r) (rawRVSpace d) rvValues rvValues
    SpecialTransformations.Section4.rvValues_decode SpecialTransformations.Section4.rvValues_decode
    (slice_definable (valueFamily_definable hX f a c hc j T k) τ
      (rvFun_definableFun (LRV.definableFun_const _ (Set.mem_insert _ _))))

variable (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ)

local notation "Dτ" => transportedDomain hX f a c hc j T k τ
local notation "Aτ" => stratumFibre hX f a c hc j T k τ
local notation "Vτ" => transportedValueGraph hX f a c hc j T k τ

include hτ0 hτ in
private theorem transportedValueGraph_domain {v : Fin r → RVSort 𝕌} {p : Fin d → RVSort 𝕌}
    (hp : (Vτ) v p) :
    v ∈ (Dτ).carrier ∧ p ∈ (DefSet.univ (rawRVSpace (M := 𝕌) d) (insert τ.val CCs)).carrier :=
  ⟨transport_value_domain hX f a c hc j T k τ hτ0 hτ v p hp, Set.mem_univ _⟩

include hτ0 hτ in
private theorem transportedValueGraph_exists (v : Dτ) : ∃ p, (Vτ) v.val p :=
  (transport_value hX f a c hc j T k τ hτ0 hτ v.val v.property).exists

include hτ0 hτ in
private theorem transportedValueGraph_unique (v : Fin r → RVSort 𝕌) (p q : Fin d → RVSort 𝕌)
    (hp : (Vτ) v p) (hq : (Vτ) v q) : p = q :=
  (transport_value hX f a c hc j T k τ hτ0 hτ v
    (transportedValueGraph_domain hX f a c hc j T k τ hτ0 hτ hp).1).unique hp hq

/-- The transported RV object of degree `d` at a nonzero parameter of positive valuation. -/
def transportedRVObject : SpecialTransformations.Section4.RVObject (M := 𝕌) (insert τ.val CCs) d where
  arity := r
  domain := Dτ
  volume := Map.ofFunctionalRelation (transportedValueGraph_definable hX f a c hc j T k τ)
    (fun _ _ => transportedValueGraph_domain hX f a c hc j T k τ hτ0 hτ)
    (transportedValueGraph_exists hX f a c hc j T k τ hτ0 hτ)
    (transportedValueGraph_unique hX f a c hc j T k τ hτ0 hτ)

local notation "Uτ" => transportedRVObject hX f a c hc j T k τ hτ0 hτ

/-- The structural map of the transported object is given by the value-map family. -/
theorem transportedRVObject_value_iff (v : (Uτ).domain) (p : Fin d → RVSort 𝕌) :
    (Uτ).value v = p ↔
      Sum.elim (fun _ => (rv 𝕌 τ).val) (Sum.elim (rvValues v.val) (rvValues p)) ∈
        valueFamily hX f a c hc j T k := by
  have hp : (Vτ) v.val ((Uτ).value v) :=
    Map.ofFunctionalRelation_graph (transportedValueGraph_definable hX f a c hc j T k τ)
      (fun _ _ => transportedValueGraph_domain hX f a c hc j T k τ hτ0 hτ)
      (transportedValueGraph_exists hX f a c hc j T k τ hτ0 hτ)
      (transportedValueGraph_unique hX f a c hc j T k τ hτ0 hτ) v
  exact ⟨fun he => he ▸ hp,
    fun he => transportedValueGraph_unique hX f a c hc j T k τ hτ0 hτ _ _ _ hp he⟩


/-- Each transported RV object has doubly bounded domain and structural image. -/
theorem transportedRVObject_doublyBounded :
    DiamondIntegral.Section2.RVValueDoublyBounded (Uτ).domain.carrier ∧
      DiamondIntegral.Section2.RVValueDoublyBounded (Set.range (Uτ).value) := by
  refine ⟨domainFamily_doublyBounded hX f a c hc j T k τ hτ0 hτ, ?_⟩
  obtain ⟨γ, hγ⟩ := valueFamily_doublyBounded hX f a c hc j T k τ hτ0 hτ
  refine ⟨γ, ?_⟩
  rintro p ⟨v, rfl⟩ i
  exact hγ _ ⟨v.val, (transportedRVObject_value_iff hX f a c hc j T k τ hτ0 hτ v _).mp rfl⟩ i

/-- Every structural fibre of a transported RV object is finite. -/
theorem transportedRVObject_finite : (Uτ).volume.FiniteFibres := by
  intro p
  apply ((transport_finite hX f a c hc j T k τ hτ0 hτ p.val).preimage Subtype.val_injective.injOn).subset
  intro v hv
  exact (transportedRVObject_value_iff hX f a c hc j T k τ hτ0 hτ v p.val).mp
    (congrArg Subtype.val hv)

/-- Structural leading terms of the transported lift are nonzero. -/
theorem transportedRVObject_nonzero (v : (Uτ).domain) (i : Fin d) :
    (Uτ).value v i ≠ 0 :=
  transport_value_nonzero hX f a c hc j T k τ hτ0 hτ _ _
    ((transportedRVObject_value_iff hX f a c hc j T k τ hτ0 hτ v _).mp rfl) i

private theorem transportedRVLift_mem (q : (rawMixedSpace (M := 𝕌) d r).Carrier) :
    q ∈ (rvLift (Uτ)).carrier ↔
      Sum.elim (fun _ => τ.val) (mixedValues q) ∈ liftFamily hX f a c hc j T k := by
  rcases q with ⟨z, v⟩
  rw [mem_liftFamily hX f a c hc j T k τ z v]
  constructor
  · rintro ⟨u, hu, hp⟩
    change u.val = v at hu
    rw [← hu]
    exact (transportedRVObject_value_iff hX f a c hc j T k τ hτ0 hτ u _).mp hp
  · intro h
    let u : (Uτ).domain := ⟨v, transport_value_domain hX f a c hc j T k τ hτ0 hτ _ _ h⟩
    exact ⟨u, rfl, (transportedRVObject_value_iff hX f a c hc j T k τ hτ0 hτ u _).mpr h⟩

private def transportedMapGraph (x : (rawMixedSpace (M := 𝕌) d s).Carrier)
    (y : (rawMixedSpace (M := 𝕌) d r).Carrier) : Prop :=
  Sum.elim (fun _ => τ.val) (Sum.elim (mixedValues x) (mixedValues y)) ∈ mapFamily hX f a c hc j T k

local notation "Gτ" => transportedMapGraph hX f a c hc j T k τ

private theorem transportedMapGraph_definable :
    (rawMixedSpace (M := 𝕌) d s).RelationDefinable (rawMixedSpace d r) (insert τ.val CCs) (Gτ) := by
  unfold transportedMapGraph
  exact relationFromCodes_definable (rawMixedSpace d s) (rawMixedSpace d r)
    mixedValues mixedValues mixedValues_decode mixedValues_decode
    (slice_definable (mapFamily_definable hX f a c hc j T k) τ
      (LRV.definableFun_const _ (Set.mem_insert _ _)))

private theorem transportedMapGraph_spec :
    (∀ x y, (Gτ) x y → x ∈ (Aτ).carrier ∧ y ∈ (rvLift (Uτ)).carrier) ∧
    (∀ x : Aτ, ∃ y, (Gτ) x.val y) ∧
    (∀ x y y', (Gτ) x y → (Gτ) x y' → y = y') ∧
    (∀ y : rvLift (Uτ), ∃ x, (Gτ) x y.val) ∧
    (∀ x x' y, (Gτ) x y → (Gτ) x' y → x = x') := by
  obtain ⟨hdom, htotal, hunique, honto, hinj⟩ :=
    bijGraph_iff.mp (transport_bijGraph hX f a c hc j T k τ hτ0 hτ)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact ⟨(hdom _ _ h).1, (transportedRVLift_mem hX f a c hc j T k τ hτ0 hτ y).mpr (hdom _ _ h).2⟩
  · intro x
    obtain ⟨y, hy⟩ := htotal (mixedValues x.val) x.property
    have hd : y ∈ (rawMixedSpace (M := 𝕌) d r).domain := ((hdom _ _ hy).2).1
    refine ⟨(rawMixedSpace d r).decode ⟨y, hd⟩, ?_⟩
    unfold transportedMapGraph
    rwa [mixedValues_decode]
  · intro x y y' hy hy'
    exact mixedValues_injective (hunique _ _ _ hy hy')
  · intro y
    obtain ⟨x, hx⟩ := honto (mixedValues y.val) ((transportedRVLift_mem hX f a c hc j T k τ hτ0 hτ y.val).mp y.property)
    have hd : x ∈ (rawMixedSpace (M := 𝕌) d s).domain :=
      stratumCodes_sorted hX f a c hc j T k (hdom _ _ hx).1
    refine ⟨(rawMixedSpace d s).decode ⟨x, hd⟩, ?_⟩
    unfold transportedMapGraph
    rwa [mixedValues_decode]
  · intro x x' y hx hx'
    exact mixedValues_injective (hinj _ _ _ hx hx')

/-- The fibre of the map family gives a definable map into the transported RV lift. -/
def transportedLiftMap : Map (Aτ) (rvLift (Uτ)) :=
  let h := transportedMapGraph_spec hX f a c hc j T k τ hτ0 hτ
  Map.ofFunctionalRelation (transportedMapGraph_definable hX f a c hc j T k τ) h.1 h.2.1 h.2.2.1

local notation "Fτ" => transportedLiftMap hX f a c hc j T k τ hτ0 hτ

/-- The transported map has the graph prescribed by the family. -/
theorem transportedLiftMap_graph (x : Aτ) :
    Sum.elim (fun _ => τ.val) (Sum.elim (mixedValues x.val) (mixedValues ((Fτ) x).val)) ∈
      mapFamily hX f a c hc j T k := by
  let h := transportedMapGraph_spec hX f a c hc j T k τ hτ0 hτ
  exact Map.ofFunctionalRelation_graph (transportedMapGraph_definable hX f a c hc j T k τ)
    h.1 h.2.1 h.2.2.1 x

/-- The transported map is a definable bijection. -/
theorem transportedLiftMap_bijective : Function.Bijective (Fτ) := by
  let h := transportedMapGraph_spec hX f a c hc j T k τ hτ0 hτ
  have hg (x : Aτ) : (Gτ) x.val ((Fτ) x).val :=
    transportedLiftMap_graph hX f a c hc j T k τ hτ0 hτ x
  constructor
  · intro x x' he
    exact Subtype.ext (h.2.2.2.2 _ _ _ (hg x) (he.symm ▸ hg x'))
  · intro y
    obtain ⟨x, hx⟩ := h.2.2.2.1 y
    let p : Aτ := ⟨x, (h.1 _ _ hx).1⟩
    exact ⟨p, Subtype.ext (h.2.2.1 _ _ _ (hg p) hx)⟩

/-- The transported map preserves the residue-label coordinates. -/
theorem transportedLiftMap_retains (x : Aτ) :
    ((Fτ) x).val.2 ∘ baseLiftLabelBlock hX f a c hc j T k =
      x.val.2 ∘ Fin.natAdd (T.graph k).A.rvArity :=
  transport_retains hX f a c hc j T k τ hτ0 hτ
    (transportedLiftMap_graph hX f a c hc j T k τ hτ0 hτ x)

end FibreObjects

open private nearbyTubeLabelPoint_closedImage from MotivicDualitySection2.NearbyTube
open private singlePresentation from MotivicDualitySection2.LabelledBounded

section Thickening

attribute [local instance] chartAlgebra

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a) {d : ℕ}
variable (j : c.pres.index) (T : NearbyTubeStratification hX f a c hc d j)
variable (k : NearbyTubeStratumIndex hX f a c hc d j)

private abbrev realGround : Set 𝕌 := S_base.real

private theorem stratum_parameter_positive (τ : VFU)
    (p : (rawMixedSpace (M := 𝕌) d (stratumLabels hX f a c hc j T k)).Carrier)
    (hp : Sum.elim (fun _ => τ.val) (mixedValues p) ∈ stratumCodes hX f a c hc j T k) :
    1 < Values.vfValueHom τ := by
  let i := nearbyTubeChart hX f a c hc j
  obtain ⟨z, hz, hf, -, -, -⟩ := hp
  obtain ⟨q, ⟨hqi, hqC⟩, rfl⟩ := (DiamondIntegral.Section8.Remark815.mem_preimage_iff ambient _ z).mp hz
  let x := (a.integralPointsEquiv i).symm ⟨q, hqi⟩
  have hxq : (a.integralPointsEquiv i x).val = q := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hcoords : q.1 = fun l => ((a.coords i x.val x.property l : 𝒪U) : VFU) := by
    rw [← hxq, a.integralPointsEquiv_coords]
  have hcentre : x.val.closedImage ∈ nearbyTubeCentres hX f c j := (T.subset k hqC).1.1
  have hn : x.val.closedImage ∉ X.scheme.basicOpen f := by
    have hx : x.val.closedImage ∈ Set.range (nearbyZeroInclusion hX f).hom := by
      obtain ⟨y, hy⟩ := hcentre
      exact ⟨(c.pres.inclusion j).hom y, Scheme.Hom.comp_apply _ _ y ▸ hy⟩
    rwa [nearbyZeroInclusion_range] at hx
  let H := chartFunction f a i
  let F : 𝒪U := MvPolynomial.aeval (a.coords i x.val x.property) H
  have hnonunit : ¬ IsUnit F := by
    intro hu
    have ho := (a.closedImage_mem_basicOpen_iff i x.val x.property H).mpr hu
    rw [show a.polynomialMap i H = _ from chartFunction_spec f a i,
      X.scheme.basicOpen_res f (homOfLE (le_top : a.U i ≤ ⊤)).op] at ho
    exact hn ho.2
  have hF : 1 < Values.vfValueHom (F : VFU) := (mem_maximalIdeal_𝒪U_iff F).mp
    ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnonunit))
  have he : rv 𝕌 (F : VFU) = rv 𝕌 τ := by
    apply Subtype.ext
    change iRv ((F : VFU).val) = iRv τ.val
    rw [show (F : VFU) = MvPolynomial.aeval q.1 H by rw [hcoords, aeval_coe_𝒪U],
      ← polyCode_eq Sum.inl H (mixedValues q) q.1 (fun _ => rfl)]
    exact hf
  change 1 < Values.vrv (rv 𝕌 τ)
  rw [← he]
  exact hF

private theorem stratum_label_mem (τ : VFU)
    (p : (rawMixedSpace (M := 𝕌) d (stratumLabels hX f a c hc j T k)).Carrier)
    (hp : Sum.elim (fun _ => τ.val) (mixedValues p) ∈ stratumCodes hX f a c hc j T k) :
    p.2 ∘ Fin.natAdd (T.graph k).A.rvArity ∈ (c.labels j).carrier := by
  let i := nearbyTubeChart hX f a c hc j
  obtain ⟨z, hz, -, -, -, hρ⟩ := hp
  obtain ⟨q, ⟨hqi, hqC⟩, rfl⟩ := (DiamondIntegral.Section8.Remark815.mem_preimage_iff ambient _ z).mp hz
  let x := (a.integralPointsEquiv i).symm ⟨q, hqi⟩
  have hxq : (a.integralPointsEquiv i x).val = q := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hcoords : q.1 = fun l => ((a.coords i x.val x.property l : 𝒪U) : VFU) := by
    rw [← hxq, a.integralPointsEquiv_coords]
  have hcentre : x.val.closedImage ∈ nearbyTubeCentres hX f c j := (T.subset k hqC).1.1
  let P := nearbyTubePolynomials hX f a c hc j
  let w := labelSpacePoint (fun l => MvPolynomial.aeval (a.coords i x.val x.property) (P l))
  have hu (l : Fin (c.dim j)) : IsUnit (labelSpaceCoords w l) := by
    simpa only [w, labelSpaceCoords_point] using
      nearbyTube_label_isUnit hX f a c hc j x.val x.property hcentre l
  have hl := (mem_resPoints_iff_closedImage (c.image j) (c.image_constructible j)
    (c.image_subset_torusLocus j) w hu).mpr
    (nearbyTubeLabelPoint_closedImage hX f a c hc j x.val x.property hcentre)
  have he : p.2 ∘ Fin.natAdd (T.graph k).A.rvArity =
      (fun l => rv 𝕌 ((labelSpaceCoords w l : 𝒪U) : VFU)) := by
    funext l
    apply Subtype.ext
    change (p.2 (Fin.natAdd _ l)).val = iRv ((labelSpaceCoords w l : 𝒪U) : VFU).val
    rw [show labelSpaceCoords w l = MvPolynomial.aeval (a.coords i x.val x.property) (P l) by
      simp only [w, labelSpaceCoords_point], ← aeval_coe_𝒪U, ← hcoords,
      ← polyCode_eq Sum.inl (P l) (mixedValues q) q.1 (fun _ => rfl)]
    exact hρ l
  rw [he]
  exact hl

/-- The leading terms whose product with the uniformizer after raising to the indicated power has positive valuation. -/
def Rm (m : ℕ+) : Set RV0U :=
  {r | r ≠ 0 ∧ 1 < (piV ambient).val * Values.vrv r ^ (m : ℕ)}

private theorem uniformizer_ne_zero : tN ambient ≠ (0 : VFU) :=
  (RVOperations.rv_ne_zero (tN ambient)).mp (fun h =>
    DiamondIntegral.Section8.Remark815.rvt_ne_zero ambient
      ((congrArg Subtype.val h).trans RVOperations.zero_val))

private theorem thick_parameter_ne_zero {w : VFU} (hw : w ≠ 0) (m : ℕ+) :
    tN ambient * w ^ (m : ℕ) ≠ 0 :=
  mul_ne_zero uniformizer_ne_zero (pow_ne_zero _ hw)

private theorem thick_parameter_rv (w : VFU) (m : ℕ+) :
    rv 𝕌 (tN ambient * w ^ (m : ℕ)) = rv 𝕌 (tN ambient) * (rv 𝕌 w) ^ (m : ℕ) := by
  change RVOperations.rvHom (_ * _) = RVOperations.rvHom _ * (RVOperations.rvHom _) ^ _
  rw [map_mul, map_pow]

private theorem thick_parameter_value (w : VFU) (m : ℕ+) :
    Values.vfValueHom (tN ambient * w ^ (m : ℕ)) =
      (piV ambient).val * Values.vrv (rv 𝕌 w) ^ (m : ℕ) := by
  rw [map_mul, map_pow, DiamondIntegral.Section8.Milnor.value_tN]
  rfl

private theorem rv_mem_Rm (m : ℕ+) (w : VFU) :
    rv 𝕌 w ∈ Rm m ↔ w ≠ 0 ∧ 1 < Values.vfValueHom (tN ambient * w ^ (m : ℕ)) := by
  change (CanonicalRV.encodedRv w ≠ 0 ∧
    1 < (piV ambient).val * Values.vrv (rv 𝕌 w) ^ (m : ℕ)) ↔ _
  rw [RVOperations.rv_ne_zero, thick_parameter_value]

private theorem vfCode_mul {ι : Type} {S : Set 𝕌} {u v : (ι → 𝕌) → 𝕌}
    (hu : S.DefinableFun LRV u) (hv : S.DefinableFun LRV v) :
    S.DefinableFun LRV (fun x => iVFMul (u x) (v x)) :=
  (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfMul)).comp
    (show S.DefinableMap LRV (fun x => ![u x, v x]) from fun i => by
      fin_cases i
      · exact hu
      · exact hv)

private def vfCodePow (x : 𝕌) : ℕ → 𝕌
  | 0 => (1 : VFU).val
  | n + 1 => iVFMul (vfCodePow x n) x

private theorem vfCodePow_definable {ι : Type} {S : Set 𝕌} {u : (ι → 𝕌) → 𝕌}
    (h1 : (1 : VFU).val ∈ S) (hu : S.DefinableFun LRV u) (n : ℕ) :
    S.DefinableFun LRV (fun x => vfCodePow (u x) n) := by
  induction n with
  | zero => exact LRV.definableFun_const _ h1
  | succ n ih => exact vfCode_mul ih hu

private theorem vfCodePow_eq (x : VFU) (n : ℕ) : vfCodePow x.val n = (x ^ n).val := by
  induction n with
  | zero => simp [vfCodePow]
  | succ n ih => rw [vfCodePow, pow_succ, VFAlgClosed.vf_mul_val, ih]

private def thickParameterCode (m : ℕ+) (x : 𝕌) : 𝕌 :=
  iVFMul (tN ambient).val (vfCodePow x m)

private theorem thickParameterCode_definable {ι : Type} {u : (ι → 𝕌) → 𝕌}
    (hu : realGround.DefinableFun LRV u) (m : ℕ+) :
    realGround.DefinableFun LRV (fun z => thickParameterCode m (u z)) :=
  vfCode_mul (LRV.definableFun_const _ (DiamondIntegral.Section8.Milnor.tN_mem ambient))
    (vfCodePow_definable ((DiamondIntegral.Section8.Remark815.CC_sub_real ambient)
      (DiamondIntegral.Section8.Remark815.CC_one ambient)) hu m)

private theorem thickParameterCode_eq (m : ℕ+) (w : VFU) :
    thickParameterCode m w.val = (tN ambient * w ^ (m : ℕ)).val := by
  rw [thickParameterCode, vfCodePow_eq, VFAlgClosed.vf_mul_val]

private theorem rvCode_mul {ι : Type} {S : Set 𝕌} {u v : (ι → 𝕌) → 𝕌}
    (hu : S.DefinableFun LRV u) (hv : S.DefinableFun LRV v) :
    S.DefinableFun LRV (fun x => iRVMul (u x) (v x)) :=
  (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMul)).comp
    (show S.DefinableMap LRV (fun x => ![u x, v x]) from fun i => by
      fin_cases i
      · exact hu
      · exact hv)

private theorem nullary_definable {ι : Type} (S : Set 𝕌) (f : LRV.Functions 0) :
    S.DefinableFun LRV (fun _ : ι → 𝕌 => FirstOrder.Language.Structure.funMap f Fin.elim0) :=
  (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) f)).comp
    (show S.DefinableMap LRV (fun _ : ι → 𝕌 => (Fin.elim0 : Fin 0 → 𝕌)) from fun i => i.elim0)

private def rvCodePow (r : 𝕌) : ℕ → 𝕌
  | 0 => iRVOne
  | n + 1 => iRVMul (rvCodePow r n) r

private theorem rvCodePow_definable {ι : Type} {S : Set 𝕌} {u : (ι → 𝕌) → 𝕌}
    (hu : S.DefinableFun LRV u) (n : ℕ) : S.DefinableFun LRV (fun x => rvCodePow (u x) n) := by
  induction n with
  | zero => exact nullary_definable S Fn.rvOne
  | succ n ih => exact rvCode_mul ih hu

private theorem rvCodePow_eq (r : RV0U) (n : ℕ) : rvCodePow r.val n = (r ^ n).val := by
  induction n with
  | zero => simp [rvCodePow, RVOperations.one_val]
  | succ n ih => rw [rvCodePow, pow_succ, RVOperations.mul_val, ih]

private def jointParameterCode (m : ℕ+) (r : 𝕌) : 𝕌 :=
  iRVMul (iRv (tN ambient).val) (rvCodePow r m)

private theorem jointParameterCode_definable {ι : Type} [finiteJointIndex : Finite ι] {u : (ι → 𝕌) → 𝕌}
    (hu : realGround.DefinableFun LRV u) (m : ℕ+) :
    realGround.DefinableFun LRV (fun z => jointParameterCode m (u z)) :=
  rvCode_mul (rvFun_definableFun (LRV.definableFun_const _ (DiamondIntegral.Section8.Milnor.tN_mem ambient)))
    (rvCodePow_definable hu m)

private theorem jointParameterCode_eq (m : ℕ+) (r : RV0U) :
    jointParameterCode m r.val = (rv 𝕌 (tN ambient) * r ^ (m : ℕ)).val := by
  rw [jointParameterCode, rvCodePow_eq, RVOperations.mul_val, rv_val]

private def RmCodes (m : ℕ+) : Set (Unit → 𝕌) :=
  {z | z () ≠ iRVZero ∧ ¬ iLe (jointParameterCode m (z ())) iRVOne}

private theorem RmCodes_definable (m : ℕ+) : realGround.Definable LRV (RmCodes m) := by
  have hne := ((Set.DefinableFun.proj LRV (A := realGround) (i := ())).ofPred_eq
    (nullary_definable realGround Fn.rvZero)).compl
  have hle := (GammaParameters.raw_le_definable realGround).preimage_map
    (show realGround.DefinableMap LRV (fun z : Unit → 𝕌 => ![jointParameterCode m (z ()), iRVOne]) from
      fun i => by
        fin_cases i
        · exact jointParameterCode_definable (Set.DefinableFun.proj LRV) m
        · exact nullary_definable realGround Fn.rvOne)
  exact hne.inter hle.compl

private theorem mem_RmCodes (m : ℕ+) (r : RV0U) :
    (fun _ => r.val) ∈ RmCodes m ↔ r ∈ Rm m := by
  have hle := Values.vrv_le_iff (rv 𝕌 (tN ambient) * r ^ (m : ℕ)) (1 : RV0U)
  change (r.val ≠ iRVZero ∧ ¬ iLe (jointParameterCode m r.val) iRVOne) ↔ _
  rw [jointParameterCode_eq, ← RVOperations.one_val, ← hle, not_le]
  change (r.val ≠ iRVZero ∧ Values.vrv (1 : RV0U) < RVOperations.vrvHom (_ * r ^ (m : ℕ))) ↔ _
  rw [map_mul, map_pow, RVOperations.vrv_one, ← RVOperations.zero_val]
  exact and_congr (not_congr Subtype.ext_iff.symm) Iff.rfl

private theorem prodCodes_definable (P Q : Space LRV 𝕌) (S : Set 𝕌)
    (encodeP : P.Carrier → P.Index → 𝕌) (encodeQ : Q.Carrier → Q.Index → 𝕌)
    (hP : ∀ z : P.domain, encodeP (P.decode z) = z.val)
    (hQ : ∀ z : Q.domain, encodeQ (Q.decode z) = z.val)
    (A : Set (P.Index ⊕ Q.Index → 𝕌)) (hA : S.Definable LRV A) :
    (P.prod Q).Definable S {p | Sum.elim (encodeP p.1) (encodeQ p.2) ∈ A} :=
  (P.definable_prod_iff Q S _).mpr (relationFromCodes_definable P Q encodeP encodeQ hP hQ hA)

variable (m : ℕ+)

local notation "s" => stratumLabels hX f a c hc j T k
local notation "b" => LiftArity hX f a c hc j T k
local notation "Λ" => ResidueLabels.toGammaGroundDefSet (c.labels j)

private def thickDomain : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (d + 1) s) :=
  GammaGroundDefSet.ofReal ⟨{p | p.1 (Fin.last d) ≠ 0 ∧
    Sum.elim (fun _ => (tN ambient * p.1 (Fin.last d) ^ (m : ℕ)).val)
      (mixedValues (Fin.init p.1, p.2)) ∈ stratumCodes hX f a c hc j T k}, by
    let I := Fin (d + 1) ⊕ Fin s
    let last : I := .inl (Fin.last d)
    let C : Set (I → 𝕌) := {z | z last ≠ (0 : VFU).val ∧
      Sum.elim (fun _ => thickParameterCode m (z last))
        (Sum.elim (fun i => z (.inl i.castSucc)) (fun i => z (.inr i))) ∈ stratumCodes hX f a c hc j T k}
    have hn := ((Set.DefinableFun.proj LRV (A := realGround) (i := last)).ofPred_eq
      (LRV.definableFun_const I ((DiamondIntegral.Section8.Remark815.CC_sub_real ambient)
        (DiamondIntegral.Section8.Remark815.CC_zero ambient)))).compl
    have h := ((stratumCodes_definable hX f a c hc j T k).mono
      (DiamondIntegral.Section8.Remark815.CC_sub_real ambient)).preimage_map
      (show realGround.DefinableMap LRV (fun z : I → 𝕌 =>
        (Sum.elim (fun _ : Unit => thickParameterCode m (z last))
          (Sum.elim (fun i : Fin d => z (.inl i.castSucc)) (fun i => z (.inr i))) :
            Unit ⊕ (Fin d ⊕ Fin s) → 𝕌)) from fun i => by
          rcases i with _ | (i | i)
          · exact thickParameterCode_definable (Set.DefinableFun.proj LRV) m
          · exact Set.DefinableFun.proj LRV
          · exact Set.DefinableFun.proj LRV)
    have hC : realGround.Definable LRV C := hn.inter h
    convert mixedValues_preimage_definable C hC using 1
    ext p
    have he : (fun i : Fin d => (p.1 i.castSucc).val) = fun i => (Fin.init p.1 i).val := rfl
    change (p.1 (Fin.last d) ≠ 0 ∧ _ ) ↔ (p.1 (Fin.last d)).val ≠ (0 : VFU).val ∧
      Sum.elim (fun _ => thickParameterCode m (p.1 (Fin.last d)).val)
        (Sum.elim (fun i : Fin d => (p.1 i.castSucc).val) (rvValues p.2)) ∈ stratumCodes hX f a c hc j T k
    rw [thickParameterCode_eq, he]
    exact and_congr (not_congr ⟨congrArg Subtype.val, Subtype.ext⟩) Iff.rfl⟩

private abbrev thickTail (p : (rawMixedSpace (M := 𝕌) (d + 1) s).Carrier) : VFU :=
  p.1 (Fin.last d)

private abbrev thickParam (p : (rawMixedSpace (M := 𝕌) (d + 1) s).Carrier) : VFU :=
  tN ambient * thickTail hX f a c hc j T k p ^ (m : ℕ)

private theorem thickDomain_pos (p : thickDomain hX f a c hc j T k m) :
    1 < Values.vfValueHom (thickParam hX f a c hc j T k m p.val) :=
  stratum_parameter_positive hX f a c hc j T k _ _ p.property.2

/-- The stratum of the thickened tube with the last field coordinate recording the thickening parameter. -/
def thickStratum : LabelledVFObject Λ where
  A :=
    { vfArity := d + 1
      rvArity := s
      domain := thickDomain hX f a c hc j T k m
      finite := fun z => by
        by_cases hw : z (Fin.last d) = 0
        · exact Set.finite_empty.subset (fun ρ hρ => (hρ.1 hw).elim)
        by_cases hv : 1 < Values.vfValueHom (tN ambient * z (Fin.last d) ^ (m : ℕ))
        · exact (transport_stratum_finite hX f a c hc j T k _ (thick_parameter_ne_zero hw m) hv
            (Fin.init z)).subset (fun _ hρ => hρ.2)
        · exact Set.finite_empty.subset (fun ρ hρ =>
            (hv (thickDomain_pos hX f a c hc j T k m ⟨(z, ρ), hρ⟩)).elim) }
  h :=
    let select := GammaGroundMap.ofGlobal
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) s))
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) (c.dim j)))
      (rvSelectCoordinates (Fin.natAdd (T.graph k).A.rvArity) (DefSet.univ (rawRVSpace s) realGround))
      (fun _ => Set.mem_univ _)
    (select.comp (nativeMixedRVProjection (thickDomain hX f a c hc j T k m))).corestrict
      (fun p => stratum_label_mem hX f a c hc j T k _ _ p.property.2)

/-- Membership in the thickened stratum is the tube condition at the thickened field parameter. -/
theorem mem_thickStratum
    (p : (rawMixedSpace (M := 𝕌) (d + 1) s).Carrier) :
    p ∈ (thickStratum hX f a c hc j T k m).A.domain.carrier ↔ p.1 (Fin.last d) ≠ 0 ∧
      Sum.elim (fun _ => (tN ambient * p.1 (Fin.last d) ^ (m : ℕ)).val)
        (mixedValues (Fin.init p.1, p.2)) ∈ stratumCodes hX f a c hc j T k :=
  Iff.rfl


private abbrev jointParam (r : RV0U) : RV0U :=
  rv 𝕌 (tN ambient) * r ^ (m : ℕ)

private def jointDomain : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) (b + 1)) :=
  GammaGroundDefSet.ofReal ⟨{u | u (Fin.last b) ∈ Rm m ∧
    Sum.elim (fun _ => (jointParam m (u (Fin.last b))).val) (rvValues (Fin.init u)) ∈
      domainFamily hX f a c hc j T k}, by
    let I := Fin (b + 1)
    let C : Set (I → 𝕌) := {z | (fun _ => z (Fin.last b)) ∈ RmCodes m ∧
      Sum.elim (fun _ => jointParameterCode m (z (Fin.last b))) (Fin.init z) ∈ domainFamily hX f a c hc j T k}
    have hr := (RmCodes_definable m).preimage_comp (fun _ => Fin.last b)
    have hd := ((domainFamily_definable hX f a c hc j T k).mono
      (DiamondIntegral.Section8.Remark815.CC_sub_real ambient)).preimage_map
      (show realGround.DefinableMap LRV (fun z : I → 𝕌 =>
        (Sum.elim (fun _ : Unit => jointParameterCode m (z (Fin.last b))) (Fin.init z) : Unit ⊕ Fin b → 𝕌)) from
        fun i => by
          rcases i with _ | i
          · exact jointParameterCode_definable (Set.DefinableFun.proj LRV) m
          · exact Set.DefinableFun.proj LRV)
    have hC : realGround.Definable LRV C := hr.inter hd
    convert rvValues_preimage_definable C hC using 1
    ext u
    change _ ↔ (fun _ => (u (Fin.last b)).val) ∈ RmCodes m ∧
      Sum.elim (fun _ => jointParameterCode m (u (Fin.last b)).val) (rvValues (Fin.init u)) ∈
        domainFamily hX f a c hc j T k
    rw [mem_RmCodes, jointParameterCode_eq]
    rfl⟩

private def jointValueRel (u : Fin (b + 1) → RV0U) (q : Fin (d + 1) → RV0U) : Prop :=
  q (Fin.last d) = u (Fin.last b) ∧
    Sum.elim (fun _ => (jointParam m (u (Fin.last b))).val)
      (Sum.elim (rvValues (Fin.init u)) (rvValues (Fin.init q))) ∈ valueFamily hX f a c hc j T k

private theorem jointValueRel_definable :
    GammaGroundDefinable ambient.hc S_base
      ((rawRVSpace (M := 𝕌) (b + 1)).prod (rawRVSpace (d + 1)))
      {u | jointValueRel hX f a c hc j T k m u.1 u.2} := by
  let I := Fin (b + 1) ⊕ Fin (d + 1)
  let C : Set (I → 𝕌) := {z | z (.inr (Fin.last d)) = z (.inl (Fin.last b)) ∧
    Sum.elim (fun _ => jointParameterCode m (z (.inl (Fin.last b))))
      (Sum.elim (fun i => z (.inl i.castSucc)) (fun i => z (.inr i.castSucc))) ∈ valueFamily hX f a c hc j T k}
  have hd := ((valueFamily_definable hX f a c hc j T k).mono
    (DiamondIntegral.Section8.Remark815.CC_sub_real ambient)).preimage_map
    (show realGround.DefinableMap LRV (fun z : I → 𝕌 =>
      (Sum.elim (fun _ : Unit => jointParameterCode m (z (.inl (Fin.last b))))
        (Sum.elim (fun i : Fin b => z (.inl i.castSucc)) (fun i : Fin d => z (.inr i.castSucc))) :
          Unit ⊕ (Fin b ⊕ Fin d) → 𝕌)) from fun i => by
      rcases i with _ | (i | i)
      · exact jointParameterCode_definable (Set.DefinableFun.proj LRV) m
      · exact Set.DefinableFun.proj LRV
      · exact Set.DefinableFun.proj LRV)
  have hC : realGround.Definable LRV C :=
    (definable_coord_eq realGround (.inr (Fin.last d) : I) (.inl (Fin.last b))).inter hd
  apply GammaGroundDefinable.of_real
  convert prodCodes_definable (rawRVSpace (M := 𝕌) (b + 1)) (rawRVSpace (d + 1)) realGround
    rvValues rvValues SpecialTransformations.Section4.rvValues_decode
    SpecialTransformations.Section4.rvValues_decode C hC using 1
  ext u
  change (_ ∧ _) ↔ (u.2 (Fin.last d)).val = (u.1 (Fin.last b)).val ∧ _
  rw [Subtype.val_inj]
  change _ ↔ u.2 (Fin.last d) = u.1 (Fin.last b) ∧
    Sum.elim (fun _ => jointParameterCode m (u.1 (Fin.last b)).val)
      (Sum.elim (rvValues (Fin.init u.1)) (rvValues (Fin.init u.2))) ∈ valueFamily hX f a c hc j T k
  rw [jointParameterCode_eq]

private theorem jointParam_witness {r : RV0U} (hr : r ∈ Rm m) :
    ∃ τ : VFU, τ ≠ 0 ∧ 1 < Values.vfValueHom τ ∧ rv 𝕌 τ = jointParam m r := by
  obtain ⟨w, hwr⟩ := CanonicalRV.encodedRv_surjective r
  change rv 𝕌 w = r at hwr
  have hw := (rv_mem_Rm m w).mp (hwr.symm ▸ hr)
  refine ⟨tN ambient * w ^ (m : ℕ), thick_parameter_ne_zero hw.1 m, hw.2, ?_⟩
  rw [thick_parameter_rv, hwr]

private theorem jointValue_existsUnique (u : jointDomain hX f a c hc j T k m) :
    ∃! q, jointValueRel hX f a c hc j T k m u.val q := by
  obtain ⟨τ, hτ0, hτ, huτ⟩ := jointParam_witness m u.property.1
  have hu := u.property.2
  rw [← huτ] at hu
  obtain ⟨q, hq, huniq⟩ := transport_value hX f a c hc j T k τ hτ0 hτ (Fin.init u.val) hu
  let r := u.val (Fin.last b)
  refine ⟨Fin.snoc q r, ⟨Fin.snoc_last _ _, ?_⟩, ?_⟩
  · rw [Fin.init_snoc, ← huτ]
    exact hq
  · intro q' hq'
    have h := hq'.2
    rw [← huτ] at h
    rw [← Fin.snoc_init_self q', huniq _ h, hq'.1]

private def jointValueMap :
    GammaGroundMap (jointDomain hX f a c hc j T k m)
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) (d + 1))) where
  toFun u := ⟨(jointValue_existsUnique hX f a c hc j T k m u).choose, Set.mem_univ _⟩
  graph_definable := by
    apply (((jointDomain hX f a c hc j T k m).definable.preimage
      (universalProductFst (rawRVSpace (b + 1)) (rawRVSpace (d + 1)) realGround)).inter
      (jointValueRel_definable hX f a c hc j T k m)).congr
    intro z
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨⟨z.1, hz⟩, rfl, ((jointValue_existsUnique hX f a c hc j T k m ⟨z.1, hz⟩).choose_spec.2 _ h).symm⟩
    · rintro ⟨u, hu, hq⟩
      have h := (jointValue_existsUnique hX f a c hc j T k m u).choose_spec.1
      change (jointValue_existsUnique hX f a c hc j T k m u).choose = z.2 at hq
      change z.1 ∈ (jointDomain hX f a c hc j T k m).carrier ∧
        jointValueRel hX f a c hc j T k m z.1 z.2
      refine ⟨hu ▸ u.property, ?_⟩
      rw [← hu, ← hq]
      exact h

private theorem jointValueMap_spec (u : jointDomain hX f a c hc j T k m) :
    jointValueRel hX f a c hc j T k m u.val (jointValueMap hX f a c hc j T k m u).val :=
  (jointValue_existsUnique hX f a c hc j T k m u).choose_spec.1

private theorem jointValue_finite : (jointValueMap hX f a c hc j T k m).FiniteFibres := by
  intro q
  by_cases hr : q.val (Fin.last d) ∈ Rm m
  · obtain ⟨τ, hτ0, hτ, hqτ⟩ := jointParam_witness m hr
    let E := {v : Fin b → RV0U | Sum.elim (fun _ => (rv 𝕌 τ).val)
      (Sum.elim (rvValues v) (rvValues (Fin.init q.val))) ∈ valueFamily hX f a c hc j T k}
    have hfin : E.Finite := transport_finite hX f a c hc j T k τ hτ0 hτ (Fin.init q.val)
    refine ((hfin.image (fun v => Fin.snoc v (q.val (Fin.last d)))).preimage
      (fun u _ v _ huv => Subtype.ext huv :
        Set.InjOn (fun u : jointDomain hX f a c hc j T k m => u.val) _)).subset ?_
    intro u hu
    change jointValueMap hX f a c hc j T k m u = q at hu
    have h := jointValueMap_spec hX f a c hc j T k m u
    rw [hu] at h
    refine ⟨Fin.init u.val, ?_, ?_⟩
    · change Sum.elim (fun _ => (rv 𝕌 τ).val)
        (Sum.elim (rvValues (Fin.init u.val)) (rvValues (Fin.init q.val))) ∈ valueFamily hX f a c hc j T k
      rw [hqτ, h.1]
      exact h.2
    · change Fin.snoc (Fin.init u.val) (q.val (Fin.last d)) = u.val
      rw [h.1, Fin.snoc_init_self]
  · refine Set.finite_empty.subset ?_
    intro u hu
    change jointValueMap hX f a c hc j T k m u = q at hu
    have h := jointValueMap_spec hX f a c hc j T k m u
    rw [hu] at h
    exact (hr (h.1.symm ▸ u.property.1)).elim


private abbrev uniformGraph (τ : VFU)
    (x : (rawMixedSpace (M := 𝕌) d s).Carrier) (y : (rawMixedSpace (M := 𝕌) d b).Carrier) : Prop :=
  Sum.elim (fun _ => τ.val) (Sum.elim (mixedValues x) (mixedValues y)) ∈ mapFamily hX f a c hc j T k

private theorem uniformGraph_mem (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ)
    {x : (rawMixedSpace (M := 𝕌) d s).Carrier} {y : (rawMixedSpace (M := 𝕌) d b).Carrier}
    (h : uniformGraph hX f a c hc j T k τ x y) :
    Sum.elim (fun _ => τ.val) (mixedValues x) ∈ stratumCodes hX f a c hc j T k ∧
    Sum.elim (fun _ => τ.val) (mixedValues y) ∈ liftFamily hX f a c hc j T k :=
  (bijGraph_iff.mp (transport_bijGraph hX f a c hc j T k τ hτ0 hτ)).1 _ _ h

private theorem uniformGraph_total (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ)
    (x : (rawMixedSpace (M := 𝕌) d s).Carrier)
    (hx : Sum.elim (fun _ => τ.val) (mixedValues x) ∈ stratumCodes hX f a c hc j T k) :
    ∃ y : (rawMixedSpace (M := 𝕌) d b).Carrier, uniformGraph hX f a c hc j T k τ x y := by
  have h := bijGraph_iff.mp (transport_bijGraph hX f a c hc j T k τ hτ0 hτ)
  obtain ⟨z, hz⟩ := h.2.1 _ hx
  have hz' := (h.1 _ _ hz).2
  have hsort : z ∈ (rawMixedSpace (M := 𝕌) d b).domain := by
    change (Sum.elim (fun _ : Unit => τ.val) z ∘ Sum.inr) ∈ _ at hz'
    exact hz'.1
  let y := (rawMixedSpace (M := 𝕌) d b).decode ⟨z, hsort⟩
  refine ⟨y, ?_⟩
  change Sum.elim (fun _ => τ.val) (Sum.elim (mixedValues x) (mixedValues y)) ∈ _
  simpa only [y, mixedValues_decode] using (show Sum.elim (fun _ => τ.val) _ ∈ mapFamily hX f a c hc j T k from hz)

private theorem uniformGraph_surj (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ)
    (y : (rawMixedSpace (M := 𝕌) d b).Carrier)
    (hy : Sum.elim (fun _ => τ.val) (mixedValues y) ∈ liftFamily hX f a c hc j T k) :
    ∃ x : (rawMixedSpace (M := 𝕌) d s).Carrier, uniformGraph hX f a c hc j T k τ x y := by
  have h := bijGraph_iff.mp (transport_bijGraph hX f a c hc j T k τ hτ0 hτ)
  obtain ⟨z, hz⟩ := h.2.2.2.1 _ hy
  have hsort : z ∈ (rawMixedSpace (M := 𝕌) d s).domain :=
    stratumCodes_sorted hX f a c hc j T k (h.1 _ _ hz).1
  let x := (rawMixedSpace (M := 𝕌) d s).decode ⟨z, hsort⟩
  refine ⟨x, ?_⟩
  change Sum.elim (fun _ => τ.val) (Sum.elim (mixedValues x) (mixedValues y)) ∈ _
  simpa only [x, mixedValues_decode] using (show Sum.elim (fun _ => τ.val) _ ∈ mapFamily hX f a c hc j T k from hz)

private theorem jointLabel_mem (u : jointDomain hX f a c hc j T k m) :
    u.val ∘ (Fin.castSucc ∘ baseLiftLabelBlock hX f a c hc j T k) ∈ (c.labels j).carrier := by
  obtain ⟨τ, hτ0, hτ, hτu⟩ := jointParam_witness m u.property.1
  let v := Fin.init u.val
  let p := Fin.init (jointValueMap hX f a c hc j T k m u).val
  obtain ⟨z, hz⟩ := SpecialTransformations.Section4.tupleRV_surjective p
  have hy : Sum.elim (fun _ => τ.val) (mixedValues (z, v)) ∈ liftFamily hX f a c hc j T k := by
    apply (mem_liftFamily hX f a c hc j T k τ z v).mpr
    rw [hz, hτu]
    exact (jointValueMap_spec hX f a c hc j T k m u).2
  obtain ⟨x, hx⟩ := uniformGraph_surj hX f a c hc j T k τ hτ0 hτ _ hy
  have h := transport_retains hX f a c hc j T k τ hτ0 hτ hx
  change v ∘ baseLiftLabelBlock hX f a c hc j T k =
    x.2 ∘ Fin.natAdd (T.graph k).A.rvArity at h
  change v ∘ baseLiftLabelBlock hX f a c hc j T k ∈ (c.labels j).carrier
  rw [h]
  exact stratum_label_mem hX f a c hc j T k τ x (uniformGraph_mem hX f a c hc j T k τ hτ0 hτ hx).1

/-- The joint leading-term object with its last coordinate recording the leading term of the thickening parameter. -/
def jointObject : LabelledRVObject Λ (d + 1) where
  arity := b + 1
  domain := jointDomain hX f a c hc j T k m
  p := jointValueMap hX f a c hc j T k m
  label := GammaGroundMap.ofGlobal _ _
    (rvSelectCoordinates (Fin.castSucc ∘ baseLiftLabelBlock hX f a c hc j T k)
      (DefSet.univ (rawRVSpace (b + 1)) realGround))
    (jointLabel_mem hX f a c hc j T k m)
  nonzero u i := by
    obtain ⟨τ, hτ0, hτ, hτu⟩ := jointParam_witness m u.property.1
    have h := jointValueMap_spec hX f a c hc j T k m u
    have he := h.2
    rw [← hτu] at he
    have hne : (jointValueMap hX f a c hc j T k m u).val i ≠ 0 := by
      refine Fin.lastCases ?_ (fun l => ?_) i
      · rw [h.1]
        exact u.property.1.1
      · exact transport_value_nonzero hX f a c hc j T k τ hτ0 hτ _ _ he l
    exact fun hz => hne (Subtype.ext (hz.trans RVOperations.zero_val.symm))
  fibre_finite q y := ((jointValue_finite hX f a c hc j T k m) ⟨y, Set.mem_univ _⟩).subset
    (fun _ hu => Subtype.ext hu.2)

/-- Fixing the complete structural value fixes the last leading term and leaves a finite fibre. -/
theorem jointObject_totallyFinite : IsTotallyFinite (jointObject hX f a c hc j T k m) :=
  jointValue_finite hX f a c hc j T k m

/-- The joint domain consists of the RV-family fibre at the thickened parameter and its last leading term. -/
theorem mem_jointObject (u : Fin (b + 1) → RV0U) :
    u ∈ (jointObject hX f a c hc j T k m).domain.carrier ↔ u (Fin.last b) ∈ Rm m ∧
      Sum.elim (fun _ => (rv 𝕌 (tN ambient) * u (Fin.last b) ^ (m : ℕ)).val)
        (rvValues (Fin.init u)) ∈ domainFamily hX f a c hc j T k :=
  Iff.rfl

/-- The structural map uses the transported value in its first coordinates and retains the last leading term. -/
theorem jointObject_value (u : (jointObject hX f a c hc j T k m).domain) :
    let q := ((jointObject hX f a c hc j T k m).p u).val
    q (Fin.last d) = u.val (Fin.last b) ∧
      Sum.elim (fun _ => (rv 𝕌 (tN ambient) * u.val (Fin.last b) ^ (m : ℕ)).val)
        (Sum.elim (rvValues (Fin.init u.val)) (rvValues (Fin.init q))) ∈ valueFamily hX f a c hc j T k :=
  jointValueMap_spec hX f a c hc j T k m u

/-- The joint object carries the residue label of its transported RV point. -/
theorem jointObject_label (u : (jointObject hX f a c hc j T k m).domain) :
    ((jointObject hX f a c hc j T k m).label u).val =
      Fin.init u.val ∘ baseLiftLabelBlock hX f a c hc j T k :=
  rfl


private theorem mem_jointLift
    (q : (rawMixedSpace (M := 𝕌) (d + 1) (b + 1)).Carrier) :
    q ∈ (labelledLift (jointObject hX f a c hc j T k m)).carrier ↔
      q.2 (Fin.last b) ∈ Rm m ∧
        jointValueRel hX f a c hc j T k m q.2 (DiamondIntegral.Section2.tupleRV 𝕌 q.1) := by
  constructor
  · rintro ⟨hq, hv⟩
    exact ⟨hq.1, hv.symm ▸ jointValueMap_spec hX f a c hc j T k m ⟨q.2, hq⟩⟩
  · rintro ⟨hr, h⟩
    obtain ⟨τ, hτ0, hτ, hτq⟩ := jointParam_witness m hr
    have hval := h.2
    rw [← hτq] at hval
    have hd := transport_value_domain hX f a c hc j T k τ hτ0 hτ _ _ hval
    rw [hτq] at hd
    have hq : q.2 ∈ (jointObject hX f a c hc j T k m).domain.carrier := ⟨hr, hd⟩
    exact ⟨hq, (jointValue_existsUnique hX f a c hc j T k m ⟨q.2, hq⟩).choose_spec.2 _ h⟩

private def thickLiftRel (x : (rawMixedSpace (M := 𝕌) (d + 1) s).Carrier)
    (y : (rawMixedSpace (M := 𝕌) (d + 1) (b + 1)).Carrier) : Prop :=
  x.1 (Fin.last d) = y.1 (Fin.last d) ∧ rv 𝕌 (x.1 (Fin.last d)) = y.2 (Fin.last b) ∧
    uniformGraph hX f a c hc j T k (thickParam hX f a c hc j T k m x)
      (Fin.init x.1, x.2) (Fin.init y.1, Fin.init y.2)

private theorem thickLiftRel_definable :
    GammaGroundDefinable ambient.hc S_base
      ((rawMixedSpace (M := 𝕌) (d + 1) s).prod (rawMixedSpace (d + 1) (b + 1)))
      {u | thickLiftRel hX f a c hc j T k m u.1 u.2} := by
  let I := (Fin (d + 1) ⊕ Fin s) ⊕ (Fin (d + 1) ⊕ Fin (b + 1))
  let xw : I := .inl (.inl (Fin.last d))
  let yw : I := .inr (.inl (Fin.last d))
  let yr : I := .inr (.inr (Fin.last b))
  let F (u : I → 𝕌) : Unit ⊕ ((Fin d ⊕ Fin s) ⊕ (Fin d ⊕ Fin b)) → 𝕌 :=
    Sum.elim (fun _ => thickParameterCode m (u xw))
      (Sum.elim (Sum.elim (fun i => u (.inl (.inl i.castSucc))) (fun i => u (.inl (.inr i))))
        (Sum.elim (fun i => u (.inr (.inl i.castSucc))) (fun i => u (.inr (.inr i.castSucc)))))
  let C : Set (I → 𝕌) := {z | z xw = z yw ∧ iRv (z xw) = z yr ∧ F z ∈ mapFamily hX f a c hc j T k}
  have hmap := ((mapFamily_definable hX f a c hc j T k).mono
    (DiamondIntegral.Section8.Remark815.CC_sub_real ambient)).preimage_map
    (show realGround.DefinableMap LRV F from fun i => by
      rcases i with _ | (i | i) | (i | i)
      · exact thickParameterCode_definable (Set.DefinableFun.proj LRV) m
      all_goals exact Set.DefinableFun.proj LRV)
  have hC : realGround.Definable LRV C := (definable_coord_eq realGround xw yw).inter
    (((rvCoord_definableFun realGround xw).ofPred_eq (Set.DefinableFun.proj (i := yr) LRV)).inter hmap)
  apply GammaGroundDefinable.of_real
  convert prodCodes_definable (rawMixedSpace (M := 𝕌) (d + 1) s)
    (rawMixedSpace (d + 1) (b + 1)) realGround mixedValues mixedValues mixedValues_decode mixedValues_decode C hC using 1
  ext u
  change _ ↔ (u.1.1 (Fin.last d)).val = (u.2.1 (Fin.last d)).val ∧
    (rv 𝕌 (u.1.1 (Fin.last d))).val = (u.2.2 (Fin.last b)).val ∧
    Sum.elim (fun _ => thickParameterCode m (u.1.1 (Fin.last d)).val)
      (Sum.elim (mixedValues (Fin.init u.1.1, u.1.2)) (mixedValues (Fin.init u.2.1, Fin.init u.2.2))) ∈ _
  rw [Subtype.val_inj, Subtype.val_inj, thickParameterCode_eq]
  rfl

private theorem thickLiftRel_total (x : (thickStratum hX f a c hc j T k m).A.domain) :
    ∃ y : labelledLift (jointObject hX f a c hc j T k m), thickLiftRel hX f a c hc j T k m x.val y.val := by
  let w := x.val.1 (Fin.last d)
  let τ := tN ambient * w ^ (m : ℕ)
  have hw : w ≠ 0 := x.property.1
  have hτ0 : τ ≠ 0 := thick_parameter_ne_zero hw m
  have hτ : 1 < Values.vfValueHom τ := thickDomain_pos hX f a c hc j T k m x
  obtain ⟨y, hy⟩ := uniformGraph_total hX f a c hc j T k τ hτ0 hτ _ x.property.2
  have h := (mem_liftFamily hX f a c hc j T k τ y.1 y.2).mp
    (uniformGraph_mem hX f a c hc j T k τ hτ0 hτ hy).2
  let z : Fin d → VFU := y.1
  let v : Fin b → RV0U := y.2
  let q : (Fin (d + 1) → VFU) × (Fin (b + 1) → RV0U) :=
    (Fin.snoc (α := fun _ => VFU) z w, Fin.snoc (α := fun _ => RV0U) v (rv 𝕌 w))
  have hq : q ∈ (labelledLift (jointObject hX f a c hc j T k m)).carrier := by
    apply (mem_jointLift hX f a c hc j T k m q).mpr
    have hR := (rv_mem_Rm m w).mpr ⟨hw, hτ⟩
    change (Fin.snoc (α := fun _ => RV0U) v (rv 𝕌 w) (Fin.last b)) ∈ Rm m ∧ _
    rw [Fin.snoc_last]
    refine ⟨hR, ?_⟩
    change rv 𝕌 (Fin.snoc (α := fun _ => VFU) z w (Fin.last d)) = Fin.snoc (α := fun _ => RV0U) v (rv 𝕌 w) (Fin.last b) ∧
      Sum.elim (fun _ => (jointParam m (Fin.snoc (α := fun _ => RV0U) v (rv 𝕌 w) (Fin.last b))).val)
        (Sum.elim (rvValues (Fin.init (Fin.snoc (α := fun _ => RV0U) v (rv 𝕌 w))))
          (rvValues (SpecialTransformations.Section4.tupleRV (Fin.init (Fin.snoc (α := fun _ => VFU) z w))))) ∈ _
    rw [Fin.snoc_last, Fin.snoc_last, Fin.init_snoc, Fin.init_snoc]
    exact ⟨rfl, by simpa only [τ, thick_parameter_rv] using h⟩
  refine ⟨⟨q, hq⟩, ?_⟩
  change w = Fin.snoc (α := fun _ => VFU) z w (Fin.last d) ∧ rv 𝕌 w = Fin.snoc (α := fun _ => RV0U) v (rv 𝕌 w) (Fin.last b) ∧
    uniformGraph hX f a c hc j T k τ (Fin.init x.val.1, x.val.2)
      (Fin.init (Fin.snoc (α := fun _ => VFU) z w), Fin.init (Fin.snoc (α := fun _ => RV0U) v (rv 𝕌 w)))
  rw [Fin.snoc_last, Fin.snoc_last, Fin.init_snoc, Fin.init_snoc]
  exact ⟨rfl, rfl, hy⟩

private theorem thickLiftRel_unique (x : (thickStratum hX f a c hc j T k m).A.domain)
    {y z : labelledLift (jointObject hX f a c hc j T k m)}
    (hy : thickLiftRel hX f a c hc j T k m x.val y.val)
    (hz : thickLiftRel hX f a c hc j T k m x.val z.val) : y = z := by
  let τ := thickParam hX f a c hc j T k m x.val
  have h := bijGraph_iff.mp (transport_bijGraph hX f a c hc j T k τ
    (thick_parameter_ne_zero x.property.1 m) (thickDomain_pos hX f a c hc j T k m x))
  have he := mixedValues_injective (h.2.2.1 _ _ _ hy.2.2 hz.2.2)
  apply Subtype.ext
  apply Prod.ext
  · calc
      y.val.1 = Fin.snoc (Fin.init y.val.1) (y.val.1 (Fin.last d)) := (Fin.snoc_init_self _).symm
      _ = Fin.snoc (Fin.init z.val.1) (z.val.1 (Fin.last d)) :=
        congrArg₂ Fin.snoc (congrArg Prod.fst he) (hy.1.symm.trans hz.1)
      _ = z.val.1 := Fin.snoc_init_self _
  · calc
      y.val.2 = Fin.snoc (Fin.init y.val.2) (y.val.2 (Fin.last b)) := (Fin.snoc_init_self _).symm
      _ = Fin.snoc (Fin.init z.val.2) (z.val.2 (Fin.last b)) :=
        congrArg₂ Fin.snoc (congrArg Prod.snd he) (hy.2.1.symm.trans hz.2.1)
      _ = z.val.2 := Fin.snoc_init_self _

private theorem thickLiftRel_surj (y : labelledLift (jointObject hX f a c hc j T k m)) :
    ∃ x : (thickStratum hX f a c hc j T k m).A.domain, thickLiftRel hX f a c hc j T k m x.val y.val := by
  let w := y.val.1 (Fin.last d)
  let τ := tN ambient * w ^ (m : ℕ)
  obtain ⟨hr, hw, hv⟩ := (mem_jointLift hX f a c hc j T k m y.val).mp y.property
  change rv 𝕌 w = y.val.2 (Fin.last b) at hw
  have hwp : rv 𝕌 w ∈ Rm m := hw.symm ▸ hr
  obtain ⟨hw0, hτ⟩ := (rv_mem_Rm m w).mp hwp
  have hτ0 := thick_parameter_ne_zero hw0 m
  have hy : Sum.elim (fun _ => τ.val) (mixedValues (Fin.init y.val.1, Fin.init y.val.2)) ∈
      liftFamily hX f a c hc j T k := by
    apply (mem_liftFamily hX f a c hc j T k τ _ _).mpr
    change Sum.elim (fun _ => (rv 𝕌 (tN ambient * w ^ (m : ℕ))).val) _ ∈ _
    rw [thick_parameter_rv, hw]
    exact hv
  obtain ⟨x, hx⟩ := uniformGraph_surj hX f a c hc j T k τ hτ0 hτ _ hy
  have h := (uniformGraph_mem hX f a c hc j T k τ hτ0 hτ hx).1
  let z : Fin d → VFU := x.1
  let p : (Fin (d + 1) → VFU) × (Fin s → RV0U) := (Fin.snoc (α := fun _ => VFU) z w, x.2)
  have hp : p ∈ (thickStratum hX f a c hc j T k m).A.domain.carrier := by
    rw [mem_thickStratum]
    change Fin.snoc (α := fun _ => VFU) z w (Fin.last d) ≠ 0 ∧
      Sum.elim (fun _ => (tN ambient * (Fin.snoc (α := fun _ => VFU) z w (Fin.last d)) ^ (m : ℕ)).val)
        (mixedValues (Fin.init (Fin.snoc (α := fun _ => VFU) z w), x.2)) ∈ _
    rw [Fin.snoc_last, Fin.init_snoc]
    exact ⟨hw0, h⟩
  refine ⟨⟨p, hp⟩, ?_⟩
  change Fin.snoc (α := fun _ => VFU) z w (Fin.last d) = w ∧ rv 𝕌 (Fin.snoc (α := fun _ => VFU) z w (Fin.last d)) = _ ∧
    uniformGraph hX f a c hc j T k (tN ambient * (Fin.snoc (α := fun _ => VFU) z w (Fin.last d)) ^ (m : ℕ))
      (Fin.init (Fin.snoc (α := fun _ => VFU) z w), x.2) (Fin.init y.val.1, Fin.init y.val.2)
  rw [Fin.snoc_last, Fin.init_snoc]
  exact ⟨rfl, hw, hx⟩

private theorem thickLiftRel_inj {x z : (thickStratum hX f a c hc j T k m).A.domain}
    (y : labelledLift (jointObject hX f a c hc j T k m))
    (hx : thickLiftRel hX f a c hc j T k m x.val y.val)
    (hz : thickLiftRel hX f a c hc j T k m z.val y.val) : x = z := by
  let τ := thickParam hX f a c hc j T k m x.val
  have he : x.val.1 (Fin.last d) = z.val.1 (Fin.last d) := hx.1.trans hz.1.symm
  have h := bijGraph_iff.mp (transport_bijGraph hX f a c hc j T k τ
    (thick_parameter_ne_zero x.property.1 m) (thickDomain_pos hX f a c hc j T k m x))
  have hz' := hz.2.2
  change uniformGraph hX f a c hc j T k (tN ambient * z.val.1 (Fin.last d) ^ (m : ℕ))
    (Fin.init z.val.1, z.val.2) (Fin.init y.val.1, Fin.init y.val.2) at hz'
  rw [← he] at hz'
  have hq := mixedValues_injective (h.2.2.2.2 _ _ _ hx.2.2 hz')
  apply Subtype.ext
  apply Prod.ext
  · calc
      x.val.1 = Fin.snoc (Fin.init x.val.1) (x.val.1 (Fin.last d)) := (Fin.snoc_init_self _).symm
      _ = Fin.snoc (Fin.init z.val.1) (z.val.1 (Fin.last d)) := congrArg₂ Fin.snoc (congrArg Prod.fst hq) he
      _ = z.val.1 := Fin.snoc_init_self _
  · exact congrArg (fun u : (rawMixedSpace (M := 𝕌) d s).Carrier => u.2) hq

private def thickLiftMap :
    GammaGroundMap (thickStratum hX f a c hc j T k m).A.domain
      (labelledLift (jointObject hX f a c hc j T k m)) where
  toFun x := (thickLiftRel_total hX f a c hc j T k m x).choose
  graph_definable := by
    let P := rawMixedSpace (M := 𝕌) (d + 1) s
    let Q := rawMixedSpace (M := 𝕌) (d + 1) (b + 1)
    let A := (thickStratum hX f a c hc j T k m).A.domain
    let B := labelledLift (jointObject hX f a c hc j T k m)
    have hA := A.definable.preimage (universalProductFst P Q realGround)
    have hB := B.definable.preimage (universalProductSnd P Q realGround)
    apply ((hA.inter hB).inter (thickLiftRel_definable hX f a c hc j T k m)).congr
    intro z
    constructor
    · rintro ⟨⟨hx, hy⟩, h⟩
      let x : A := ⟨z.1, hx⟩
      let y : B := ⟨z.2, hy⟩
      change thickLiftRel hX f a c hc j T k m x.val y.val at h
      have he := thickLiftRel_unique hX f a c hc j T k m x
        (thickLiftRel_total hX f a c hc j T k m x).choose_spec h
      exact ⟨x, rfl, congrArg Subtype.val he⟩
    · rintro ⟨x, hx, hy⟩
      let y := (thickLiftRel_total hX f a c hc j T k m x).choose
      change y.val = z.2 at hy
      change (z.1 ∈ A.carrier ∧ z.2 ∈ B.carrier) ∧ thickLiftRel hX f a c hc j T k m z.1 z.2
      refine ⟨⟨hx ▸ x.property, hy ▸ y.property⟩, ?_⟩
      rw [← hx, ← hy]
      exact (thickLiftRel_total hX f a c hc j T k m x).choose_spec

/-- The thickened contraction retains the last field coordinate and appends its leading term to the lifted RV coordinates. -/
def thickLiftBijection :
    GammaGroundBijection (thickStratum hX f a c hc j T k m).A.domain
      (labelledLift (jointObject hX f a c hc j T k m)) where
  map := thickLiftMap hX f a c hc j T k m
  bijective := by
    constructor
    · intro x z h
      apply thickLiftRel_inj hX f a c hc j T k m (thickLiftMap hX f a c hc j T k m x)
      · exact (thickLiftRel_total hX f a c hc j T k m x).choose_spec
      · rw [h]
        exact (thickLiftRel_total hX f a c hc j T k m z).choose_spec
    · intro y
      obtain ⟨x, hx⟩ := thickLiftRel_surj hX f a c hc j T k m y
      exact ⟨x, thickLiftRel_unique hX f a c hc j T k m x
        (thickLiftRel_total hX f a c hc j T k m x).choose_spec hx⟩

/-- The value-map family and the last leading term characterize the joint structural map. -/
theorem jointObject_value_iff (u : (jointObject hX f a c hc j T k m).domain)
    (q : Fin (d + 1) → RV0U) :
    ((jointObject hX f a c hc j T k m).p u).val = q ↔
      q (Fin.last d) = u.val (Fin.last b) ∧
        Sum.elim (fun _ => (rv 𝕌 (tN ambient) * u.val (Fin.last b) ^ (m : ℕ)).val)
          (Sum.elim (rvValues (Fin.init u.val)) (rvValues (Fin.init q))) ∈
            valueFamily hX f a c hc j T k := by
  constructor
  · rintro rfl
    exact jointObject_value hX f a c hc j T k m u
  · intro h
    exact ((jointValue_existsUnique hX f a c hc j T k m u).choose_spec.2 q h).symm

/-- The thickened label is the residue block of the source tuple. -/
theorem thickStratum_label (x : (thickStratum hX f a c hc j T k m).A.domain) :
    ((thickStratum hX f a c hc j T k m).h x).val =
      x.val.2 ∘ Fin.natAdd (T.graph k).A.rvArity :=
  rfl

/-- The thickened contraction adjoins `w` and `rv w` to the image under the lift at `t w^m`. -/
theorem thickLiftBijection_coordinates (x : (thickStratum hX f a c hc j T k m).A.domain) :
    let y := ((thickLiftBijection hX f a c hc j T k m).map x).val
    let w := x.val.1 (Fin.last d)
    y.1 (Fin.last d) = w ∧ y.2 (Fin.last b) = rv 𝕌 w ∧
      Sum.elim (fun _ => (tN ambient * w ^ (m : ℕ)).val)
        (Sum.elim (mixedValues (Fin.init x.val.1, x.val.2))
          (mixedValues (Fin.init y.1, Fin.init y.2))) ∈ mapFamily hX f a c hc j T k := by
  have h := (thickLiftRel_total hX f a c hc j T k m x).choose_spec
  exact ⟨h.1.symm, h.2.1.symm, h.2.2⟩

/-- The thickened contraction preserves the residue label. -/
theorem thickLiftBijection_preserves_label (x : (thickStratum hX f a c hc j T k m).A.domain) :
    (jointObject hX f a c hc j T k m).label
        (labelledLiftProjection (jointObject hX f a c hc j T k m)
          ((thickLiftBijection hX f a c hc j T k m).map x)) =
      (thickStratum hX f a c hc j T k m).h x := by
  apply Subtype.ext
  rw [jointObject_label, thickStratum_label]
  exact transport_retains hX f a c hc j T k (thickParam hX f a c hc j T k m x.val)
    (thick_parameter_ne_zero x.property.1 m) (thickDomain_pos hX f a c hc j T k m x)
    (thickLiftBijection_coordinates hX f a c hc j T k m x).2.2


/-- The thickened stratum has the labelled integral of the joint leading-term object. -/
theorem integral_thickStratum :
    integral (thickStratum hX f a c hc j T k m) = labelledClass (jointObject hX f a c hc j T k m) := by
  let A := thickStratum hX f a c hc j T k m
  let B := jointObject hX f a c hc j T k m
  let F := thickLiftBijection hX f a c hc j T k m
  let P := singlePresentation A B (jointObject_totallyFinite hX f a c hc j T k m) F
    (thickLiftBijection_preserves_label hX f a c hc j T k m)
  rw [integral_eq P]
  simp [P, A, B, Presentation.cls, singlePresentation]

end Thickening

end MotivicDuality.Section7
