import MotivicDualitySection2.RelativeRES
import MotivicDualitySection2.LabelledSpreading
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundBijectionProducts
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundBijectionRestrictions
import FubiniTheorems.Comparison.RESGroundTransfer
import FubiniTheorems.Comparison.RESValueBoundDefinability
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVFiniteValueFibres
import FubiniTheorems.Prerequisites.Grothendieck.ResidueGammaClosureInvariant
import «section 6».PaddedMeasuredRVObjects

/-! # Spreading absolute RES classes to germs of labelled families -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace MotivicDuality.Section2.Labelled

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section7
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section8.Closed (ambient)
open RVMeasuredCharts Section3RVCodeBridge
open IntegrationInACVF.Section6

variable {e : ℕ} {Λ : ResidueLabels e}

private def paddedVolume {n : ℕ} (A : Labels n) (m : ℕ) :
    GammaGroundMap A (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (n + m))) :=
  GammaGroundMap.ofGlobal _ _
    ((DiamondIntegral.Section6.rvPadOnesMap S_base.real n m).comp
      (cleanRVMap (DefSet.univ (rawRVSpace n) S_base.real))) (fun _ => Set.mem_univ _)

private theorem paddedVolume_finite {n : ℕ} (A : Labels n) (m : ℕ) :
    (paddedVolume A m).FiniteFibres := by
  intro y
  let U := DefSet.univ (rawRVSpace n) S_base.real
  let incl : A → U := fun x => ⟨x.val, Set.mem_univ _⟩
  have hinj : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (fun z : U => z.val) h)
  have hfin := (Map.finiteFibres_of_injective
    (DiamondIntegral.Section6.rvPadOnesMap_injective (M := 𝕌) S_base.real n m)).comp
      (cleanRVMap_finite U)
  exact (hfin ⟨y.val, Set.mem_univ _⟩).preimage hinj.injOn

private theorem paddedVolume_nonzero {n : ℕ} (A : Labels n) (m : ℕ) (x : A) (i : Fin (n + m)) :
    ((paddedVolume A m x).val i).val ≠ iRVZero := by
  change ((productTuple (cleanRV x.val) (fun _ : Fin m => (1 : RV0U)) i)).val ≠ iRVZero
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)).surjective i
  cases j with
  | inl j =>
    change (productTuple (cleanRV x.val) (fun _ : Fin m => (1 : RV0U)) (productLeft n m j)).val ≠ _
    rw [productTuple_left]
    exact cleanRV_nonzero x.val j
  | inr j =>
    change (productTuple (cleanRV x.val) (fun _ : Fin m => (1 : RV0U)) (productRight n m j)).val ≠ _
    rw [productTuple_right]
    exact (DiamondIntegral.Section6.rv_nonzero_code_iff _).mpr one_ne_zero

private def resAsRV (X : LabelledRESSet Λ) (m k : ℕ) (h : X.arity + m = k) :
    LabelledRVObject Λ.toGammaGroundDefSet k where
  arity := X.arity
  domain := X.domain
  label := X.label
  p := h ▸ paddedVolume X.domain m
  nonzero := by
    subst k
    exact paddedVolume_nonzero _ _
  fibre_finite := by
    subst k
    intro _ y
    exact (paddedVolume_finite X.domain m ⟨y, Set.mem_univ _⟩).subset
      (fun _ hu => Subtype.ext hu.2)

/-- The fibre of a labelled RES set, viewed over the ground with the label adjoined. -/
def resRow (r : Λ) (X : LabelledRESSet Λ) :
    GammaGroundRESObject ambient.hc (Br r.val) X.arity :=
  ⟨row r (resAsRV X 0 X.arity rfl), by
    apply X.finite_value_patterns.subset
    rintro _ ⟨x, ⟨u, rfl, _⟩, rfl⟩
    exact ⟨u, rfl⟩⟩

private theorem mem_resRow (r : Λ) (X : LabelledRESSet Λ) (x : Fin X.arity → RV0U) :
    x ∈ (resRow r X).obj.domain.carrier ↔ ∃ u : X.domain, u.val = x ∧ X.label u = r :=
  Iff.rfl

private theorem resRow_subset (r : Λ) (X : LabelledRESSet Λ) :
    (resRow r X).obj.domain.carrier ⊆ X.domain.carrier := by
  rintro _ ⟨u, rfl, _⟩
  exact u.property

private def resRow_cut (r : Λ) (D : Labels e) (hr : r.val ∈ D.carrier) (X : LabelledRESSet Λ) :
    GammaGroundBijection (resRow r (RelRES.cutObj D X)).obj.domain (resRow r X).obj.domain := by
  apply GammaGroundBijection.ofCarrierEq
  ext x
  rw [mem_resRow, mem_resRow]
  constructor
  · rintro ⟨u, rfl, hu⟩
    exact ⟨⟨u.val, X.label.preimage_subset D u.property⟩, rfl, hu⟩
  · rintro ⟨u, rfl, hu⟩
    exact ⟨⟨u.val, ⟨u, rfl, hu.symm ▸ hr⟩⟩, rfl, hu⟩

/-- A bijection of RES fibres extends to a labelled isomorphism on a definable neighbourhood. -/
theorem spread_res_iso (r : Λ) (X Y : LabelledRESSet Λ)
    (f : GammaGroundBijection (resRow r X).obj.domain (resRow r Y).obj.domain) :
    ∃ D : Labels e, r.val ∈ D.carrier ∧ Nonempty (LabelledRESIso (RelRES.cutObj D X) (RelRES.cutObj D Y)) := by
  let k := max X.arity Y.arity
  let U := resAsRV X (k - X.arity) k (Nat.add_sub_of_le (le_max_left _ _))
  let V := resAsRV Y (k - Y.arity) k (Nat.add_sub_of_le (le_max_right _ _))
  obtain ⟨D, hr, ⟨F⟩⟩ := spread_iso r U V f
  exact ⟨D, hr, ⟨⟨F.bij, F.map_label⟩⟩⟩

/-- Families with definably bijective fibres at the label have the same germ there. -/
theorem germ_class_eq_of_row_iso (r : Λ) (X Y : LabelledRESSet Λ)
    (f : GammaGroundBijection (resRow r X).obj.domain (resRow r Y).obj.domain) :
    RelRES.germ r (RelRES.classOf X) = RelRES.germ r (RelRES.classOf Y) := by
  obtain ⟨D, hr, ⟨F⟩⟩ := spread_res_iso r X Y f
  rw [← RelRES.germ_cut r D hr (RelRES.classOf X),
    ← RelRES.germ_cut r D hr (RelRES.classOf Y), RelRES.cut_class, RelRES.cut_class, RelRES.class_iso F]

private theorem mem_resRow_restrict (r : Λ) (X : LabelledRESSet Λ)
    (A : Labels X.arity) (hA : A.carrier ⊆ X.domain.carrier) (x : Fin X.arity → RV0U) :
    x ∈ (resRow r (X.restrict A hA)).obj.domain.carrier ↔
      x ∈ (resRow r X).obj.domain.carrier ∧ x ∈ A.carrier := by
  rw [mem_resRow, mem_resRow]
  constructor
  · rintro ⟨u, rfl, hu⟩
    exact ⟨⟨⟨u.val, hA u.property⟩, rfl, hu⟩, u.property⟩
  · rintro ⟨⟨u, rfl, hu⟩, hx⟩
    exact ⟨⟨u.val, hx⟩, rfl, hu⟩

private def resRow_unit (r : Λ) :
    GammaGroundBijection (resRow r (LabelledRESSet.unit Λ)).obj.domain
      (Section3RVChartBridge.nativeRES ambient.hc (RESChartRing.unit (Br r.val))).obj.domain := by
  let A := (resRow r (LabelledRESSet.unit Λ)).obj.domain
  let C := (GammaGroundRVObject.unit ambient.hc (Br r.val)).domain
  let f : GammaGroundMap A C := GammaGroundMap.ofGlobal _ _ (rvSelectCoordinates Fin.elim0 _) (fun _ => Set.mem_univ _)
  have hu (u : A) : u.val = r.val := by
    obtain ⟨z, hzu, hz⟩ := (mem_resRow r (LabelledRESSet.unit Λ) u.val).mp u.property
    exact hzu.symm.trans (congrArg Subtype.val hz)
  refine Section3RVBasicClasses.nativeUnitIso.symm.comp ⟨f, ?_, ?_⟩
  · intro u v _
    exact Subtype.ext ((hu u).trans (hu v).symm)
  · intro y
    exact ⟨⟨r.val, ⟨r, rfl, rfl⟩⟩, Subtype.ext (funext fun i => i.elim0)⟩

private def resRow_empty (r : Λ) {k : ℕ} (a : RESChart (Br r.val) k) (ha : a.domain = ∅) :
    GammaGroundBijection (resRow r (LabelledRESSet.empty Λ)).obj.domain
      (Section3RVChartBridge.nativeRES ambient.hc a).obj.domain :=
  Section3RVBasicClasses.emptyBijection _ _
    (fun u => resRow_subset r (LabelledRESSet.empty Λ) u.property)
    (fun u => by
      have h : rvValues u.val ∈ a.domain := u.property
      rw [ha] at h
      exact h)

private theorem gamma_descends (r : Λ) (γ : GammaU)
    (hγ : GammaDefinableClosureAtBase (Br r.val) γ) :
    GammaDefinableClosureAtBase S_base γ := by
  let R : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) e) :=
    ⟨{u | (fun i => (u i : RV0U)) ∈ Λ.carrier},
      Λ.definable.preimage (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace e) S_base.real))⟩
  have hR : (rvUnitTupleValues '' R.carrier).Finite := by
    apply (Set.finite_singleton (fun _ : Fin e => (1 : GammaU))).subset
    rintro _ ⟨u, hu, rfl⟩
    apply Set.mem_singleton_iff.mpr
    funext i
    exact Subtype.ext (Λ.value_one _ hu i)
  have hn (i : Fin e) : r.val i ≠ 0 := by
    intro hz
    exact (1 : GammaU).property ((Λ.value_one r.val r.property i).symm.trans
      ((Values.vrv_eq_infinity_iff _).mpr
        ((congrArg Subtype.val hz).trans RVOperations.zero_val)))
  let u : R := ⟨fun i => Units.mk0 (r.val i) (hn i), r.property⟩
  exact (gammaGroundRVUnit_residue_gamma_closure_iff ambient.G.uncountable.le
    ambient.G.saturated ambient.G.model00 small_S.1 R hR u γ).mp hγ

private def rawRESCoordinate {B : Base (M := 𝕌)}
    {a : ℕ} (A : GammaGroundDefSet ambient.hc B (rawRVSpace a)) (i : Fin a) :
    GammaGroundDefSet ambient.hc B (rawRVUnitSpace 1) :=
  gammaGroundRVUnitSetOfBase _ ((rawDomain_definable A).image_real (fun _ : Fin 1 => i))

private theorem mem_rawRESCoordinate {B : Base (M := 𝕌)}
    {a : ℕ} (A : GammaGroundDefSet ambient.hc B (rawRVSpace a)) (i : Fin a)
    (u : (rawRVUnitSpace (M := 𝕌) 1).Carrier) :
    u ∈ (rawRESCoordinate A i).carrier ↔
      ∃ x ∈ A.carrier, (u 0).val.val = (x i).val := by
  change rvUnitValues u ∈ (fun z => z ∘ (fun _ : Fin 1 => i)) '' rawDomain A ↔ _
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, hz⟩
    exact ⟨x, hx, (congrFun hz 0).symm⟩
  · rintro ⟨x, hx, he⟩
    refine ⟨rvValues x, ⟨x, hx, rfl⟩, ?_⟩
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact he.symm

private theorem resValue_definable {B : Base (M := 𝕌)} {a : ℕ}
    (A : GammaGroundDefSet ambient.hc B (rawRVSpace a)) (i : Fin a)
    (hf : ((fun x => Values.vrv (x i)) '' A.carrier).Finite) (γ : GammaU)
    (hγ : γ.val ∈ (fun x => Values.vrv (x i)) '' A.carrier) :
    GammaDefinableClosureAtBase B γ := by
  let R := rawRESCoordinate A i
  let v := GammaGroundMap.ofGlobal R (GammaGroundDefSet.univ ambient.hc B
    ((volumeGammaSpace ambient.hc).power (Fin 1))) (rvUnitGammaMap ambient.hc B.real 1)
    (fun _ => Set.mem_univ _)
  have hvals : v.image.carrier ⊆ (fun δ : Fin 1 → GammaU => (δ 0).val) ⁻¹'
      ((fun x => Values.vrv (x i)) '' A.carrier) := by
    rintro δ ⟨u, rfl⟩
    obtain ⟨x, hx, he⟩ := (mem_rawRESCoordinate A i u.val).mp u.property
    exact ⟨x, hx, congrArg Values.vrv (Subtype.ext he.symm)⟩
  have hinj : Function.Injective (fun δ : Fin 1 → GammaU => (δ 0).val) := by
    intro δ ε h
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    simpa only [hj] using Subtype.ext h
  obtain ⟨x, hx, he⟩ := hγ
  have hzero : x i ≠ 0 := by
    intro hi
    apply γ.property
    rw [← he]
    exact (Values.vrv_eq_infinity_iff _).mpr ((congrArg Subtype.val hi).trans RVOperations.zero_val)
  let u : R := ⟨fun _ => Units.mk0 (x i) hzero,
    (mem_rawRESCoordinate A i _).mpr ⟨x, hx, rfl⟩⟩
  have hgamma : (v u).val 0 = γ := Subtype.ext he
  rw [← hgamma]
  exact gammaGroundGamma_finite_tuple_point_definable v.image
    ((hf.preimage hinj.injOn).subset hvals) (v u).val ⟨u, rfl⟩ 0

private theorem resValueFibre_definable (δ : Values.GammaTop (M := 𝕌))
    (hδ : ∀ h : δ ≠ Values.infinity, GammaDefinableClosureAtBase S_base ⟨δ, h⟩) :
    GammaGroundDefinable ambient.hc S_base (rawRVSpace 1)
      {x : Fin 1 → RV0U | Values.vrv (x 0) = δ} := by
  by_cases h : δ = Values.infinity
  · subst δ
    let Z : GammaGroundDefSet ambient.hc S_base (rawRVSpace 1) :=
      GammaGroundDefSet.ofReal (rvZeroPattern S_base.real Set.univ)
    apply Z.definable.congr
    intro x
    change (∀ i, (x i).val = iRVZero ↔ i ∈ (Set.univ : Set (Fin 1))) ↔
      Values.vrv (x 0) = Values.infinity
    rw [Values.vrv_eq_infinity_iff]
    constructor
    · exact fun hx => (hx 0).mpr (Set.mem_univ _)
    · intro hx i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp [hx]
  · exact (valueFibre ⟨δ, h⟩ (hδ h)).definable.congr (mem_valueFibre ⟨δ, h⟩ (hδ h))

private theorem spread_res_uncut (r : Λ) {k : ℕ} (a : RESChart (Br r.val) k) :
    ∃ (X : LabelledRESSet Λ) (D : Labels e), r.val ∈ D.carrier ∧
      Nonempty (GammaGroundBijection (resRow r X).obj.domain
        (Section3RVChartBridge.nativeRES ambient.hc a).obj.domain) := by
  obtain ⟨F, hr, hF⟩ := res_set_schema_at_parameter ambient.hc S_base (fun _ => .rv)
    (rvValues r.val) (fun i => (r.val i).property) a
  let A := (Section3RVChartBridge.nativeRES ambient.hc a).obj.domain
  let Q (i : Fin a.arity) := (fun x : Fin a.arity → RV0U => Values.vrv (x i)) '' A.carrier
  have hQ (i : Fin a.arity) : (Q i).Finite :=
    (((Section3RVChartBridge.nativeRES ambient.hc a).property).image (fun γ => γ i)).subset
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
  let Coord (i : Fin a.arity) (u : Fin (e + a.arity) → RV0U) :=
    Values.vrv (u (Fin.natAdd e i))
  -- The finite set of values at the chosen label descends to the ground.
  have hguard (i : Fin a.arity) : GammaGroundDefinable ambient.hc S_base
      (rawRVSpace (e + a.arity)) {u | Coord i u ∈ Q i} := by
    let : Finite (Q i) := (hQ i).to_subtype
    have hpieces (δ : Q i) : GammaGroundDefinable ambient.hc S_base
        (rawRVSpace (e + a.arity)) {u | Coord i u = δ.val} :=
      (resValueFibre_definable δ.val (fun h =>
        gamma_descends r ⟨δ.val, h⟩ (resValue_definable A i (hQ i) _ δ.property))).preimage
          (rvSelectCoordinates (fun _ => Fin.natAdd e i) _)
    exact (GammaGroundDefinable.iUnion hpieces).congr (fun u => by
      change (u ∈ ⋃ δ : Q i, {u | Coord i u = δ.val}) ↔ Coord i u ∈ Q i
      rw [Set.mem_iUnion]
      exact ⟨fun ⟨δ, h⟩ => (show Coord i u = δ.val from h) ▸ δ.property,
        fun h => ⟨⟨Coord i u, h⟩, rfl⟩⟩)
  let Box : GammaGroundDefSet ambient.hc S_base (rawRVSpace (e + a.arity)) :=
    ⟨{u | ∀ i, Coord i u ∈ Q i}, (GammaGroundDefinable.iInter hguard).congr
      (fun u => Set.mem_iInter)⟩
  let D := Λ.toGammaGroundDefSet.inter (ofRaw _ (F.valid_definable ambient.hc))
  have hrD : r.val ∈ D.carrier := ⟨r.property, hr⟩
  let T := originalRVTotalFamily D F.domain
  have hprefix (u : T.inter Box) : u.val ∘ Fin.castAdd a.arity ∈ Λ.carrier :=
    (((originalRVTotalFamily_mem D F.domain u.val).mp u.property.1).1).1
  let X : LabelledRESSet Λ :=
    { arity := e + a.arity
      domain := T.inter Box
      label := GammaGroundMap.ofGlobal _ _ (rvSelectCoordinates (Fin.castAdd a.arity) _) hprefix
      finite_values := by
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · exact (Set.finite_singleton 1).subset (by
            rintro _ ⟨u, hu, rfl⟩
            exact Λ.value_one _ (hprefix ⟨u, hu⟩) j)
        · exact (hQ j).subset (by
            rintro _ ⟨u, hu, rfl⟩
            exact hu.2 j) }
  have hrow (u : (resRow r X).obj.domain) : u.val ∘ Fin.castAdd a.arity = r.val := by
    obtain ⟨v, hv, hl⟩ := u.property
    exact hv ▸ congrArg Subtype.val hl
  have hsuffix (u : (resRow r X).obj.domain) : u.val ∘ Fin.natAdd e ∈ A.carrier := by
    obtain ⟨v, hv, _⟩ := u.property
    have hT : rvValues u.val ∈ F.domain.val :=
      hv ▸ ((originalRVTotalFamily_mem D F.domain v.val).mp v.property.1).2
    have hp := congrArg rvValues (hrow u)
    change rvValues u.val ∘ Fin.castAdd a.arity = rvValues r.val at hp
    change rvValues (u.val ∘ Fin.natAdd e) ∈ a.domain
    rw [← hF]
    change Fin.append (rvValues r.val) (rvValues u.val ∘ Fin.natAdd e) ∈ F.domain.val
    have he : Fin.append (rvValues r.val) (rvValues u.val ∘ Fin.natAdd e) = rvValues u.val :=
      (congrArg (fun z => Fin.append z (rvValues u.val ∘ Fin.natAdd e)) hp.symm).trans
        Fin.append_castAdd_natAdd
    exact he.symm ▸ hT
  let f := GammaGroundMap.ofGlobal (resRow r X).obj.domain A
    (rvSelectCoordinates (Fin.natAdd e) _) hsuffix
  refine ⟨X, D, hrD, ⟨⟨f, ?_, ?_⟩⟩⟩
  · intro u v h
    apply Subtype.ext
    have hs : u.val ∘ Fin.natAdd e = v.val ∘ Fin.natAdd e := congrArg Subtype.val h
    calc
      u.val = Fin.append (u.val ∘ Fin.castAdd a.arity) (u.val ∘ Fin.natAdd e) :=
        Fin.append_castAdd_natAdd.symm
      _ = Fin.append (v.val ∘ Fin.castAdd a.arity) (v.val ∘ Fin.natAdd e) := by
        rw [hrow u, hrow v, hs]
      _ = v.val := Fin.append_castAdd_natAdd
  · intro z
    have hz : Fin.append (rvValues r.val) (rvValues z.val) ∈ F.domain.val :=
      (Set.ext_iff.mp hF _).mpr z.property
    let u : X.domain := ⟨Fin.append r.val z.val,
      (originalRVTotalFamily_append_mem D F.domain _ _).mpr ⟨hrD, hz⟩, fun j => by
        change Values.vrv (Fin.append r.val z.val (Fin.natAdd e j)) ∈ Q j
        rw [Fin.append_right]
        exact ⟨z.val, z.property, rfl⟩⟩
    have hlu : X.label u = r := Subtype.ext (funext (Fin.append_left _ _))
    exact ⟨⟨u.val, ⟨u, rfl, hlu⟩⟩, Subtype.ext (funext (Fin.append_right _ _))⟩

/-- A chart over the ground with the label adjoined is the fibre of a labelled RES family. -/
theorem spread_res (r : Λ) {k : ℕ} (a : RESChart (Br r.val) k) :
    ∃ (X : LabelledRESSet Λ) (D : Labels e), r.val ∈ D.carrier ∧
      Nonempty (GammaGroundBijection (resRow r (RelRES.cutObj D X)).obj.domain
        (Section3RVChartBridge.nativeRES ambient.hc a).obj.domain) := by
  obtain ⟨X, D, hr, ⟨f⟩⟩ := spread_res_uncut r a
  exact ⟨X, D, hr, ⟨f.comp (resRow_cut r D hr X)⟩⟩

private def row_constant (r : Λ) {a : ℕ} (A : Labels a)
    (hA : ∀ i : Fin a, ((fun x : Fin a → RV0U => Values.vrv (x i)) '' A.carrier).Finite) :
    GammaGroundBijection (resRow r (LabelledRESSet.constant Λ A hA)).obj.domain
      (A.monoReal (T := (Br r.val).real) Set.subset_union_left) := by
  let X := LabelledRESSet.constant Λ A hA
  let P := gammaGroundRVPackBijection A Λ.toGammaGroundDefSet
  have label_pack (u : A.prod Λ.toGammaGroundDefSet) : (X.label (P.map u)).val = u.val.2 := by
    change (gammaGroundRVUnpack A Λ.toGammaGroundDefSet (P.map u)).val.2 = u.val.2
    exact congrArg (fun v : A.prod Λ.toGammaGroundDefSet => v.val.2)
      (P.map.inverse_apply P.bijective u)
  have row_repr (x : (resRow r X).obj.domain) :
      ∃ v ∈ A.carrier, x.val = Fin.append v r.val := by
    obtain ⟨u, hu, hr⟩ := (mem_resRow r X x.val).mp x.property
    obtain ⟨w, hw⟩ := P.bijective.surjective u
    have hlabel : w.val.2 = r.val := (label_pack w).symm.trans (congrArg Subtype.val (hw ▸ hr))
    refine ⟨w.val.1, w.property.1, ?_⟩
    calc
      x.val = u.val := hu.symm
      _ = (P.map w).val := congrArg Subtype.val hw.symm
      _ = Fin.append w.val.1 w.val.2 := rfl
      _ = Fin.append w.val.1 r.val := congrArg (Fin.append w.val.1) hlabel
  let f := GammaGroundMap.ofGlobal ((resRow r X).obj.domain)
    (A.monoReal (T := (Br r.val).real) Set.subset_union_left)
    (rvSelectCoordinates (Fin.castAdd e) _) (fun x => by
      obtain ⟨v, hv, hx⟩ := row_repr x
      change x.val ∘ Fin.castAdd e ∈ A.carrier
      have hp : Fin.append v r.val ∘ Fin.castAdd e = v := funext (Fin.append_left _ _)
      rwa [hx, hp])
  refine ⟨f, ?_, ?_⟩
  · intro x y h
    obtain ⟨v, _, hx⟩ := row_repr x
    obtain ⟨w, _, hy⟩ := row_repr y
    have hv : v = w := by
      have he := congrArg Subtype.val h
      change x.val ∘ Fin.castAdd e = y.val ∘ Fin.castAdd e at he
      rw [hx, hy] at he
      funext i
      simpa only [Function.comp_apply, Fin.append_left] using congrFun he i
    exact Subtype.ext (hx.trans (hv ▸ hy.symm))
  · intro v
    let w : A.prod Λ.toGammaGroundDefSet := ⟨(v.val, r.val), v.property, r.property⟩
    have hr : X.label (P.map w) = r := Subtype.ext (label_pack w)
    let x : (resRow r X).obj.domain := ⟨(P.map w).val, (mem_resRow r X _).mpr
      ⟨P.map w, rfl, hr⟩⟩
    refine ⟨x, Subtype.ext ?_⟩
    change Fin.append v.val r.val ∘ Fin.castAdd e = v.val
    exact funext (Fin.append_left _ _)

private def resRow_mul (r : Λ) (X Y : LabelledRESSet Λ) :
    GammaGroundBijection (resRow r (X.mul Y)).obj.domain
      (gammaGroundRVProductDomain (resRow r X).obj.domain (resRow r Y).obj.domain) := by
  apply GammaGroundBijection.ofCarrierEq
  ext z
  rw [mem_resRow, mem_gammaGroundRVProductDomain]
  constructor
  · rintro ⟨v, rfl, hv⟩
    let x := X.mulFst Y v
    let y := X.mulSnd Y v
    have hx : x.val ∈ (resRow r X).obj.domain.carrier :=
      (mem_resRow r X x.val).mpr ⟨x, rfl, hv⟩
    have hy : y.val ∈ (resRow r Y).obj.domain.carrier :=
      (mem_resRow r Y y.val).mpr ⟨y, rfl, (X.mul_label_eq Y v).symm.trans hv⟩
    refine ⟨x.val, hx, y.val, hy, ?_⟩
    let p := gammaGroundRVPackBijection X.domain Y.domain
    exact congrArg Subtype.val (p.map.apply_inverse p.bijective ⟨v.val, by
      obtain ⟨w, hw, _⟩ := v.property
      exact hw ▸ w.property⟩)
  · rintro ⟨_, hx, _, hy, rfl⟩
    obtain ⟨x, rfl, hxr⟩ := (mem_resRow r X _).mp hx
    obtain ⟨y, rfl, hyr⟩ := (mem_resRow r Y _).mp hy
    let p := gammaGroundRVPackBijection X.domain Y.domain
    let w : X.domain.prod Y.domain := ⟨(x.val, y.val), x.property, y.property⟩
    have hw := p.map.inverse_apply p.bijective w
    have hp : (p.map w).val ∈ (X.mul Y).domain.carrier := by
      refine ⟨p.map w, rfl, ?_⟩
      change (X.label (GammaGroundMap.prodFst _ _ (p.symm.map (p.map w)))).val =
        (Y.label (GammaGroundMap.prodSnd _ _ (p.symm.map (p.map w)))).val
      rw [show p.symm.map (p.map w) = w from hw]
      exact congrArg Subtype.val (hxr.trans hyr.symm)
    refine ⟨⟨(p.map w).val, hp⟩, rfl, ?_⟩
    change X.label (GammaGroundMap.prodFst _ _ (p.symm.map (p.map w))) = r
    rw [show p.symm.map (p.map w) = w from hw]
    exact hxr

private def chartFamily (r : Λ) {k : ℕ} (a : RESChart (Br r.val) k) : LabelledRESSet Λ :=
  Classical.choose (spread_res_uncut r a)

private def chartFamily_bij (r : Λ) {k : ℕ} (a : RESChart (Br r.val) k) :
    GammaGroundBijection (resRow r (chartFamily r a)).obj.domain
      (Section3RVChartBridge.nativeRES ambient.hc a).obj.domain :=
  Classical.choice (by
    obtain ⟨_, _, hf⟩ := Classical.choose_spec (spread_res_uncut r a)
    exact hf)

private def chartGerm (r : Λ) {k : ℕ} (a : RESChart (Br r.val) k) : RelRES.Germ r :=
  RelRES.germ r (RelRES.classOf (chartFamily r a))

private theorem chartGerm_eq (r : Λ) {k : ℕ} (a : RESChart (Br r.val) k) (X : LabelledRESSet Λ)
    (f : GammaGroundBijection (resRow r X).obj.domain
      (Section3RVChartBridge.nativeRES ambient.hc a).obj.domain) :
    chartGerm r a = RelRES.germ r (RelRES.classOf X) :=
  germ_class_eq_of_row_iso r _ X (f.symm.comp (chartFamily_bij r a))

private theorem chartGerm_iso (r : Λ) {k l : ℕ} (a : RESChart (Br r.val) k)
    (b : RESChart (Br r.val) l) (F : RVUnderlyingIsomorphisms.Iso a.toChart b.toChart) :
    chartGerm r a = chartGerm r b := by
  let G := bijectionOfRaw (hc := ambient.hc) a.domain b.domain a.domain_definable b.domain_definable
    F.extension F.extension_graph F.extension_bijOn
  exact chartGerm_eq r a (chartFamily r b) (G.symm.comp (chartFamily_bij r b))

private theorem chartGerm_product (r : Λ) {k l : ℕ} (a : RESChart (Br r.val) k)
    (b : RESChart (Br r.val) l) :
    chartGerm r (RVMeasuredProductProperties.resProduct a b) = chartGerm r a * chartGerm r b := by
  let X := chartFamily r a
  let Y := chartFamily r b
  let A := (Section3RVChartBridge.nativeRES ambient.hc a).obj.domain
  let B := (Section3RVChartBridge.nativeRES ambient.hc b).obj.domain
  let F := (gammaGroundRVPackBijection B A).comp ((chartFamily_bij r b).prodMap (chartFamily_bij r a))
  let G := F.comp ((gammaGroundRVPackBijection (resRow r Y).obj.domain (resRow r X).obj.domain).symm.comp
    (resRow_mul r Y X))
  rw [chartGerm_eq r (RVMeasuredProductProperties.resProduct a b) (Y.mul X)
      ((Section3RVBasicClasses.nativeProductIso a.toChart b.toChart).comp G), RelRES.class_mul, map_mul]
  exact mul_comm _ _

open RVChartRestrictions RVAdmissibleFamilies in
private def chartGermCutInvariant (r : Λ) :
    RVAdmissibleRestrictionInvariants.Ordinary (res (Br r.val)) (RelRES.Germ r) where
  value _ a ha := chartGerm r ⟨a, ha⟩
  iso _ a b ha hb F := chartGerm_iso r ⟨a, ha⟩ ⟨b, hb⟩ (RVUnderlyingIsomorphisms.ofFixed F)
  partition := by
    intro n k a ha I hI
    let V : RESChart (Br r.val) k := ⟨a.toChart, ha⟩
    let A : RESChart (Br r.val) k := ⟨(inside a I hI).toChart,
      (res (Br r.val)).inside_good a I hI ha⟩
    let B : RESChart (Br r.val) k := ⟨(outside a I hI).toChart,
      (res (Br r.val)).outside_good a I hI ha⟩
    let X := chartFamily r V
    let f := chartFamily_bij r V
    let C := (Section3RVChartBridge.nativeRES ambient.hc V).obj.domain
    let D := ofRaw (hc := ambient.hc) (a.domain ∩ I) (a.domain_definable.inter hI)
    have hD : D.carrier ⊆ C.carrier := fun _ hx => hx.1
    let T := f.map.preimage D
    have hT := f.map.preimage_subset D
    obtain ⟨Y, hY, hYrow⟩ := spread_cut r (resAsRV X 0 X.arity rfl) T hT
    change (resRow r (X.restrict Y hY)).obj.domain.carrier = T.carrier at hYrow
    have memPreimage (E : GammaGroundDefSet ambient.hc (Br r.val) (rawRVSpace n))
        (z : (resRow r X).obj.domain) :
        z.val ∈ (f.inverseImage E).carrier ↔ (f.map z).val ∈ E.carrier := by
      constructor
      · rintro ⟨w, hw, hm⟩
        have he : w = z := Subtype.ext hw
        exact he ▸ hm
      · intro h
        exact ⟨z, rfl, h⟩
    have hmem (z : (resRow r X).obj.domain) : z.val ∈ Y.carrier ↔ (f.map z).val ∈ D.carrier := by
      calc
        z.val ∈ Y.carrier ↔ z.val ∈ (resRow r (X.restrict Y hY)).obj.domain.carrier :=
          ((mem_resRow_restrict r X Y hY z.val).trans (and_iff_right z.property)).symm
        _ ↔ z.val ∈ T.carrier := by rw [hYrow]
        _ ↔ (f.map z).val ∈ D.carrier := memPreimage D z
    let W := X.domain.sdiff Y
    have hW : W.carrier ⊆ X.domain.carrier := fun _ hx => hx.1
    let E := C.sdiff D
    have hE : E.carrier ⊆ C.carrier := fun _ hx => hx.1
    have hWrow : (resRow r (X.restrict W hW)).obj.domain.carrier = (f.inverseImage E).carrier := by
      ext u
      rw [mem_resRow_restrict]
      constructor
      · intro ⟨hu, hw⟩
        let z : (resRow r X).obj.domain := ⟨u, hu⟩
        exact (memPreimage E z).mpr ⟨(f.map z).property, fun hd => hw.2 ((hmem z).mpr hd)⟩
      · intro he
        have hu := f.inverseImage_subset E he
        let z : (resRow r X).obj.domain := ⟨u, hu⟩
        exact ⟨hu, resRow_subset r X hu, fun hy => ((memPreimage E z).mp he).2 ((hmem z).mp hy)⟩
    have fA : GammaGroundBijection (resRow r (X.restrict Y hY)).obj.domain
        (Section3RVChartBridge.nativeRES ambient.hc A).obj.domain :=
      (Section3RVRestrictionBridge.nativeRestrictionIso a.toChart (a.domain ∩ I)
        (a.domain_definable.inter hI) (fun _ hx => hx.1)).comp
        ((f.restrictTarget D hD).comp (GammaGroundBijection.ofCarrierEq hYrow))
    have fB : GammaGroundBijection (resRow r (X.restrict W hW)).obj.domain
        (Section3RVChartBridge.nativeRES ambient.hc B).obj.domain :=
      (Section3RVClassCuts.complementIso a I hI).comp
        ((f.restrictTarget E hE).comp (GammaGroundBijection.ofCarrierEq hWrow))
    change chartGerm r V = chartGerm r B + chartGerm r A
    rw [chartGerm_eq r V X f, chartGerm_eq r A (X.restrict Y hY) fA,
      chartGerm_eq r B (X.restrict W hW) fB, add_comm, ← map_add, RelRES.class_scissor]

private theorem chartGerm_scissor (r : Λ) {k : ℕ} (a b c d : RESChart (Br r.val) k)
    (h : RVForgetScissors.Scissor a.toChart b.toChart c.toChart d.toChart) :
    chartGerm r c + chartGerm r d = chartGerm r a + chartGerm r b :=
  RVAdmissibleRestrictionInvariants.ordinary_scissor (RVAdmissibleFamilies.res (Br r.val))
    (chartGermCutInvariant r) a.toChart b.toChart c.toChart d.toChart
    a.finite_values b.finite_values c.finite_values d.finite_values h

private def spreadingInvariant (r : Λ) : RESOrdinaryRing.Invariant (Br r.val) (RelRES.Germ r) where
  value _ a := chartGerm r a
  unit := by
    rw [chartGerm_eq r _ (LabelledRESSet.unit Λ) (resRow_unit r), RelRES.class_one, map_one]
  product _ _ a b := chartGerm_product r a b
  iso _ a b F := chartGerm_iso r a b (RVUnderlyingIsomorphisms.ofFixed F)
  empty _ a ha := by
    rw [chartGerm_eq r a (LabelledRESSet.empty Λ) (resRow_empty r a ha),
      RelRES.class_empty_family, map_zero]
  scissor _ a b c d h := chartGerm_scissor r a b c d h

/-- Spread ordinary RES classes to germs by choosing a family for each chart. -/
def ThetaOrdinary (r : Λ) : RESOrdinaryRing.Ring (Br r.val) →+* RelRES.Germ r :=
  RESOrdinaryRing.lift (Br r.val) (spreadingInvariant r)

/-- An ordinary chart maps to the germ of any family with a bijective row. -/
theorem ThetaOrdinary_class (r : Λ) {k : ℕ} (a : RESChart (Br r.val) k) (X : LabelledRESSet Λ)
    (f : GammaGroundBijection (resRow r X).obj.domain
      (Section3RVChartBridge.nativeRES ambient.hc a).obj.domain) :
    ThetaOrdinary r (RESOrdinaryRing.objectClass a) = RelRES.germ r (RelRES.classOf X) :=
  (RESOrdinaryRing.lift_objectClass _ (spreadingInvariant r) a).trans (chartGerm_eq r a X f)

private theorem ThetaOrdinary_iso (r : Λ) {k l : ℕ} (a : RESChart (Br r.val) k)
    (b : RESChart (Br r.val) l) (F : RVUnderlyingIsomorphisms.Iso a.toChart b.toChart) :
    ThetaOrdinary r (RESOrdinaryRing.objectClass a) = ThetaOrdinary r (RESOrdinaryRing.objectClass b) :=
  (RESOrdinaryRing.lift_objectClass _ (spreadingInvariant r) a).trans
    ((chartGerm_iso r a b F).trans (RESOrdinaryRing.lift_objectClass _ (spreadingInvariant r) b).symm)

private theorem thetaOrdinary_fibre (r : Λ) (γ : GammaU)
    (hγ : GammaDefinableClosureAtBase (Br r.val) γ) :
    ThetaOrdinary r (RESOrdinaryRing.objectClass
      (RESFibreObjects.fibre (Br r.val) γ 1 hγ
        (GammaGroupNames.one_definable_base (Br r.val)))) =
      ThetaOrdinary r (RESOrdinaryRing.objectClass (RESFibreObjects.torus (Br r.val))) := by
  let η := gamma_descends r γ hγ
  let η₁ := GammaGroupNames.one_definable_base S_base
  let A := valueFibre γ η
  let A₁ := valueFibre 1 η₁
  let X := LabelledRESSet.constant Λ A (valueFibre_finite γ η)
  let X₁ := LabelledRESSet.constant Λ A₁ (valueFibre_finite 1 η₁)
  have hA : GammaGroundBijection (resRow r X).obj.domain
      (Section3RVChartBridge.nativeRES ambient.hc
        (RESFibreObjects.fibre (Br r.val) γ 1 hγ
          (GammaGroupNames.one_definable_base (Br r.val)))).obj.domain :=
    (GammaGroundBijection.ofCarrierEq rfl).comp (row_constant r A (valueFibre_finite γ η))
  have hA₁ : GammaGroundBijection (resRow r X₁).obj.domain
      (Section3RVChartBridge.nativeRES ambient.hc (RESFibreObjects.torus (Br r.val))).obj.domain :=
    (GammaGroundBijection.ofCarrierEq rfl).comp (row_constant r A₁ (valueFibre_finite 1 η₁))
  rw [ThetaOrdinary_class r _ X hA, ThetaOrdinary_class r _ X₁ hA₁]
  exact congrArg (RelRES.germ r)
    (RelRES.class_scale_fibre (LabelledRESSet.unit Λ) γ η)

private theorem thetaOrdinary_kills (r : Λ) :
    RESDimensionFreeRing.degreeIdeal (Br r.val) ⊔ RESOrdinaryReduction.fibreIdeal (Br r.val) ≤
      RingHom.ker (ThetaOrdinary r) := by
  apply sup_le
  · apply Ideal.span_le.mpr
    rintro _ ⟨k, l, a, b, F, rfl⟩
    change ThetaOrdinary r (_ - _) = 0
    rw [map_sub, ThetaOrdinary_iso r a b F, sub_self]
  · apply Ideal.span_le.mpr
    rintro _ ⟨γ, hγ, rfl⟩
    change ThetaOrdinary r (_ - _) = 0
    rw [map_sub, thetaOrdinary_fibre r γ hγ, sub_self]

/-- Spread absolute RES classes to germs of definable families at the given label. -/
def Theta (r : Λ) : RESDimensionFreeReduction.Ring (Br r.val) →+* RelRES.Germ r :=
  (Ideal.Quotient.lift _ (ThetaOrdinary r) (fun _ h => thetaOrdinary_kills r h)).comp
    (DoubleQuot.quotQuotEquivQuotSup (RESDimensionFreeRing.degreeIdeal (Br r.val))
      (RESOrdinaryReduction.fibreIdeal (Br r.val))).toRingHom

private theorem Theta_fromOrdinary (r : Λ) (x : RESOrdinaryRing.Ring (Br r.val)) :
    Theta r (RESDimensionFreeReduction.fromOrdinary (Br r.val) x) = ThetaOrdinary r x := by
  let I := RESDimensionFreeRing.degreeIdeal (Br r.val)
  let J := RESOrdinaryReduction.fibreIdeal (Br r.val)
  change Ideal.Quotient.lift (I ⊔ J) (ThetaOrdinary r)
    (fun _ h => thetaOrdinary_kills r h)
    (DoubleQuot.quotQuotEquivQuotSup I J (DoubleQuot.quotQuotMk I J x)) = _
  rw [DoubleQuot.quotQuotEquivQuotSup_quotQuotMk, Ideal.Quotient.lift_mk]

/-- A chart maps to the germ of any family whose row is definably bijective to its domain. -/
theorem Theta_class (r : Λ) {k : ℕ} (a : RESChart (Br r.val) k) (X : LabelledRESSet Λ)
    (f : GammaGroundBijection (resRow r X).obj.domain
      (Section3RVChartBridge.nativeRES ambient.hc a).obj.domain) :
    Theta r (RESDimensionFreeReduction.fromOrdinary (Br r.val) (RESOrdinaryRing.objectClass a)) =
      RelRES.germ r (RelRES.classOf X) :=
  (Theta_fromOrdinary r _).trans (ThetaOrdinary_class r a X f)

/-- Spreading a row recovers the germ of the original family. -/
theorem Theta_row (r : Λ) (X : LabelledRESSet Λ) :
    Theta r (RESDimensionFreeReduction.quotient (Br r.val)
      (nativeUngradedClass ambient.hc (resRow r X))) = RelRES.germ r (RelRES.classOf X) :=
  Theta_class r (Section3RVChartBridge.chartRES (resRow r X)) X
    (Section3RVRoundtripBridge.native_chart (resRow r X).obj).symm

/-- The germ of a chart can be computed using a family restricted to any neighbourhood of the label. -/
theorem Theta_spread (r : Λ) {k : ℕ} (a : RESChart (Br r.val) k) (X : LabelledRESSet Λ)
    (D : Labels e) (hr : r.val ∈ D.carrier)
    (f : GammaGroundBijection (resRow r (RelRES.cutObj D X)).obj.domain
      (Section3RVChartBridge.nativeRES ambient.hc a).obj.domain) :
    Theta r (RESDimensionFreeReduction.fromOrdinary (Br r.val) (RESOrdinaryRing.objectClass a)) =
      RelRES.germ r (RelRES.classOf X) := by
  rw [Theta_class r a (RelRES.cutObj D X) f, ← RelRES.cut_class, RelRES.germ_cut r D hr]

private theorem definableOverBr (r : Λ) {n : ℕ} (sn : Fin n → SortTag)
    (A : Set (Fin n → 𝕌)) (hA : DefinableOverBase S_base sn A) :
    DefinableOverBase (Br r.val) sn A :=
  hA.mono Set.subset_union_left (fun _ h => h)

/-- Extend an absolute RES class by adjoining the coordinates of the label. -/
def extendRES (r : Λ) :
    RESDimensionFreeReduction.Ring S_base →+* RESDimensionFreeReduction.Ring (Br r.val) :=
  resGroundTransferReduced (definableOverBr r)

private theorem extendRES_chart (r : Λ) {k : ℕ} (a : RESChart S_base k) :
    extendRES r (RESDimensionFreeReduction.fromOrdinary S_base (RESOrdinaryRing.objectClass a)) =
      RESDimensionFreeReduction.fromOrdinary (Br r.val) (RESOrdinaryRing.objectClass
        (resGroundTransferObject (definableOverBr r) a)) :=
  resGroundTransferOrdinary_class (definableOverBr r) a ▸ rfl

private theorem dimensionFreeAffine_charts (B : Base (M := 𝕌)) :
    RESAffineLocalization.dimensionFreeAffine B =
      RESDimensionFreeReduction.fromOrdinary B (RESOrdinaryRing.objectClass (RESFibreObjects.torus B)) +
      RESDimensionFreeReduction.fromOrdinary B (RESOrdinaryRing.objectClass (RESFibreObjects.point B)) := by
  unfold RESAffineLocalization.dimensionFreeAffine RESAffineLocalization.affineClass
    RESOrdinaryReduction.torusClass RESOrdinaryReduction.pointClass
  rw [map_add, RESDimensionFreeReduction.fromGradedReduced_raw,
    RESDimensionFreeReduction.fromGradedReduced_raw]

/-- Extending the base sends the absolute affine class to the affine class over the label. -/
theorem extendRES_affine (r : Λ) :
    extendRES r (RESAffineLocalization.dimensionFreeAffine S_base) =
      RESAffineLocalization.dimensionFreeAffine (Br r.val) := by
  have torus :
      RESOrdinaryRing.objectClass (resGroundTransferObject (definableOverBr r)
          (RESFibreObjects.torus S_base)) =
        RESOrdinaryRing.objectClass (RESFibreObjects.torus (Br r.val)) :=
    RESOrdinaryRing.objectClass_iso
      (resGroundTransferFibreIso (definableOverBr r) 1 (GammaGroupNames.one_definable_base S_base))
  have point :
      RESOrdinaryRing.objectClass (resGroundTransferObject (definableOverBr r)
          (RESFibreObjects.point S_base)) =
        RESOrdinaryRing.objectClass (RESFibreObjects.point (Br r.val)) :=
    RESOrdinaryRing.objectClass_iso (RVForgetScissors.ofMap _ _ id
      (RVSharpCharts.identity_graph_definable _ _
        (definableOverBr r _ _ (RESFibreObjects.point S_base).domain_definable))
      (Set.bijOn_id _))
  rw [dimensionFreeAffine_charts, dimensionFreeAffine_charts, map_add,
    extendRES_chart, extendRES_chart, torus, point]

/-- Spreading an extended absolute class gives the germ of its constant family. -/
theorem Theta_ofAbsolute (r : Λ) (x : RESDimensionFreeReduction.Ring S_base) :
    Theta r (extendRES r x) = RelRES.germ r (RelRES.ofAbsolute Λ x) := by
  have he : (Theta r).comp ((extendRES r).comp (RESDimensionFreeReduction.fromOrdinary S_base)) =
      (RelRES.germ r).comp ((RelRES.ofAbsolute Λ).comp (RESDimensionFreeReduction.fromOrdinary S_base)) := by
    apply RESOrdinaryRing.hom_ext
    intro k a
    change Theta r (extendRES r (RESDimensionFreeReduction.fromOrdinary S_base
      (RESOrdinaryRing.objectClass a))) = RelRES.germ r (RelRES.ofAbsolute Λ
        (RESDimensionFreeReduction.fromOrdinary S_base (RESOrdinaryRing.objectClass a)))
    rw [extendRES_chart, RelRES.ofAbsolute_chart]
    apply Theta_class
    exact row_constant r _ _
  obtain ⟨y, rfl⟩ := (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective :
    Function.Surjective (RESDimensionFreeReduction.fromOrdinary S_base)) x
  exact DFunLike.congr_fun he y

/-- Spreading the absolute affine class gives the germ of the relative affine class. -/
theorem Theta_affine (r : Λ) :
    Theta r (RESAffineLocalization.dimensionFreeAffine (Br r.val)) =
      RelRES.germ r (RelRES.affine Λ) := by
  rw [← extendRES_affine r]
  exact Theta_ofAbsolute r _

/-- Spread absolute affine-localized RES classes to localized germs. -/
def ThetaLoc (r : Λ) : RESAffineLocalization.Target (Br r.val) →+* RelRES.LocalizedGerm r :=
  IsLocalization.Away.lift (RESAffineLocalization.dimensionFreeAffine (Br r.val))
    (g := (algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r)).comp (Theta r))
    (by
      change IsUnit (algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r)
        (Theta r (RESAffineLocalization.dimensionFreeAffine (Br r.val))))
      rw [Theta_affine]
      exact IsLocalization.Away.algebraMap_isUnit (RelRES.germ r (RelRES.affine Λ)))

/-- Localized spreading agrees with spreading on classes before localization. -/
theorem ThetaLoc_algebraMap (r : Λ) (x : RESDimensionFreeReduction.Ring (Br r.val)) :
    ThetaLoc r
        (algebraMap (RESDimensionFreeReduction.Ring (Br r.val))
          (RESAffineLocalization.Target (Br r.val)) x) =
      algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r) (Theta r x) :=
  IsLocalization.Away.lift_eq (RESAffineLocalization.dimensionFreeAffine (Br r.val)) _ x

/-- Localized spreading sends the image of the absolute affine class to the relative affine germ. -/
theorem ThetaLoc_affine (r : Λ) :
    ThetaLoc r
        (algebraMap (RESDimensionFreeReduction.Ring (Br r.val))
          (RESAffineLocalization.Target (Br r.val))
          (RESAffineLocalization.dimensionFreeAffine (Br r.val))) =
      algebraMap (RelRES.Germ r) (RelRES.LocalizedGerm r) (RelRES.germ r (RelRES.affine Λ)) := by
  rw [ThetaLoc_algebraMap, Theta_affine]

end MotivicDuality.Section2.Labelled
