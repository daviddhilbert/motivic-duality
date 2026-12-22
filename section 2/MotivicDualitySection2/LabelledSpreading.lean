import MotivicDualitySection2.LabelledRV
import FubiniTheorems.Decomposition.OriginalFixedRVBijectionPromotion
import FubiniTheorems.Decomposition.OriginalProductTotalBijections
import FubiniTheorems.Decomposition.OriginalRVTotalBasePreservation
import FubiniTheorems.Fubini.NativeFiniteRVSchemaPromotion
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundMapPreimages
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRealExtensions
import FubiniTheorems.Prerequisites.Grothendieck.RVZeroStrata
import IntegrationSection6.GammaFamilyBijectionValidity

/-! # Fibres and spreading of labelled RV objects -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2.Labelled

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)

/-- Definable label spaces of RV arity `e` over the ground. -/
abbrev Labels (e : ℕ) := GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)

variable {e k l : ℕ} {Λ : Labels e}

/-- Restrict an object to the points whose labels lie in `D`. -/
def cutBy (D : Labels e) (X : LabelledRVObject Λ k) : LabelledRVObject Λ k :=
  X.restrict (X.label.preimage D) (X.label.preimage_subset D)

private def rowDomain (r : Λ) (X : LabelledRVObject Λ k) :
    GammaGroundDefSet ambient.hc (Br r.val) (rawRVSpace X.arity) :=
  X.label.fibre r ⟨rvValues r.val, ⟨r.val, rfl⟩⟩ (decode_rvValues r.val)

private theorem rowDomain_subset (r : Λ) (X : LabelledRVObject Λ k) :
    (rowDomain r X).carrier ⊆ X.domain.carrier := by
  rintro _ ⟨u, rfl, _⟩
  exact u.property

/-- The RV fibre at `r` with the structural map inherited from `X`. -/
def row (r : Λ) (X : LabelledRVObject Λ k) : RVObjectOver (Br r.val) k where
  arity := X.arity
  domain := rowDomain r X
  volume := ((X.p.monoReal Set.subset_union_left).restrict (rowDomain_subset r X)).toUniv
  finite y := by
    let incl : rowDomain r X → X.domain := fun u => ⟨u.val, rowDomain_subset r X u.property⟩
    have hinj : Function.Injective incl := fun u v h =>
      Subtype.ext (congrArg (fun x : X.domain => x.val) h)
    refine ((X.fibre_finite r y.val).preimage hinj.injOn).subset ?_
    intro u hu
    obtain ⟨v, hv, hl⟩ := u.property
    have he : v = incl u := Subtype.ext hv
    exact ⟨he ▸ hl, congrArg Subtype.val hu⟩
  nonzero u i := X.nonzero ⟨u.val, rowDomain_subset r X u.property⟩ i

private theorem mem_row_domain (r : Λ) (X : LabelledRVObject Λ k) (x : Fin X.arity → RV0U) :
    x ∈ (row r X).domain.carrier ↔ ∃ u : X.domain, u.val = x ∧ X.label u = r :=
  Iff.rfl

private def monoRealRV {B : Base (M := 𝕌)} {T : Set 𝕌}
    (U : RVObjectOver B k) (h : B.real ⊆ T) : RVObjectOver ⟨T, B.gamma⟩ k where
  arity := U.arity
  domain := U.domain.monoReal h
  volume := (U.volume.monoReal h).toUniv
  finite := U.finite
  nonzero := U.nonzero

/-- Extend an RV object over the ground to the base of the fibre at `r`. -/
def extendRV (r : Λ) (V : RVObjectOver S_base l) : RVObjectOver (Br r.val) l :=
  monoRealRV V Set.subset_union_left

/-- The fibre of an external product is the product of the extended scalar and the fibre. -/
def row_scale (r : Λ) (X : LabelledRVObject Λ k) (V : RVObjectOver S_base l) :
    GammaGroundBijection (row r (X.scale V)).domain ((extendRV r V).product (row r X)).domain := by
  apply GammaGroundBijection.ofCarrierEq
  refine Set.ext (fun (t : Fin (V.arity + X.arity) → RV0U) => ?_)
  change (∃ u : (X.scale V).domain, u.val = t ∧ (X.scale V).label u = r) ↔
    t ∈ (gammaGroundRVProductDomain (extendRV r V).domain (row r X).domain).carrier
  rw [mem_gammaGroundRVProductDomain]
  let pack := gammaGroundRVPackBijection V.domain X.domain
  constructor
  · rintro ⟨u, rfl, hu⟩
    let p := gammaGroundRVUnpack V.domain X.domain u
    have hp : rvAppend p.val.1 p.val.2 = u.val :=
      congrArg Subtype.val (pack.map.apply_inverse pack.bijective u)
    exact ⟨p.val.1, p.property.1, p.val.2, ⟨⟨p.val.2, p.property.2⟩, rfl, hu⟩, hp⟩
  · rintro ⟨v, hv, _, ⟨x, rfl, hx⟩, hpack⟩
    let p : V.domain.prod X.domain := ⟨(v, x.val), hv, x.property⟩
    refine ⟨pack.map p, hpack, ?_⟩
    change X.label ⟨(gammaGroundRVUnpack V.domain X.domain (pack.map p)).val.2, _⟩ = r
    have hp : gammaGroundRVUnpack V.domain X.domain (pack.map p) = p :=
      pack.map.inverse_apply pack.bijective p
    simpa only [hp] using hx

section SpreadObject

open DiamondIntegral.Section4 DiamondIntegral.Section4.Section3RVCodeBridge
open DiamondIntegral.Section4.FiniteTupleBlocks DiamondIntegral.Section5 DiamondIntegral.Section8
open IntegrationInACVF.Section6

variable {m : ℕ}

private theorem append_prefix_suffix {A : Type} (w : Fin (e + m) → A) :
    Fin.append (w ∘ Fin.castAdd m) (w ∘ Fin.natAdd e) = w :=
  Fin.append_castAdd_natAdd

private theorem spreadSmallS0 : SmallBase S_base := small_S

private abbrev SpreadSchema (e m k : ℕ) :=
  GammaFiniteRVSchema S_base e m k (fun _ => SortTag.rv)

private def validSchemaLabels (Λ : Labels e) (F : SpreadSchema e m k) : Labels e :=
  Λ.inter (ofRaw _ (nativeFiniteRVSchemaValid_definable ambient.hc F))

private def spreadRawDomain (Λ : Labels e) (F : SpreadSchema e m k) :
    Set (Fin (e + m) → 𝕌) :=
  {w | w ∈ F.domain ∧ w ∘ Fin.castAdd m ∈ rawDomain (validSchemaLabels Λ F)}

private theorem spreadRawDomain_definable (Λ : Labels e) (F : SpreadSchema e m k) :
    DefinableOverBase S_base (fun _ => SortTag.rv) (spreadRawDomain Λ F) :=
  originalRVTotalFamily_raw_definable (validSchemaLabels Λ F) (finiteRVSchemaDomain F)

private theorem spreadRawDomain_valid (Λ : Labels e) (F : SpreadSchema e m k)
    {w : Fin (e + m) → 𝕌} (hw : w ∈ spreadRawDomain Λ F) :
    nativeFiniteRVSchemaValid F (w ∘ Fin.castAdd m) := by
  obtain ⟨s, hs, he⟩ := hw.2
  exact he ▸ hs.2

private def spreadVolumeValue (F : SpreadSchema e m k) (w : Fin (e + m) → 𝕌) :
    Fin k → 𝕌 :=
  finiteRVSchemaRawValue F (w ∘ Fin.castAdd m) (w ∘ Fin.natAdd e)

private theorem spreadVolumeValue_graph (Λ : Labels e) (F : SpreadSchema e m k)
    {w : Fin (e + m) → 𝕌} (hw : w ∈ spreadRawDomain Λ F) (y : Fin k → 𝕌) :
    Fin.append w y ∈ F.volume ↔ spreadVolumeValue F w = y := by
  simpa only [spreadVolumeValue, append_prefix_suffix] using
    finiteRVSchemaRawValue_graph F (w ∘ Fin.castAdd m) (spreadRawDomain_valid Λ F hw).1
      (w ∘ Fin.natAdd e) (by rw [append_prefix_suffix]; exact hw.1) y

private theorem spreadVolumeValue_proper (Λ : Labels e) (F : SpreadSchema e m k)
    (w : Fin (e + m) → 𝕌) (hw : w ∈ spreadRawDomain Λ F) (i : Fin k) :
    iRV (spreadVolumeValue F w i) :=
  finiteRVSchemaRawValue_proper F (w ∘ Fin.castAdd m) (spreadRawDomain_valid Λ F hw).1
    (w ∘ Fin.natAdd e) (by rw [append_prefix_suffix]; exact hw.1) i

private theorem spreadVolumeValue_definable (Λ : Labels e) (F : SpreadSchema e m k) :
    DefinableOverBase S_base (fun _ => SortTag.rv)
      (RVMeasuredCharts.graphOn (spreadRawDomain Λ F) (spreadVolumeValue F)) := by
  let I := headIndex k (e + m)
  let J := tailIndex k (e + m)
  let sorts := fun _ : Fin (k + (e + m)) => SortTag.rv
  have hV : DefinableOverBase S_base (fun _ : Fin ((e + m) + k) => SortTag.rv) F.volume := by
    convert F.volume_definable using 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [Fin.append_left, Fin.append_right]
    · simp only [Fin.append_right]
  have hD := (spreadRawDomain_definable Λ F).preimage_real sorts I
  have hG := hV.preimage_real sorts (Fin.append I J)
  convert hD.inter hG using 1
  ext w
  change (w ∘ I ∈ spreadRawDomain Λ F ∧ spreadVolumeValue F (w ∘ I) = w ∘ J) ↔
    (((w ∘ I) ∈ spreadRawDomain Λ F ∧ w ∈ sortedUniverse sorts) ∧
      (w ∘ Fin.append I J ∈ F.volume ∧ w ∈ sortedUniverse sorts))
  have he : w ∘ Fin.append I J = Fin.append (w ∘ I) (w ∘ J) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Function.comp_apply, Fin.append_left, Fin.append_right]
  rw [he]
  constructor
  · rintro ⟨hw, hy⟩
    have hs : w ∈ sortedUniverse sorts := by
      change ∀ j, iRV (w j)
      rw [← join_reconstruct k (e + m) w]
      exact forall_join_property iRV k (e + m) _ _
        (fun j => (spreadRawDomain_definable Λ F).proper _ hw j)
        (fun j => hy ▸ spreadVolumeValue_proper Λ F _ hw j)
    exact ⟨⟨hw, hs⟩, (spreadVolumeValue_graph Λ F hw _).mpr hy, hs⟩
  · rintro ⟨⟨hw, _⟩, hg, _⟩
    exact ⟨hw, (spreadVolumeValue_graph Λ F hw _).mp hg⟩

private def schemaLabelledObject (Λ : Labels e) (F : SpreadSchema e m k) :
    LabelledRVObject Λ k where
  arity := e + m
  domain := originalRVTotalFamily (validSchemaLabels Λ F) (finiteRVSchemaDomain F)
  p := mapOfRaw (spreadRawDomain Λ F) (spreadRawDomain_definable Λ F)
    (spreadVolumeValue F) (spreadVolumeValue_definable Λ F) (spreadVolumeValue_proper Λ F)
  label := GammaGroundMap.ofGlobal _ Λ (rvSelectCoordinates (Fin.castAdd m) _) fun u =>
    ((originalRVTotalFamily_mem _ _ u.val).mp u.property).1.1
  nonzero u i := by
    have hu : rvValues u.val ∈ spreadRawDomain Λ F := u.property
    change spreadVolumeValue F (rvValues u.val) i ≠ iRVZero
    apply (spreadRawDomain_valid Λ F hu).2 (rvValues u.val ∘ Fin.natAdd e)
    rw [append_prefix_suffix]
    exact (spreadVolumeValue_graph Λ F hu _).mpr rfl
  fibre_finite r y := by
    let D := originalRVTotalFamily (validSchemaLabels Λ F) (finiteRVSchemaDomain F)
    let fibre := {u : D | u.val ∘ Fin.castAdd m = r.val ∧
      spreadVolumeValue F (rvValues u.val) = rvValues y}
    suffices hf : fibre.Finite by
      apply hf.subset
      intro u hu
      exact ⟨congrArg Subtype.val hu.1, congrArg rvValues hu.2⟩
    by_cases hr : nativeFiniteRVSchemaValid F (rvValues r.val)
    · have hf := (hr.1.2.2.2 (rvValues y) (fun j => (y j).property)).1
      let suffix (u : D) := rvValues u.val ∘ Fin.natAdd e
      have hsplit (u : D) (hu : u ∈ fibre) :
          Fin.append (rvValues r.val) (suffix u) = rvValues u.val := by
        rw [← congrArg rvValues hu.1]
        exact append_prefix_suffix _
      apply hf.of_injOn (f := suffix)
      · intro u hu
        change Fin.append (Fin.append (rvValues r.val) (suffix u)) (rvValues y) ∈ F.volume
        rw [hsplit u hu]
        exact (spreadVolumeValue_graph Λ F u.property _).mpr hu.2
      · intro u hu v hv he
        apply Subtype.ext
        apply rvValues_injective
        rw [← hsplit u hu, ← hsplit v hv, he]
    · apply Set.finite_empty.subset
      intro u hu
      have hv := spreadRawDomain_valid Λ F (w := rvValues u.val) u.property
      exact (hr ((congrArg rvValues hu.1) ▸ hv)).elim

/-- Every RV object over the label parameters has domain definably bijective to a fibre. -/
theorem spread_object (r : Λ) (U : RVObjectOver (Br r.val) k) :
    ∃ X : LabelledRVObject Λ k,
      Nonempty (GammaGroundBijection (row r X).domain U.domain) := by
  obtain ⟨F, hr, hD, _⟩ := native_finite_rv_schema_at_parameter
    (B := S_base) (sp := fun _ => SortTag.rv) ambient.G.uncountable.le ambient.G.saturated
    spreadSmallS0.1 spreadSmallS0.2 (rvValues r.val) (fun j => (r.val j).property) U
  let X := schemaLabelledObject Λ F
  have hprefix (u : (row r X).domain) : u.val ∘ Fin.castAdd U.arity = r.val := by
    obtain ⟨v, hv, hl⟩ := (mem_row_domain r X u.val).mp u.property
    exact hv ▸ congrArg Subtype.val hl
  have suffix_mem (u : (row r X).domain) : u.val ∘ Fin.natAdd e ∈ U.domain.carrier := by
    obtain ⟨v, hv, _⟩ := (mem_row_domain r X u.val).mp u.property
    apply (rvValues_mem_rawDomain_iff U.domain _).mp
    apply (Set.ext_iff.mp hD _).mp
    have h := ((originalRVTotalFamily_mem _ _ v.val).mp v.property).2
    have hp : rvValues u.val ∘ Fin.castAdd U.arity = rvValues r.val :=
      congrArg rvValues (hprefix u)
    change Fin.append (rvValues r.val) (rvValues u.val ∘ Fin.natAdd e) ∈ F.domain
    have he : Fin.append (rvValues r.val) (rvValues u.val ∘ Fin.natAdd e) = rvValues v.val :=
      (congrArg (fun z => Fin.append z (rvValues u.val ∘ Fin.natAdd e)) hp.symm).trans
        ((append_prefix_suffix _).trans (congrArg rvValues hv.symm))
    exact he.symm ▸ h
  let f := GammaGroundMap.ofGlobal (row r X).domain U.domain
    (rvSelectCoordinates (Fin.natAdd e) _) suffix_mem
  refine ⟨X, ⟨⟨f, ?_, ?_⟩⟩⟩
  · intro u v huv
    apply Subtype.ext
    have hs : u.val ∘ Fin.natAdd e = v.val ∘ Fin.natAdd e := congrArg Subtype.val huv
    calc
      u.val = Fin.append (u.val ∘ Fin.castAdd U.arity) (u.val ∘ Fin.natAdd e) :=
        (append_prefix_suffix _).symm
      _ = Fin.append (v.val ∘ Fin.castAdd U.arity) (v.val ∘ Fin.natAdd e) := by
        rw [hprefix u, hprefix v, hs]
      _ = v.val := append_prefix_suffix _
  · intro v
    let u : X.domain := ⟨Fin.append r.val v.val, (originalRVTotalFamily_append_mem _ _ _ _).mpr
      ⟨⟨r.property, hr⟩, (Set.ext_iff.mp hD _).mpr ((rvValues_mem_rawDomain_iff U.domain _).mpr
        v.property)⟩⟩
    have hlu : X.label u = r := Subtype.ext (funext (Fin.append_left _ _))
    let w : (row r X).domain := ⟨u.val, (mem_row_domain r X u.val).mpr ⟨u, rfl, hlu⟩⟩
    exact ⟨w, Subtype.ext (funext (Fin.append_right _ _))⟩

end SpreadObject

-- The formulas retain the label as the first block of coordinates.
private def rowGraphMap (X : LabelledRVObject Λ k) :
    GammaGroundMap X.domain (GammaGroundDefSet.univ ambient.hc S_base
      (rawRVSpace (M := 𝕌) (e + X.arity))) :=
  (gammaGroundRVPack Λ X.domain).comp (X.label.pair (GammaGroundMap.id X.domain))

open DiamondIntegral.Section5 DiamondIntegral.Section4.Section3RVCodeBridge
open IntegrationInACVF.Section6

private def rows (X : LabelledRVObject Λ k) : GammaDomainFormula S_base e X.arity (fun _ => .rv) := by
  refine ⟨rawDomain (rowGraphMap X).image, ?_⟩
  convert rawDomain_definable (rowGraphMap X).image using 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [Fin.append_left, Fin.append_right]

private theorem mem_rows (X : LabelledRVObject Λ k) (s : Fin e → RV0U) (x : Fin X.arity → RV0U) :
    Fin.append (rvValues s) (rvValues x) ∈ (rows X).val ↔
      ∃ u : X.domain, u.val = x ∧ (X.label u).val = s := by
  change Fin.append (rvValues s) (rvValues x) ∈ rawDomain (rowGraphMap X).image ↔ _
  rw [← rvValues_append, rvValues_mem_rawDomain_iff]
  change (∃ u : X.domain, Fin.append (X.label u).val u.val = Fin.append s x) ↔ _
  constructor
  · rintro ⟨u, h⟩
    refine ⟨u, ?_, ?_⟩
    · funext i
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd e i)
    · funext i
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd X.arity i)
  · rintro ⟨u, hx, hs⟩
    exact ⟨u, congrArg₂ Fin.append hs hx⟩

private theorem rows_spec (r : Λ) (X : LabelledRVObject Λ k) :
    {w | Fin.append (rvValues r.val) w ∈ (rows X).val} = rawDomain (row r X).domain := by
  ext w
  change Fin.append (rvValues r.val) w ∈ (rows X).val ↔ w ∈ rawDomain (row r X).domain
  constructor
  · intro h
    have hs := (rows X).property.proper _ h
    let x : Fin X.arity → RV0U := fun i => ⟨w i, by
      change sortEval SortTag.rv (w i)
      simpa only [Fin.append_right] using hs (Fin.natAdd e i)⟩
    have hx : rvValues x = w := rfl
    obtain ⟨u, hu, hl⟩ := (mem_rows X r.val x).mp (hx.symm ▸ h)
    exact ⟨x, (mem_row_domain r X x).mpr ⟨u, hu, Subtype.ext hl⟩, hx⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hl⟩ := (mem_row_domain r X x).mp hx
    exact (mem_rows X r.val x).mpr ⟨u, hu, congrArg Subtype.val hl⟩

private def cutGraphMap (D : Labels e) (X : LabelledRVObject Λ k) :
    GammaGroundMap (cutBy D X).domain (originalRVTotalFamily D (rows X)) := by
  refine ((rowGraphMap X).restrict (X.label.preimage_subset D)).corestrict ?_
  intro u
  let v : X.domain := ⟨u.val, X.label.preimage_subset D u.property⟩
  change Fin.append (X.label v).val v.val ∈ (originalRVTotalFamily D (rows X)).carrier
  apply (originalRVTotalFamily_append_mem D (rows X) _ _).mpr
  refine ⟨?_, (mem_rows X (X.label v).val v.val).mpr ⟨v, rfl, rfl⟩⟩
  obtain ⟨a, ha, hl⟩ := u.property
  have hv : a = v := Subtype.ext ha
  exact hv ▸ hl

private def cutGraphBij (D : Labels e) (X : LabelledRVObject Λ k) :
    GammaGroundBijection (cutBy D X).domain (originalRVTotalFamily D (rows X)) := by
  refine ⟨cutGraphMap D X, ?_, ?_⟩
  · intro u v h
    apply Subtype.ext
    have hval : Fin.append ((cutBy D X).label u).val u.val =
        Fin.append ((cutBy D X).label v).val v.val := congrArg Subtype.val h
    funext i
    simpa only [Fin.append_right] using congrFun hval (Fin.natAdd e i)
  · intro y
    let s := y.val ∘ Fin.castAdd X.arity
    let x := y.val ∘ Fin.natAdd e
    have hsplit : Fin.append s x = y.val := Fin.append_castAdd_natAdd
    obtain ⟨hs, hx⟩ := (originalRVTotalFamily_append_mem D (rows X) s x).mp (hsplit.symm ▸ y.property)
    obtain ⟨u, hu, hl⟩ := (mem_rows X s x).mp hx
    let v : (cutBy D X).domain := ⟨u.val, ⟨u, rfl, hl.symm ▸ hs⟩⟩
    refine ⟨v, Subtype.ext ?_⟩
    change Fin.append (X.label u).val u.val = y.val
    rw [hl, hu, hsplit]

private theorem cutGraphBij_label (D : Labels e) (X : LabelledRVObject Λ k) (u : (cutBy D X).domain) :
    ((cutGraphBij D X).map u).val ∘ Fin.castAdd X.arity = ((cutBy D X).label u).val := by
  funext i
  exact Fin.append_left _ _ i

/-- A definable bijection of fibres spreads to a labelled isomorphism over a definable locus. -/
theorem spread_iso (r : Λ) (X Y : LabelledRVObject Λ k)
    (f : GammaGroundBijection (row r X).domain (row r Y).domain) :
    ∃ D : Labels e, r.val ∈ D.carrier ∧ Nonempty (LabelledRVIso (cutBy D X) (cutBy D Y)) := by
  obtain ⟨H, hr⟩ := original_fixed_rv_bijection_schema_at_parameter ambient.hc S_base
    (fun _ => .rv) (rvValues r.val) (fun i => (r.val i).property) (rows X) (rows Y)
    (row r X).domain (row r Y).domain (rows_spec r X) (rows_spec r Y) f
  let valid : Labels e := ofRaw _ (gamma_bijection_validity_definable
    (fun _ => .rv) (fun _ => .rv) (fun _ => .rv) (rows X).property (rows Y).property H.property)
  let D := Λ.inter valid
  have hD (s : D) : bijectiveMapRowValid (fun _ => .rv) (fun _ => .rv)
      (rows X).val (rows Y).val H.val (rvValues s.val) := s.property.2
  let bX := cutGraphBij D X
  let bY := cutGraphBij D Y
  let F := originalRVTotalBijection D (rows X) (rows Y) H hD
  let g := bY.symm.comp (F.comp bX)
  refine ⟨D, ⟨r.property, hr⟩, ⟨⟨g, ?_⟩⟩⟩
  intro u
  apply Subtype.ext
  have hg : bY.map (g.map u) = F.map (bX.map u) := bY.map.apply_inverse bY.bijective _
  rw [← cutGraphBij_label D Y (g.map u), ← cutGraphBij_label D X u]
  change (bY.map (g.map u)).val ∘ Fin.castAdd Y.arity = (bX.map u).val ∘ Fin.castAdd X.arity
  rw [hg]
  exact originalRVTotalBijection_preserves_base D (rows X) (rows Y) H hD (bX.map u)

/-- A definable subset of a fibre is the fibre of a definable restriction. -/
theorem spread_cut (r : Λ) (X : LabelledRVObject Λ k)
    (T : GammaGroundDefSet ambient.hc (Br r.val) (rawRVSpace X.arity))
    (hT : T.carrier ⊆ (row r X).domain.carrier) :
    ∃ (Y : GammaGroundDefSet ambient.hc S_base (rawRVSpace X.arity))
      (hY : Y.carrier ⊆ X.domain.carrier), (row r (X.restrict Y hY)).domain.carrier = T.carrier := by
  obtain ⟨F, hF, _⟩ := original_rv_domain_at_parameter ambient.hc S_base
    (fun _ => .rv) (rvValues r.val) (fun i => (r.val i).property) T
  let P := originalRVTotalFamily Λ F
  let Y := (rowGraphMap X).preimage P
  have hY := (rowGraphMap X).preimage_subset P
  have hRow (u : X.domain) (hu : X.label u = r) : u.val ∈ Y.carrier ↔ u.val ∈ T.carrier := by
    have hpre : u.val ∈ Y.carrier ↔ Fin.append (X.label u).val u.val ∈ P.carrier := by
      constructor
      · rintro ⟨a, ha, hp⟩
        have he : a = u := Subtype.ext ha
        exact he ▸ hp
      · intro hp
        exact ⟨u, rfl, hp⟩
    rw [hpre, hu, originalRVTotalFamily_append_mem]
    change r.val ∈ Λ.carrier ∧ rvValues u.val ∈ {v | Fin.append (rvValues r.val) v ∈ F.val} ↔ _
    rw [hF, rvValues_mem_rawDomain_iff]
    exact and_iff_right r.property
  refine ⟨Y, hY, ?_⟩
  ext x
  rw [mem_row_domain]
  constructor
  · rintro ⟨v, rfl, hv⟩
    exact (hRow ⟨v.val, hY v.property⟩ hv).mp v.property
  · intro hx
    obtain ⟨u, hu, hl⟩ := (mem_row_domain r X x).mp (hT hx)
    exact ⟨⟨u.val, (hRow u hl).mpr (hu.symm ▸ hx)⟩, hu, hl⟩

end MotivicDuality.Section2.Labelled
