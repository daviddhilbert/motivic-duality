import MotivicDualitySection2.LabelledRV
import MotivicDualitySection2.LabelledSpreading
import FubiniTheorems.Comparison.RVRectangleUniformity
import FubiniTheorems.Comparison.RVRectangleTotalPartitions
import FubiniTheorems.Decomposition.ResidueGammaFamilyTemplates
import FubiniTheorems.Decomposition.RawRVUnitPartitions
import FubiniTheorems.Decomposition.OriginalRawGammaValues
import FubiniTheorems.Decomposition.OriginalProductTotalBijections
import FubiniTheorems.Fubini.InflatedGammaFamilyRows
import FubiniTheorems.Prerequisites.Grothendieck.RESUnitCoordinates
import FubiniTheorems.Prerequisites.Euler.Section3RVProductBridge
import FubiniTheorems.Prerequisites.Euler.Section3GammaRVCodeBridge
import FubiniTheorems.Fubini.NativeMonomialEvaluation
import FubiniTheorems.Fubini.NativeRVSetValues
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundGammaRVCodeMembership
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVProductLaws
import FubiniTheorems.Prerequisites.Euler.RVMeasuredIsomorphisms
import FubiniTheorems.Prerequisites.Euler.RVUnderlyingProducts
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundBijectionRestrictions
import FubiniTheorems.Prerequisites.Grothendieck.RVUnitGammaCodeBijection
import FubiniTheorems.Prerequisites.Grothendieck.RVProductRESFactor
import Section4.EarlierRVInputs
import «section 4».GammaFiniteFirstMatch

/-! # Relative product decompositions of labelled RV objects -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2.Labelled

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section4.Section3RVCodeBridge
open DiamondIntegral.Section8.Closed (ambient)
open IntegrationInACVF.Section6

variable {e k : ℕ} {Λ : Labels e}

/-- A labelled piece presented as a residue factor times the full inverse image of a Gamma set. -/
structure RelativeProductPiece (X : LabelledRVObject Λ k) where
  source : Labels X.arity
  source_subset : source.carrier ⊆ X.domain.carrier
  freeArity : ℕ
  freeArity_le : freeArity ≤ k
  residue : GammaGroundRESObject ambient.hc S_base (k - freeArity)
  gamma : GammaGroundGammaPiece ambient.hc S_base freeArity
  label : GammaGroundMap residue.obj.domain Λ
  bij : GammaGroundBijection source
    (residue.obj.domain.prod (gammaGroundGammaRVCodeLift gamma).domain)
  map_label : ∀ u : source, label (GammaGroundMap.prodFst _ _ (bij.map u)) =
    (X.label.restrict source_subset) u

/-- A finite disjoint cover of a labelled RV object by relative product pieces. -/
structure RelativeDecomposition (X : LabelledRVObject Λ k) where
  size : ℕ
  pieces : Fin size → RelativeProductPiece X
  disjoint : ∀ i j, i ≠ j → Disjoint (pieces i).source.carrier (pieces j).source.carrier
  cover : ∀ x, x ∈ X.domain.carrier ↔ ∃ i, x ∈ (pieces i).source.carrier

/-! ## Rectangle schemas over the label space -/

private def rowGraph (X : LabelledRVObject Λ k) :
    GammaGroundMap X.domain (GammaGroundDefSet.univ ambient.hc S_base
      (rawRVSpace (M := 𝕌) (e + X.arity))) :=
  (gammaGroundRVPack Λ X.domain).comp (X.label.pair (GammaGroundMap.id X.domain))

private def rowFormula (X : LabelledRVObject Λ k) :
    GammaDomainFormula S_base e X.arity (fun _ => .rv) := by
  refine ⟨rawDomain (rowGraph X).image, ?_⟩
  convert rawDomain_definable (rowGraph X).image using 1
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

private def totalRowBijection (X : LabelledRVObject Λ k) :
    GammaGroundBijection X.domain (originalRVTotalFamily Λ (rowFormula X)) := by
  let g := rowGraph X
  have hg : Function.Injective g := by
    intro u v h
    apply Subtype.ext
    funext i
    have h' : Fin.append (X.label u).val u.val = Fin.append (X.label v).val v.val :=
      congrArg Subtype.val h
    simpa only [Fin.append_right] using congrFun h' (Fin.natAdd e i)
  have he : g.image.carrier = (originalRVTotalFamily Λ (rowFormula X)).carrier := by
    ext x
    rw [originalRVTotalFamily_mem]
    change x ∈ g.image.carrier ↔ x ∘ Fin.castAdd X.arity ∈ Λ.carrier ∧
      rvValues x ∈ rawDomain g.image
    rw [rvValues_mem_rawDomain_iff]
    refine ⟨fun hx => ⟨?_, hx⟩, And.right⟩
    obtain ⟨u, rfl⟩ := hx
    have hp : Fin.append (X.label u).val u.val ∘ Fin.castAdd X.arity = (X.label u).val :=
      funext (Fin.append_left _ _)
    exact hp.symm ▸ (X.label u).property
  exact (GammaGroundBijection.ofCarrierEq he).comp ⟨g.toImage, g.toImage_bijective hg⟩

private theorem totalRowBijection_prefix (X : LabelledRVObject Λ k) (u : X.domain) :
    ((totalRowBijection X).map u).val ∘ Fin.castAdd X.arity = (X.label u).val :=
  funext (Fin.append_left _ _)

private def firstMatch {n m : ℕ} (C : Fin n → Labels m) (i : Fin n) : Labels m :=
  (C i).sdiff ⟨⋃ j : {j : Fin n // j < i}, (C j.val).carrier,
    GammaGroundDefinable.iUnion (fun j => (C j.val).definable)⟩

private theorem firstMatch_carrier {n m : ℕ} (C : Fin n → Labels m) (i : Fin n) :
    (firstMatch C i).carrier = GammaFiniteFirstMatch.first (fun j => (C j).carrier) i := by
  ext x
  change (_ ∧ x ∉ ⋃ j : {j : Fin n // j < i}, (C j.val).carrier) ↔
    (_ ∧ ∀ j, j < i → x ∉ (C j).carrier)
  simp only [Set.mem_iUnion, not_exists, Subtype.forall]

private theorem rectangleCatalogue (D : GammaDomainFormula S_base e k (fun _ => .rv)) (L : Labels e) :
    ∃ (n : ℕ) (A : Fin n → Labels e) (W : Fin n → RVRectangleDecompositionSchema D),
      (∀ i j, i ≠ j → Disjoint (A i).carrier (A j).carrier) ∧
      (∀ x, x ∈ L.carrier ↔ ∃ i, x ∈ (A i).carrier) ∧
      (∀ i (x : A i), (W i).Valid ambient.hc (rvValues x.val)) := by
  obtain ⟨J, hJ⟩ := rv_rectangle_finite_catalog ambient.hc ambient.G.model00
    ambient.G.uncountable.le ambient.G.saturated small_S.1 small_S.2
    ambient.G.nontrivial_definable_gamma (rawDomain L) (rawDomain_definable L) D
  let W := fun i => ((Fintype.equivFin ↥J).symm i).val
  let C := fun i => L.inter (ofRaw _ ((W i).valid_definable ambient.hc))
  have hc : ∀ x, x ∈ L.carrier ↔ ∃ i, x ∈ (C i).carrier := by
    intro x
    constructor
    · intro hx
      obtain ⟨w, hw, h⟩ := hJ (rvValues x) ⟨x, hx, rfl⟩
      let i := Fintype.equivFin ↥J ⟨w, hw⟩
      have hi : W i = w := congrArg Subtype.val ((Fintype.equivFin ↥J).symm_apply_apply ⟨w, hw⟩)
      exact ⟨i, hx, hi.symm ▸ h⟩
    · rintro ⟨i, hi⟩
      exact hi.1
  refine ⟨_, firstMatch C, W, ?_, ?_, ?_⟩
  · intro i j hij
    rw [firstMatch_carrier, firstMatch_carrier]
    exact GammaFiniteFirstMatch.disjoint _ i j hij
  · intro x
    simpa only [firstMatch_carrier] using (hc x).trans (GammaFiniteFirstMatch.cover
      (fun i => (C i).carrier) x)
  · intro i x
    exact x.property.1.2

private structure RectangleProduct {a : ℕ} (L : Labels e)
    (F : RVRectanglePieceSchema S_base e a (fun _ => .rv)) (Λ : Labels e) where
  target : Labels (e + (F.residueArity + F.freeArity))
  target_subset : target.carrier ⊆ (originalRVTotalFamily L F.target).carrier
  residueArity : ℕ
  residue : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) residueArity)
  finite_values : (rvUnitTupleValues '' residue.carrier).Finite
  gamma : GammaGroundGammaPiece ambient.hc S_base F.freeArity
  label : GammaGroundMap residue Λ
  bij : GammaGroundBijection target (residue.prod (gammaGroundRVUnitGammaPreimage gamma))
  map_label : ∀ u : target, (label (GammaGroundMap.prodFst _ _ (bij.map u))).val =
    u.val ∘ Fin.castAdd (F.residueArity + F.freeArity)

private def degreePiece {n m : ℕ} (X : LabelledRVObject Λ k) (hX : IsTotallyFinite X)
    (A : Labels X.arity) (hA : A.carrier ⊆ X.domain.carrier) (hne : A.carrier.Nonempty)
    (R : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) n))
    (hR : (rvUnitTupleValues '' R.carrier).Finite)
    (G : GammaGroundGammaPiece ambient.hc S_base m)
    (F : GammaGroundBijection A (R.prod (gammaGroundRVUnitGammaPreimage G)))
    (ℓ : GammaGroundMap R Λ)
    (hlabel : ∀ u : A, ℓ (GammaGroundMap.prodFst _ _ (F.map u)) = (X.label.restrict hA) u) :
    RelativeProductPiece X := by
  let hex := rvExchangeInput_of_earlier ambient.G.uncountable.le ambient.G.saturated ambient.G.model00
  let hγ := gammaRVAlgebraicityInput_of_earlier ambient.G.uncountable.le ambient.G.saturated
    ambient.G.model00
  let f := (X.p.restrict hA).comp F.symm.map
  have hf : f.FiniteFibres :=
    (show (X.p.restrict hA).FiniteFibres from hX.restrict A hA).comp
      (GammaGroundMap.finiteFibres_of_injective F.symm.bijective.injective)
  let q := F.map ⟨hne.choose, hne.choose_spec⟩
  have hG : G.carrier.Nonempty := ⟨rvUnitTupleValues q.val.2, q.property.2⟩
  let r : R := ⟨q.val.1, q.property.1⟩
  have hdeg := gammaGroundRVProduct_residue_rank_add_le hex ambient.G.uncountable.le
    ambient.G.saturated ambient.G.model00 hγ small_S.1 R G hG _ f hf r
  have hmk : m ≤ k := (Nat.le_add_left m _).trans hdeg
  choose U hU using gammaGroundRVProduct_RES_factor hex ambient.G.uncountable.le
    ambient.G.saturated ambient.G.model00 hγ small_S.1 R hR G hG _ f hf
  let eR := Classical.choice hU
  refine ⟨A, hA, m, hmk, U, G, ℓ.comp eR.symm.map,
    (eR.prodMap (gammaGroundRVUnitGammaCodeBijection G)).comp F, fun u => ?_⟩
  change ℓ (eR.symm.map (eR.map (GammaGroundMap.prodFst R _ (F.map u)))) = _
  rw [show eR.symm.map (eR.map _) = _ from eR.map.inverse_apply _ _]
  exact hlabel u

/-! ## Constant Gamma factors and finite residue support -/

private abbrev UnitSet (n : ℕ) :=
  GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) n)

private def unitLabels (A : Labels e) : UnitSet e :=
  ⟨{u | (fun i => (u i : RV0U)) ∈ A.carrier},
    A.definable.preimage (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace e) S_base.real))⟩

private def unitLabelBij (A : Labels e)
    (hA : ∀ r ∈ A.carrier, ∀ i, Values.vrv (r i) = 1) :
    GammaGroundBijection (unitLabels A) A where
  map := GammaGroundMap.ofGlobal _ _
    (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace e) S_base.real)) (fun u => u.property)
  bijective := by
    constructor
    · intro x y h
      apply Subtype.ext
      funext i
      exact Units.ext (congrArg (fun z : A => z.val i) h)
    · intro x
      have hn (i : Fin e) : x.val i ≠ 0 := by
        intro hz
        exact (1 : GammaU).property ((hA x.val x.property i).symm.trans
          ((Values.vrv_eq_infinity_iff _).mpr
            ((congrArg Subtype.val hz).trans RVOperations.zero_val)))
      let u : unitLabels A := ⟨fun i => Units.mk0 (x.val i) (hn i), x.property⟩
      exact ⟨u, Subtype.ext rfl⟩

private theorem unitLabels_finite (A : Labels e)
    (hA : ∀ r ∈ A.carrier, ∀ i, Values.vrv (r i) = 1) :
    (rvUnitTupleValues '' (unitLabels A).carrier).Finite := by
  apply (Set.finite_singleton (fun _ : Fin e => (1 : GammaU))).subset
  rintro _ ⟨u, hu, rfl⟩
  apply Set.mem_singleton_iff.mpr
  funext i
  exact Subtype.ext (hA _ hu i)

private def familyPrefix {a : ℕ} (A : Labels e)
    (D : GammaDomainFormula S_base e a (fun _ => .rv)) :
    GammaGroundMap (originalRVTotalFamily A D) A :=
  GammaGroundMap.ofGlobal _ _ (inflatedRVReindexMap S_base.real (Fin.castAdd a))
    (fun u => ((originalRVTotalFamily_mem A D u.val).mp u.property).1)

private theorem gamma_templates {a : ℕ} (A : Labels e)
    (hA : ∀ r ∈ A.carrier, ∀ i, Values.vrv (r i) = 1)
    (F : RVRectanglePieceSchema S_base e a (fun _ => .rv))
    (hF : ∀ r : A, F.Valid ambient.hc (rvValues r.val)) :
    ∃ N : ℕ, ∃ L : Fin N → UnitSet e,
      ∃ G : Fin N → GammaGroundGammaPiece ambient.hc S_base F.freeArity,
      (∀ i, (L i).carrier ⊆ (unitLabels A).carrier) ∧
      (∀ i j, i ≠ j → Disjoint (L i).carrier (L j).carrier) ∧
      (∀ u, u ∈ (unitLabels A).carrier ↔ ∃ i, u ∈ (L i).carrier) ∧
      (∀ i (u : unitLabels A), u.val ∈ (L i).carrier → ∀ v,
        Fin.append (rvUnitValues u.val) (rvUnitValues v) ∈ F.gamma.val ↔
          rvUnitTupleValues v ∈ (G i).carrier) := by
  let U := unitLabels A
  let T := originalGammaFamilyRealization U F.gamma
  have hGamma (u : U) : originalGammaSourceValid ambient.hc F.gamma (rvUnitValues u.val) :=
    F.euler.source_valid F.gamma _ (hF ((unitLabelBij A hA).map u)).2.1
  obtain ⟨N, L, G, hL, _, hd, hc, hg⟩ :=
    residue_gamma_family_templates ambient.G.uncountable.le ambient.G.saturated ambient.G.model00
      small_S.1 small_S.2 ambient.G.nontrivial_definable_gamma T U (unitLabels_finite A hA)
      (fun u v h => originalGammaFamilyRealization_projection U F.gamma u v h)
  refine ⟨N, L, G, hL, hd, hc, ?_⟩
  intro i u hu v
  exact (originalGammaRawUnits_row F.gamma ((unitLabelBij A hA).map u).val v (hGamma u)).trans
    (((originalGammaFamilyRealization_row U F.gamma hGamma u _).symm).trans (hg i u.val hu _))

private theorem finite_coded_residue {a : ℕ} (A : Labels e)
    (hA : ∀ r ∈ A.carrier, ∀ i, Values.vrv (r i) = 1)
    (F : RESSetSchema S_base e a (fun _ => .rv))
    (hF : ∀ r : A, F.Valid ambient.hc (rvValues r.val)) :
    (rvUnitTupleValues '' (gammaGroundRVNonzeroTupleCodeMap
      (originalRVTotalFamily A F.domain)).image.carrier).Finite := by
  -- The unit code retains zero coordinates while recording each row's valuation pattern.
  let P := originalRVTotalFamily A F.domain
  let b := unitLabelBij A hA
  let l := b.symm.map.comp (familyPrefix A F.domain)
  let c := gammaGroundRVNonzeroTupleCodeMap P
  let v := (GammaGroundMap.ofGlobal _ (GammaGroundDefSet.univ ambient.hc S_base
    ((volumeGammaSpace ambient.hc).power (Fin ((e+a)*2))))
    (rvUnitGammaMap ambient.hc S_base.real ((e+a)*2))
    (fun _ => Set.mem_univ _)).comp c
  let T := (l.pair v).image
  have ht (u : unitLabels A) : {g | (u.val,g) ∈ T.carrier}.Finite := by
    let r := b.map u
    have hf := ((F.valid_iff_finite_values ambient.hc (rvValues r.val)).mp (hF r)).2.1
    let f (g : Fin ((e + a)*2) → GammaU) := fun i => (g i).val
    have hi : Function.Injective f := fun x y h => funext fun i => Subtype.ext (congrFun h i)
    let code (w : Fin a → Values.GammaTop (M := 𝕌)) :=
      rvNonzeroTupleValueCode (Fin.append (fun _ : Fin e => (1 : Values.GammaTop (M := 𝕌))) w)
    apply ((hf.image code).preimage hi.injOn).subset
    rintro g ⟨x, hx⟩
    have he : l x = u := Subtype.ext (congrArg Prod.fst hx)
    have hp : x.val ∘ Fin.castAdd a = r.val := by
      have h := congrArg (fun t : unitLabels A => (b.map t).val) he
      change (b.map (b.map.inverse b.bijective (familyPrefix A F.domain x))).val = r.val at h
      rw [GammaGroundMap.apply_inverse] at h
      exact h
    let y := x.val ∘ Fin.natAdd e
    have happ : Fin.append r.val y = x.val := by
      rw [← hp]
      exact Fin.append_castAdd_natAdd
    have hy : rvValues y ∈ F.rowDomain (rvValues r.val) := by
      change Fin.append (rvValues r.val) (rvValues y) ∈ F.domain.val
      rw [← rvValues_append, happ]
      exact ((originalRVTotalFamily_mem A F.domain x.val).mp x.property).2
    refine ⟨rawRVValuePattern (rvValues y), ⟨rvValues y, hy, rfl⟩, ?_⟩
    have hv : rvUnitTupleValues (rvNonzeroTupleCode x.val) = g := congrArg Prod.snd hx
    change code (rawRVValuePattern (rvValues y)) = f g
    rw [← hv]
    change _ = fun i => (rvUnitTupleValues (rvNonzeroTupleCode x.val) i).val
    rw [rvNonzeroTupleCode_values, ← happ, rawRVValuePattern_of_tuple]
    apply congrArg rvNonzeroTupleValueCode
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (hA r.val r.property j).symm
    · simp only [Fin.append_right]
  have hsub (x : (rawRVUnitSpace (M := 𝕌) e).Carrier)
      (g : Fin ((e+a)*2) → GammaU) (h : (x,g) ∈ T.carrier) :
      x ∈ (unitLabels A).carrier := by
    obtain ⟨p,hp⟩ := h
    have he : (l p).val = x := congrArg Prod.fst hp
    exact he ▸ (l p).property
  obtain ⟨N, L, G, hL, _, _, hcov, hrow⟩ :=
    residue_gamma_family_templates ambient.G.uncountable.le ambient.G.saturated ambient.G.model00
      small_S.1 small_S.2 ambient.G.nontrivial_definable_gamma T (unitLabels A)
      (unitLabels_finite A hA) hsub
  let H (i : Fin N) : Set (Fin ((e+a)*2) → GammaU) :=
    if (L i).carrier.Nonempty then (G i).carrier else ∅
  have hH (i : Fin N) : (H i).Finite := by
    by_cases h : (L i).carrier.Nonempty
    · obtain ⟨u, hu⟩ := h
      have hf := ht ⟨u,hL i hu⟩
      have he : {g | (u,g) ∈ T.carrier} = (G i).carrier := Set.ext (hrow i u hu)
      change (if (L i).carrier.Nonempty then (G i).carrier else ∅).Finite
      rw [ite_eq_left ⟨u,hu⟩, ← he]
      exact hf
    · change (if (L i).carrier.Nonempty then (G i).carrier else ∅).Finite
      rw [ite_eq_right h]
      exact Set.finite_empty
  apply (Set.finite_iUnion hH).subset
  rintro g ⟨u,⟨x,hx⟩,rfl⟩
  obtain ⟨i, hi⟩ := (hcov (l x).val).mp (l x).property
  apply Set.mem_iUnion.mpr
  refine ⟨i, ?_⟩
  change _ ∈ (if (L i).carrier.Nonempty then (G i).carrier else ∅)
  rw [ite_eq_left ⟨(l x).val,hi⟩]
  apply (hrow i (l x).val hi _).mp
  exact ⟨x, Prod.ext rfl (congrArg rvUnitTupleValues hx)⟩

private theorem rectangleProducts {a : ℕ} (A : Labels e)
    (F : RVRectanglePieceSchema S_base e a (fun _ => .rv))
    (hA : A.carrier ⊆ Λ.carrier) (hΛ : ∀ r ∈ Λ.carrier, ∀ i, Values.vrv (r i) = 1)
    (hv : ∀ r : A, F.Valid ambient.hc (rvValues r.val)) :
    ∃ n : ℕ, ∃ B : Fin n → RectangleProduct A F Λ,
      (∀ i j, i ≠ j → Disjoint (B i).target.carrier (B j).target.carrier) ∧
      ∀ x, x ∈ (originalRVTotalFamily A F.target).carrier ↔ ∃ i, x ∈ (B i).target.carrier := by
  have ha : ∀ r ∈ A.carrier, ∀ i, Values.vrv (r i) = 1 := fun r h => hΛ r (hA h)
  obtain ⟨n, L, G, _, hd, hcov, hrow⟩ := gamma_templates A ha F hv
  let P := originalRVTotalFamily A F.residue.domain
  let U := GammaGroundDefSet.univ ambient.hc S_base (rawRVUnitSpace (M := 𝕌) F.freeArity)
  let l := (unitLabelBij A ha).symm.map.comp (familyPrefix A F.residue.domain)
  let Pj (j : Fin n) := l.preimage (L j)
  let Q (j : Fin n) := (Pj j).prod (gammaGroundRVUnitGammaPreimage (G j))
  have hPj (j : Fin n) (x : P) : x.val ∈ (Pj j).carrier ↔ (l x).val ∈ (L j).carrier := by
    constructor
    · rintro ⟨y,hy,h⟩
      rw [Subtype.ext hy] at h
      exact h
    · exact fun h => ⟨x,rfl,h⟩
  have hpSub (j : Fin n) : (Pj j).carrier ⊆ P.carrier :=
    fun _ ⟨y,hy,_⟩ => hy ▸ y.property
  let i : Fin e → Fin (e + F.residueArity) := Fin.castAdd F.residueArity
  let D := (rawParameterProjectionRecode S_base i).domain F.gamma
  have hD (x : P) : originalGammaSourceValid ambient.hc D (rvValues x.val) := by
    have h := (rawParameterProjectionRecode_euler_valid_iff ambient.hc i F.euler F.gamma
      (rvValues x.val) (fun j => (x.val j).property)).mp
        (hv (familyPrefix A F.residue.domain x)).2.1
    exact (F.euler.recode (rawParameterProjectionRecode S_base i)).source_valid D _ h
  let T := originalRVTotalFamily P D
  let pack := rawGammaTotalPacking (n := F.freeArity) P
  let T' := pack.inverseImage T
  let pack' := pack.restrictTarget T (originalRVTotalFamily_subset_gamma_packing P D hD)
  let assoc := originalProductTotalBijection A F.residue.domain F.gamma
  let E := pack'.symm.comp assoc
  have hMem (x : P.prod U) :
      x.val ∈ T'.carrier ↔
        Fin.append (rvValues ((familyPrefix A F.residue.domain ⟨x.val.1,x.property.1⟩).val))
            (rvUnitValues x.val.2) ∈ F.gamma.val := by
    rw [groundBijection_inverseImage_at pack T x,rawGammaTotalPacking_value,
      originalRVTotalFamily_append_mem]
    simp only [x.property.1, true_and]
    have hh := rawParameterProjectionRecode_domain_agreement i F.gamma
      (rvValues x.val.1) (fun j => (x.val.1 j).property)
    exact (hh (rvUnitValues x.val.2)).symm
  have hProd (j : Fin n) : (Q j).carrier ⊆ T'.carrier := by
    intro y hy
    let x : P.prod U := ⟨y,hpSub j hy.1,Set.mem_univ _⟩
    let r := l ⟨x.val.1,x.property.1⟩
    have hr := (hPj j ⟨x.val.1,x.property.1⟩).mp hy.1
    have hh := (hrow j r hr x.val.2).mpr hy.2
    apply (hMem x).mpr
    have eq : (unitLabelBij A ha).map r = familyPrefix A F.residue.domain ⟨x.val.1,x.property.1⟩ :=
      GammaGroundMap.apply_inverse _ _ _
    rw [← eq]
    exact hh
  have hProdCover (x : T') : ∃ j, x.val ∈ (Q j).carrier := by
    let u : P.prod U := ⟨x.val,pack.inverseImage_subset T x.property⟩
    let r := l ⟨u.val.1,u.property.1⟩
    obtain ⟨j,hj⟩ := (hcov r.val).mp r.property
    refine ⟨j,(hPj j ⟨u.val.1,u.property.1⟩).mpr hj, (hrow j r hj u.val.2).mp ?_⟩
    have h := (hMem u).mp x.property
    have eq : (unitLabelBij A ha).map r = familyPrefix A F.residue.domain ⟨u.val.1,u.property.1⟩ :=
      GammaGroundMap.apply_inverse _ _ _
    rw [← eq] at h
    exact h
  have hProdDisjoint (j k : Fin n) (hjk : j ≠ k) :
      Disjoint (Q j).carrier (Q k).carrier := by
    apply Set.disjoint_left.mpr
    intro y hyj hyk
    let x : P := ⟨y.1,hpSub j hyj.1⟩
    exact Set.disjoint_left.mp (hd j k hjk) ((hPj j x).mp hyj.1) ((hPj k x).mp hyk.1)
  have hfin := finite_coded_residue A ha F.residue (fun r => (hv r).1)
  let code (j : Fin n) := gammaGroundRVNonzeroTupleCodeMap (Pj j)
  let codeBij (j : Fin n) := gammaGroundRVNonzeroTupleCodeBijection ambient.G.model00 (Pj j)
  have hcodeFin (j : Fin n) : (rvUnitTupleValues '' (code j).image.carrier).Finite := by
    apply hfin.subset
    apply Set.image_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,hpSub j x.property⟩,rfl⟩
  let B (j : Fin n) : RectangleProduct A F Λ :=
    { target := E.inverseImage (Q j)
      target_subset := E.inverseImage_subset (Q j)
      residueArity := (e+F.residueArity)*2
      residue := (code j).image
      finite_values := hcodeFin j
      gamma := G j
      label := (GammaGroundMap.inclusion hA).comp
        (((familyPrefix A F.residue.domain).restrict (hpSub j)).comp (codeBij j).symm.map)
      bij := ((codeBij j).prodMap (GammaGroundBijection.id _)).comp (E.restrictTarget (Q j) (hProd j))
      map_label := by
        intro u
        let u' : originalRVTotalFamily A F.target := ⟨u.val,E.inverseImage_subset (Q j) u.property⟩
        let y := (E.restrictTarget (Q j) (hProd j)).map u
        let v : Pj j := ⟨y.val.1,y.property.1⟩
        change ((codeBij j).symm.map ((codeBij j).map v)).val ∘ i =
          u.val ∘ Fin.castAdd (F.residueArity+F.freeArity)
        change ((codeBij j).map.inverse (codeBij j).bijective ((codeBij j).map v)).val ∘ i = _
        rw [GammaGroundMap.inverse_apply]
        have he := congrArg Subtype.val
          (GammaGroundMap.apply_inverse pack'.map pack'.bijective (assoc.map u'))
        change Fin.append v.val (fun j => ((E.map u').val.2 j : RV0U)) =
          u.val ∘ finCongr (Nat.add_assoc e F.residueArity F.freeArity) at he
        funext t
        have hh := congrFun he (Fin.castAdd F.freeArity (i t))
        rw [Fin.append_left] at hh
        exact hh.trans (congrArg u.val (Fin.ext rfl)) }
  refine ⟨n,B,?_,?_⟩
  · intro j k hjk
    apply Set.disjoint_left.mpr
    intro x hx hy
    let u : originalRVTotalFamily A F.target := ⟨x,(B j).target_subset hx⟩
    exact Set.disjoint_left.mp (hProdDisjoint j k hjk)
      ((groundBijection_inverseImage_at E (Q j) u).mp hx)
      ((groundBijection_inverseImage_at E (Q k) u).mp hy)
  · intro x
    constructor
    · intro hx
      let u : originalRVTotalFamily A F.target := ⟨x,hx⟩
      obtain ⟨j,hj⟩ := hProdCover (E.map u)
      exact ⟨j,(groundBijection_inverseImage_at E (Q j) u).mpr hj⟩
    · rintro ⟨j,hj⟩
      exact (B j).target_subset hj

/-- A totally finite object with residue labels admits a finite relative product decomposition. -/
theorem exists_relativeDecomposition (L : ResidueLabels e)
    (X : LabelledRVObject L.toGammaGroundDefSet k) (hX : IsTotallyFinite X) :
    Nonempty (RelativeDecomposition X) := by
  let Λ := L.toGammaGroundDefSet
  let D := rowFormula X
  obtain ⟨N, A, W, hAd, hAc, hW⟩ := rectangleCatalogue D Λ
  let Cell := Σ i : Fin N, Fin (W i).size
  let F (c : Cell) := (W c.1).cells c.2
  let S (c : Cell) := originalRVTotalFamily (A c.1) (F c).source
  let Y := totalRowBijection X
  have hScover (x) : x ∈ (originalRVTotalFamily Λ D).carrier ↔ ∃ c, x ∈ (S c).carrier := by
    rw [originalRVTotalFamily_mem]
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨i, hi⟩ := (hAc _).mp h₁
      have hx := (originalRVTotalFamily_mem (A i) D x).mpr ⟨hi, h₂⟩
      obtain ⟨j, hj⟩ := ((W i).total_partition (A i) (hW i)).2 x |>.mp hx
      exact ⟨⟨i, j⟩, hj⟩
    · rintro ⟨⟨i, j⟩, hj⟩
      have hx := ((W i).total_partition (A i) (hW i)).2 x |>.mpr ⟨j, hj⟩
      obtain ⟨h₁, h₂⟩ := (originalRVTotalFamily_mem (A i) D x).mp hx
      exact ⟨(hAc _).mpr ⟨i, h₁⟩, h₂⟩
  have hSdis (c d : Cell) (hne : c ≠ d) : Disjoint (S c).carrier (S d).carrier := by
    obtain ⟨i, j⟩ := c
    obtain ⟨i', j'⟩ := d
    by_cases hi : i = i'
    · subst i'
      exact ((W i).total_partition (A i) (hW i)).1 j j'
        (fun h => hne (by subst j'; rfl))
    · apply Set.disjoint_left.mpr
      intro x hx hy
      exact Set.disjoint_left.mp (hAd i i' hi)
        ((originalRVTotalFamily_mem _ _ x).mp hx).1 ((originalRVTotalFamily_mem _ _ x).mp hy).1
  have hvalid (c : Cell) (r : A c.1) : (F c).Valid ambient.hc (rvValues r.val) :=
    (hW c.1 r).2.1 c.2
  let E (c : Cell) := originalRVTotalBijection (A c.1) (F c).source (F c).target (F c).graph
    (fun r => (hvalid c r).2.2)
  choose n P hPd hPc using fun c : Cell =>
    rectangleProducts (A c.1) (F c) (fun _ hx => (hAc _).mpr ⟨c.1, hx⟩) L.value_one (hvalid c)
  let Index := Σ c : Cell, Fin (n c)
  let U (i : Index) := (E i.1).inverseImage (P i.1 i.2).target
  have hUs (i : Index) : (U i).carrier ⊆ (originalRVTotalFamily Λ D).carrier :=
    fun x hx => (hScover x).mpr ⟨i.1, (E i.1).inverseImage_subset _ hx⟩
  have hUcover (x) : x ∈ (originalRVTotalFamily Λ D).carrier ↔ ∃ i, x ∈ (U i).carrier := by
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := (hScover x).mp hx
      obtain ⟨j, hj⟩ := ((groundBijection_pullback_partition (E c) (fun j => (P c j).target)
        (hPd c) (hPc c)).2 x).mp hc
      exact ⟨⟨c, j⟩, hj⟩
    · rintro ⟨i, hi⟩
      exact hUs i hi
  have hUdis (i j : Index) (hne : i ≠ j) : Disjoint (U i).carrier (U j).carrier := by
    obtain ⟨c, i⟩ := i
    obtain ⟨d, j⟩ := j
    by_cases h : c = d
    · subst d
      exact (groundBijection_pullback_partition (E c) (fun j => (P c j).target)
        (hPd c) (hPc c)).1 i j (fun h => hne (by subst j; rfl))
    · apply Set.disjoint_left.mpr
      intro x hx hy
      exact Set.disjoint_left.mp (hSdis c d h)
        ((E c).inverseImage_subset _ hx) ((E d).inverseImage_subset _ hy)
  let B (i : Index) := Y.inverseImage (U i)
  have hBs (i : Index) : (B i).carrier ⊆ X.domain.carrier := Y.inverseImage_subset _
  obtain ⟨hd, hc⟩ := groundBijection_pullback_partition Y U hUdis hUcover
  -- A point in the piece supplies the witnesses needed for the rank bound.
  let NonemptyIndex := {i : Index // (B i).carrier.Nonempty}
  let piece (i : NonemptyIndex) : RelativeProductPiece X := by
    let p := P i.val.1 i.val.2
    let g := Y.restrictTarget (U i.val) (hUs i.val)
    let f := (E i.val.1).restrictTarget p.target p.target_subset
    refine degreePiece X hX (B i.val) (hBs i.val) i.property p.residue p.finite_values p.gamma
      (p.bij.comp (f.comp g)) p.label (fun u => ?_)
    apply Subtype.ext
    change (p.label (GammaGroundMap.prodFst _ _ (p.bij.map (f.map (g.map u))))).val =
      (X.label ⟨u.val, hBs i.val u.property⟩).val
    rw [p.map_label]
    change ((E i.val.1).map ⟨(g.map u).val, _⟩).val ∘ Fin.castAdd _ = _
    rw [originalRVTotalBijection_preserves_base]
    exact totalRowBijection_prefix X ⟨u.val, hBs i.val u.property⟩
  let idx := (Fintype.equivFin NonemptyIndex).symm
  refine ⟨⟨_, fun i => piece (idx i), ?_, ?_⟩⟩
  · intro i j h
    exact hd (idx i).val (idx j).val (fun he => h (idx.injective (Subtype.ext he)))
  · intro x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := (hc x).mp hx
      let t : NonemptyIndex := ⟨i, x, hi⟩
      exact ⟨Fintype.equivFin NonemptyIndex t, by
        change x ∈ (B (idx (Fintype.equivFin NonemptyIndex t)).val).carrier
        rw [show idx (Fintype.equivFin NonemptyIndex t) = t from
          (Fintype.equivFin NonemptyIndex).symm_apply_apply t]
        exact hi⟩
    · rintro ⟨i, hi⟩
      exact (hc x).mpr ⟨(idx i).val, hi⟩

/-! ## Product decompositions on fibres -/

private def rowProdBijection {l m : ℕ}
    (X : LabelledRVObject Λ k) (V : LabelledRVObject Λ l)
    (G : Labels m) (F : GammaGroundBijection X.domain (V.domain.prod G))
    (hF : ∀ u : X.domain, V.label ⟨(F.map u).val.1, (F.map u).property.1⟩ = X.label u)
    (r : Λ) :
    GammaGroundBijection (row r X).domain
      ((row r V).domain.prod (G.monoReal Set.subset_union_left)) := by
  let F' : GammaGroundBijection
      (X.domain.monoReal (T := (Br r.val).real) Set.subset_union_left)
      ((V.domain.prod G).monoReal Set.subset_union_left) :=
    ⟨F.map.monoReal _, F.bijective⟩
  let Y := (row r V).domain.prod (G.monoReal Set.subset_union_left)
  have hY : Y.carrier ⊆ ((V.domain.prod G).monoReal
      (T := (Br r.val).real) Set.subset_union_left).carrier := by
    rintro _ ⟨⟨v, hv, _⟩, hg⟩
    exact ⟨hv ▸ v.property, hg⟩
  have hpre : (row r X).domain.carrier = (F'.inverseImage Y).carrier := by
    ext x
    change (∃ u : X.domain, u.val = x ∧ X.label u = r) ↔
      ∃ u : X.domain, u.val = x ∧ (F.map u).val ∈ Y.carrier
    constructor
    · rintro ⟨u, rfl, hu⟩
      exact ⟨u, rfl, ⟨⟨⟨(F.map u).val.1, (F.map u).property.1⟩, rfl,
        (hF u).trans hu⟩, (F.map u).property.2⟩⟩
    · rintro ⟨u, rfl, ⟨⟨v, hv, hr⟩, _⟩⟩
      have he : v = (⟨(F.map u).val.1, (F.map u).property.1⟩ : V.domain) :=
        Subtype.ext hv
      exact ⟨u, rfl, (hF u).symm.trans (he ▸ hr)⟩
  exact (F'.restrictTarget Y hY).comp (GammaGroundBijection.ofCarrierEq hpre)

private theorem rowRESProperty {l : ℕ} (r : Λ) (V : LabelledRVObject Λ l)
    (hV : ((fun t : Fin V.arity → RV0U => fun i => Values.vrv (t i)) '' V.domain.carrier).Finite) :
    gammaGroundResProperty (row r V) := by
  apply hV.subset
  rintro _ ⟨x, ⟨v, rfl, _⟩, rfl⟩
  exact ⟨v.val, v.property, rfl⟩

namespace RelativeProductPiece

variable {X : LabelledRVObject Λ k}

/-- The RES factor with its given label. -/
def residueObject (P : RelativeProductPiece X) : LabelledRVObject Λ (k - P.freeArity) where
  arity := P.residue.obj.arity
  domain := P.residue.obj.domain
  p := P.residue.obj.volume
  label := P.label
  nonzero := P.residue.obj.nonzero
  fibre_finite _ y := (P.residue.obj.finite ⟨y, Set.mem_univ _⟩).subset fun _ h =>
    Subtype.ext h.2

/-- The Gamma factor over the base with the row parameter adjoined. -/
def gammaRow (P : RelativeProductPiece X) (r : Λ) :
    GammaGroundGammaPiece ambient.hc (Br r.val) P.freeArity :=
  P.gamma.monoReal Set.subset_union_left

/-- The RES fibre with structure of degree given by the residue factor. -/
def residueRow (P : RelativeProductPiece X) (r : Λ) :
    GammaGroundRESObject ambient.hc (Br r.val) (k - P.freeArity) :=
  ⟨row r P.residueObject, rowRESProperty r P.residueObject P.residue.property⟩

/-- Each source fibre is definably bijective to its RES fibre times the sharp Gamma factor. -/
def rowBijection (P : RelativeProductPiece X) (r : Λ) :
    GammaGroundBijection (row r (X.restrict P.source P.source_subset)).domain
      ((P.residueRow r).obj.domain.prod (gammaGroundGammaRVCodeLift (P.gammaRow r)).domain) := by
  let G := (gammaGroundGammaRVCodeLift P.gamma).domain
  have hg : (G.monoReal (T := (Br r.val).real) Set.subset_union_left).carrier =
      (gammaGroundGammaRVCodeLift (P.gammaRow r)).domain.carrier := by
    ext t
    change t ∈ G.carrier ↔ _
    rw [gammaGroundGammaRVCodeLift_mem, gammaGroundGammaRVCodeLift_mem]
    rfl
  exact ((GammaGroundBijection.id _).prodMap (GammaGroundBijection.ofCarrierEq hg)).comp
    (rowProdBijection (X.restrict P.source P.source_subset) P.residueObject G P.bij P.map_label r)

/-- The fibre bijection as an underlying chart isomorphism for `nativeRVEvaluation_monomial`. -/
def rowChartIso (P : RelativeProductPiece X) (r : Λ) :
    RVUnderlyingIsomorphisms.Iso
      (Section3RVChartBridge.chart (row r (X.restrict P.source P.source_subset)))
      (RVMeasuredProduct.product (Section3RVChartBridge.chartRES (P.residueRow r)).toChart
        (GammaOrdinaryCharts.sharpChart (Section3GammaChartBridge.chart (P.gammaRow r)))) := by
  let V := (P.residueRow r).obj
  let I := P.gammaRow r
  let G := gammaGroundGammaRVCodeLift I
  let F : GammaGroundBijection (row r (X.restrict P.source P.source_subset)).domain
      (G.product V).domain :=
    (gammaGroundRVPackBijection G.domain V.domain).comp
      ((GammaGroundBijection.prodSwap V.domain G.domain).comp (P.rowBijection r))
  let A := Section3RVChartBridge.chart G
  let B := GammaOrdinaryCharts.sharpChart (Section3GammaChartBridge.chart I)
  have hD : A.domain = B.domain := Section3GammaRVCodeBridge.rawDomain_codeLift I
  let f : RVUnderlyingIsomorphisms.Iso A B :=
    RVUnderlyingIsomorphisms.ofMap A B id
      (RVSharpCharts.identity_graph_definable _ _ A.domain_definable)
      (by rw [hD]; exact Set.bijOn_id _)
  exact RVUnderlyingIsomorphisms.trans (nativeRVObjectUnderlyingIso F)
    (RVUnderlyingIsomorphisms.trans
      (RVUnderlyingIsomorphisms.ofFixed (Section3RVProductBridge.productIso G V))
      (RVUnderlyingProducts.productIso (RVUnderlyingIsomorphisms.refl _) f))

end RelativeProductPiece

/-- The fibres of the source pieces partition the fibre of the original object. -/
theorem RelativeDecomposition.row_partition {X : LabelledRVObject Λ k}
    (D : RelativeDecomposition X) (r : Λ) :
    (∀ i j : Fin D.size, i ≠ j →
      Disjoint (row r (X.restrict (D.pieces i).source (D.pieces i).source_subset)).domain.carrier
        (row r (X.restrict (D.pieces j).source (D.pieces j).source_subset)).domain.carrier) ∧
    (∀ x, x ∈ (row r X).domain.carrier ↔
      ∃ i : Fin D.size, x ∈
        (row r (X.restrict (D.pieces i).source (D.pieces i).source_subset)).domain.carrier) := by
  constructor
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨u, hu, _⟩ ⟨v, hv, _⟩
    exact Set.disjoint_left.mp (D.disjoint i j hij) (hu ▸ u.property) (hv ▸ v.property)
  · intro x
    constructor
    · rintro ⟨u, rfl, hu⟩
      obtain ⟨i, hi⟩ := (D.cover u.val).mp u.property
      exact ⟨i, ⟨⟨u.val, hi⟩, rfl, hu⟩⟩
    · rintro ⟨i, u, rfl, hu⟩
      exact ⟨⟨u.val, (D.pieces i).source_subset u.property⟩, rfl, hu⟩

end MotivicDuality.Section2.Labelled
