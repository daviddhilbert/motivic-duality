import MotivicDualitySection2.LabelledBounded
import MotivicDualitySection2.RelativeDecomposition
import FubiniTheorems.Decomposition.GlobalAngularPartition
import FubiniTheorems.Prerequisites.Grothendieck.RVAngularGammaWeights
import «section 4».RVBoundedDecomposition
import «section 8».HmLattice

/-! # Product decompositions with residue labels and valuation data -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section6 (rvTailIndex)
open DiamondIntegral.Section4.Section3RVCodeBridge
open DiamondIntegral.Section8.Closed (ambient)
open IntegrationInACVF.Section3 IntegrationInACVF.Section3ACVF
open IntegrationInACVF.Section6
open Labelled

private abbrev UnitRV := (CanonicalRV.RVSort 𝕌)ˣ

private abbrev UnitSet (n : ℕ) :=
  GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) n)

variable {e k n : ℕ} {Λ : ResidueLabels e}

/-- The form-one weight followed by the structural coordinate values, in multiplicative notation. -/
def labelledFormOneData (U : LabelledRVObject Λ.toGammaGroundDefSet k) (u : U.domain) :
    Fin (k + 1) → GammaU :=
  Fin.cases (∏ i : Fin k, codeValue ((U.p u).val i).val)
    (fun i => codeValue ((U.p u).val i).val)

/-- A labelled product piece with bounded Gamma support that determines the form-one data and
the original domain values used in the lattice test. -/
structure LabelledLatticePiece (U : LabelledRVObject Λ.toGammaGroundDefSet k)
    extends RelativeProductPiece U where
  gamma_bounded : ∃ β : GammaU, ∀ (γ : Fin freeArity → GammaU), γ ∈ gamma.carrier →
    ∀ i, β⁻¹ ≤ γ i ∧ γ i ≤ β
  dataMap : (Fin freeArity → GammaU) → Fin (k + 1) → GammaU
  data_definable : ∀ i, FullGammaFunction (integrationGammaBase S_base) (fun γ => dataMap γ i)
  map_data : ∀ (u : source) (γ : Fin freeArity → GammaU), γ ∈ gamma.carrier →
    (∀ i, Values.vrv ((bij.map u).val.2 i) = (γ i).val) →
    labelledFormOneData U ⟨u.val, source_subset u.property⟩ = dataMap γ
  domainValues : (Fin freeArity → GammaU) → Fin U.arity → GammaU
  domainValues_definable : ∀ i,
    FullGammaFunction (integrationGammaBase S_base) (fun γ => domainValues γ i)
  map_domainValues : ∀ (u : source) (γ : Fin freeArity → GammaU), γ ∈ gamma.carrier →
    (∀ i, Values.vrv ((bij.map u).val.2 i) = (γ i).val) →
    (fun i => codeValue (u.val i).val) = domainValues γ

/-- A finite disjoint cover by labelled product pieces carrying their form-one data. -/
structure LabelledLatticeDecomposition (U : LabelledRVObject Λ.toGammaGroundDefSet k) where
  size : ℕ
  pieces : Fin size → LabelledLatticePiece U
  disjoint : ∀ i j, i ≠ j → Disjoint (pieces i).source.carrier (pieces j).source.carrier
  cover : ∀ x, x ∈ U.domain.carrier ↔ ∃ i, x ∈ (pieces i).source.carrier

private theorem singleCharacter (j : Fin n) (x : Fin n → UnitRV) :
    integerCharacter (Pi.single j 1) x = x j := by
  unfold integerCharacter
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem labelAngularCell {A : Set (Fin n → UnitRV)} (E : RVAngularCell A)
    (idx : Fin e → Fin n) (hl : ∀ x ∈ A, ∀ i, rvUnitValueHom (x (idx i)) = 1) :
    ∃ F : RVAngularCell A, ∀ x y : Fin n → UnitRV,
      (∀ i, integerMonomialBasisEquiv F.basis x (F.active i) =
        integerMonomialBasisEquiv F.basis y (F.active i)) →
      ∀ j, x (idx j) = y (idx j) := by
  -- Both the existing active characters and the residue labels have finite value image.
  let W : Set (Fin n → ℤ) := {w | (characterValueImage rvUnitValueHom A w).Finite}
  have hOld (i : Fin E.residueArity) : E.basis (E.active i) ∈ W := by
    apply (E.finite_values.image (fun z => z i)).subset
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hLabel (i : Fin e) : Pi.single (idx i) (1 : ℤ) ∈ W := by
    apply (Set.finite_singleton (1 : GammaU)).subset
    rintro _ ⟨x, hx, rfl⟩
    change rvUnitValueHom (integerCharacter (Pi.single (idx i) 1) x) = 1
    rw [singleCharacter]
    exact hl x hx i
  obtain ⟨r, F, hr, hfinite, hdep⟩ :=
    rv_exists_monomial_residue_coordinates A W (fun _ h => h)
  refine ⟨⟨r, F.bM, F.f, hr, hfinite, ?_⟩, ?_⟩
  · intro x hx y ha hf
    apply E.invariant x hx y
    · intro i
      exact hdep _ (Submodule.subset_span (hOld i)) x y ha
    · intro i _
      change rvUnitValueHom (integerMonomialMap (integerBasisMatrix E.basis) x i) =
        rvUnitValueHom (integerMonomialMap (integerBasisMatrix E.basis) y i)
      have hv := funext (integerMonomialBasis_value_eq_of_active_and_free rvUnitValueHom F x y ha hf)
      have he := congrFun (congrArg (integerMonomialMap (integerBasisMatrix E.basis)) hv) i
      simpa only [← monomial_map_value] using he
  · intro x y ha i
    simpa only [singleCharacter] using hdep _ (Submodule.subset_span (hLabel i)) x y ha

private def graphMap (U : LabelledRVObject Λ.toGammaGroundDefSet k) :
    GammaGroundMap U.domain
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) (U.arity + k))) :=
  (gammaGroundRVPack U.domain _).comp ((GammaGroundMap.id U.domain).pair U.p)

private theorem graphMap_value (U : LabelledRVObject Λ.toGammaGroundDefSet k) (u : U.domain) :
    (graphMap U u).val = Fin.append u.val (U.p u).val := rfl

private def unitsOf (A : Labels n) : UnitSet n :=
  ⟨{u | (fun i => (u i : RV0U)) ∈ A.carrier},
    A.definable.preimage (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace n) S_base.real))⟩

private def unitsBijection (A : Labels n)
    (hA : ∀ x ∈ A.carrier, ∀ i, x i ≠ 0) : GammaGroundBijection (unitsOf A) A where
  map := GammaGroundMap.ofGlobal _ _
    (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace n) S_base.real)) (fun u => u.property)
  bijective := by
    constructor
    · intro u v h
      apply Subtype.ext
      funext i
      exact Units.ext (congrArg (fun z : A => z.val i) h)
    · intro x
      exact ⟨⟨fun i => Units.mk0 (x.val i) (hA x.val x.property i), x.property⟩, Subtype.ext rfl⟩

private abbrev packedGraph (U : LabelledRVObject Λ.toGammaGroundDefSet k) : UnitSet (U.arity + k) :=
  unitsOf (graphMap U).image

private theorem rvZero_eq_zero : (DiamondIntegral.Section2.rvZero 𝕌 : RV0U) = 0 :=
  Subtype.ext RVOperations.zero_val.symm

private theorem graphMapNonzero (U : LabelledRVObject Λ.toGammaGroundDefSet k) (hU : U.doublyBounded) :
    ∀ x ∈ (graphMap U).image.carrier, ∀ i, x i ≠ 0 := by
  rintro _ ⟨u, rfl⟩ i
  change (graphMap U u).val i ≠ 0
  rw [graphMap_value]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    simpa only [rvZero_eq_zero] using hU.1.nonzero u.val u.property j
  · rw [Fin.append_right]
    simpa only [rvZero_eq_zero] using hU.2.nonzero (U.p u).val ⟨u,rfl⟩ j

private def graphBijection (U : LabelledRVObject Λ.toGammaGroundDefSet k) (hU : U.doublyBounded) :
    GammaGroundBijection U.domain (packedGraph U) := by
  have hinj : Function.Injective (graphMap U) := by
    intro u v h
    apply Subtype.ext
    funext i
    have he := congrArg (fun z => z.val (Fin.castAdd k i)) h
    simpa only [graphMap_value, Fin.append_left] using he
  exact (unitsBijection (graphMap U).image (graphMapNonzero U hU)).symm.comp
    ⟨(graphMap U).toImage, (graphMap U).toImage_bijective hinj⟩

private theorem graphBijection_value (U : LabelledRVObject Λ.toGammaGroundDefSet k)
    (hU : U.doublyBounded) (u : U.domain) :
    (fun i => (((graphBijection U hU).map u).val i : RV0U)) = Fin.append u.val (U.p u).val := by
  let b := unitsBijection (graphMap U).image (graphMapNonzero U hU)
  change (b.map (b.map.inverse b.bijective ((graphMap U).toImage u))).val = _
  rw [GammaGroundMap.apply_inverse]
  rfl

private theorem existsFactorMap {Q R T : Space LRV 𝕌}
    {A : GammaGroundDefSet ambient.hc S_base Q} {B : GammaGroundDefSet ambient.hc S_base R}
    {C : GammaGroundDefSet ambient.hc S_base T} (f : GammaGroundMap A B) (g : GammaGroundMap A C)
    (hf : Function.Surjective f) (hg : ∀ a a' : A, f a = f a' → g a = g a') :
    ∃ h : GammaGroundMap B C, ∀ a, h (f a) = g a := by
  let h : B → C := fun b => g (Classical.choose (hf b))
  have hh (a : A) : h (f a) = g a := hg _ _ (Classical.choose_spec (hf (f a)))
  refine ⟨⟨h, ?_⟩, hh⟩
  apply (f.pair g).image.definable.congr
  intro z
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨f a, congrArg Prod.fst ha, ?_⟩
    rw [hh a]
    exact congrArg Prod.snd ha
  · rintro ⟨b, hb, hc'⟩
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a, Prod.ext hb ((congrArg Subtype.val (hh a)).symm.trans hc')⟩

private theorem boundedGammaFactor {U : LabelledRVObject Λ.toGammaGroundDefSet k}
    (hU : U.doublyBounded) (A : Labels U.arity) (hA : A.carrier ⊆ U.domain.carrier)
    {v m : ℕ} {V : Labels v} {G : GammaGroundGammaPiece ambient.hc S_base m}
    (F : GammaGroundBijection A (V.prod (gammaGroundGammaRVCodeLift G).domain))
    (hv : V.carrier.Nonempty) :
    ∃ β : GammaU, ∀ (γ : Fin m → GammaU), γ ∈ G.carrier → ∀ i, β⁻¹ ≤ γ i ∧ γ i ≤ β := by
  have hNZ : ∀ x ∈ rawDomain A, ∀ i, NonzeroRV (x i) := by
    rintro _ ⟨x, hx, rfl⟩ i
    refine ⟨(x i).property, fun hz => hU.1.nonzero x (hA hx) i ?_⟩
    exact Subtype.ext hz
  have hBound : ∃ β : GammaU, ∀ x ∈ rawDomain A, ∀ i,
      β⁻¹ ≤ codeValue (x i) ∧ codeValue (x i) ≤ β := by
    obtain ⟨β, hβ⟩ := hU.1
    refine ⟨β, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ i
    change (β⁻¹).val ≤ (codeValue (x i).val).val ∧ (codeValue (x i).val).val ≤ β.val
    rw [DiamondIntegral.Section2.nonzero_rv_codeValue_val _ (hU.1.nonzero x (hA hx) i)]
    exact hβ x (hA hx) i
  let f := (GammaGroundMap.prodSnd V (gammaGroundGammaRVCodeLift G).domain).comp F.map
  obtain ⟨β,hβ⟩ := RVBoundedDecomposition.map_bounded ambient.hc ambient.G.model00
    ambient.G.uncountable.le ambient.G.saturated small_S.1 small_S.2
    ambient.G.nontrivial_definable_gamma _ hNZ hBound (rawMap f) (rawMap_definable f)
  refine ⟨β, ?_⟩
  intro γ hγ i
  choose t ht htg using fun j => EndpointLogic.codeValue_surjective (γ j)
  let tu : Fin m → RV0U := fun j => ⟨t j, (ht j).1⟩
  have htu : tu ∈ (gammaGroundGammaRVCodeLift G).domain.carrier := by
    apply (gammaGroundGammaRVCodeLift_mem G tu).mpr
    refine ⟨γ, hγ, fun j => ?_⟩
    exact (congrArg Subtype.val (htg j)).symm.trans (RVDefinableGraphRES.codeValue_vrv _ (ht j))
  obtain ⟨w, hw⟩ := hv
  obtain ⟨a, ha⟩ := F.bijective.2 ⟨(w, tu), hw, htu⟩
  have he : rawMap f (rvValues a.val) = t := by
    rw [rawMap_apply]
    change rvValues ((F.map a).val.2) = t
    rw [show (F.map a).val = (w, tu) from congrArg Subtype.val ha]
    rfl
  have hout := hβ _ ⟨a.val, a.property, rfl⟩ i (congrFun he i ▸ ht i)
  rw [he, htg i] at hout
  exact hout

private theorem rectangleBijection {A : UnitSet n} (E : RVAngularCell A.carrier)
    (K : DiamondIntegral.Section2.ZeroFaceChart (Set.range E.active))
    (Y : UnitSet n) (R : UnitSet K.zeroArity)
    (G : GammaGroundGammaPiece ambient.hc S_base K.freeArity)
    (himage : E.coordinateEquiv K '' Y.carrier = (R.prod (gammaGroundRVUnitGammaPreimage G)).carrier) :
    ∃ F : GammaGroundBijection Y (R.prod (gammaGroundRVUnitGammaPreimage G)),
      ∀ y, (F.map y).val = E.coordinateEquiv K y.val := by
  let f : GammaGroundMap Y (R.prod (gammaGroundRVUnitGammaPreimage G)) :=
    GammaGroundMap.ofGlobal _ _ (rvAngularGlobalCoordinateMap E K S_base.real)
      (fun y => himage ▸ ⟨y.val, y.property, rfl⟩)
  refine ⟨⟨f, ?_⟩, fun _ => rfl⟩
  constructor
  · intro x y h
    exact Subtype.ext ((E.coordinateEquiv K).injective (congrArg Subtype.val h))
  · intro y
    have hy : y.val ∈ E.coordinateEquiv K '' Y.carrier := himage.symm ▸ y.property
    obtain ⟨x, hx, he⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩

private theorem reconstructionDefinable {A : UnitSet n} (E : RVAngularCell A.carrier)
    (K : DiamondIntegral.Section2.ZeroFaceChart (Set.range E.active))
    (β : Fin K.zeroArity → GammaU) (hβ : ∀ i, GammaDefinableClosureAtBase S_base (β i))
    (i : Fin n) : FullGammaFunction (integrationGammaBase S_base)
      (fun η : Fin K.freeArity → GammaU => E.valueReconstruction K (Sum.elim β η) i) :=
  (E.valueReconstruction_definable K (integrationGammaBase S_base) i).freezeLeft β hβ

private theorem pieceOfRectangle (U : LabelledRVObject Λ.toGammaGroundDefSet k)
    (hU : U.doublyBounded) (hFin : IsTotallyFinite U) (tail : e ≤ U.arity)
    (hTail : ∀ u : U.domain, (U.label u).val = u.val ∘ rvTailIndex tail)
    {A : UnitSet (U.arity + k)} (E : RVAngularCell A.carrier)
    (K : DiamondIntegral.Section2.ZeroFaceChart (Set.range E.active))
    (hLabels : ∀ x y : Fin (U.arity + k) → UnitRV,
      (∀ i, integerMonomialBasisEquiv E.basis x (E.active i) =
        integerMonomialBasisEquiv E.basis y (E.active i)) →
      ∀ j : Fin e, x (Fin.castAdd k (rvTailIndex tail j)) = y (Fin.castAdd k (rvTailIndex tail j)))
    (Y : UnitSet (U.arity + k)) (hY : Y.carrier ⊆ (packedGraph U).carrier) (hne : Y.carrier.Nonempty)
    (R : UnitSet K.zeroArity) (G : GammaGroundGammaPiece ambient.hc S_base K.freeArity)
    (β : Fin K.zeroArity → GammaU) (hβ : ∀ i, GammaDefinableClosureAtBase S_base (β i))
    (hR : rvUnitTupleValues '' R.carrier ⊆ {β})
    (F : GammaGroundBijection Y (R.prod (gammaGroundRVUnitGammaPreimage G)))
    (hF : ∀ y, (F.map y).val = E.coordinateEquiv K y.val) :
    ∃ P : LabelledLatticePiece U, P.source = (graphBijection U hU).inverseImage Y := by
  let g := graphBijection U hU
  let S := g.inverseImage Y
  let hS := g.inverseImage_subset Y
  let b := g.restrictTarget Y hY
  let f := F.comp b
  let L := (U.label.restrict hS)
  let π := (GammaGroundMap.prodFst R (gammaGroundRVUnitGammaPreimage G)).comp f.map
  let q := F.map ⟨hne.choose, hne.choose_spec⟩
  let r : R := ⟨q.val.1, q.property.1⟩
  let t : gammaGroundRVUnitGammaPreimage G := ⟨q.val.2, q.property.2⟩
  have hG : G.carrier.Nonempty := ⟨rvUnitTupleValues t.val, t.property⟩
  have hπ : Function.Surjective π := by
    intro a
    obtain ⟨u, hu⟩ := f.bijective.2 ⟨(a.val, t.val), a.property, t.property⟩
    exact ⟨u, Subtype.ext (congrArg (fun z => z.val.1) hu)⟩
  have hlabel_at (u : S) (i : Fin e) :
      ((b.map u).val (Fin.castAdd k (rvTailIndex tail i)) : RV0U) = (L u).val i := by
    have he := congrFun (graphBijection_value U hU ⟨u.val, hS u.property⟩)
      (Fin.castAdd k (rvTailIndex tail i))
    rw [Fin.append_left] at he
    exact he.trans (congrFun (hTail ⟨u.val, hS u.property⟩) i).symm
  obtain ⟨l, hl⟩ := existsFactorMap π L hπ (by
    intro a a' he
    have hp : (E.coordinateEquiv K (b.map a).val).1 = (E.coordinateEquiv K (b.map a').val).1 := by
      rw [← hF, ← hF]
      exact congrArg Subtype.val he
    have hh := hLabels (b.map a).val (b.map a').val (by
      intro i
      obtain ⟨j, hj⟩ := coordinateProductChart_fixed_cover K (E.active i) (Set.mem_range_self i)
      rw [hj]
      exact congrFun hp j)
    apply Subtype.ext
    funext i
    exact (hlabel_at a i).symm.trans ((congrArg Units.val (hh i)).trans (hlabel_at a' i)))
  let hex := rvExchangeInput_of_earlier ambient.G.uncountable.le ambient.G.saturated ambient.G.model00
  let hγ := gammaRVAlgebraicityInput_of_earlier ambient.G.uncountable.le ambient.G.saturated
    ambient.G.model00
  let p := (U.p.restrict hS).comp f.symm.map
  have hp : p.FiniteFibres :=
    (show (U.p.restrict hS).FiniteFibres from hFin.restrict S hS).comp
      (GammaGroundMap.finiteFibres_of_injective f.symm.bijective.injective)
  have hdeg := gammaGroundRVProduct_residue_rank_add_le hex ambient.G.uncountable.le
    ambient.G.saturated ambient.G.model00 hγ small_S.1 R G hG _ p hp r
  have hm : K.freeArity ≤ k := (Nat.le_add_left _ _).trans hdeg
  have hfinite : (rvUnitTupleValues '' R.carrier).Finite := (Set.finite_singleton β).subset hR
  obtain ⟨V, ⟨fR⟩⟩ := gammaGroundRVProduct_RES_factor hex ambient.G.uncountable.le
    ambient.G.saturated ambient.G.model00 hγ small_S.1 R hfinite G hG _ p hp
  let fG := gammaGroundRVUnitGammaCodeBijection G
  let d := (fR.prodMap fG).comp f
  let recon := fun η : Fin K.freeArity → GammaU => E.valueReconstruction K (Sum.elim β η)
  let P : RelativeProductPiece U :=
    ⟨S, hS, K.freeArity, hm, V, G, l.comp fR.symm.map, d, fun u => by
      change l (fR.symm.map (fR.map (π u))) = L u
      rw [show fR.symm.map (fR.map (π u)) = π u from fR.map.inverse_apply _ _]
      exact hl u⟩
  let weight := fun η => ∏ i : Fin k, recon η (Fin.natAdd U.arity i)
  let dataMap (η : Fin K.freeArity → GammaU) : Fin (k + 1) → GammaU :=
    Fin.cases (weight η) (fun i => recon η (Fin.natAdd U.arity i))
  have hval (u : S) (η : Fin K.freeArity → GammaU)
      (hη : ∀ i, Values.vrv ((d.map u).val.2 i) = (η i).val) :
      recon η = rvUnitTupleValues (b.map u).val := by
    have hrec := E.valueReconstruction_coordinate K (b.map u).val
    rw [← hF] at hrec
    have hβ' : rvUnitTupleValues (f.map u).val.1 = β :=
      hR ⟨_, (f.map u).property.1, rfl⟩
    have hη' : rvUnitTupleValues (f.map u).val.2 = η := by
      funext i
      exact Subtype.ext (hη i)
    change E.valueReconstruction K (Sum.elim (rvUnitTupleValues (f.map u).val.1)
      (rvUnitTupleValues (f.map u).val.2)) = _ at hrec
    rwa [hβ', hη'] at hrec
  refine ⟨⟨P, boundedGammaFactor hU S hS d ⟨(fR.map r).val, (fR.map r).property⟩,
    dataMap, ?_, ?_, fun η i => recon η (Fin.castAdd k i),
    fun i => reconstructionDefinable E K β hβ (Fin.castAdd k i), ?_⟩, rfl⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact FullGammaFunction.prod Finset.univ _
        (fun j _ => reconstructionDefinable E K β hβ (Fin.natAdd U.arity j))
    · exact reconstructionDefinable E K β hβ (Fin.natAdd U.arity j)
  · intro u η _ hη
    have hstruct (i : Fin k) : codeValue ((U.p ⟨u.val, hS u.property⟩).val i).val =
        recon η (Fin.natAdd U.arity i) := by
      rw [hval u η hη]
      apply Subtype.ext
      have he := congrFun (graphBijection_value U hU ⟨u.val, hS u.property⟩)
        (Fin.natAdd U.arity i)
      rw [Fin.append_right] at he
      change ((b.map u).val (Fin.natAdd U.arity i) : RV0U) = (U.p ⟨u.val, hS u.property⟩).val i at he
      change (codeValue _).val = Values.vrv (((b.map u).val (Fin.natAdd U.arity i)) : RV0U)
      rw [he]
      let a : U.domain := ⟨u.val, hS u.property⟩
      exact RVDefinableGraphRES.codeValue_vrv _ ⟨((U.p a).val i).property, U.nonzero a i⟩
    funext i
    refine Fin.cases ?_ (fun j => hstruct j) i
    change (∏ j : Fin k, codeValue ((U.p ⟨u.val, hS u.property⟩).val j).val) =
      ∏ j : Fin k, recon η (Fin.natAdd U.arity j)
    exact Finset.prod_congr rfl (fun j _ => hstruct j)
  · intro u η _ hη
    funext i
    change codeValue (u.val i).val = recon η (Fin.castAdd k i)
    rw [hval u η hη]
    apply Subtype.ext
    have he := congrFun (graphBijection_value U hU ⟨u.val, hS u.property⟩) (Fin.castAdd k i)
    rw [Fin.append_left] at he
    change ((b.map u).val (Fin.castAdd k i) : RV0U) = u.val i at he
    change (codeValue _).val = Values.vrv (((b.map u).val (Fin.castAdd k i)) : RV0U)
    rw [he]
    exact DiamondIntegral.Section2.nonzero_rv_codeValue_val _ (hU.1.nonzero _ (hS u.property) i)

/-- A doubly bounded object with a residue tail has a labelled decomposition preserving the form-one data. -/
theorem exists_labelledLatticeDecomposition (U : LabelledRVObject Λ.toGammaGroundDefSet k)
    (hU : U.doublyBounded) (hFin : IsTotallyFinite U) (tail : e ≤ U.arity)
    (hTail : ∀ u : U.domain, (U.label u).val = u.val ∘ rvTailIndex tail) :
    Nonempty (LabelledLatticeDecomposition U) := by
  let g := graphBijection U hU
  let idx := fun i : Fin e => Fin.castAdd k (rvTailIndex tail i)
  have hlabel (x : Fin (U.arity + k) → UnitRV) (hx : x ∈ (packedGraph U).carrier) (i : Fin e) :
      rvUnitValueHom (x (idx i)) = 1 := by
    obtain ⟨u, hu⟩ := g.bijective.surjective ⟨x,hx⟩
    have he := congrFun (graphBijection_value U hU u) (idx i)
    change (((g.map u).val (idx i) : UnitRV) : RV0U) = _ at he
    rw [hu] at he
    have hval : (x (idx i) : RV0U) = (U.label u).val i := by
      change (x (idx i) : RV0U) = _ at he
      rw [Fin.append_left] at he
      exact he.trans (congrFun (hTail u) i).symm
    apply Subtype.ext
    change Values.vrv (x (idx i) : RV0U) = 1
    rw [hval]
    exact Λ.value_one _ (U.label u).property i
  obtain ⟨N, A, D, hA, hcut, hdis, hcover⟩ := ground_global_angular_value_partition
    ambient.G.uncountable.le ambient.G.saturated ambient.G.model00 small_S.1 (packedGraph U)
  have hAsub (i : Fin N) : (A i).carrier ⊆ (packedGraph U).carrier := by
    rw [hcut i]
    exact Set.inter_subset_left
  choose E hE using fun i : Fin N =>
    labelAngularCell (Classical.choice (hA i)) idx (fun x hx => hlabel x (hAsub i hx))
  let K := fun i => DiamondIntegral.Section2.zeroFaceChart (Set.range (E i).active)
  choose M β R G Y T hβ hR _ himage hYcut hTdis hTcover using fun i : Fin N =>
    ground_angular_value_partition ambient.G.uncountable.le ambient.G.saturated ambient.G.model00
      small_S.1 small_S.2 ambient.G.nontrivial_definable_gamma (A i) (E i) (K i)
  let J := (i : Fin N) × Fin (M i)
  let B (j : J) := Y j.1 j.2
  have hBsub (j : J) : (B j).carrier ⊆ (packedGraph U).carrier := by
    change (Y j.1 j.2).carrier ⊆ _
    rw [hYcut]
    exact Set.inter_subset_left.trans (hAsub j.1)
  have hBdis (j j' : J) (hne : j ≠ j') : Disjoint (B j).carrier (B j').carrier := by
    obtain ⟨i, s⟩ := j
    obtain ⟨i', s'⟩ := j'
    apply Set.disjoint_left.mpr
    intro x hx hx'
    change x ∈ (Y i s).carrier at hx
    change x ∈ (Y i' s').carrier at hx'
    rw [hYcut] at hx hx'
    by_cases hi : i = i'
    · subst i'
      exact Set.disjoint_left.mp (hTdis i s s' (fun h => hne (by rw [h]))) hx.2 hx'.2
    · rw [hcut] at hx hx'
      exact Set.disjoint_left.mp (hdis i i' hi) hx.1.2 hx'.1.2
  have hBcover (x) : x ∈ (packedGraph U).carrier ↔ ∃ j : J, x ∈ (B j).carrier := by
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := (hcover (rvUnitTupleValues x)).mp ⟨x,hx,rfl⟩
      have hAx : x ∈ (A i).carrier := by rw [hcut]; exact ⟨hx, hi⟩
      obtain ⟨s, hs⟩ := (hTcover i (rvUnitTupleValues x)).mp ⟨x,hAx,rfl⟩
      refine ⟨⟨i,s⟩, ?_⟩
      change x ∈ (Y i s).carrier
      rw [hYcut]
      exact ⟨hAx, hs⟩
    · rintro ⟨j,hj⟩
      exact hBsub j hj
  let J' := {j : J // (B j).carrier.Nonempty}
  have hP (j : J') : ∃ P : LabelledLatticePiece U, P.source = g.inverseImage (B j.val) := by
    let i := j.val.1
    let s := j.val.2
    obtain ⟨F, hF⟩ := rectangleBijection (E i) (K i) (Y i s) (R i s) (G i s) (himage i s)
    exact pieceOfRectangle U hU hFin tail hTail (E i) (K i) (hE i) (B j.val) (hBsub j.val)
      j.property (R i s) (G i s) (β i s) (hβ i s) (hR i s) F hF
  choose P hP using hP
  obtain ⟨hpdis, hpcov⟩ := groundBijection_pullback_partition g B hBdis hBcover
  let j := (Fintype.equivFin J').symm
  refine ⟨⟨_, fun i => P (j i), ?_, ?_⟩⟩
  · intro i i' hne
    rw [hP, hP]
    exact hpdis (j i).val (j i').val (fun h => hne (j.injective (Subtype.ext h)))
  · intro x
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := (hpcov x).mp hx
      have hs' := ((groundBijection_inverseImage_at g (B s) ⟨x,hx⟩).mp hs)
      let w : J' := ⟨s, (g.map ⟨x,hx⟩).val, hs'⟩
      obtain ⟨i, hi⟩ := j.surjective w
      refine ⟨i, ?_⟩
      rw [hi, hP]
      exact hs
    · rintro ⟨i,hi⟩
      exact (P (j i)).source_subset hi

end MotivicDuality.Section2
