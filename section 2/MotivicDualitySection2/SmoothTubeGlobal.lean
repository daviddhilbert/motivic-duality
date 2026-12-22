import MotivicDualitySection2.SmoothTubeVolume
import MotivicDualitySection2.SmoothTubeBounded
import FubiniTheorems.Decomposition.AffineVarietyEmbeddings
import FubiniTheorems.Decomposition.FiniteValuePatterns
import FubiniTheorems.Decomposition.InvariantAffineStratification
import FubiniTheorems.Fubini.NativePrincipalChartBridge
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVCoproducts

/-! # Smooth tubes over a residue chart -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal (rational_tuple_common_level)
open DiamondIntegral.Section8.Hm
open scoped AlgebraicGeometry BigOperators

attribute [local instance] Object.reduced

/-- An affine cover with diagonal embeddings and a partition by constructible centres. -/
structure TubePresentation (Y : Object) where
  ι : Type
  [fintype : Fintype ι]
  U : ι → Object
  incl : ∀ α, Morphism (U α) Y
  incl_openImmersion : ∀ α, IsOpenImmersion (incl α).hom
  affine : ∀ α, IsAffine (U α).scheme
  m : ι → ℕ
  q : ∀ α, Fin (m α) → ℚ
  N : ι → ℕ+
  b : ∀ α, Fin (m α) → ℤ
  hb : ∀ α i, q α i = (b α i : ℚ) / (N α : ℕ)
  emb : ∀ α, Morphism (U α) (rationalAffineObject (q α))
  emb_closed : ∀ α, IsClosedImmersion (emb α).hom
  C : ∀ α, Set (U α).scheme
  C_constructible : ∀ α, IsConstructible (C α)
  C_invariant : ∀ α, (U α).Invariant (C α)
  partition : ∀ y : Y.scheme, ∃! α, y ∈ (incl α).hom '' C α

private theorem smoothTubeGlobal_exists_cover (Y : Object) :
    ∃ (k : ℕ) (U : Fin k → Object) (incl : ∀ α, Morphism (U α) Y)
      (C : ∀ α, Set (U α).scheme),
      (∀ α, IsOpenImmersion (incl α).hom) ∧ (∀ α, IsAffine (U α).scheme) ∧
      (∀ α, IsConstructible (C α)) ∧ (∀ α, (U α).Invariant (C α)) ∧
      (∀ y : Y.scheme, ∃! α, y ∈ (incl α).hom '' C α) := by
  classical
  obtain ⟨N, ρ, hρ⟩ := Y.finite_level
  let smoothTubeGlobalLevelNeZero : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  let smoothTubeGlobalYCompact : CompactSpace Y.scheme := Y.compact
  let smoothTubeGlobalYSeparated : Y.scheme.IsSeparated := Y.schemeSeparated
  have hGood (y : Y.scheme) :
      ∃ V : Y.scheme.Opens, IsAffineOpen V ∧
        ∀ g : rootsOfUnity (N : ℕ) ℂ, schemePointAction ρ g y ∈ V := by
    obtain ⟨V, hV, hOrbit⟩ := Y.good y
    refine ⟨V, hV, ?_⟩
    intro g
    obtain ⟨η, hη⟩ := finiteRootProjection_surjective N g
    have h := hOrbit η
    rw [hρ] at h
    change schemePointAction ρ (finiteRootProjection N η) y ∈ V at h
    simpa only [hη] using h
  obtain ⟨s, W, hW, hWInv, hCover⟩ := finite_invariant_affine_cover ρ hGood
  let k := Fintype.card s
  let e : Fin k ≃ s := (Fintype.equivFin s).symm
  let V (i : Fin k) := W (e i).val
  have hVInv (i : Fin k) : Y.Invariant (V i : Set Y.scheme) := by
    intro η y
    rw [hρ]
    exact hWInv (e i).val (finiteRootProjection N η) y
  have hVCover (y : Y.scheme) : ∃ i, y ∈ V i := by
    obtain ⟨x, hx, hy⟩ := hCover y
    refine ⟨e.symm ⟨x, hx⟩, ?_⟩
    change y ∈ W (e (e.symm ⟨x, hx⟩)).val
    rwa [e.apply_symm_apply]
  have hRangeInv (i : Fin k) : Y.Invariant (Set.range (V i).ι) := by
    simpa only [Scheme.Opens.range_ι] using hVInv i
  let U (i : Fin k) := invariantImmersedObject Y (V i).ι (hRangeInv i)
  let incl (i : Fin k) : Morphism (U i) Y :=
    invariantImmersedInclusion Y (V i).ι (hRangeInv i)
  let C (i : Fin k) : Set (U i).scheme := (incl i).hom ⁻¹' orderedOpenPiece V i
  refine ⟨k, U, incl, C, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact inferInstanceAs (IsOpenImmersion (V i).ι)
  · intro i
    exact hW (e i).val
  · intro i
    have hClosed : IsClosed (C i) := orderedOpenPiece_closed V i
    let smoothTubeGlobalUNoetherian : NoetherianSpace (U i).scheme := (U i).noetherian
    exact ((NoetherianSpace.isCompact (C i)ᶜ).isConstructible hClosed.isOpen_compl).of_compl
  · intro i η x
    have he := congrArg (fun f : (U i).scheme ⟶ Y.scheme => f x) ((incl i).equivariant η)
    change (incl i).hom (schemePointAction (U i).action η x) =
      schemePointAction Y.action η ((incl i).hom x) at he
    change (incl i).hom (schemePointAction (U i).action η x) ∈ orderedOpenPiece V i ↔
      (incl i).hom x ∈ orderedOpenPiece V i
    rw [he]
    exact orderedOpenPiece_invariant V (schemePointAction Y.action η)
      (fun j => hVInv j η) i ((incl i).hom x)
  · intro y
    have hImage (i : Fin k) : (incl i).hom '' C i = orderedOpenPiece V i := by
      change (V i).ι '' ((V i).ι ⁻¹' orderedOpenPiece V i) = orderedOpenPiece V i
      rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
      exact Set.inter_eq_left.mpr (fun _ hy => hy.1)
    simpa only [hImage] using orderedOpenPiece_unique V hVCover y

private theorem smoothTubeGlobal_trivial_embedding {Y U : Object} (hY : TrivialAction Y)
    (i : Morphism U Y) [smoothTubeGlobalOpen : IsOpenImmersion i.hom]
    [smoothTubeGlobalAffine : IsAffine U.scheme] :
    ∃ (m : ℕ) (f : Morphism U (labelSpace m)), IsClosedImmersion f.hom := by
  obtain ⟨m, q, f, hf⟩ := affine_variety_diagonal_closed_embedding U
  have hU : TrivialAction U := by
    intro η
    apply Aut.ext
    apply CategoryTheory.Iso.ext
    apply (cancel_mono i.hom).mp
    rw [i.equivariant η, hY η]
    simp
  let f' : U.scheme ⟶ (labelSpace m).scheme := f.hom
  let g : Morphism U (labelSpace m) := {
    hom := f'
    overC := by
      change f.hom ≫ (rationalAffineObject q).toC = U.toC
      exact f.overC
    equivariant := fun η => by
      rw [hU η, labelSpace_trivial m η]
      simp }
  refine ⟨m, g, ?_⟩
  change IsClosedImmersion f.hom
  exact hf

private theorem smoothTubeGlobal_exists_presentation (Y : Object) :
    ∃ P : TubePresentation Y, TrivialAction Y → ∀ α i, P.b α i = 0 := by
  classical
  obtain ⟨k, U, incl, C, hOpen, hAffine, hC, hInv, hPartition⟩ :=
    smoothTubeGlobal_exists_cover Y
  have hEmbedding (α : Fin k) :
      ∃ (m : ℕ) (q : Fin m → ℚ) (N : ℕ+) (b : Fin m → ℤ)
        (f : Morphism (U α) (rationalAffineObject q)),
        (∀ i, q i = (b i : ℚ) / (N : ℕ)) ∧ IsClosedImmersion f.hom ∧
          (TrivialAction Y → ∀ i, b i = 0) := by
    let smoothTubeGlobalAffine := hAffine α
    by_cases hY : TrivialAction Y
    · let smoothTubeGlobalOpenImmersion := hOpen α
      obtain ⟨m, f, hf⟩ := smoothTubeGlobal_trivial_embedding hY (incl α)
      refine ⟨m, fun _ => 0, 1, fun _ => 0, f, ?_, hf, fun _ _ => rfl⟩
      simp
    · obtain ⟨m, q, f, hf⟩ := affine_variety_diagonal_closed_embedding (U α)
      obtain ⟨N, b, hb⟩ := rational_tuple_common_level m q
      exact ⟨m, q, N, b, f, hb, hf, fun h => False.elim (hY h)⟩
  choose m q N b emb hb hClosed hZero using hEmbedding
  exact ⟨{ ι := Fin k
           fintype := inferInstance
           U := U
           incl := incl
           incl_openImmersion := hOpen
           affine := hAffine
           m := m
           q := q
           N := N
           b := b
           hb := hb
           emb := emb
           emb_closed := hClosed
           C := C
           C_constructible := hC
           C_invariant := hInv
           partition := hPartition }, fun hY α => hZero α hY⟩

/-- Every variety with good action admits a finite affine tube presentation. -/
theorem exists_tubePresentation (Y : Object) : Nonempty (TubePresentation Y) := by
  obtain ⟨P, _⟩ := smoothTubeGlobal_exists_presentation Y
  exact ⟨P⟩

/-- A variety with trivial action has a tube presentation with all weights zero. -/
theorem exists_tubePresentation_zero_weights (Y : Object) (hY : TrivialAction Y) :
    ∃ P : TubePresentation Y, ∀ α i, P.b α i = 0 := by
  obtain ⟨P, hP⟩ := smoothTubeGlobal_exists_presentation Y
  exact ⟨P, hP hY⟩

attribute [local instance] TubePresentation.fintype

local instance smoothTubeGlobalOpenImmersion {Y : Object} (P : TubePresentation Y)
    (α : P.ι) : IsOpenImmersion (P.incl α).hom := P.incl_openImmersion α

local instance smoothTubeGlobalClosedImmersion {Y : Object} (P : TubePresentation Y)
    (α : P.ι) : IsClosedImmersion (P.emb α).hom := P.emb_closed α

/-- The sum of the labelled tube classes of the centres over the given chart. -/
def smoothTubeClass {Y B : Object} (P : TubePresentation Y) (p : Morphism Y B)
    (c : ResidueChart B) (hB : TrivialAction B) : KVF B c :=
  ∑ α, KVF.cls (smoothTube (P.emb α) (P.N α) (P.b α) (p.comp (P.incl α)) c (P.C α)
    (P.hb α) hB (P.C_constructible α))

private theorem smoothTubeGlobal_smooth {Y : Object} (P : TubePresentation Y) (α : P.ι)
    {n : ℕ} [smoothTubeGlobalSmooth : SmoothOfRelativeDimension n Y.toC] :
    SmoothOfRelativeDimension n (P.U α).toC := by
  rw [← (P.incl α).overC]
  simpa only [Nat.zero_add] using
    (smoothOfRelativeDimension_comp (n := 0) (m := n) (P.incl α).hom Y.toC)

open private tubeVolume_constructibleCls_image tubeVolume_constructible_image
  from MotivicDualitySection2.SmoothTubeVolume
open private constructibleCls_congr constructibleCls_finset
  from MotivicDualitySection2.RelativeRealization

private theorem smoothTubeGlobal_imageInvariant {U Y : Object} (f : Morphism U Y)
    {C : Set U.scheme} (hC : U.Invariant C) : Y.Invariant (f.hom '' C) := by
  have hforward (g : CompatibleRoots ℂ) (y : Y.scheme) (hy : y ∈ f.hom '' C) :
      schemePointAction Y.action g y ∈ f.hom '' C := by
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨schemePointAction U.action g x, (hC g x).mpr hx,
      congrArg (fun m : U.scheme ⟶ Y.scheme => m x) (f.equivariant g)⟩
  intro g y
  constructor
  · intro hy
    have h := hforward g⁻¹ _ hy
    rwa [← schemePointAction_mul, inv_mul_cancel, schemePointAction_one] at h
  · exact hforward g y

private theorem smoothTubeGlobal_partition {Y B : Object} (P : TubePresentation Y) (p : Morphism Y B) :
    (∑ α, K0.constructibleCls ⟨P.U α, p.comp (P.incl α)⟩ (P.C α)
      (P.C_constructible α) (P.C_invariant α)) = K0.cls ⟨Y, p⟩ := by
  classical
  let X : Rel B := ⟨Y, p⟩
  let D (α : P.ι) : Set Y.scheme := (P.incl α).hom '' P.C α
  have hD (α : P.ι) : IsConstructible (D α) :=
    tubeVolume_constructible_image (P.incl α) _ (P.C_constructible α) (P.C_invariant α)
  have hiD (α : P.ι) : Y.Invariant (D α) :=
    smoothTubeGlobal_imageInvariant (P.incl α) (P.C_invariant α)
  have hd : Set.PairwiseDisjoint ((Finset.univ : Finset P.ι) : Set P.ι) D := by
    intro α _ β _ hab
    apply Set.disjoint_left.mpr
    intro y hya hyb
    obtain ⟨γ, _, uniq⟩ := P.partition y
    exact hab ((uniq α hya).trans (uniq β hyb).symm)
  have hc : (⋃ α ∈ (Finset.univ : Finset P.ι), D α) = Set.range (Morphism.id Y).hom := by
    ext y
    constructor
    · intro _
      exact ⟨y, rfl⟩
    · intro _
      obtain ⟨α, hα, _⟩ := P.partition y
      exact Set.mem_iUnion₂.mpr ⟨α, Finset.mem_univ _, hα⟩
  calc
    _ = ∑ α, K0.constructibleCls X (D α) (hD α) (hiD α) := by
      apply Finset.sum_congr rfl
      intro α _
      exact (tubeVolume_constructibleCls_image (P.incl α) p (P.C α)
        (P.C_constructible α) (P.C_invariant α) (D α) (hD α) (hiD α) rfl).symm
    _ = _ := by
      rw [← constructibleCls_finset X Finset.univ D hD hiD hd]
      have hr : IsConstructible (Set.range (Morphism.id Y).hom) := by
        have : Set.range (Morphism.id Y).hom = Set.univ := Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
        rw [this]
        exact IsConstructible.univ
      let smoothTubeGlobalIdImmersion : IsImmersion (Morphism.id Y).hom :=
        inferInstanceAs (IsImmersion (𝟙 Y.scheme))
      rw [constructibleCls_congr X (hE := hr) (hiE := (Morphism.id Y).range_invariant) hc,
        K0.constructibleCls_of_immersion]
      congr 2

/-- The bounded volume of a smooth tube class is the class of its source over the base. -/
theorem lemma_2_4_volB {Y B : Object} (P : TubePresentation Y) (p : Morphism Y B)
    (c : ResidueChart B) (hB : TrivialAction B) {n : ℕ}
    [smoothTubeGlobalSmooth : SmoothOfRelativeDimension n Y.toC] :
    volB c (smoothTubeClass P p c hB) = K0.cls ⟨Y, p⟩ := by
  rw [smoothTubeClass, map_sum, ← smoothTubeGlobal_partition P p]
  apply Finset.sum_congr rfl
  intro α _
  let smoothTubeGlobalPieceSmooth := smoothTubeGlobal_smooth P α (n := n)
  exact smoothTube_volB (n := n) (P.emb α) (p.comp (P.incl α)) c (P.N α) (P.b α)
    (P.hb α) hB (P.C α) (P.C_constructible α) (P.C_invariant α)

/-- A smooth tube class is bounded in the relative dimension of its source. -/
theorem smoothTubeClass_bounded {Y B : Object} (P : TubePresentation Y) (p : Morphism Y B)
    (c : ResidueChart B) (hB : TrivialAction B) {n : ℕ}
    [smoothTubeGlobalSmooth : SmoothOfRelativeDimension n Y.toC] :
    smoothTubeClass P p c hB ∈ KVF.boundedOfDegree c n := by
  unfold smoothTubeClass
  apply AddSubgroup.sum_mem
  intro α _
  let smoothTubeGlobalPieceSmooth := smoothTubeGlobal_smooth P α (n := n)
  exact smoothTube_bounded (P.emb α) (P.N α) (P.b α) (p.comp (P.incl α)) c (P.C α)
    (P.hb α) hB (P.C_constructible α) (P.C_invariant α)

/-- The geometric volume is the source class scaled by the inverse Lefschetz power. -/
theorem lemma_2_4_volG {Y B : Object} (P : TubePresentation Y) (p : Morphism Y B)
    (c : ResidueChart B) (hB : TrivialAction B) {n : ℕ}
    [smoothTubeGlobalSmooth : SmoothOfRelativeDimension n Y.toC] :
    volG c (smoothTubeClass P p c hB) =
      (↑(Lunit⁻¹ ^ n) : Rloc) • RS.ofK0 B (K0.cls ⟨Y, p⟩) := by
  rw [volG_of_boundedOfDegree (smoothTubeClass_bounded P p c hB (n := n)),
    lemma_2_4_volB P p c hB (n := n)]

section LabelledIntegral

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section6
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.GammaCells (qpow)
open DiamondIntegral.Section8.PuiseuxValues (uniformizerValue)
open Labelled

open private openBall_class openBallProduct_class_zero openBallProduct_class_succ
  upperRayRV mem_upperRayRV from MotivicDualitySection2.SmoothTubeEvaluation
open private absoluteIdeal absolute_smul_class underlyingRV
  from MotivicDualitySection2.LabelledIntegralOps

private abbrev smoothTubeGlobalUnitValue :=
  qpow (uniformizerValue ambient) 0

private abbrev smoothTubeGlobalPoint : RVObjectOver S_base 1 :=
  GammaGroundRVObject.ofReal (hc := ambient.hc) (ground := S_base) (rvOneObject S_base.real)

private abbrev smoothTubeGlobalPositive : RVObjectOver S_base 1 :=
  GammaGroundRVObject.ofReal (hc := ambient.hc) (ground := S_base) (rvPositiveObject ambient.hc S_base.real)

private theorem smoothTubeGlobal_positive_eq :
    rvClass (upperRayRV smoothTubeGlobalUnitValue (smoothTube_qpow_definable 0)) =
      rvClass smoothTubeGlobalPositive := by
  change Algebra.GrothendieckAddGroup.of (gammaGroundRVSemiringClass _) =
    Algebra.GrothendieckAddGroup.of (gammaGroundRVSemiringClass _)
  congr 1
  refine PositiveGrothendieck.of_iso (gammaGroundRVSemiringPresentation _ _) ⟨rfl, ⟨?_⟩⟩
  apply GammaGroundBijection.ofCarrierEq
  ext (x : Fin 1 → RV0U)
  change x ∈ (upperRayRV smoothTubeGlobalUnitValue (smoothTube_qpow_definable 0)).domain.carrier ↔
    (x 0).val ≠ iRVZero ∧ EndpointLogic.codeLt iRVOne (x 0).val
  rw [mem_upperRayRV]
  have hunit : smoothTubeGlobalUnitValue = 1 := qpow_zero' ambient
  rw [hunit, Values.gamma_val_one]
  refine and_congr_right fun hn => ?_
  rw [EndpointLogic.codeLt_iff _ _ nativeOne_nonzero ⟨(x 0).property, hn⟩, nativeCodeValue_one]
  change 1 < Values.vrv (x 0) ↔ (1 : GammaU).val < (codeValue (x 0).val).val
  rw [RVDefinableGraphRES.codeValue_vrv _ ⟨(x 0).property, hn⟩, Values.gamma_val_one]

private theorem smoothTubeGlobal_unitBall_integral :
    eq_2_3 (vfClass (smoothTubeOpenBall smoothTubeGlobalUnitValue (smoothTube_qpow_definable 0))) =
      Ideal.Quotient.mk absoluteIdeal (rvClass smoothTubeGlobalPoint) := by
  rw [openBall_class, map_add, map_one]
  unfold vfClass
  rw [eq_2_3_lift_class]
  change 1 + Ideal.Quotient.mk absoluteIdeal
    (rvClass (upperRayRV smoothTubeGlobalUnitValue (smoothTube_qpow_definable 0))) = _
  rw [smoothTubeGlobal_positive_eq]
  have h : Ideal.Quotient.mk absoluteIdeal sigma = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change Ideal.Quotient.mk absoluteIdeal
    (rvClass smoothTubeGlobalPoint - rvClass smoothTubeGlobalPositive - 1) = 0 at h
  rw [map_sub, map_sub, map_one, sub_eq_zero, sub_eq_iff_eq_add] at h
  rw [h, add_comm]

/-- The product of the given number of copies of the open unit ball. -/
def smoothTubeUnitBalls (r : ℕ) : VFStarObject S_base :=
  smoothTubeOpenBallProduct (fun _ : Fin r => smoothTubeGlobalUnitValue)
    (fun _ => smoothTube_qpow_definable 0)

private def smoothTubeGlobalPoints : (r : ℕ) → RVObjectOver S_base r
  | 0 => GammaGroundRVObject.unit ambient.hc S_base
  | r + 1 => (smoothTubeGlobalPoints r).product smoothTubeGlobalPoint

private theorem smoothTubeGlobal_points_class (r : ℕ) :
    rvClass (smoothTubeGlobalPoints r) = rvClass smoothTubeGlobalPoint ^ r := by
  induction r with
  | zero =>
    rw [smoothTubeGlobalPoints, pow_zero]
    exact (congrArg Algebra.GrothendieckAddGroup.of gammaGroundRVSemiringClass_unit).trans
      Algebra.GrothendieckAddGroup.one_def.symm
  | succ r hr =>
    have h (X : RVObjectOver S_base r) (Y : RVObjectOver S_base 1) :
        rvClass (X.product Y) = rvClass X * rvClass Y := by
      unfold Labelled.rvClass
      rw [gammaGroundRVSemiringClass_product]
      exact map_mul Algebra.GrothendieckAddGroup.ofRingHom _ _
    rw [smoothTubeGlobalPoints, h, hr, pow_succ]

private theorem smoothTubeGlobal_ballPower_integral (r : ℕ) :
    eq_2_3 (vfClass (smoothTubeUnitBalls r)) =
      Ideal.Quotient.mk absoluteIdeal (rvClass smoothTubeGlobalPoint) ^ r := by
  induction r with
  | zero =>
    rw [smoothTubeUnitBalls, openBallProduct_class_zero, map_one, pow_zero]
  | succ r hr =>
    rw [smoothTubeUnitBalls, openBallProduct_class_succ, map_mul, smoothTubeGlobal_unitBall_integral,
      pow_succ]
    exact congrArg (· * Ideal.Quotient.mk absoluteIdeal (rvClass smoothTubeGlobalPoint)) hr

open private embeddingCoordinates from MotivicDualitySection2.TwistedPoints

open private stratumPiece stratumZero stratum_arity zeroCount positiveCount scaleValue
  from MotivicDualitySection2.SmoothTube

private theorem smoothTubeGlobal_labelledClass_cast {e k l : ℕ} {Λ : Labels e}
    (X : LabelledRVObject Λ k) (h : k = l) :
    labelledClass (h ▸ X : LabelledRVObject Λ l) = labelledClass X := by
  subst l
  rfl

section Stratum

variable {m n : ℕ} {q : Fin m → ℚ} {U B : Object}
variable (f : Morphism U (rationalAffineObject q))
variable [smoothTubeGlobalEmbedding : IsClosedImmersion f.hom]
variable (p : Morphism U B) (c : ResidueChart B) (C : Set U.scheme)
variable (hC : IsConstructible C) (j : c.pres.index)
variable (N : ℕ+) (b : Fin m → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ))
variable (hB : TrivialAction B) (hCinv : U.Invariant C)
variable (β : Fin n ↪ Fin m) (Z : Finset (Fin m))
variable (hstratum : C ⊆ (embeddingCoordinates f).etaleLocus 0 β ∩
  smoothTubeZeroPattern (embeddingCoordinates f) 0 Z)

private theorem smoothTubeGlobal_stratum_degree {r : ℕ} (hr : n ≤ r) :
    ((r - n) + zeroCount β Z) + positiveCount β Z = r := by
  rw [Nat.add_assoc, Nat.add_comm (zeroCount β Z) (positiveCount β Z),
    stratum_arity, Nat.sub_add_cancel hr]

private def smoothTubeGlobal_stratumPadded {r : ℕ} (hr : n ≤ r) :
    LabelledRVObject (c.labels j).toGammaGroundDefSet r :=
  smoothTubeGlobal_stratum_degree β Z hr ▸
    (smoothTubeStratumRV f p c C hC j N b hb hB hCinv β Z hstratum).scale
      (smoothTubeGlobalPoints ((r - n) + zeroCount β Z))

private theorem smoothTubeGlobal_stratumPadded_class {r : ℕ} (hr : n ≤ r) :
    labelledClass (smoothTubeGlobal_stratumPadded f p c C hC j N b hb hB hCinv β Z hstratum hr) =
    labelledClass ((smoothTubeStratumRV f p c C hC j N b hb hB hCinv β Z hstratum).scale
      (smoothTubeGlobalPoints ((r - n) + zeroCount β Z))) := by
  exact smoothTubeGlobal_labelledClass_cast _ _

private theorem smoothTubeGlobal_stratum_integral {r : ℕ} (hr : n ≤ r)
    (htriv : ∀ i, b i = 0) :
    integral ((stratumPiece f p c C hC j N b hb hB).scale (smoothTubeUnitBalls (r - n))) =
      labelledClass (smoothTubeGlobal_stratumPadded f p c C hC j N b hb hB hCinv β Z hstratum hr) := by
  have hq : q = fun _ => 0 := funext fun i => by simp [hb, htriv]
  have hball : smoothTubeStratumBalls (q := q) β Z = smoothTubeUnitBalls (zeroCount β Z) := by
    subst q
    rfl
  rw [integral_scale, integral_iso (smoothTube_stratum_product f p c C hC j N b hb hB hCinv β Z hstratum),
    hball, integral_scale, integral_liftObject, smoothTubeGlobal_ballPower_integral,
    smoothTubeGlobal_ballPower_integral, smul_smul, ← pow_add, ← map_pow,
    ← smoothTubeGlobal_points_class, absolute_smul_class, smoothTubeGlobal_stratumPadded_class]

end Stratum

section Coproduct

variable {e r : ℕ} {Λ : Labels e}

private def smoothTubeGlobal_coprod (X Y : LabelledRVObject Λ r)
    (hX : IsTotallyFinite X) (hY : IsTotallyFinite Y) : LabelledRVObject Λ r :=
  let A := (underlyingRV X hX).coprod (underlyingRV Y hY)
  { arity := A.arity
    domain := A.domain
    p := A.volume
    label := (X.label.comp (gammaGroundRVUntagLeft X.domain Y.arity)).union
      (Y.label.comp (gammaGroundRVUntagRight Y.domain X.arity))
    nonzero := A.nonzero
    fibre_finite := fun _ y => (A.finite ⟨y, Set.mem_univ _⟩).subset fun _ h => Subtype.ext h.2 }

private theorem smoothTubeGlobal_coprod_finite (X Y : LabelledRVObject Λ r)
    (hX : IsTotallyFinite X) (hY : IsTotallyFinite Y) :
    IsTotallyFinite (smoothTubeGlobal_coprod X Y hX hY) :=
  ((underlyingRV X hX).coprod (underlyingRV Y hY)).finite

private theorem smoothTubeGlobal_coprod_class (X Y : LabelledRVObject Λ r)
    (hX : IsTotallyFinite X) (hY : IsTotallyFinite Y) :
    labelledClass (smoothTubeGlobal_coprod X Y hX hY) = labelledClass X + labelledClass Y := by
  let W := smoothTubeGlobal_coprod X Y hX hY
  let D := (gammaGroundRVLeftTag X.domain Y.arity).image
  let E := (gammaGroundRVRightTag Y.domain X.arity).image
  have hD : D.carrier ⊆ W.domain.carrier := fun _ h => Or.inl h
  have hd := gammaGroundRVTaggedImages_disjoint X.domain Y.domain
  have hdiff : (W.domain.sdiff D).carrier = E.carrier := by
    ext t
    constructor
    · rintro ⟨ht, hn⟩
      exact ht.resolve_left hn
    · intro ht
      exact ⟨Or.inr ht, fun hx => Set.disjoint_left.mp hd hx ht⟩
  let f := (gammaGroundRVLeftTag X.domain Y.arity).toImage
  let g := (gammaGroundRVRightTag Y.domain X.arity).toImage
  have hf := (gammaGroundRVLeftTag X.domain Y.arity).toImage_bijective
    (gammaGroundRVLeftTag_injective X.domain Y.arity)
  have hg := (gammaGroundRVRightTag Y.domain X.arity).toImage_bijective
    (gammaGroundRVRightTag_injective Y.domain X.arity)
  have hleft : LabelledRVIso X (W.restrict D hD) := ⟨⟨f, hf⟩, by
    intro x
    let v := f x
    change ((X.label.comp (gammaGroundRVUntagLeft X.domain Y.arity)).union
      (Y.label.comp (gammaGroundRVUntagRight Y.domain X.arity)))
      ⟨v.val, Or.inl v.property⟩ = _
    rw [GammaGroundMap.union_on_left]
    exact congrArg X.label (GammaGroundMap.inverse_apply _ hf x)⟩
  let g' : GammaGroundBijection E (W.domain.sdiff D) :=
    GammaGroundBijection.ofCarrierEq hdiff.symm
  have hright : LabelledRVIso Y (W.restrict (W.domain.sdiff D) (fun _ h => h.1)) :=
    ⟨g'.comp ⟨g, hg⟩, by
      intro y
      let v := g y
      change ((X.label.comp (gammaGroundRVUntagLeft X.domain Y.arity)).union
        (Y.label.comp (gammaGroundRVUntagRight Y.domain X.arity)))
        ⟨v.val, Or.inr v.property⟩ = _
      rw [GammaGroundMap.union_on_right _ _ hd]
      exact congrArg Y.label (GammaGroundMap.inverse_apply _ hg y)⟩
  exact (labelledClass_scissor W D hD).symm.trans
    (congrArg₂ (· + ·) (labelledClass_iso rfl hleft).symm (labelledClass_iso rfl hright).symm)

end Coproduct

private def smoothTubeGlobal_rvSum {e r : ℕ} {Λ : Labels e} :
    {a : ℕ} → (Fin a → {V : LabelledRVObject Λ r // IsTotallyFinite V}) →
      {V : LabelledRVObject Λ r // IsTotallyFinite V}
  | 0, _ => ⟨LabelledRVObject.empty Λ r, fun _ =>
      Set.Subsingleton.finite (fun a _ _ _ => a.property.elim)⟩
  | a + 1, F =>
    let X := F 0
    let Y := smoothTubeGlobal_rvSum (fun i : Fin a => F i.succ)
    ⟨smoothTubeGlobal_coprod X.val Y.val X.property Y.property,
      smoothTubeGlobal_coprod_finite X.val Y.val X.property Y.property⟩

private theorem smoothTubeGlobal_rvSum_class {e r a : ℕ} {Λ : Labels e}
    (F : Fin a → {V : LabelledRVObject Λ r // IsTotallyFinite V}) :
    labelledClass (smoothTubeGlobal_rvSum F).val = ∑ i, labelledClass (F i).val := by
  induction a with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact labelledClass_eq_zero_of_empty _ rfl
  | succ a ha =>
    rw [Fin.sum_univ_succ]
    change labelledClass (smoothTubeGlobal_coprod (F 0).val
      (smoothTubeGlobal_rvSum (fun i : Fin a => F i.succ)).val (F 0).property
      (smoothTubeGlobal_rvSum (fun i : Fin a => F i.succ)).property) = _
    rw [smoothTubeGlobal_coprod_class, ha]

section Assembly

variable {m n : ℕ} {q : Fin m → ℚ} {U B : Object}
variable (f : Morphism U (rationalAffineObject q))
variable [smoothTubeGlobalEmbedding : IsClosedImmersion f.hom]
variable (p : Morphism U B) (c : ResidueChart B) (C : Set U.scheme)
variable (hC : IsConstructible C) (j : c.pres.index)
variable (N : ℕ+) (b : Fin m → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ))
variable (hB : TrivialAction B) (hCinv : U.Invariant C)

variable {I : Type} [smoothTubeGlobalIndex : Fintype I]
variable (S : I → Set U.scheme) (hS : ∀ i, IsConstructible (S i)) (hSinv : ∀ i, U.Invariant (S i))
variable (β : I → Fin n ↪ Fin m) (Z : I → Finset (Fin m))
variable (hstratum : ∀ i, S i ⊆ (embeddingCoordinates f).etaleLocus 0 (β i) ∩
  smoothTubeZeroPattern (embeddingCoordinates f) 0 (Z i))

omit [Fintype I] in
private theorem smoothTubeGlobal_stratumPadded_finite {r : ℕ} (hr : n ≤ r) (i : I) :
    IsTotallyFinite (smoothTubeGlobal_stratumPadded f p c (S i) (hS i) j N b hb hB (hSinv i)
      (β i) (Z i) (hstratum i) hr) := by
  have transport {e k l : ℕ} {Λ : Labels e} (V : LabelledRVObject Λ k)
      (h : k = l) (hV : IsTotallyFinite V) : IsTotallyFinite (h ▸ V : LabelledRVObject Λ l) := by
    subst l
    exact hV
  exact transport _ _ ((smoothTubeStratumRV_finite f p c (S i) (hS i) j N b hb hB (hSinv i)
    (β i) (Z i) (hstratum i)).scale _)

private def smoothTubeGlobal_residuePointsOfDegree {r : ℕ} (hr : n ≤ r) :
    {V : LabelledRVObject (c.labels j).toGammaGroundDefSet r // IsTotallyFinite V} :=
  let F (i : I) := ⟨smoothTubeGlobal_stratumPadded f p c (S i) (hS i) j N b hb hB (hSinv i)
    (β i) (Z i) (hstratum i) hr, smoothTubeGlobal_stratumPadded_finite f p c j N b hb hB
      S hS hSinv β Z hstratum hr i⟩
  smoothTubeGlobal_rvSum (F ∘ (Fintype.equivFin I).symm)

private theorem smoothTubeGlobal_residuePointsOfDegree_class {r : ℕ} (hr : n ≤ r) :
    labelledClass (smoothTubeGlobal_residuePointsOfDegree f p c j N b hb hB
        S hS hSinv β Z hstratum hr).val =
      ∑ i, labelledClass (smoothTubeGlobal_stratumPadded f p c (S i) (hS i) j N b hb hB (hSinv i)
        (β i) (Z i) (hstratum i) hr) := by
  rw [smoothTubeGlobal_residuePointsOfDegree, smoothTubeGlobal_rvSum_class]
  exact Fintype.sum_equiv (Fintype.equivFin I).symm _ _ fun _ => rfl

include hCinv in
private theorem smoothTubeGlobal_affineIntegral {r : ℕ} (hr : n ≤ r) (htriv : ∀ i, b i = 0)
    (hSC : ∀ i, S i ⊆ C) (hpart : ∀ x, x ∈ C ↔ ∃! i, x ∈ S i) :
    integral (((smoothTube f N b p c C hb hB hC).piece j).scale (smoothTubeUnitBalls (r - n))) =
      labelledClass (smoothTubeGlobal_residuePointsOfDegree f p c j N b hb hB
        S hS hSinv β Z hstratum hr).val := by
  let F := KLabelledVF.lift integral (fun g => integral_iso g) integral_scissors
    (integral_empty (c.labels j).toGammaGroundDefSet)
  have h := congrArg F
    (smoothTube_class_partition f p c C hC j N b hb hB hCinv S hS hSinv hSC hpart)
  simp only [map_sum, F, KLabelledVF.lift_cls] at h
  rw [integral_scale, h, Finset.smul_sum, smoothTubeGlobal_residuePointsOfDegree_class]
  exact Finset.sum_congr rfl fun i _ =>
    (integral_scale _ _).symm.trans
      (smoothTubeGlobal_stratum_integral f p c (S i) (hS i) j N b hb hB (hSinv i)
        (β i) (Z i) (hstratum i) hr htriv)

end Assembly

section ChosenStrata

variable {m n : ℕ} {q : Fin m → ℚ} {U B : Object}
variable (f : Morphism U (rationalAffineObject q))
variable [smoothTubeGlobalEmbedding : IsClosedImmersion f.hom]
variable (p : Morphism U B) (c : ResidueChart B) (C : Set U.scheme)
variable (hC : IsConstructible C) (j : c.pres.index)
variable (N : ℕ+) (b : Fin m → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ))
variable (hB : TrivialAction B) (hCinv : U.Invariant C)

private def smoothTubeGlobal_residuePointsData
    [smoothTubeGlobalSmooth : SmoothOfRelativeDimension n U.toC] {r : ℕ} (hr : n ≤ r) :
    {V : LabelledRVObject (c.labels j).toGammaGroundDefSet r //
      IsTotallyFinite V ∧ ((∀ i, b i = 0) →
        integral (((smoothTube f N b p c C hb hB hC).piece j).scale
          (smoothTubeUnitBalls (r - n))) = labelledClass V)} := by
  classical
  let hs := smoothTube_embedding_strata f C hC N b hb (n := n) hCinv
  let S := hs.choose
  have hS := hs.choose_spec.1
  have hSinv := hs.choose_spec.2.1
  have hsub := hs.choose_spec.2.2.1
  have hpart := hs.choose_spec.2.2.2
  have hSC (i : (Fin n ↪ Fin m) × Finset (Fin m)) : S i ⊆ C :=
    fun _ hx => (hsub i hx).1.1
  have hstratum (i : (Fin n ↪ Fin m) × Finset (Fin m)) :
      S i ⊆ (embeddingCoordinates f).etaleLocus 0 i.1 ∩
        smoothTubeZeroPattern (embeddingCoordinates f) 0 i.2 :=
    fun _ hx => ⟨(hsub i hx).1.2, (hsub i hx).2⟩
  let V := smoothTubeGlobal_residuePointsOfDegree f p c j N b hb hB S hS hSinv
    Prod.fst Prod.snd hstratum hr
  exact ⟨V.val, V.property, fun htriv =>
    smoothTubeGlobal_affineIntegral f p c C hC j N b hb hB hCinv S hS hSinv
      Prod.fst Prod.snd hstratum hr htriv hSC hpart⟩

end ChosenStrata

section GlobalAssembly

variable {Y B : Object} (P : TubePresentation Y) (p : Morphism Y B) (c : ResidueChart B)
variable (hB : TrivialAction B) (j : c.pres.index) {n r : ℕ}
variable [smoothTubeGlobalSmooth : SmoothOfRelativeDimension n Y.toC] (hr : n ≤ r)

private def smoothTubeGlobal_residueData :
    {V : LabelledRVObject (c.labels j).toGammaGroundDefSet r // IsTotallyFinite V ∧
      ((∀ α i, P.b α i = 0) →
        (KLabelledVF.lift integral (fun g => integral_iso g) integral_scissors (integral_empty _))
          (KVF.smul c (vfClass (smoothTubeUnitBalls (r - n))) (smoothTubeClass P p c hB) j) =
          labelledClass V)} := by
  let F (α : P.ι) :=
    let smoothTubeGlobalPieceSmooth := smoothTubeGlobal_smooth P α (n := n)
    smoothTubeGlobal_residuePointsData (P.emb α) (p.comp (P.incl α)) c (P.C α)
      (P.C_constructible α) j (P.N α) (P.b α) (P.hb α) hB (P.C_invariant α) hr
  let G (α : P.ι) : {V : LabelledRVObject (c.labels j).toGammaGroundDefSet r //
      IsTotallyFinite V} := ⟨(F α).val, (F α).property.1⟩
  let V := smoothTubeGlobal_rvSum (G ∘ (Fintype.equivFin P.ι).symm)
  refine ⟨V.val, V.property, ?_⟩
  intro hzero
  have hClass : labelledClass V.val = ∑ α, labelledClass (F α).val := by
    change labelledClass (smoothTubeGlobal_rvSum (G ∘ (Fintype.equivFin P.ι).symm)).val = _
    rw [smoothTubeGlobal_rvSum_class]
    exact Fintype.sum_equiv (Fintype.equivFin P.ι).symm _ _ fun _ => rfl
  rw [hClass, KVF.smul_apply, smoothTubeClass, Finset.sum_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro α _
  change (KLabelledVF.lift integral (fun g => integral_iso g) integral_scissors (integral_empty _))
    (KLabelledVF.smul _ (vfClass (smoothTubeUnitBalls (r - n)))
      (KLabelledVF.cls ((smoothTube (P.emb α) (P.N α) (P.b α) (p.comp (P.incl α)) c
        (P.C α) (P.hb α) hB (P.C_constructible α)).piece j))) = _
  rw [KLabelledVF.smul_cls, KLabelledVF.lift_cls]
  exact (F α).property.2 (hzero α)

/-- The degree-r residue object is the tagged union of the labelled étale stratum centres.
Its structural map uses the nonvanishing coordinates in each stratum's RV projection and
enough copies of the degree-one RV point to reach degree r. -/
def smoothTubeResidueObjectOfDegree : LabelledRVObject (c.labels j).toGammaGroundDefSet r :=
  (smoothTubeGlobal_residueData P p c hB j hr).val

/-- For zero weights, the labelled integral of the smooth tube times the extra open unit balls
is the class of its degree-r residue object on each base chart piece. -/
theorem lemma_2_4_labelled_integral (hzero : ∀ α i, P.b α i = 0) :
    (KLabelledVF.lift integral (fun g => integral_iso g) integral_scissors (integral_empty _))
      (KVF.smul c (vfClass (smoothTubeUnitBalls (r - n))) (smoothTubeClass P p c hB) j) =
      labelledClass (smoothTubeResidueObjectOfDegree P p c hB j hr) :=
  (smoothTubeGlobal_residueData P p c hB j hr).property.2 hzero

end GlobalAssembly

section ResidueGraph

open DiamondIntegral.Section5.PuiseuxOriginal

local instance smoothTubeGlobalCanonicalStructure : LRV.Structure Carrier := canonicalInterpret
local instance smoothTubeGlobalCanonicalModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

open private keptCount stratumKeep from MotivicDualitySection2.SmoothTube
open private smoothTubeVolume_complex_centre from MotivicDualitySection2.SmoothTubeVolume

/-- In zero weights the stratum's RV carrier on complex residue points is the graph of the base label. -/
theorem smoothTubeStratumRV_residue_graph {m n : ℕ} {q : Fin m → ℚ} {U B : Object}
    (f : Morphism U (rationalAffineObject q)) [smoothTubeGlobalEmbedding : IsClosedImmersion f.hom]
    (p : Morphism U B) (c : ResidueChart B) (C : Set U.scheme)
    (hC : IsConstructible C) (j : c.pres.index)
    (N : ℕ+) (b : Fin m → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ))
    (hB : TrivialAction B) (hCinv : U.Invariant C)
    (β : Fin n ↪ Fin m) (Z : Finset (Fin m))
    (hstratum : C ⊆ (embeddingCoordinates f).etaleLocus 0 β ∩
      smoothTubeZeroPattern (embeddingCoordinates f) 0 Z)
    (hq : ∀ i, q i = 0) (z : Fin m → ℂ) (l : Fin (c.dim j) → ℂ) :
    let X := smoothTubeStratumRV f p c C hC j N b hb hB hCinv β Z hstratum
    let lift (x : ℂ) := elementaryRVMap ambient.e (rvTag (residueLift x))
    let u := lift ∘ Fin.append (z ∘ stratumKeep Z) l
    (∃ hu : u ∈ X.domain.carrier, (∀ i ∈ Z, z i = 0) ∧
      (X.label ⟨u, hu⟩).val = lift ∘ l) ↔
      ∃ (y : U.Points ℂ) (v : (c.pres.piece j).Points ℂ), y.closedImage ∈ C ∧
        v.map (c.pres.inclusion j) = y.map p ∧
        affinePointsEquiv q ℂ (y.map f) = z ∧ labelSpaceCoords (v.map (c.emb j)) = l := by
  dsimp only
  have hFrame :
      elementaryRVMap ambient.e ∘
        Fin.append (rationalFrame (q ∘ stratumKeep Z) (z ∘ stratumKeep Z))
          (fun i => rvTag (residueLift (l i))) =
      (fun x : ℂ => elementaryRVMap ambient.e (rvTag (residueLift x))) ∘
        Fin.append (z ∘ stratumKeep Z) l := by
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [Function.comp_apply, Fin.append_left, rationalFrame, hq]
      rfl
    · simp only [Function.comp_apply, Fin.append_right]
  constructor
  · rintro ⟨hu, hz, _⟩
    rw [← hFrame] at hu
    exact (smoothTubeVolume_complex_centre f p c C hC j N b hb hB hCinv β Z hstratum z l hz).mp hu
  · rintro ⟨y, v, hy, hv, hcoords, hlabel⟩
    have hz (i : Fin m) (hi : i ∈ Z) : z i = 0 := by
      rw [← hcoords, ← embeddingCoordinates_coords f y]
      exact ((smoothTube_zeroPattern_iff (embeddingCoordinates f) 0 y
        (embeddingCoordinates_inChart f y) Z).mp (hstratum hy).2 i).mp hi
    refine ⟨hFrame ▸ (smoothTubeVolume_complex_centre f p c C hC j N b hb hB hCinv
      β Z hstratum z l hz).mpr ⟨y, v, hy, hv, hcoords, hlabel⟩, hz, ?_⟩
    funext i
    change elementaryRVMap ambient.e (rvTag (residueLift
      (Fin.append (z ∘ stratumKeep Z) l (Fin.natAdd (keptCount Z) i)))) =
      elementaryRVMap ambient.e (rvTag (residueLift (l i)))
    rw [Fin.append_right]

end ResidueGraph

end LabelledIntegral

end MotivicDuality.Section2
