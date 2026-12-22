import MotivicDualitySection2.LabelledGround
import FubiniTheorems.Fubini.NativeRESClasses
import FubiniTheorems.Prerequisites.Euler.RESAffineLocalization
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundCompactness
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundEqualizers
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVPackPairs
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundRVTags

/-! # The relative dimension-free RES ring and its germs -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace MotivicDuality.Section2.Labelled

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section8.Closed (ambient)

local notation "DefRV" => fun a : ℕ =>
  GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) a)

private def FiniteValues {a : ℕ} (A : DefRV a) : Prop :=
  ∀ i : Fin a, ((fun x : Fin a → RV0U => Values.vrv (x i)) '' A.carrier).Finite

private theorem FiniteValues.mono {a : ℕ} {A B : DefRV a} (hB : FiniteValues B)
    (h : A.carrier ⊆ B.carrier) : FiniteValues A :=
  fun i => (hB i).subset (Set.image_mono h)

private def packedFst {a b : ℕ} (A : DefRV a) (B : DefRV b) :
    GammaGroundMap (gammaGroundRVProductDomain A B) A :=
  (GammaGroundMap.prodFst A B).comp (gammaGroundRVUnpack A B)

private def packedSnd {a b : ℕ} (A : DefRV a) (B : DefRV b) :
    GammaGroundMap (gammaGroundRVProductDomain A B) B :=
  (GammaGroundMap.prodSnd A B).comp (gammaGroundRVUnpack A B)

private def packedPair {a b : ℕ} {T : Space LRV 𝕌} {C : GammaGroundDefSet ambient.hc S_base T}
    {A : DefRV a} {B : DefRV b} (f : GammaGroundMap C A) (g : GammaGroundMap C B) :
    GammaGroundMap C (gammaGroundRVProductDomain A B) :=
  (gammaGroundRVPackBijection A B).map.comp (f.pair g)

@[simp] private theorem packedFst_pair {a b : ℕ} {T : Space LRV 𝕌}
    {C : GammaGroundDefSet ambient.hc S_base T} {A : DefRV a} {B : DefRV b}
    (f : GammaGroundMap C A) (g : GammaGroundMap C B) (z : C) :
    packedFst A B (packedPair f g z) = f z := by
  change (GammaGroundMap.prodFst A B)
    (gammaGroundRVUnpack A B (gammaGroundRVPackPair A B (f z) (g z))) = f z
  rw [gammaGroundRVUnpack_pair]
  rfl

@[simp] private theorem packedSnd_pair {a b : ℕ} {T : Space LRV 𝕌}
    {C : GammaGroundDefSet ambient.hc S_base T} {A : DefRV a} {B : DefRV b}
    (f : GammaGroundMap C A) (g : GammaGroundMap C B) (z : C) :
    packedSnd A B (packedPair f g z) = g z := by
  change (GammaGroundMap.prodSnd A B)
    (gammaGroundRVUnpack A B (gammaGroundRVPackPair A B (f z) (g z))) = g z
  rw [gammaGroundRVUnpack_pair]
  rfl

private theorem packed_ext {a b : ℕ} (A : DefRV a) (B : DefRV b)
    {z w : gammaGroundRVProductDomain A B}
    (hf : packedFst A B z = packedFst A B w) (hs : packedSnd A B z = packedSnd A B w) :
    z = w :=
  (gammaGroundRVPackBijection A B).symm.bijective.injective
    (Subtype.ext (Prod.ext (congrArg Subtype.val hf) (congrArg Subtype.val hs)))

private theorem FiniteValues.product {a b : ℕ} {A : DefRV a} {B : DefRV b}
    (hA : FiniteValues A) (hB : FiniteValues B) :
    FiniteValues (gammaGroundRVProductDomain A B) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine (hA j).subset ?_
    rintro _ ⟨x, ⟨u, rfl⟩, rfl⟩
    refine ⟨u.val.1, u.property.1, ?_⟩
    change Values.vrv (u.val.1 j) = Values.vrv (Fin.append u.val.1 u.val.2 (Fin.castAdd b j))
    rw [Fin.append_left]
  · refine (hB j).subset ?_
    rintro _ ⟨x, ⟨u, rfl⟩, rfl⟩
    refine ⟨u.val.2, u.property.2, ?_⟩
    change Values.vrv (u.val.2 j) = Values.vrv (Fin.append u.val.1 u.val.2 (Fin.natAdd a j))
    rw [Fin.append_right]

private theorem FiniteValues.leftTag {a : ℕ} {A : DefRV a} (hA : FiniteValues A) (b : ℕ) :
    FiniteValues (gammaGroundRVLeftTag A b).image := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine (Set.finite_singleton (Values.vrv (rvZeroTuple (M := 𝕌) 1 j))).subset ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    change Values.vrv (rvLeftTag b x.val (Fin.castAdd (a + b) j)) = _
    simp only [rvLeftTag, Fin.append_left, rvZeroTuple]
  · refine Fin.addCases (fun l => ?_) (fun r => ?_) j
    · refine (hA l).subset ?_
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨x.val, x.property, ?_⟩
      change Values.vrv (x.val l) =
        Values.vrv (rvLeftTag b x.val (Fin.natAdd 1 (Fin.castAdd b l)))
      rw [rvLeftTag, rvAppend, Fin.append_right, Fin.append_left]
    · refine (Set.finite_singleton (Values.vrv (rvZeroTuple (M := 𝕌) b r))).subset ?_
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      change Values.vrv (rvLeftTag b x.val (Fin.natAdd 1 (Fin.natAdd a r))) = _
      rw [rvLeftTag, rvAppend, Fin.append_right, Fin.append_right]

private theorem FiniteValues.rightTag {b : ℕ} {B : DefRV b} (hB : FiniteValues B) (a : ℕ) :
    FiniteValues (gammaGroundRVRightTag B a).image := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · let one : RV0U := ⟨iRVOne, rv_one_mem (inferInstance : 𝕌 ⊨ Axioms.ACVF)⟩
    refine (Set.finite_singleton (Values.vrv one)).subset ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    change Values.vrv (rvRightTag a x.val (Fin.castAdd (a + b) j)) = _
    rw [rvRightTag, Fin.append_left]
  · refine Fin.addCases (fun l => ?_) (fun r => ?_) j
    · refine (Set.finite_singleton (Values.vrv (rvZeroTuple (M := 𝕌) a l))).subset ?_
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      change Values.vrv (rvRightTag a x.val (Fin.natAdd 1 (Fin.castAdd b l))) = _
      rw [rvRightTag, rvAppend, Fin.append_right, Fin.append_left]
    · refine (hB r).subset ?_
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨x.val, x.property, ?_⟩
      change Values.vrv (x.val r) =
        Values.vrv (rvRightTag a x.val (Fin.natAdd 1 (Fin.natAdd a r)))
      rw [rvRightTag, rvAppend, Fin.append_right, Fin.append_right]

private theorem labels_finite {e : ℕ} (Λ : ResidueLabels e) :
    FiniteValues Λ.toGammaGroundDefSet :=
  fun i => (Set.finite_singleton 1).subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact Λ.value_one x hx i)

/-- A definable RV set with finite valuation support and a definable map to the label space. -/
structure LabelledRESSet {e : ℕ} (Λ : ResidueLabels e) where
  /-- The number of RV coordinates on the domain. -/
  arity : ℕ
  /-- The domain as a definable subset of an RV power. -/
  domain : DefRV arity
  /-- The map to the label space. -/
  label : GammaGroundMap domain Λ.toGammaGroundDefSet
  /-- Each coordinate takes only finitely many valuations on the domain. -/
  finite_values : ∀ i : Fin arity,
    ((fun x : Fin arity → RV0U => Values.vrv (x i)) '' domain.carrier).Finite

/-- A definable bijection commuting with the labelling maps. -/
structure LabelledRESIso {e : ℕ} {Λ : ResidueLabels e} (X Y : LabelledRESSet Λ) where
  /-- The underlying definable bijection. -/
  bij : GammaGroundBijection X.domain Y.domain
  /-- The bijection preserves the label of each point. -/
  map_label : ∀ z : X.domain, Y.label (bij.map z) = X.label z

namespace LabelledRESSet

variable {e : ℕ} {Λ : ResidueLabels e}

/-- The tuples of valuations occurring in a labelled family form a finite set. -/
theorem finite_value_patterns (X : LabelledRESSet Λ) :
    (Set.range (fun x : X.domain => fun i => Values.vrv (x.val i))).Finite :=
  (Set.Finite.pi' X.finite_values).subset fun _ ⟨x, hx⟩ i =>
    ⟨x.val, x.property, congrFun hx i⟩

/-- Restrict a family to a definable subset of its domain. -/
def restrict (X : LabelledRESSet Λ) (A : DefRV X.arity)
    (hA : A.carrier ⊆ X.domain.carrier) : LabelledRESSet Λ where
  arity := X.arity
  domain := A
  label := X.label.restrict hA
  finite_values := FiniteValues.mono X.finite_values hA

/-- The identity family on the label space. -/
def unit (Λ : ResidueLabels e) : LabelledRESSet Λ where
  arity := e
  domain := Λ.toGammaGroundDefSet
  label := GammaGroundMap.id _
  finite_values := labels_finite Λ

/-- The empty family over a residue label space. -/
def empty (Λ : ResidueLabels e) : LabelledRESSet Λ where
  arity := 0
  domain := GammaGroundDefSet.empty ambient.hc S_base (rawRVSpace 0)
  label :=
    { toFun := fun z => False.elim z.property
      graph_definable := (GammaGroundDefSet.empty ambient.hc S_base
        ((rawRVSpace 0).prod (rawRVSpace e))).definable.congr
          fun _ => ⟨False.elim, fun ⟨z, _, _⟩ => False.elim z.property⟩ }
  finite_values i := Fin.elim0 i

/-- The tagged disjoint union of two families over the same label space. -/
def coprod (X Y : LabelledRESSet Λ) : LabelledRESSet Λ where
  arity := 1 + (X.arity + Y.arity)
  domain := (gammaGroundRVLeftTag X.domain Y.arity).image.union
    (gammaGroundRVRightTag Y.domain X.arity).image
  label := (X.label.comp (gammaGroundRVUntagLeft X.domain Y.arity)).union
    (Y.label.comp (gammaGroundRVUntagRight Y.domain X.arity))
  finite_values i := by
    change ((fun x : Fin (1 + (X.arity + Y.arity)) → RV0U => Values.vrv (x i)) ''
      ((gammaGroundRVLeftTag X.domain Y.arity).image.carrier ∪
        (gammaGroundRVRightTag Y.domain X.arity).image.carrier)).Finite
    rw [Set.image_union]
    exact ((FiniteValues.leftTag X.finite_values Y.arity) i).union
      ((FiniteValues.rightTag Y.finite_values X.arity) i)

/-- Take a Cartesian product with a finite-valuation RV set, retaining the family's label. -/
def scale (X : LabelledRESSet Λ) {a : ℕ} (A : DefRV a)
    (hA : ∀ i : Fin a, ((fun x : Fin a → RV0U => Values.vrv (x i)) '' A.carrier).Finite) :
    LabelledRESSet Λ where
  arity := a + X.arity
  domain := gammaGroundRVProductDomain A X.domain
  label := X.label.comp (packedSnd A X.domain)
  finite_values := FiniteValues.product hA X.finite_values

/-- The constant family with the given finite-valuation RV set as fibre. -/
def constant (Λ : ResidueLabels e) {a : ℕ} (A : DefRV a)
    (hA : ∀ i : Fin a, ((fun x : Fin a → RV0U => Values.vrv (x i)) '' A.carrier).Finite) :
    LabelledRESSet Λ :=
  (unit Λ).scale A hA

private def mulLeft (X Y : LabelledRESSet Λ) :
    GammaGroundMap (gammaGroundRVProductDomain X.domain Y.domain) Λ.toGammaGroundDefSet :=
  X.label.comp (packedFst X.domain Y.domain)

private def mulRight (X Y : LabelledRESSet Λ) :
    GammaGroundMap (gammaGroundRVProductDomain X.domain Y.domain) Λ.toGammaGroundDefSet :=
  Y.label.comp (packedSnd X.domain Y.domain)

/-- The fibre product of two families over the label space. -/
def mul (X Y : LabelledRESSet Λ) : LabelledRESSet Λ where
  arity := X.arity + Y.arity
  domain := (mulLeft X Y).equalizer (mulRight X Y)
  label := (mulLeft X Y).restrict ((mulLeft X Y).equalizer_subset (mulRight X Y))
  finite_values := FiniteValues.mono (FiniteValues.product X.finite_values Y.finite_values)
    ((mulLeft X Y).equalizer_subset (mulRight X Y))

/-- The first projection of the fibre product. -/
def mulFst (X Y : LabelledRESSet Λ) : GammaGroundMap (X.mul Y).domain X.domain :=
  (packedFst X.domain Y.domain).restrict ((mulLeft X Y).equalizer_subset (mulRight X Y))

/-- The second projection of the fibre product. -/
def mulSnd (X Y : LabelledRESSet Λ) : GammaGroundMap (X.mul Y).domain Y.domain :=
  (packedSnd X.domain Y.domain).restrict ((mulLeft X Y).equalizer_subset (mulRight X Y))

/-- The two projections of a point in the fibre product have the same label. -/
theorem mul_label_eq (X Y : LabelledRESSet Λ) (z : (X.mul Y).domain) :
    (X.mul Y).label z = Y.label (mulSnd X Y z) := by
  obtain ⟨x, hx, he⟩ := z.property
  have hz : (⟨z.val, (mulLeft X Y).equalizer_subset (mulRight X Y) z.property⟩ :
    gammaGroundRVProductDomain X.domain Y.domain) = x := Subtype.ext hx.symm
  change mulLeft X Y ⟨z.val, _⟩ = mulRight X Y ⟨z.val, _⟩
  rw [hz]
  exact Subtype.ext he

/-- Points in the fibre product are determined by the two projections. -/
theorem mul_ext (X Y : LabelledRESSet Λ) {z w : (X.mul Y).domain}
    (hf : mulFst X Y z = mulFst X Y w) (hs : mulSnd X Y z = mulSnd X Y w) : z = w :=
  Subtype.ext (congrArg (fun u : gammaGroundRVProductDomain X.domain Y.domain => u.val)
    (packed_ext X.domain Y.domain hf hs))

/-- Pair maps into the two factors when their labels agree. -/
def mulLift {X Y : LabelledRESSet Λ} {a : ℕ} {A : DefRV a}
    (f : GammaGroundMap A X.domain) (g : GammaGroundMap A Y.domain)
    (h : ∀ z : A, X.label (f z) = Y.label (g z)) : GammaGroundMap A (X.mul Y).domain :=
  (packedPair f g).corestrict (fun z => by
    refine ⟨packedPair f g z, rfl, ?_⟩
    apply congrArg Subtype.val
    change X.label (packedFst _ _ (packedPair f g z)) =
      Y.label (packedSnd _ _ (packedPair f g z))
    rw [packedFst_pair, packedSnd_pair, h])

/-- The first projection of the paired map recovers its first component. -/
@[simp] theorem mulFst_lift {X Y : LabelledRESSet Λ} {a : ℕ} {A : DefRV a}
    (f : GammaGroundMap A X.domain) (g : GammaGroundMap A Y.domain)
    (h : ∀ z : A, X.label (f z) = Y.label (g z)) (z : A) :
    mulFst X Y (mulLift f g h z) = f z :=
  packedFst_pair f g z

/-- The second projection of the paired map recovers its second component. -/
@[simp] theorem mulSnd_lift {X Y : LabelledRESSet Λ} {a : ℕ} {A : DefRV a}
    (f : GammaGroundMap A X.domain) (g : GammaGroundMap A Y.domain)
    (h : ∀ z : A, X.label (f z) = Y.label (g z)) (z : A) :
    mulSnd X Y (mulLift f g h z) = g z :=
  packedSnd_pair f g z

end LabelledRESSet

open RVMeasuredCharts

private def chartDomain {k : ℕ} (a : RESChart S_base k) : DefRV a.arity :=
  (Section3RVChartBridge.nativeRES ambient.hc a).obj.domain

private theorem chartDomain_finite {k : ℕ} (a : RESChart S_base k) : FiniteValues (chartDomain a) :=
  fun i => ((Section3RVChartBridge.nativeRES ambient.hc a).property.image (fun γ => γ i)).subset
    (by rintro v ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩)

/-- The full RV fibre over a value definable over the ground. -/
def valueFibre (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) : DefRV 1 :=
  chartDomain (RESFibreObjects.fibre S_base γ 1 hγ (GammaGroupNames.one_definable_base S_base))

/-- A point lies in a full value fibre exactly when its valuation is the specified value. -/
theorem mem_valueFibre (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ)
    (x : Fin 1 → RV0U) :
    x ∈ (valueFibre γ hγ).carrier ↔ Values.vrv (x 0) = γ.val := by
  change (∀ i, NonzeroRV ((x i).val)) ∧ codeValue ((x 0).val) = γ ↔ _
  constructor
  · rintro ⟨hx, hval⟩
    let t : Code (M := 𝕌) := ⟨x 0, (hx 0).2⟩
    change codeValue (raw t) = γ at hval
    rw [codeValue_raw] at hval
    exact congrArg Subtype.val hval
  · intro h
    have hzero : (x 0).val ≠ iRVZero := by
      intro hz
      exact γ.property (h.symm.trans ((Values.vrv_eq_infinity_iff (x 0)).mpr hz))
    refine ⟨fun i => ?_, ?_⟩
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact ⟨(x 0).property, hzero⟩
    · let t : Code (M := 𝕌) := ⟨x 0, hzero⟩
      change codeValue (raw t) = γ
      rw [codeValue_raw]
      exact Subtype.ext h

/-- A full value fibre has finite valuation support. -/
theorem valueFibre_finite (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) (i : Fin 1) :
    ((fun x : Fin 1 → RV0U => Values.vrv (x i)) '' (valueFibre γ hγ).carrier).Finite :=
  chartDomain_finite (RESFibreObjects.fibre S_base γ 1 hγ
    (GammaGroupNames.one_definable_base S_base)) i

private def fibreFamily {e : ℕ} (Λ : ResidueLabels e) (γ : GammaU)
    (hγ : GammaDefinableClosureAtBase S_base γ) : LabelledRESSet Λ :=
  LabelledRESSet.constant Λ (valueFibre γ hγ) (valueFibre_finite γ hγ)

private def torusFamily {e : ℕ} (Λ : ResidueLabels e) : LabelledRESSet Λ :=
  fibreFamily Λ 1 (GammaGroupNames.one_definable_base S_base)

private abbrev symbol {e : ℕ} {Λ : ResidueLabels e} (X : LabelledRESSet Λ) :=
  FreeCommRing.of X

private inductive Relation {e : ℕ} (Λ : ResidueLabels e) :
    FreeCommRing (LabelledRESSet Λ) → Prop
  | unit : Relation Λ (symbol (LabelledRESSet.unit Λ) - 1)
  | mul (X Y : LabelledRESSet Λ) : Relation Λ (symbol (X.mul Y) - symbol X * symbol Y)
  | iso {X Y : LabelledRESSet Λ} (F : LabelledRESIso X Y) :
      Relation Λ (symbol X - symbol Y)
  | empty (X : LabelledRESSet Λ) (hX : X.domain.carrier = ∅) : Relation Λ (symbol X)
  | scissor (X : LabelledRESSet Λ) (A : DefRV X.arity) (hA : A.carrier ⊆ X.domain.carrier) :
      Relation Λ (symbol (X.restrict A hA) +
        symbol (X.restrict (X.domain.sdiff A) (fun _ h => h.1)) - symbol X)
  | fibre (γ : GammaU) (hγ : GammaDefinableClosureAtBase S_base γ) :
      Relation Λ (symbol (fibreFamily Λ γ hγ) - symbol (torusFamily Λ))

private def relationIdeal {e : ℕ} (Λ : ResidueLabels e) :
    Ideal (FreeCommRing (LabelledRESSet Λ)) :=
  Ideal.span {r | Relation Λ r}

/-- The dimension-free RES ring of definable families over the residue label space. -/
def RelRES {e : ℕ} (Λ : ResidueLabels e) : Type :=
  FreeCommRing (LabelledRESSet Λ) ⧸ relationIdeal Λ
  deriving CommRing

namespace RelRES

variable {e : ℕ} {Λ : ResidueLabels e}

/-- The class of a labelled RES family. -/
def classOf (X : LabelledRESSet Λ) : RelRES Λ :=
  Ideal.Quotient.mk (relationIdeal Λ) (symbol X)

private theorem relation_zero {p : FreeCommRing (LabelledRESSet Λ)} (h : Relation Λ p) :
    Ideal.Quotient.mk (relationIdeal Λ) p = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span h)

/-- The identity family represents the multiplicative unit. -/
theorem class_one (Λ : ResidueLabels e) : classOf (LabelledRESSet.unit Λ) = 1 := by
  have h := relation_zero (Relation.unit (Λ := Λ))
  rwa [map_sub, map_one, sub_eq_zero] at h

/-- The class of a fibre product is the product of the two classes. -/
theorem class_mul (X Y : LabelledRESSet Λ) :
    classOf (X.mul Y) = classOf X * classOf Y := by
  have h := relation_zero (Relation.mul X Y)
  rwa [map_sub, map_mul, sub_eq_zero] at h

/-- A label-preserving definable bijection identifies the two classes. -/
theorem class_iso {X Y : LabelledRESSet Λ} (F : LabelledRESIso X Y) : classOf X = classOf Y := by
  have h := relation_zero (Relation.iso F)
  rwa [map_sub, sub_eq_zero] at h

/-- A family with empty domain represents zero. -/
theorem class_empty (X : LabelledRESSet Λ) (hX : X.domain.carrier = ∅) : classOf X = 0 :=
  relation_zero (Relation.empty X hX)

/-- The class of a family splits along a definable subset of its domain. -/
theorem class_scissor (X : LabelledRESSet Λ) (A : DefRV X.arity)
    (hA : A.carrier ⊆ X.domain.carrier) :
    classOf (X.restrict A hA) + classOf (X.restrict (X.domain.sdiff A) (fun _ h => h.1)) =
      classOf X := by
  have h := relation_zero (Relation.scissor X A hA)
  rwa [map_sub, map_add, sub_eq_zero] at h

/-- The empty family has zero class. -/
theorem class_empty_family (Λ : ResidueLabels e) : classOf (LabelledRESSet.empty Λ) = 0 :=
  class_empty _ rfl

/-- The class of a tagged disjoint union is the sum of the two classes. -/
theorem class_coprod (X Y : LabelledRESSet Λ) :
    classOf (X.coprod Y) = classOf X + classOf Y := by
  let Z := X.coprod Y
  let f := gammaGroundRVLeftTag X.domain Y.arity
  let g := gammaGroundRVRightTag Y.domain X.arity
  let A := f.image
  let B := g.image
  have hA : A.carrier ⊆ Z.domain.carrier := fun _ hx => Or.inl hx
  have hdiff : B.carrier = (Z.domain.sdiff A).carrier := by
    ext z
    exact ⟨fun hz => ⟨Or.inr hz, fun ha =>
      Set.disjoint_left.mp (gammaGroundRVTaggedImages_disjoint X.domain Y.domain) ha hz⟩,
      fun ⟨hz, ha⟩ => hz.resolve_left ha⟩
  let F : GammaGroundBijection X.domain A :=
    ⟨f.toImage, f.toImage_bijective (gammaGroundRVLeftTag_injective X.domain Y.arity)⟩
  let G : GammaGroundBijection Y.domain B :=
    ⟨g.toImage, g.toImage_bijective (gammaGroundRVRightTag_injective Y.domain X.arity)⟩
  have hF : LabelledRESIso X (Z.restrict A hA) :=
    { bij := F
      map_label := fun x => by
        have hmem : (F.map x).val ∈ (gammaGroundRVLeftTag X.domain Y.arity).image.carrier :=
          (F.map x).property
        have hinv : gammaGroundRVUntagLeft X.domain Y.arity (F.map x) = x :=
          GammaGroundMap.inverse_apply _ F.bijective x
        change ((X.label.comp (gammaGroundRVUntagLeft X.domain Y.arity)).union
          (Y.label.comp (gammaGroundRVUntagRight Y.domain X.arity)))
            ⟨(F.map x).val, hA hmem⟩ = X.label x
        simpa only [GammaGroundMap.union, dite_eq_left hmem, GammaGroundMap.comp]
          using congrArg X.label hinv }
  have hG : LabelledRESIso Y (Z.restrict (Z.domain.sdiff A) (fun _ h => h.1)) :=
    { bij := (GammaGroundBijection.ofCarrierEq hdiff).comp G
      map_label := fun y => by
        have hmem := (G.map y).property
        have hnot : (G.map y).val ∉ (gammaGroundRVLeftTag X.domain Y.arity).image.carrier :=
          (hdiff.le hmem).2
        have hinv : gammaGroundRVUntagRight Y.domain X.arity (G.map y) = y :=
          GammaGroundMap.inverse_apply _ G.bijective y
        change ((X.label.comp (gammaGroundRVUntagLeft X.domain Y.arity)).union
          (Y.label.comp (gammaGroundRVUntagRight Y.domain X.arity)))
            ⟨(G.map y).val, Or.inr hmem⟩ = Y.label y
        simpa only [GammaGroundMap.union, dite_eq_right hnot, GammaGroundMap.comp]
          using congrArg Y.label hinv }
  rw [class_iso hF, class_iso hG]
  exact (class_scissor Z A hA).symm

private theorem class_fibre (Λ : ResidueLabels e) (γ : GammaU)
    (hγ : GammaDefinableClosureAtBase S_base γ) :
    classOf (fibreFamily Λ γ hγ) = classOf (torusFamily Λ) := by
  have h := relation_zero (Relation.fibre (Λ := Λ) γ hγ)
  rwa [map_sub, sub_eq_zero] at h

/-- An external product is multiplication by the corresponding constant family. -/
theorem class_scale (X : LabelledRESSet Λ) {a : ℕ} (A : DefRV a)
    (hA : ∀ i : Fin a, ((fun x : Fin a → RV0U => Values.vrv (x i)) '' A.carrier).Finite) :
    classOf (X.scale A hA) = classOf (LabelledRESSet.constant Λ A hA) * classOf X := by
  let U := LabelledRESSet.constant Λ A hA
  let Z := X.scale A hA
  let f : GammaGroundMap Z.domain U.domain :=
    packedPair (packedFst A X.domain) Z.label
  let g : GammaGroundMap Z.domain X.domain := packedSnd A X.domain
  have hf (z : Z.domain) : U.label (f z) = X.label (g z) :=
    packedSnd_pair (packedFst A X.domain) Z.label z
  let F := LabelledRESSet.mulLift f g hf
  let H : GammaGroundMap (U.mul X).domain Z.domain :=
    packedPair ((packedFst A Λ.toGammaGroundDefSet).comp (U.mulFst X)) (U.mulSnd X)
  have hleft (z : Z.domain) : H (F z) = z := by
    apply packed_ext A X.domain
    · change packedFst A X.domain
        (packedPair ((packedFst A Λ.toGammaGroundDefSet).comp (U.mulFst X))
          (U.mulSnd X) (F z)) = _
      rw [packedFst_pair]
      change packedFst A Λ.toGammaGroundDefSet (U.mulFst X (F z)) = _
      rw [LabelledRESSet.mulFst_lift]
      exact packedFst_pair (packedFst A X.domain) Z.label z
    · exact (packedSnd_pair _ _ _).trans (LabelledRESSet.mulSnd_lift f g hf z)
  have hright (z : (U.mul X).domain) : F (H z) = z := by
    apply U.mul_ext X
    · rw [LabelledRESSet.mulFst_lift]
      apply packed_ext A Λ.toGammaGroundDefSet
      · change packedFst A Λ.toGammaGroundDefSet (packedPair (packedFst A X.domain) Z.label (H z)) = _
        rw [packedFst_pair]
        exact packedFst_pair _ _ _
      · change packedSnd A Λ.toGammaGroundDefSet (packedPair (packedFst A X.domain) Z.label (H z)) = _
        rw [packedSnd_pair]
        change X.label (packedSnd A X.domain
          (packedPair ((packedFst A Λ.toGammaGroundDefSet).comp (U.mulFst X)) (U.mulSnd X) z)) = _
        rw [packedSnd_pair]
        exact (U.mul_label_eq X z).symm
    · exact (LabelledRESSet.mulSnd_lift f g hf (H z)).trans (packedSnd_pair _ _ _)
  rw [← class_mul]
  exact class_iso
    { bij := ⟨F, (show Function.LeftInverse H F from hleft).injective,
        (show Function.RightInverse H F from hright).surjective⟩
      map_label := fun z => (U.mul_label_eq X (F z)).trans
        (congrArg X.label (LabelledRESSet.mulSnd_lift f g hf z)) }

/-- Replacing a full value fibre by the residue torus preserves every external product class. -/
theorem class_scale_fibre (X : LabelledRESSet Λ) (γ : GammaU)
    (hγ : GammaDefinableClosureAtBase S_base γ) :
    classOf (X.scale (valueFibre γ hγ) (valueFibre_finite γ hγ)) =
      classOf (X.scale (valueFibre 1 (GammaGroupNames.one_definable_base S_base))
        (valueFibre_finite 1 _)) := by
  rw [class_scale, class_scale]
  exact congrArg (· * classOf X) (class_fibre Λ γ hγ)

section Absolute

open LabelledRESSet

variable {e : ℕ} (Λ : ResidueLabels e)

private def constantIso {a b : ℕ} {A : DefRV a} {B : DefRV b}
    (hA : FiniteValues A) (hB : FiniteValues B)
    (F : GammaGroundBijection A B) :
    LabelledRESIso (constant Λ A hA) (constant Λ B hB) := by
  let L := Λ.toGammaGroundDefSet
  let f := packedPair (F.map.comp (packedFst A L)) (packedSnd A L)
  let g := packedPair (F.symm.map.comp (packedFst B L)) (packedSnd B L)
  refine ⟨⟨f, ?_⟩, fun z => packedSnd_pair _ _ z⟩
  have left : Function.LeftInverse g f := by
    intro z
    apply packed_ext A L
    · simp only [f, g, packedFst_pair, GammaGroundMap.comp_apply]
      exact F.map.inverse_apply F.bijective _
    · simp only [f, g, packedSnd_pair]
  have right : Function.RightInverse g f := by
    intro z
    apply packed_ext B L
    · simp only [f, g, packedFst_pair, GammaGroundMap.comp_apply]
      exact F.map.apply_inverse F.bijective _
    · simp only [f, g, packedSnd_pair]
  exact ⟨left.injective, right.surjective⟩

private def constantUnitIso :
    LabelledRESIso
      (constant Λ (chartDomain (RESChartRing.unit S_base)) (chartDomain_finite _))
      (LabelledRESSet.unit Λ) := by
  let A := chartDomain (RESChartRing.unit S_base)
  let L := Λ.toGammaGroundDefSet
  let f := packedSnd A L
  let u : A := ⟨Fin.elim0, Set.mem_univ _⟩
  refine ⟨⟨f, ?_, ?_⟩, fun _ => rfl⟩
  · intro z w h
    exact packed_ext A L (Subtype.ext (funext fun i => i.elim0)) h
  · intro z
    refine ⟨gammaGroundRVPackPair A L u z, ?_⟩
    change GammaGroundMap.prodSnd A L (gammaGroundRVUnpack A L (gammaGroundRVPackPair A L u z)) = z
    rw [gammaGroundRVUnpack_pair]
    rfl

private def constantProductIso {a b : ℕ} (A : DefRV a) (B : DefRV b)
    (hA : FiniteValues A) (hB : FiniteValues B) :
    LabelledRESIso (constant Λ (gammaGroundRVProductDomain A B) (FiniteValues.product hA hB))
      ((constant Λ B hB).scale A hA) := by
  let L := Λ.toGammaGroundDefSet
  let P := gammaGroundRVProductDomain A B
  let Q := gammaGroundRVProductDomain B L
  let f := packedPair ((packedFst A B).comp (packedFst P L))
    (packedPair ((packedSnd A B).comp (packedFst P L)) (packedSnd P L))
  let g := packedPair (packedPair (packedFst A Q) ((packedFst B L).comp (packedSnd A Q)))
    ((packedSnd B L).comp (packedSnd A Q))
  refine ⟨⟨f, ?_⟩, ?_⟩
  · have left : Function.LeftInverse g f := by
      intro z
      apply packed_ext P L
      · apply packed_ext A B <;>
          simp only [f, g, GammaGroundMap.comp_apply, packedFst_pair, packedSnd_pair]
      · simp only [f, g, GammaGroundMap.comp_apply, packedSnd_pair]
    have right : Function.RightInverse g f := by
      intro z
      apply packed_ext A Q
      · simp only [f, g, GammaGroundMap.comp_apply, packedFst_pair]
      · apply packed_ext B L <;>
          simp only [f, g, GammaGroundMap.comp_apply, packedFst_pair, packedSnd_pair]
    exact ⟨left.injective, right.surjective⟩
  · intro z
    change packedSnd B L (packedSnd A Q (f z)) = packedSnd P L z
    simp only [f, packedSnd_pair]

private theorem mem_preimage_iff {a b : ℕ} {A : DefRV a} {B : DefRV b}
    (f : GammaGroundMap A B) (C : DefRV b) (z : A) :
    z.val ∈ (f.preimage C).carrier ↔ (f z).val ∈ C.carrier := by
  constructor
  · rintro ⟨w, hw, hm⟩
    have he : w = z := Subtype.ext hw
    exact he ▸ hm
  · intro h
    exact ⟨z, rfl, h⟩

private def constantRestrictIso {a : ℕ} {A D : DefRV a}
    (hA : FiniteValues A) (hD : FiniteValues D) (hd : D.carrier ⊆ A.carrier)
    (T : DefRV (a + e)) (ht : T.carrier ⊆ (gammaGroundRVProductDomain A Λ.toGammaGroundDefSet).carrier)
    (hc : ∀ z : gammaGroundRVProductDomain A Λ.toGammaGroundDefSet,
      z.val ∈ T.carrier ↔ (packedFst A Λ.toGammaGroundDefSet z).val ∈ D.carrier) :
    LabelledRESIso (constant Λ D hD) ((constant Λ A hA).restrict T ht) := by
  let L := Λ.toGammaGroundDefSet
  let U := gammaGroundRVProductDomain D L
  let f₀ := packedPair ((GammaGroundMap.inclusion hd).comp (packedFst D L)) (packedSnd D L)
  have hf (z : U) : (f₀ z).val ∈ T.carrier := by
    apply (hc (f₀ z)).mpr
    simp only [f₀, packedFst_pair, GammaGroundMap.comp_apply]
    exact (packedFst D L z).property
  let g₀ := (packedFst A L).restrict ht
  have hg (z : T) : (g₀ z).val ∈ D.carrier :=
    (hc ⟨z.val, ht z.property⟩).mp z.property
  let f : GammaGroundMap U T := f₀.corestrict hf
  let g : GammaGroundMap T U := packedPair (g₀.corestrict hg) ((packedSnd A L).restrict ht)
  refine ⟨⟨f, ?_⟩, ?_⟩
  · have left : Function.LeftInverse g f := by
      intro z
      apply packed_ext D L
      · simp only [g, packedFst_pair]
        apply Subtype.ext
        change (packedFst A L (f₀ z)).val = _
        simp only [f₀, packedFst_pair, GammaGroundMap.comp_apply]
        rfl
      · simp only [g, packedSnd_pair]
        change packedSnd A L (f₀ z) = _
        simp only [f₀, packedSnd_pair]
    have right : Function.RightInverse g f := by
      intro z
      apply Subtype.ext
      apply congrArg Subtype.val
        (show f₀ (g z) = (⟨z.val, ht z.property⟩ : gammaGroundRVProductDomain A L) from ?_)
      apply packed_ext A L
      · simp only [f₀, g, packedFst_pair, GammaGroundMap.comp_apply]
        rfl
      · simp only [f₀, g, packedSnd_pair]
        rfl
    exact ⟨left.injective, right.surjective⟩
  · intro z
    change packedSnd A L (f₀ z) = _
    simp only [f₀, packedSnd_pair]
    rfl

private theorem constant_scissor {a : ℕ} (A D : DefRV a)
    (hA : FiniteValues A) (hD : FiniteValues D) (hd : D.carrier ⊆ A.carrier) :
    classOf (constant Λ D hD) +
      classOf (constant Λ (A.sdiff D) (FiniteValues.mono hA (fun _ h => h.1))) =
      classOf (constant Λ A hA) := by
  let L := Λ.toGammaGroundDefSet
  let X := constant Λ A hA
  let f := packedFst A L
  let T := f.preimage D
  have ht : T.carrier ⊆ X.domain.carrier := f.preimage_subset D
  have h₁ := class_iso (constantRestrictIso Λ hA hD hd T ht (mem_preimage_iff f D))
  have h₂ : classOf (constant Λ (A.sdiff D) (FiniteValues.mono hA (fun _ h => h.1))) =
      classOf (X.restrict (X.domain.sdiff T) (fun _ h => h.1)) := by
    apply class_iso
    refine constantRestrictIso (D := A.sdiff D) Λ hA (FiniteValues.mono hA (fun _ h => h.1))
      (fun _ h => h.1) (X.domain.sdiff T) (fun _ h => h.1) ?_
    intro z
    change (z.val ∈ (gammaGroundRVProductDomain A L).carrier ∧ z.val ∉ T.carrier) ↔
      ((f z).val ∈ A.carrier ∧ (f z).val ∉ D.carrier)
    rw [mem_preimage_iff f D z, and_iff_right z.property, and_iff_right (f z).property]
  rw [h₁, h₂]
  exact class_scissor X T ht

private abbrev chartFamily {k : ℕ} (a : RESChart S_base k) : LabelledRESSet Λ :=
  constant Λ (chartDomain a) (chartDomain_finite a)

private theorem chartClass_iso {k l : ℕ} {a : RESChart S_base k} {b : RESChart S_base l}
    (F : RVUnderlyingIsomorphisms.Iso a.toChart b.toChart) :
    classOf (chartFamily Λ a) = classOf (chartFamily Λ b) :=
  class_iso (constantIso Λ (chartDomain_finite a) (chartDomain_finite b)
    (Section3RVCodeBridge.bijectionOfRaw a.domain b.domain a.domain_definable b.domain_definable
      F.extension F.extension_graph F.extension_bijOn))

private theorem chartClass_product {k l : ℕ} (a : RESChart S_base k) (b : RESChart S_base l) :
    classOf (chartFamily Λ (RVMeasuredProductProperties.resProduct a b)) =
      classOf (chartFamily Λ a) * classOf (chartFamily Λ b) := by
  have h := class_iso (constantProductIso Λ (chartDomain b) (chartDomain a)
    (chartDomain_finite b) (chartDomain_finite a))
  rw [class_scale, mul_comm] at h
  exact (class_iso (constantIso Λ _ _ (Section3RVBasicClasses.nativeProductIso
    (hc := ambient.hc) a.toChart b.toChart))).symm.trans h

private theorem chartClass_empty {k : ℕ} (a : RESChart S_base k) (ha : a.domain = ∅) :
    classOf (chartFamily Λ a) = 0 := by
  apply class_empty
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have h := (packedFst (chartDomain a) Λ.toGammaGroundDefSet ⟨z, hz⟩).property
  change rvValues _ ∈ a.domain at h
  rw [ha] at h
  exact h

open RVChartRestrictions RVAdmissibleFamilies in
private def chartCutInvariant : RVAdmissibleRestrictionInvariants.Ordinary
    (res S_base) (RelRES Λ) where
  value _ a ha := classOf (chartFamily Λ ⟨a, ha⟩)
  iso _ _ _ _ _ F := chartClass_iso Λ (RVUnderlyingIsomorphisms.ofFixed F)
  partition := by
    intro n k a ha I hI
    let V : RESChart S_base k := ⟨a.toChart, ha⟩
    let D := Section3RVCodeBridge.ofRaw (hc := ambient.hc) (a.domain ∩ I) (a.domain_definable.inter hI)
    have hD : D.carrier ⊆ (chartDomain V).carrier := fun _ h => h.1
    have hf := FiniteValues.mono (chartDomain_finite V) hD
    let A : RESChart S_base k := ⟨(inside a I hI).toChart, (res S_base).inside_good a I hI ha⟩
    let B : RESChart S_base k := ⟨(outside a I hI).toChart, (res S_base).outside_good a I hI ha⟩
    have hi : classOf (constant Λ D hf) = classOf (chartFamily Λ A) :=
      class_iso (constantIso Λ hf (chartDomain_finite A)
        (Section3RVRestrictionBridge.nativeRestrictionIso a.toChart
          (a.domain ∩ I) (a.domain_definable.inter hI) (fun _ hx => hx.1)))
    have ho : classOf (constant Λ ((chartDomain V).sdiff D)
        (FiniteValues.mono (chartDomain_finite V) (fun _ h => h.1))) =
        classOf (chartFamily Λ B) :=
      class_iso (constantIso Λ _ (chartDomain_finite B) (Section3RVClassCuts.complementIso a I hI))
    have h := constant_scissor Λ (chartDomain V) D (chartDomain_finite V) hf hD
    rw [hi, ho] at h
    exact h.symm.trans (add_comm _ _)

private def ordinaryInvariant : RESOrdinaryRing.Invariant S_base (RelRES Λ) where
  value _ a := classOf (chartFamily Λ a)
  unit := (class_iso (constantUnitIso Λ)).trans (class_one Λ)
  product _ _ a b := chartClass_product Λ a b
  iso _ _ _ F := chartClass_iso Λ (RVUnderlyingIsomorphisms.ofFixed F)
  empty _ a ha := chartClass_empty Λ a ha
  scissor _ a b c d h := RVAdmissibleRestrictionInvariants.ordinary_scissor
    (RVAdmissibleFamilies.res S_base) (chartCutInvariant Λ) a.toChart b.toChart c.toChart d.toChart
    a.finite_values b.finite_values c.finite_values d.finite_values h

private def ofOrdinary : RESOrdinaryRing.Ring S_base →+* RelRES Λ :=
  RESOrdinaryRing.lift S_base (ordinaryInvariant Λ)

private theorem ofOrdinary_class {k : ℕ} (a : RESChart S_base k) :
    ofOrdinary Λ (RESOrdinaryRing.objectClass a) = classOf (chartFamily Λ a) :=
  RESOrdinaryRing.lift_objectClass S_base (ordinaryInvariant Λ) a

private def ofDegreeFree : RESDimensionFreeRing.Ring S_base →+* RelRES Λ :=
  Ideal.Quotient.lift (RESDimensionFreeRing.degreeIdeal S_base) (ofOrdinary Λ) (by
    have hk : RESDimensionFreeRing.degreeIdeal S_base ≤ RingHom.ker (ofOrdinary Λ) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨k, l, a, b, F, rfl⟩
      change ofOrdinary Λ (_ - _) = 0
      rw [map_sub, ofOrdinary_class, ofOrdinary_class, chartClass_iso Λ F, sub_self]
    exact fun _ hx => hk hx)

private theorem ofDegreeFree_class {k : ℕ} (a : RESChart S_base k) :
    ofDegreeFree Λ (RESDimensionFreeRing.objectClass a) = classOf (chartFamily Λ a) :=
  ofOrdinary_class Λ a

/-- Pull an absolute RES class back to the constant family over the label space. -/
def ofAbsolute : RESDimensionFreeReduction.Ring S_base →+* RelRES Λ :=
  Ideal.Quotient.lift (RESDimensionFreeReduction.fibreIdeal S_base) (ofDegreeFree Λ) (by
    have hk : RESDimensionFreeReduction.fibreIdeal S_base ≤ RingHom.ker (ofDegreeFree Λ) := by
      rw [RESDimensionFreeReduction.fibreIdeal, RESOrdinaryReduction.fibreIdeal, Ideal.map_span]
      apply Ideal.span_le.mpr
      rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
      change ofDegreeFree Λ (RESDimensionFreeRing.quotient S_base (_ - _)) = 0
      rw [map_sub, map_sub]
      change ofDegreeFree Λ (RESDimensionFreeRing.objectClass
        (RESFibreObjects.fibre S_base γ 1 hγ (GammaGroupNames.one_definable_base S_base))) -
        ofDegreeFree Λ (RESDimensionFreeRing.objectClass (RESFibreObjects.torus S_base)) = 0
      rw [ofDegreeFree_class, ofDegreeFree_class]
      exact sub_eq_zero.mpr (class_fibre Λ γ hγ)
    exact fun _ hx => hk hx)

/-- The absolute class of a chart becomes its constant family over the labels. -/
theorem ofAbsolute_chart {k : ℕ} (a : RESChart S_base k) :
    ofAbsolute Λ (RESDimensionFreeReduction.fromOrdinary S_base (RESOrdinaryRing.objectClass a)) =
      classOf (constant Λ (Section3RVChartBridge.nativeRES ambient.hc a).obj.domain
        (chartDomain_finite a)) :=
  ofOrdinary_class Λ a

private theorem nativeDomain_finite {k : ℕ} (U : GammaGroundRESObject ambient.hc S_base k) :
    FiniteValues U.obj.domain :=
  fun i => (U.property.image (fun γ => γ i)).subset (by
    rintro v ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩)

/-- The native absolute class of a RES object becomes its constant family over the labels. -/
theorem ofAbsolute_nativeClass {k : ℕ} (U : GammaGroundRESObject ambient.hc S_base k) :
    ofAbsolute Λ (RESDimensionFreeReduction.quotient S_base (nativeUngradedClass ambient.hc U)) =
      classOf (constant Λ U.obj.domain (nativeDomain_finite U)) := by
  change ofAbsolute Λ (RESDimensionFreeReduction.fromOrdinary S_base
    (RESOrdinaryRing.objectClass (Section3RVChartBridge.chartRES U))) = _
  rw [ofAbsolute_chart]
  exact class_iso (constantIso Λ _ _ (Section3RVRoundtripBridge.native_chart U.obj))

/-- The relative ring is an algebra over the absolute, dimension-free RES ring. -/
instance absoluteAlgebra : Algebra (RESDimensionFreeReduction.Ring S_base) (RelRES Λ) :=
  (ofAbsolute Λ).toAlgebra

end Absolute

/-- Restrict a labelled RES set to the points whose labels belong to a definable set. -/
def cutObj (D : DefRV e) (X : LabelledRESSet Λ) : LabelledRESSet Λ :=
  X.restrict (X.label.preimage D) (X.label.preimage_subset D)

/-- Membership in a cut is membership in the source with label in the cutting set. -/
theorem mem_cutObj_domain (D : DefRV e) (X : LabelledRESSet Λ)
    (x : Fin X.arity → RV0U) :
    x ∈ (cutObj D X).domain.carrier ↔
      ∃ hx : x ∈ X.domain.carrier, (X.label ⟨x, hx⟩).val ∈ D.carrier := by
  constructor
  · rintro ⟨a, rfl, ha⟩
    exact ⟨a.property, ha⟩
  · rintro ⟨hx, hD⟩
    exact ⟨⟨x, hx⟩, rfl, hD⟩

/-- The class of the inclusion of the labels belonging to a definable set. -/
def cutClass (Λ : ResidueLabels e) (D : DefRV e) : RelRES Λ :=
  classOf (cutObj D (LabelledRESSet.unit Λ))

/-- Restrict a relative RES class by multiplying by the class of the corresponding label family. -/
def cut (Λ : ResidueLabels e) (D : DefRV e) : RelRES Λ →+ RelRES Λ :=
  AddMonoidHom.mulLeft (cutClass Λ D)

/-- Restriction is multiplication by the restricted unit. -/
theorem cut_mul (Λ : ResidueLabels e) (D : DefRV e) (x : RelRES Λ) :
    cut Λ D x = cut Λ D 1 * x := by
  change cutClass Λ D * x = (cutClass Λ D * 1) * x
  rw [mul_one]

private theorem cutClass_mul_classOf (D : DefRV e) (X : LabelledRESSet Λ) :
    cutClass Λ D * classOf X = classOf (cutObj D X) := by
  let A := cutObj D X
  let Y := cutObj D (LabelledRESSet.unit Λ)
  let f : GammaGroundMap A.domain X.domain := GammaGroundMap.inclusion (X.label.preimage_subset D)
  have hD (a : A.domain) : (X.label (f a)).val ∈ D.carrier := by
    obtain ⟨_, ha⟩ := (mem_cutObj_domain D X a.val).mp a.property
    exact ha
  let g : GammaGroundMap A.domain Y.domain := (X.label.comp f).corestrict (fun a =>
    (mem_cutObj_domain D (LabelledRESSet.unit Λ) (X.label (f a)).val).mpr
      ⟨(X.label (f a)).property, hD a⟩)
  have hfg (a : A.domain) : X.label (f a) = Y.label (g a) := rfl
  let m : GammaGroundMap A.domain (X.mul Y).domain := LabelledRESSet.mulLift f g hfg
  have him : LabelledRESIso A (X.mul Y) :=
    { bij :=
        { map := m
          bijective := by
            constructor
            · intro a b hab
              have hf := congrArg (fun t => X.mulFst Y t) hab
              change X.mulFst Y (LabelledRESSet.mulLift f g hfg a) =
                X.mulFst Y (LabelledRESSet.mulLift f g hfg b) at hf
              rw [LabelledRESSet.mulFst_lift, LabelledRESSet.mulFst_lift] at hf
              exact Subtype.ext (congrArg (fun t : X.domain => t.val) hf)
            · intro z
              let b := X.mulFst Y z
              let c := X.mulSnd Y z
              have hl : X.label b = Y.label c := X.mul_label_eq Y z
              obtain ⟨_, hc⟩ := (mem_cutObj_domain D (LabelledRESSet.unit Λ) c.val).mp c.property
              have hbc : (X.label b).val ∈ D.carrier := by
                rw [hl]
                exact hc
              let a : A.domain := ⟨b.val, (mem_cutObj_domain D X b.val).mpr ⟨b.property, hbc⟩⟩
              refine ⟨a, X.mul_ext Y ?_ ?_⟩
              · change X.mulFst Y (LabelledRESSet.mulLift f g hfg a) = b
                rw [LabelledRESSet.mulFst_lift]
                rfl
              · change X.mulSnd Y (LabelledRESSet.mulLift f g hfg a) = c
                rw [LabelledRESSet.mulSnd_lift]
                exact Subtype.ext (congrArg (fun t : Λ.toGammaGroundDefSet => t.val) hl) }
      map_label a := by
        change X.label (X.mulFst Y (LabelledRESSet.mulLift f g hfg a)) = X.label (f a)
        rw [LabelledRESSet.mulFst_lift] }
  change classOf Y * classOf X = classOf A
  rw [mul_comm, ← class_mul]
  exact (class_iso him).symm

/-- Restricting the class of an object gives the class of the corresponding restricted object. -/
theorem cut_class (D : DefRV e) (X : LabelledRESSet Λ) :
    cut Λ D (classOf X) = classOf (cutObj D X) :=
  cutClass_mul_classOf D X

/-- The restriction depends only on the intersection of the defining set with the label space. -/
theorem cut_congr {D E : DefRV e} (h : D.carrier ∩ Λ.carrier = E.carrier ∩ Λ.carrier)
    (x : RelRES Λ) : cut Λ D x = cut Λ E x := by
  change cutClass Λ D * x = cutClass Λ E * x
  congr 1
  apply class_iso
  refine ⟨GammaGroundBijection.ofCarrierEq ?_, fun _ => rfl⟩
  ext u
  rw [mem_cutObj_domain, mem_cutObj_domain]
  change (∃ _ : u ∈ Λ.carrier, u ∈ D.carrier) ↔ (∃ _ : u ∈ Λ.carrier, u ∈ E.carrier)
  constructor
  · rintro ⟨hu, hD⟩
    exact ⟨hu, (h ▸ (show u ∈ D.carrier ∩ Λ.carrier from ⟨hD, hu⟩)).1⟩
  · rintro ⟨hu, hE⟩
    exact ⟨hu, (h.symm ▸ (show u ∈ E.carrier ∩ Λ.carrier from ⟨hE, hu⟩)).1⟩

/-- Composing restrictions gives restriction to the intersection. -/
theorem cut_inter (D E : DefRV e) (x : RelRES Λ) :
    cut Λ D (cut Λ E x) = cut Λ (D.inter E) x := by
  change cutClass Λ D * (cutClass Λ E * x) = cutClass Λ (D.inter E) * x
  rw [← mul_assoc]
  congr 1
  change cutClass Λ D * classOf (cutObj E (LabelledRESSet.unit Λ)) =
    classOf (cutObj (D.inter E) (LabelledRESSet.unit Λ))
  rw [cutClass_mul_classOf]
  apply class_iso
  refine ⟨GammaGroundBijection.ofCarrierEq ?_, fun _ => rfl⟩
  ext u
  rw [mem_cutObj_domain D (cutObj E (LabelledRESSet.unit Λ)) u,
    mem_cutObj_domain (D.inter E) (LabelledRESSet.unit Λ) u]
  change (∃ _ : u ∈ (cutObj E (LabelledRESSet.unit Λ)).domain.carrier, u ∈ D.carrier) ↔
    (∃ _ : u ∈ Λ.carrier, u ∈ (D.inter E).carrier)
  constructor
  · rintro ⟨hu, hD⟩
    obtain ⟨hΛ, hE⟩ := (mem_cutObj_domain E (LabelledRESSet.unit Λ) u).mp hu
    exact ⟨hΛ, hD, hE⟩
  · rintro ⟨hΛ, hD, hE⟩
    exact ⟨(mem_cutObj_domain E (LabelledRESSet.unit Λ) u).mpr ⟨hΛ, hE⟩, hD⟩

/-- The cuts to a definable set and its complement sum to the identity. -/
theorem cut_split_compl (D : DefRV e) (x : RelRES Λ) :
    x = cut Λ D x + cut Λ D.compl x := by
  let U := LabelledRESSet.unit Λ
  let A := U.label.preimage D
  have hc : classOf (U.restrict (U.domain.sdiff A) (fun _ h => h.1)) = classOf (cutObj D.compl U) := by
    apply class_iso
    refine ⟨GammaGroundBijection.ofCarrierEq ?_, fun _ => rfl⟩
    ext u
    change (u ∈ Λ.carrier ∧ u ∉ (cutObj D U).domain.carrier) ↔
      u ∈ (cutObj D.compl U).domain.carrier
    rw [mem_cutObj_domain, mem_cutObj_domain]
    change (u ∈ Λ.carrier ∧ ¬ (∃ _ : u ∈ Λ.carrier, u ∈ D.carrier)) ↔
      (∃ _ : u ∈ Λ.carrier, u ∉ D.carrier)
    exact ⟨fun ⟨hu, hn⟩ => ⟨hu, fun hD => hn ⟨hu, hD⟩⟩,
      fun ⟨hu, hn⟩ => ⟨hu, fun ⟨_, hD⟩ => hn hD⟩⟩
  have ha := class_scissor U A (U.label.preimage_subset D)
  rw [hc, class_one] at ha
  change classOf (cutObj D U) + classOf (cutObj D.compl U) = (1 : RelRES Λ) at ha
  change x = cutClass Λ D * x + cutClass Λ D.compl * x
  rw [← add_mul]
  change x = (classOf (cutObj D U) + classOf (cutObj D.compl U)) * x
  rw [ha, one_mul]

/-- Restricting to the full label space is the identity. -/
theorem cut_full (x : RelRES Λ) : cut Λ Λ.toGammaGroundDefSet x = x := by
  change cutClass Λ Λ.toGammaGroundDefSet * x = x
  have hunit : cutClass Λ Λ.toGammaGroundDefSet = 1 := by
    rw [← class_one Λ]
    apply class_iso
    refine ⟨GammaGroundBijection.ofCarrierEq ?_, fun _ => rfl⟩
    ext u
    rw [mem_cutObj_domain]
    change (∃ _ : u ∈ Λ.carrier, u ∈ Λ.carrier) ↔ u ∈ Λ.carrier
    exact ⟨fun ⟨hu, _⟩ => hu, fun hu => ⟨hu, hu⟩⟩
  rw [hunit, one_mul]

/-- Restricting to the whole ambient RV space is the identity. -/
theorem cut_univ (x : RelRES Λ) :
    cut Λ (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) e)) x = x := by
  rw [cut_congr (E := Λ.toGammaGroundDefSet) _ x, cut_full]
  exact (Set.univ_inter _).trans (Set.inter_self _).symm

/-- Restricting to an empty definable set yields zero. -/
theorem cut_empty (D : DefRV e) (h : D.carrier = ∅) (x : RelRES Λ) :
    cut Λ D x = 0 := by
  change cutClass Λ D * x = 0
  have hzero : cutClass Λ D = 0 := by
    apply class_empty
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨_, hD⟩ := (mem_cutObj_domain D (LabelledRESSet.unit Λ) u).mp hu
    rw [h] at hD
    exact hD
  rw [hzero, zero_mul]

private theorem cut_union_indicator (D E : DefRV e) :
    cut Λ (D.union E) 1 = cut Λ D 1 + cut Λ D.compl 1 * cut Λ E 1 := by
  rw [cut_split_compl D (cut Λ (D.union E) 1), cut_inter, cut_inter]
  have h₁ : (D.inter (D.union E)).carrier ∩ Λ.carrier = D.carrier ∩ Λ.carrier := by
    ext u
    change (u ∈ D.carrier ∧ (u ∈ D.carrier ∨ u ∈ E.carrier)) ∧ u ∈ Λ.carrier ↔
      u ∈ D.carrier ∧ u ∈ Λ.carrier
    tauto
  have h₂ : (D.compl.inter (D.union E)).carrier ∩ Λ.carrier =
      (D.compl.inter E).carrier ∩ Λ.carrier := by
    ext u
    change (u ∉ D.carrier ∧ (u ∈ D.carrier ∨ u ∈ E.carrier)) ∧ u ∈ Λ.carrier ↔
      (u ∉ D.carrier ∧ u ∈ E.carrier) ∧ u ∈ Λ.carrier
    tauto
  rw [cut_congr h₁, cut_congr h₂, ← cut_inter, cut_mul Λ D.compl]

private theorem cut_image_union_of_zero {R : Type*} [CommRing R] (f : RelRES Λ →+* R)
    {D E : DefRV e} {x : R} (hD : f (cut Λ D 1) * x = 0) (hE : f (cut Λ E 1) * x = 0) :
    f (cut Λ (D.union E) 1) * x = 0 := by
  rw [cut_union_indicator, map_add, map_mul, add_mul, mul_assoc, hD, hE, mul_zero, add_zero]

/-- If a class vanishes on two definable sets, it vanishes on their union. -/
theorem cut_union_of_zero {D E : DefRV e} {x : RelRES Λ}
    (hD : cut Λ D x = 0) (hE : cut Λ E x = 0) :
    cut Λ (D.union E) x = 0 := by
  rw [cut_mul]
  exact cut_image_union_of_zero (RingHom.id (RelRES Λ))
    ((cut_mul Λ D x).symm.trans hD) ((cut_mul Λ E x).symm.trans hE)

/-! ## Germs at a label -/

/-- The ideal of classes vanishing on a definable set that contains the label. -/
def vanishing {e : ℕ} {Λ : ResidueLabels e} (r : Λ) : Ideal (RelRES Λ) where
  carrier := {x | ∃ D : DefRV e, r.val ∈ D.carrier ∧ cut Λ D x = 0}
  zero_mem' := ⟨Λ.toGammaGroundDefSet, r.property, map_zero _⟩
  add_mem' := by
    rintro x y ⟨D, hrD, hx⟩ ⟨E, hrE, hy⟩
    have hx' : cut Λ (D.inter E) x = 0 := by
      rw [← cut_inter, cut_mul Λ D, cut_mul Λ E, mul_left_comm, ← cut_mul Λ D, hx,
        mul_zero]
    have hy' : cut Λ (D.inter E) y = 0 := by
      rw [← cut_inter, hy, map_zero]
    exact ⟨D.inter E, ⟨hrD, hrE⟩, by rw [map_add, hx', hy', add_zero]⟩
  smul_mem' := by
    rintro a x ⟨D, hrD, hx⟩
    exact ⟨D, hrD, by rw [smul_eq_mul, cut_mul Λ D, mul_left_comm, ← cut_mul Λ D, hx,
      mul_zero]⟩

/-- The quotient ring giving the germ at a label. -/
abbrev Germ {e : ℕ} {Λ : ResidueLabels e} (r : Λ) : Type :=
  RelRES Λ ⧸ vanishing r

/-- The quotient map from relative classes to germs at a label. -/
def germ {e : ℕ} {Λ : ResidueLabels e} (r : Λ) : RelRES Λ →+* Germ r :=
  Ideal.Quotient.mk (vanishing r)

/-- A germ vanishes exactly when the class vanishes on a definable set containing the label. -/
theorem germ_zero_iff {e : ℕ} {Λ : ResidueLabels e} (r : Λ) (x : RelRES Λ) :
    germ r x = 0 ↔ ∃ D : DefRV e, r.val ∈ D.carrier ∧ cut Λ D x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Restricting to a definable set that contains the label preserves the germ. -/
theorem germ_cut {e : ℕ} {Λ : ResidueLabels e} (r : Λ) (D : DefRV e)
    (hr : r.val ∈ D.carrier) (x : RelRES Λ) : germ r (cut Λ D x) = germ r x := by
  rw [← sub_eq_zero, ← map_sub, germ_zero_iff]
  refine ⟨D, hr, ?_⟩
  have hidem : (D.inter D).carrier ∩ Λ.carrier = D.carrier ∩ Λ.carrier := by
    change (D.carrier ∩ D.carrier) ∩ Λ.carrier = D.carrier ∩ Λ.carrier
    rw [Set.inter_self]
  rw [map_sub, cut_inter, cut_congr hidem x, sub_self]

private theorem definable_cut_finite_cover {e : ℕ} (Λ : ResidueLabels e)
    (P : DefRV e → Prop) (h : ∀ r : Λ, ∃ D : DefRV e, r.val ∈ D.carrier ∧ P D) :
    ∃ F : Finset (DefRV e), (∀ D ∈ F, P D) ∧ ∀ r : Λ, ∃ D ∈ F, r.val ∈ D.carrier := by
  let C : Set (Set (rawRVSpace (M := 𝕌) e).Carrier) :=
    {U | ∃ D : DefRV e, D.carrier = U ∧ P D}
  have hC : ∀ U ∈ C, GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) e) U := by
    rintro U ⟨D, rfl, _⟩
    exact D.definable
  have hcov : ∀ a ∈ Λ.carrier, ∃ U ∈ C, a ∈ U := by
    intro a ha
    obtain ⟨D, haD, hDx⟩ := h ⟨a, ha⟩
    exact ⟨D.carrier, ⟨D, rfl, hDx⟩, haD⟩
  obtain ⟨F, hFfin, hFsub, hFcov⟩ :=
    gammaGround_definable_finite_subcover ambient.G.uncountable.le ambient.G.saturated
      small_S.1 small_S.2 Λ.toGammaGroundDefSet C hC hcov
  let D (U : F) : DefRV e := Classical.choose (hFsub U.property)
  have hD (U : F) : (D U).carrier = U.val ∧ P (D U) :=
    Classical.choose_spec (hFsub U.property)
  let _ : Fintype F := hFfin.fintype
  refine ⟨Finset.univ.image D, ?_, ?_⟩
  · intro E hE
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hE
    exact (hD U).2
  · intro r
    obtain ⟨U, hUF, hrU⟩ := hFcov r.val r.property
    refine ⟨D ⟨U, hUF⟩, Finset.mem_image.mpr ⟨⟨U, hUF⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [(hD ⟨U, hUF⟩).1]
    exact hrU

private theorem cut_detects_zero {e : ℕ} {Λ : ResidueLabels e} {R : Type*} [CommRing R]
    (f : RelRES Λ →+* R) (x : R) (F : Finset (DefRV e))
    (hFzero : ∀ D ∈ F, f (cut Λ D 1) * x = 0)
    (hFcov : ∀ r : Λ, ∃ D ∈ F, r.val ∈ D.carrier) :
    x = 0 := by
  let g (D : DefRV e) := f (cut Λ D 1)
  have hgCongr {D E : DefRV e}
      (hDE : D.carrier ∩ Λ.carrier = E.carrier ∩ Λ.carrier) : g D = g E :=
    congrArg f (cut_congr hDE 1)
  have hglue : ∀ s : Finset (DefRV e), (∀ D ∈ s, g D * x = 0) →
      ∃ E : DefRV e, E.carrier = (⋃ D ∈ s, D.carrier) ∧ g E * x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      let E := GammaGroundDefSet.empty ambient.hc S_base (rawRVSpace (M := 𝕌) e)
      refine ⟨E, by simp [E, GammaGroundDefSet.empty, GammaGroundDefSet.ofReal,
        DefSet.empty], ?_⟩
      dsimp [g]
      rw [cut_empty E rfl, map_zero, zero_mul]
    | @insert D s _ ih =>
      intro hs
      obtain ⟨E, hEc, hEx⟩ := ih (fun V hV => hs V (Finset.mem_insert_of_mem hV))
      refine ⟨D.union E, ?_, cut_image_union_of_zero f (hs D (Finset.mem_insert_self _ _)) hEx⟩
      change D.carrier ∪ E.carrier = ⋃ V ∈ insert D s, V.carrier
      rw [hEc]
      simp
  obtain ⟨E, hEc, hEx⟩ := hglue F hFzero
  have hE : Λ.carrier ⊆ E.carrier := by
    intro a ha
    obtain ⟨D, hDF, haD⟩ := hFcov ⟨a, ha⟩
    rw [hEc]
    exact Set.mem_biUnion hDF haD
  have hgE : g E = g Λ.toGammaGroundDefSet := hgCongr (by
    rw [Set.inter_eq_right.mpr hE, Set.inter_self])
  rw [hgE] at hEx
  simpa [g, cut_full] using hEx

/-- Relative classes with zero germs at every label are zero. -/
theorem germ_detects_zero {e : ℕ} {Λ : ResidueLabels e} (x : RelRES Λ)
    (h : ∀ r : Λ, germ r x = 0) : x = 0 := by
  obtain ⟨F, hFzero, hFcov⟩ := definable_cut_finite_cover Λ (fun D => cut Λ D x = 0)
    (fun r => (germ_zero_iff r x).mp (h r))
  exact cut_detects_zero (RingHom.id (RelRES Λ)) x F
    (fun D hD => (cut_mul Λ D x).symm.trans (hFzero D hD)) hFcov

/-! ## Affine localization -/

/-- The relative class of the affine line. -/
def affine {e : ℕ} (Λ : ResidueLabels e) : RelRES Λ :=
  ofAbsolute Λ (RESAffineLocalization.dimensionFreeAffine S_base)

/-- The relative ring with the affine class inverted. -/
abbrev Localized {e : ℕ} (Λ : ResidueLabels e) : Type :=
  Localization.Away (affine Λ)

private theorem cut_mul_left {e : ℕ} {Λ : ResidueLabels e} (D : DefRV e)
    (a x : RelRES Λ) : cut Λ D (a * x) = a * cut Λ D x := by
  rw [cut_mul Λ D (a * x), cut_mul Λ D x, mul_left_comm]

/-- Restriction of localized classes by the image of the corresponding cut idempotent. -/
def localizedCut {e : ℕ} (Λ : ResidueLabels e) (D : DefRV e) :
    Localized Λ →+ Localized Λ :=
  AddMonoidHom.mulLeft (algebraMap (RelRES Λ) (Localized Λ) (cut Λ D 1))

/-- Localized restriction applies the original restriction to the numerator. -/
theorem localizedCut_mk {e : ℕ} {Λ : ResidueLabels e} (D : DefRV e) (x : RelRES Λ)
    (s : Submonoid.powers (affine Λ)) :
    localizedCut Λ D (IsLocalization.mk' (Localized Λ) x s) =
      IsLocalization.mk' (Localized Λ) (cut Λ D x) s := by
  change algebraMap _ _ (cut Λ D 1) * IsLocalization.mk' (Localized Λ) x s =
    IsLocalization.mk' (Localized Λ) (cut Λ D x) s
  rw [← IsLocalization.mk'_one (M := Submonoid.powers (affine Λ)) (Localized Λ),
    ← IsLocalization.mk'_mul, one_mul, cut_mul Λ D x]

/-- The localized restriction extends restriction on relative classes. -/
theorem localizedCut_algebraMap {e : ℕ} {Λ : ResidueLabels e} (D : DefRV e) (x : RelRES Λ) :
    localizedCut Λ D (algebraMap (RelRES Λ) (Localized Λ) x) =
      algebraMap (RelRES Λ) (Localized Λ) (cut Λ D x) := by
  change algebraMap (RelRES Λ) (Localized Λ) (cut Λ D 1) *
    algebraMap (RelRES Λ) (Localized Λ) x = _
  rw [← map_mul, ← cut_mul]

/-- Localized restriction to the full label space is the identity. -/
theorem localizedCut_full {e : ℕ} {Λ : ResidueLabels e} (x : Localized Λ) :
    localizedCut Λ Λ.toGammaGroundDefSet x = x := by
  change algebraMap (RelRES Λ) (Localized Λ) (cut Λ Λ.toGammaGroundDefSet 1) * x = x
  rw [cut_full, map_one, one_mul]

/-- Localized restriction to an empty definable set is zero. -/
theorem localizedCut_empty {e : ℕ} {Λ : ResidueLabels e} (D : DefRV e)
    (hD : D.carrier = ∅) (x : Localized Λ) : localizedCut Λ D x = 0 := by
  change algebraMap (RelRES Λ) (Localized Λ) (cut Λ D 1) * x = 0
  rw [cut_empty D hD, map_zero, zero_mul]

/-- Successive localized restrictions restrict to the intersection. -/
theorem localizedCut_inter {e : ℕ} {Λ : ResidueLabels e} (D E : DefRV e) (x : Localized Λ) :
    localizedCut Λ D (localizedCut Λ E x) = localizedCut Λ (D.inter E) x := by
  let f := algebraMap (RelRES Λ) (Localized Λ)
  change f (cut Λ D 1) * (f (cut Λ E 1) * x) = f (cut Λ (D.inter E) 1) * x
  rw [← mul_assoc, ← map_mul, ← cut_mul, cut_inter]

/-- A localized class splits along a definable set and its complement. -/
theorem localizedCut_split_compl {e : ℕ} {Λ : ResidueLabels e} (D : DefRV e)
    (x : Localized Λ) : x = localizedCut Λ D x + localizedCut Λ D.compl x := by
  let f := algebraMap (RelRES Λ) (Localized Λ)
  change x = f (cut Λ D 1) * x + f (cut Λ D.compl 1) * x
  rw [← add_mul, ← map_add, ← cut_split_compl, map_one, one_mul]

/-- The germ ring with the image of the affine class inverted. -/
abbrev LocalizedGerm {e : ℕ} {Λ : ResidueLabels e} (r : Λ) : Type :=
  Localization.Away (germ r (affine Λ))

/-- The germ map induced on affine localizations. -/
def localizedGerm {e : ℕ} {Λ : ResidueLabels e} (r : Λ) : Localized Λ →+* LocalizedGerm r :=
  IsLocalization.Away.map _ _ (germ r) (affine Λ)

/-- A fraction has zero germ exactly when an affine power times its numerator vanishes on
a definable set containing the label. -/
theorem localizedGerm_mk_zero_iff {e : ℕ} {Λ : ResidueLabels e} (r : Λ) (x : RelRES Λ)
    (s : Submonoid.powers (affine Λ)) :
    localizedGerm r (IsLocalization.mk' (Localized Λ) x s) = 0 ↔
      ∃ (D : DefRV e) (n : ℕ), r.val ∈ D.carrier ∧ cut Λ D (affine Λ ^ n * x) = 0 := by
  unfold localizedGerm IsLocalization.Away.map
  rw [IsLocalization.map_mk', IsLocalization.mk'_eq_zero_iff]
  constructor
  · rintro ⟨⟨_, n, rfl⟩, hn⟩
    have hg : germ r (affine Λ ^ n * x) = 0 := by
      rw [map_mul, map_pow]
      exact hn
    obtain ⟨D, hr, hx⟩ := (germ_zero_iff r _).mp hg
    exact ⟨D, n, hr, hx⟩
  · rintro ⟨D, n, hr, hx⟩
    refine ⟨⟨germ r (affine Λ) ^ n, n, rfl⟩, ?_⟩
    have hg := (germ_zero_iff r _).mpr ⟨D, hr, hx⟩
    simpa only [map_mul, map_pow] using hg

private theorem localizedCut_mk_zero_iff {e : ℕ} {Λ : ResidueLabels e} (D : DefRV e)
    (x : RelRES Λ) (s : Submonoid.powers (affine Λ)) :
    localizedCut Λ D (IsLocalization.mk' (Localized Λ) x s) = 0 ↔
      ∃ n : ℕ, cut Λ D (affine Λ ^ n * x) = 0 := by
  rw [localizedCut_mk, IsLocalization.mk'_eq_zero_iff]
  constructor
  · rintro ⟨⟨_, n, rfl⟩, hx⟩
    exact ⟨n, (cut_mul_left D _ _).trans hx⟩
  · rintro ⟨n, hn⟩
    exact ⟨⟨affine Λ ^ n, n, rfl⟩, (cut_mul_left D _ _).symm ▸ hn⟩

/-- A localized germ vanishes exactly when a cut containing the label vanishes. -/
theorem localizedGerm_zero_iff {e : ℕ} {Λ : ResidueLabels e} (r : Λ) (z : Localized Λ) :
    localizedGerm r z = 0 ↔ ∃ D : DefRV e, r.val ∈ D.carrier ∧ localizedCut Λ D z = 0 := by
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (affine Λ)) z
  simp only [localizedGerm_mk_zero_iff, localizedCut_mk_zero_iff]
  exact ⟨fun ⟨D, n, hr, hx⟩ => ⟨D, hr, n, hx⟩, fun ⟨D, hr, n, hx⟩ => ⟨D, n, hr, hx⟩⟩

/-- Zero localized germs give a finite definable cover with a fixed killing power on each piece. -/
theorem localizedGerm_mk_finite_cover {e : ℕ} {Λ : ResidueLabels e} (x : RelRES Λ)
    (s : Submonoid.powers (affine Λ))
    (h : ∀ r : Λ, localizedGerm r (IsLocalization.mk' (Localized Λ) x s) = 0) :
    ∃ F : Finset (DefRV e), (∀ D ∈ F, ∃ n : ℕ, cut Λ D (affine Λ ^ n * x) = 0) ∧
      ∀ r : Λ, ∃ D ∈ F, r.val ∈ D.carrier :=
  definable_cut_finite_cover Λ (fun D => ∃ n : ℕ, cut Λ D (affine Λ ^ n * x) = 0)
    (fun r => by
      obtain ⟨D, n, hr, hx⟩ := (localizedGerm_mk_zero_iff r x s).mp (h r)
      exact ⟨D, hr, n, hx⟩)

/-- Localized relative classes with zero germs at every label are zero. -/
theorem localizedGerm_detects_zero {e : ℕ} {Λ : ResidueLabels e} (z : Localized Λ)
    (h : ∀ r : Λ, localizedGerm r z = 0) : z = 0 := by
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (affine Λ)) z
  obtain ⟨F, hFzero, hFcov⟩ := localizedGerm_mk_finite_cover x s h
  exact cut_detects_zero (algebraMap (RelRES Λ) (Localized Λ)) _ F
    (fun D hD => (localizedCut_mk_zero_iff D x s).mpr (hFzero D hD)) hFcov

end RelRES

end MotivicDuality.Section2.Labelled
