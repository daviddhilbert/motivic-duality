import MotivicDualitySection4.LogVolume

/-!
# The refined evaluation on tensors (4.8)

The refined evaluation is defined on the labelled classes of `RV` modulo the special relation. On the tensor of a residue object
`Y → Λ` of degree `k` with a definable subset `C` of `Γ ^ ℓ` its value is `a ^ (k + ℓ) G_ℓ(C) [Y → Λ]`, as in (4.8). The tensor is
the class of `Y` multiplied by the class of the lift of `C`. The refined volume over a base is the refined evaluation of the labelled
integral on each piece of a residue chart.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section4

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.EquivariantVariety DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.Closed (ambient)
open scoped TensorProduct

open private evalWeightedMod_smul weightedAbsoluteCoeff rescaleAbsoluteWeighted_class absoluteWeightedGroundRaw absoluteWeightedRaw_gamma
  from MotivicDualitySection2.WeightedVolume

/-! ### Values of residue objects and of value-group sets -/

attribute [local instance] ImmersedPresentation.finite

local instance s4LogTensorEmbImmersion {S : Object} (c : ResidueChart S) (j : c.pres.index) :
    IsImmersion (c.emb j).hom := c.emb_immersion j

local instance s4LogTensorPresentationImmersion {B : Object} {P : Set B.scheme}
    (p : ImmersedPresentation B P) (j : p.index) : IsImmersion (p.inclusion j).hom :=
  p.immersion j

section General

variable {C : Type*} [CommRing C] [Algebra Rloc C]

/-- The absolute evaluation of the lift of a value-group set. -/
theorem absoluteWeighted_gamma (W : GammaWeight C) {l : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base l) :
    absoluteWeighted W (rvClass (GammaGroundGammaObject.single I).rvLift) = W.u ^ l * W.w l I := by
  rw [absoluteWeighted, rescaleAbsoluteWeighted_class, absoluteWeightedGroundRaw, absoluteWeightedRaw_gamma]
  rfl

variable [Module.Free Rloc C] {e : ℕ} {Λ : ResidueLabels e}

/-- Absolute classes of `RV` act on the evaluation through their value. -/
theorem evalWMod_smul (W : GammaWeight C) (s : KRVStar S_base) (x : KLabelledRVModP Λ.toGammaGroundDefSet) :
    evalWMod W (s • x) = absoluteWeighted W s • evalWMod W x := by
  refine (evalWeightedMod_smul W _ _ _ _ _ s x).trans ?_
  change (absoluteWeighted W s ⊗ₜ[Rloc] (1 : RelRES.Localized Λ)) * evalWMod W x = _
  generalize evalWMod W x = y
  induction y using TensorProduct.inductionOn with
  | tmul c z => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
  | add y z hy hz => rw [mul_add, smul_add, hy, hz]

variable {k : ℕ} (V : GammaGroundRESObject ambient.hc S_base k)
  (h : GammaGroundMap V.obj.domain Λ.toGammaGroundDefSet)

/-- A residue object of degree `k` with a map to the label space, as a labelled object of `RV`. -/
def residueObject : LabelledRVObject Λ.toGammaGroundDefSet k where
  arity := V.obj.arity
  domain := V.obj.domain
  p := V.obj.volume
  label := h
  nonzero := V.obj.nonzero
  fibre_finite r y := by
    by_cases hy : ∃ u, (V.obj.volume u).val = y
    · obtain ⟨u, hu⟩ := hy
      refine (V.obj.finite (V.obj.volume u)).subset ?_
      rintro v ⟨-, hv⟩
      exact Subtype.ext (hv.trans hu.symm)
    · refine Set.finite_empty.subset ?_
      rintro v ⟨-, hv⟩
      exact hy ⟨v, hv⟩

/-- The same residue object without its degree. -/
def residueSet : LabelledRESSet Λ where
  arity := V.obj.arity
  domain := V.obj.domain
  label := h
  finite_values i := ((V.property).image (fun v => v i)).subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun j => Values.vrv (x j), ⟨x, hx, rfl⟩, rfl⟩)

theorem residueObject_finite : IsTotallyFinite (residueObject V h) := V.obj.finite

/-- The point of `Γ ^ 0`. -/
private def gammaPoint : GammaGroundGammaPiece ambient.hc S_base 0 :=
  chartPiece (GammaOrdinaryCharts.unit S_base)

private theorem gammaPoint_carrier : (gammaPoint).carrier = Set.univ := rfl

private def pointFactor (A : Labels V.obj.arity) :
    GammaGroundBijection (A.prod (gammaGroundGammaRVCodeLift gammaPoint).domain) A where
  map := GammaGroundMap.prodFst _ _
  bijective := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact Prod.ext (congrArg Subtype.val hab) (funext fun i => i.elim0)
    · intro x
      refine ⟨⟨(x.val, fun i => i.elim0), x.property, ?_⟩, rfl⟩
      exact (gammaGroundGammaRVCodeLift_mem gammaPoint _).mpr ⟨fun i => i.elim0, Set.mem_univ _, fun i => i.elim0⟩

private def residueDecomposition : RelativeDecomposition (residueObject V h) where
  size := 1
  pieces _ :=
    { source := V.obj.domain
      source_subset := fun _ hx => hx
      freeArity := 0
      freeArity_le := Nat.zero_le k
      residue := V
      gamma := gammaPoint
      label := h
      bij := (pointFactor V V.obj.domain).symm
      map_label := fun u => by
        have hu : GammaGroundMap.prodFst _ _ ((pointFactor V V.obj.domain).symm.map u) = u :=
          (Equiv.ofBijective _ (pointFactor V V.obj.domain).bijective).apply_symm_apply u
        exact congrArg h hu }
  disjoint i j hij := absurd (Subsingleton.elim i j) hij
  cover x := ⟨fun hx => ⟨0, hx⟩, fun ⟨_, hx⟩ => hx⟩

/-- The value of a residue object of degree `k` is `u ^ k` times its class. -/
theorem evalWMod_residueObject (W : GammaWeight C) :
    evalWMod W (labelledClass (residueObject V h)) =
      (W.u ^ k) ⊗ₜ[Rloc] algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.classOf (residueSet V h)) := by
  rw [evalWMod_labelledClass_of_totallyFinite _ _ (residueObject_finite V h),
    evalW_eq W (residueObject_finite V h) (residueDecomposition V h)]
  change ∑ i : Fin 1, (W.u ^ k * W.w 0 gammaPoint) ⊗ₜ[Rloc] _ = _
  have hw : W.w 0 gammaPoint = 1 := by
    change W.weight (GammaOrdinaryRing.objectClass (GammaOrdinaryCharts.unit S_base)) = 1
    rw [GammaOrdinaryRing.class_unit, map_one]
  rw [Fin.sum_univ_one, hw, mul_one]
  rfl

end General

/-! ### The refined evaluation -/

variable {e k l : ℕ} {Λ : ResidueLabels e}

/-- The refined evaluation `𝔼_log` of the labelled classes of `RV` modulo the special relation. -/
def logEval (Λ : ResidueLabels e) : KLabelledRVModP Λ.toGammaGroundDefSet →+ MS (labelSpace e) :=
  (RefinedModule.tensorEquiv (L := Lunit) (M := RS (labelSpace e))).toLinearMap.toAddMonoidHom.comp
    ((LinearMap.lTensor (CoeffAlg Lunit) (RelRES.realizeLocalizedLinear Λ)).toAddMonoidHom.comp (evalWMod logWeight))

/-- The class of a labelled residue object in the relative Grothendieck group of varieties. -/
def residueCls (V : GammaGroundRESObject ambient.hc S_base k) (h : GammaGroundMap V.obj.domain Λ.toGammaGroundDefSet) :
    K0 (labelSpace e) := RelRES.realize Λ (RelRES.classOf (residueSet V h))

/-- (4.8): the value on the tensor of a residue object of degree `k`, with its map to the label space, and a definable subset of
`Γ ^ ℓ`. -/
theorem logEval_tensor (V : GammaGroundRESObject ambient.hc S_base k) (h : GammaGroundMap V.obj.domain Λ.toGammaGroundDefSet)
    (I : GammaGroundGammaPiece ambient.hc S_base l) :
    logEval Λ (rvClass (GammaGroundGammaObject.single I).rvLift • labelledClass (residueObject V h)) =
      (CoeffAlg.a Lunit ^ (k + l) * gammaWeight Lunit l (gammaEuler small_S .bounded I) (gammaEuler small_S .geometric I)) •
        RefinedModule.of Lunit (RS.ofK0 (labelSpace e) (residueCls V h)) := by
  change RefinedModule.tensorEquiv (LinearMap.lTensor (CoeffAlg Lunit) (RelRES.realizeLocalizedLinear Λ)
    (evalWMod logWeight _)) = _
  rw [evalWMod_smul, absoluteWeighted_gamma, evalWMod_residueObject, logWeight_w, TensorProduct.smul_tmul', LinearMap.lTensor_tmul,
    RefinedModule.tensorEquiv_tmul]
  have hr : RelRES.realizeLocalizedLinear Λ (algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.classOf (residueSet V h))) =
      RS.ofK0 (labelSpace e) (residueCls V h) := RelRES.realizeLocalized_algebraMap _
  rw [hr]
  congr 1
  change CoeffAlg.a Lunit ^ l * _ * CoeffAlg.a Lunit ^ k = _
  ring

/-- (4.8), for a sum of tensors: a totally finite labelled object of degree `k` is a finite disjoint union of tensors of a residue object of
degree `k - ℓ` with a definable subset of `Γ ^ ℓ`, and its value is the sum of the values (4.8), for every such decomposition. -/
theorem logEval_decomposition {X : LabelledRVObject Λ.toGammaGroundDefSet k} (hX : IsTotallyFinite X) (D : RelativeDecomposition X) :
    logEval Λ (labelledClass X) = ∑ i : Fin D.size,
      (CoeffAlg.a Lunit ^ k * gammaWeight Lunit (D.pieces i).freeArity (gammaEuler small_S .bounded (D.pieces i).gamma)
        (gammaEuler small_S .geometric (D.pieces i).gamma)) •
        RefinedModule.of Lunit (RS.ofK0 (labelSpace e) (residueCls (D.pieces i).residue (D.pieces i).label)) := by
  change RefinedModule.tensorEquiv (LinearMap.lTensor (CoeffAlg Lunit) (RelRES.realizeLocalizedLinear Λ)
    (evalWMod logWeight _)) = _
  rw [evalWMod_labelledClass_of_totallyFinite _ _ hX, evalW_eq logWeight hX D, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.lTensor_tmul, RefinedModule.tensorEquiv_tmul, logWeight_w]
  exact congrArg (fun y => (CoeffAlg.a Lunit ^ k * gammaWeight Lunit (D.pieces i).freeArity _ _) • RefinedModule.of Lunit y)
    (RelRES.realizeLocalized_algebraMap _)

/-- Every totally finite labelled object is a finite disjoint union of tensors. -/
theorem exists_tensorDecomposition (X : LabelledRVObject Λ.toGammaGroundDefSet k) (hX : IsTotallyFinite X) :
    Nonempty (RelativeDecomposition X) := exists_relativeDecomposition Λ X hX

/-- The refined volume of a labelled object is the refined evaluation of its labelled integral, on each piece of the chart. -/
theorem volLog_cls {S : Object} (c : ResidueChart S) (X : SVF S c) :
    volLog c (KVF.cls X) = ∑ j,
      RefinedModule.map (RS.push (c.pres.inclusion j) ∘ₗ
        RS.restrict (c.emb j)) (logEval (c.labels j) (integral (X.piece j))) := by
  rw [volLog_apply, volW_cls, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RefinedModule.tensorEquiv_lTensor]
  rfl

end MotivicDuality.Section4
