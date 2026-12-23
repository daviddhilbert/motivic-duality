import MotivicDualitySection6.AmbientBoundary
import MotivicDualitySection3.ProductTwists
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Unramified.Field

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section7

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open MotivicDuality.Section2 MotivicDuality.Section3

open scoped Polynomial

private abbrev KummerRing := LaurentPolynomial ℂ
private abbrev kummerT : KummerRing := LaurentPolynomial.T 1
private abbrev kummerTUnit : KummerRingˣ := (LaurentPolynomial.isUnit_T 1).unit
private abbrev kummerTorus : Scheme := Spec (.of KummerRing)
private abbrev kummerTorusToC : kummerTorus ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom LaurentPolynomial.C)

private theorem kummerRing_hom_ext {R : Type} [CommRing R] {f g : KummerRing →+* R}
    (hC : ∀ a : ℂ, f (LaurentPolynomial.C a) = g (LaurentPolynomial.C a))
    (hT : f kummerT = g kummerT) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : ℂ[X]))
  apply Polynomial.ringHom_ext
  · intro a
    simpa only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C] using hC a
  · simpa only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X] using hT

private def kummerScaleRing (a : ℂˣ) : KummerRing →+* KummerRing :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C
    (Units.map LaurentPolynomial.C.toMonoidHom a * kummerTUnit)

@[simp] private theorem kummerScaleRing_C (a : ℂˣ) (b : ℂ) :
    kummerScaleRing a (LaurentPolynomial.C b) = LaurentPolynomial.C b :=
  LaurentPolynomial.eval₂_C ..

@[simp] private theorem kummerScaleRing_T (a : ℂˣ) :
    kummerScaleRing a kummerT = LaurentPolynomial.C (a : ℂ) * kummerT := by
  simp only [kummerScaleRing, kummerT, LaurentPolynomial.eval₂_T, zpow_one]
  change LaurentPolynomial.C (a : ℂ) * (kummerTUnit : KummerRing) = _
  rw [IsUnit.unit_spec]

private def kummerScaleHom (a : ℂˣ) : KummerRing →ₐ[ℂ] KummerRing where
  toRingHom := kummerScaleRing a
  commutes' := kummerScaleRing_C a

private theorem kummerScaleHom_comp (a b : ℂˣ) :
    (kummerScaleHom a).comp (kummerScaleHom b) = kummerScaleHom (a * b) := by
  apply AlgHom.toRingHom_injective
  apply kummerRing_hom_ext
  · intro r
    change kummerScaleRing a (kummerScaleRing b (LaurentPolynomial.C r)) =
      kummerScaleRing (a * b) (LaurentPolynomial.C r)
    simp only [kummerScaleRing_C]
  · change kummerScaleRing a (kummerScaleRing b kummerT) = kummerScaleRing (a * b) kummerT
    simp only [kummerScaleRing_T, map_mul, kummerScaleRing_C, Units.val_mul]
    ac_rfl

private theorem kummerScaleHom_one : kummerScaleHom 1 = AlgHom.id ℂ KummerRing := by
  apply AlgHom.toRingHom_injective
  apply kummerRing_hom_ext
  · exact kummerScaleRing_C 1
  · change kummerScaleRing 1 kummerT = kummerT
    rw [kummerScaleRing_T, Units.val_one, map_one, one_mul]

private def kummerScaleEquiv (a : ℂˣ) : KummerRing ≃ₐ[ℂ] KummerRing :=
  AlgEquiv.ofAlgHom (kummerScaleHom a) (kummerScaleHom a⁻¹)
    (by rw [kummerScaleHom_comp, mul_inv_cancel, kummerScaleHom_one])
    (by rw [kummerScaleHom_comp, inv_mul_cancel, kummerScaleHom_one])

private def kummerScale : ℂˣ →* (KummerRing ≃ₐ[ℂ] KummerRing) where
  toFun := kummerScaleEquiv
  map_one' := by
    apply AlgEquiv.ext
    intro x
    exact AlgHom.congr_fun kummerScaleHom_one x
  map_mul' a b := by
    apply AlgEquiv.ext
    intro x
    exact (AlgHom.congr_fun (kummerScaleHom_comp a b) x).symm

private theorem kummerRing_finiteType : Algebra.FiniteType ℂ KummerRing := by
  have h : Algebra.FiniteType ℂ[X] KummerRing :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (Polynomial.X : ℂ[X])) _
  have he : (algebraMap ℂ[X] KummerRing).comp (algebraMap ℂ ℂ[X]) = algebraMap ℂ KummerRing :=
    RingHom.ext Polynomial.toLaurent_C
  apply RingHom.finiteType_algebraMap.mp
  rw [← he]
  exact (RingHom.finiteType_algebraMap.mpr h).comp
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ ℂ[X]))

local instance s7KummerRingFiniteType : Algebra.FiniteType ℂ KummerRing := kummerRing_finiteType

private def kummerTrivialTorus : Object := affineObject KummerRing 1 1

private theorem kummerTrivialTorus_trivial : TrivialAction kummerTrivialTorus := by
  intro η
  change algebraSpecAction (1 : rootsOfUnity 1 ℂ →* (KummerRing ≃ₐ[ℂ] KummerRing))
    (finiteRootProjection 1 η) = 1
  exact map_one (algebraSpecAction (1 : rootsOfUnity 1 ℂ →* (KummerRing ≃ₐ[ℂ] KummerRing)))

private def kummerDeckTorus (m : ℕ+) : Object :=
  affineObject KummerRing m (kummerScale.comp (rootsOfUnity (m : ℕ) ℂ).subtype)

private theorem kummerDeckTorus_action (m : ℕ+) (η : CompatibleRoots ℂ) :
    ((kummerDeckTorus m).action η).asIso.hom =
      Spec.map (CommRingCat.ofHom (kummerScaleRing (η.val m)⁻¹)) := by
  change (algebraSpecAction (kummerScale.comp (rootsOfUnity (m : ℕ) ℂ).subtype)
    (finiteRootProjection m η)).asIso.hom = _
  rw [algebraSpecAction_hom]
  congr 1

private def kummerPowerRing (m : ℕ+) : KummerRing →+* KummerRing :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C (kummerTUnit ^ (m : ℕ))

@[simp] private theorem kummerPowerRing_C (m : ℕ+) (a : ℂ) :
    kummerPowerRing m (LaurentPolynomial.C a) = LaurentPolynomial.C a := LaurentPolynomial.eval₂_C ..

@[simp] private theorem kummerPowerRing_T (m : ℕ+) : kummerPowerRing m kummerT = kummerT ^ (m : ℕ) := by
  simp only [kummerPowerRing, kummerT, LaurentPolynomial.eval₂_T, zpow_one,
    Units.val_pow_eq_pow_val, IsUnit.unit_spec]

private def kummerPower (m : ℕ+) : kummerTorus ⟶ kummerTorus :=
  Spec.map (CommRingCat.ofHom (kummerPowerRing m))

private def kummerPolynomial (m : ℕ+) : KummerRing[X] :=
  Polynomial.X ^ (m : ℕ) - Polynomial.C kummerT

private theorem kummerPolynomial_monic (m : ℕ+) : (kummerPolynomial m).Monic :=
  Polynomial.monic_X_pow_sub_C kummerT m.ne_zero

private theorem kummerRoot_pow (m : ℕ+) :
    AdjoinRoot.root (kummerPolynomial m) ^ (m : ℕ) = AdjoinRoot.of (kummerPolynomial m) kummerT := by
  apply sub_eq_zero.mp
  simpa [kummerPolynomial] using AdjoinRoot.eval₂_root (kummerPolynomial m)

private theorem kummerRoot_isUnit (m : ℕ+) : IsUnit (AdjoinRoot.root (kummerPolynomial m)) := by
  apply (isUnit_pow_iff m.ne_zero).mp
  rw [kummerRoot_pow]
  exact (LaurentPolynomial.isUnit_T 1).map (AdjoinRoot.of _)

private def kummerRootLift (m : ℕ+) : AdjoinRoot (kummerPolynomial m) →+* KummerRing :=
  AdjoinRoot.lift (kummerPowerRing m) kummerT (by simp [kummerPolynomial])

/-- Adjoining an `m`-th root of the Laurent variable gives the Laurent ring in that root. -/
private def kummerRootEquiv (m : ℕ+) : AdjoinRoot (kummerPolynomial m) ≃+* KummerRing := by
  let i := kummerRootLift m
  let j := LaurentPolynomial.eval₂ ((AdjoinRoot.of (kummerPolynomial m)).comp LaurentPolynomial.C)
    (kummerRoot_isUnit m).unit
  have hiC (a : KummerRing) : i (AdjoinRoot.of (kummerPolynomial m) a) = kummerPowerRing m a :=
    AdjoinRoot.lift_of _
  have hiT : i (AdjoinRoot.root (kummerPolynomial m)) = kummerT := AdjoinRoot.lift_root _
  have hjC (a : ℂ) :
      j (LaurentPolynomial.C a) = AdjoinRoot.of (kummerPolynomial m) (LaurentPolynomial.C a) := by
    simp [j]
  have hjT : j kummerT = AdjoinRoot.root (kummerPolynomial m) := by
    simp [j, kummerT]
  have hjBase : j.comp (kummerPowerRing m) = AdjoinRoot.of (kummerPolynomial m) := by
    apply kummerRing_hom_ext
    · intro a
      simp only [RingHom.comp_apply, kummerPowerRing_C, hjC]
    · simp only [RingHom.comp_apply, kummerPowerRing_T, map_pow, hjT, kummerRoot_pow]
  refine RingEquiv.ofRingHom i j ?_ ?_
  · apply kummerRing_hom_ext
    · intro a
      simp only [RingHom.comp_apply, hjC, hiC, kummerPowerRing_C, RingHom.id_apply]
    · simp only [RingHom.comp_apply, hjT, hiT, RingHom.id_apply]
  · apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro a
      simp only [RingHom.comp_apply, RingHom.id_apply, hiC]
      exact RingHom.congr_fun hjBase a
    · simp only [RingHom.comp_apply, hiT, hjT, RingHom.id_apply]

private theorem kummerRootEquiv_comp_of (m : ℕ+) :
    (kummerRootEquiv m).toRingHom.comp (AdjoinRoot.of (kummerPolynomial m)) = kummerPowerRing m := by
  change (kummerRootLift m).comp (AdjoinRoot.of (kummerPolynomial m)) = kummerPowerRing m
  exact AdjoinRoot.lift_comp_of _

private theorem kummerPower_isFinite (m : ℕ+) : IsFinite (kummerPower m) := by
  rw [kummerPower, IsFinite.SpecMap_iff]
  change (kummerPowerRing m).Finite
  rw [← kummerRootEquiv_comp_of]
  refine RingHom.finite_respectsIso.1 _ _ ?_
  rw [← AdjoinRoot.algebraMap_eq, RingHom.finite_algebraMap]
  exact (kummerPolynomial_monic m).finite_adjoinRoot

/-- The Bezout identity for `X^m - T` and its derivative gives a standard étale presentation. -/
private def kummerStandardEtalePair (m : ℕ+) : StandardEtalePair KummerRing where
  f := kummerPolynomial m
  monic_f := kummerPolynomial_monic m
  g := 1
  cond := by
    have hm : IsUnit ((m : ℕ) : KummerRing) := by
      simpa only [map_natCast] using
        (show IsUnit ((m : ℕ) : ℂ) from (Nat.cast_ne_zero.mpr m.ne_zero).isUnit).map
          (LaurentPolynomial.C : ℂ →+* KummerRing)
    have hsep : (kummerPolynomial m).Separable := by
      simpa [kummerPolynomial, IsUnit.unit_spec] using
        (Polynomial.separable_X_pow_sub_C_unit kummerTUnit hm)
    obtain ⟨a, b, hab⟩ := (Polynomial.separable_def' _).mp hsep
    exact ⟨b, a, 0, by simpa only [pow_zero, mul_comm, add_comm] using hab⟩

private theorem kummerAdjoinRoot_etale (m : ℕ+) :
    Algebra.Etale KummerRing (AdjoinRoot (kummerPolynomial m)) := by
  let P := kummerStandardEtalePair m
  let s := AdjoinRoot.mk P.f P.g
  have hs : IsUnit s := by
    change IsUnit (AdjoinRoot.mk P.f 1)
    rw [map_one]
    exact isUnit_one
  change Algebra.Etale KummerRing (AdjoinRoot P.f)
  let e := IsLocalization.atUnit (AdjoinRoot P.f) (Localization.Away s) s hs
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans (e.symm.restrictScalars KummerRing))

private theorem kummerPower_etale (m : ℕ+) : Etale (kummerPower m) := by
  rw [kummerPower, HasRingHomProperty.Spec_iff (P := @Etale)]
  change (kummerPowerRing m).Etale
  rw [← kummerRootEquiv_comp_of]
  refine RingHom.Etale.respectsIso.1 _ _ ?_
  change (algebraMap KummerRing (AdjoinRoot (kummerPolynomial m))).Etale
  exact RingHom.etale_algebraMap.mpr (kummerAdjoinRoot_etale m)

private def kummerPowerMorphism (m : ℕ+) : Morphism (kummerDeckTorus m) kummerTrivialTorus where
  hom := kummerPower m
  overC := by
    change kummerPower m ≫ kummerTorusToC = kummerTorusToC
    rw [kummerPower, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact kummerPowerRing_C m a
  equivariant η := by
    rw [kummerDeckTorus_action, kummerTrivialTorus_trivial η]
    change Spec.map _ ≫ kummerPower m = kummerPower m ≫ 𝟙 _
    rw [Category.comp_id, kummerPower, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply kummerRing_hom_ext
    · intro a
      change kummerScaleRing (η.val m)⁻¹ (kummerPowerRing m (LaurentPolynomial.C a)) = _
      simp
    · change kummerScaleRing (η.val m)⁻¹ (kummerPowerRing m kummerT) = kummerPowerRing m kummerT
      have h : (η.val m) ^ (m : ℕ) = 1 := (mem_rootsOfUnity _ _).mp (η.property.1 m)
      have hi : (((η.val m)⁻¹ : ℂˣ) : ℂ) ^ (m : ℕ) = 1 := by
        rw [← Units.val_pow_eq_pow_val, inv_pow, h, inv_one, Units.val_one]
      rw [kummerPowerRing_T, map_pow, kummerScaleRing_T, mul_pow, ← map_pow, hi, map_one, one_mul]

private def kummerConst (U : Object) : CommRingCat.of ℂ ⟶ Γ(U.scheme, ⊤) :=
  (Scheme.ΓSpecIso (.of ℂ)).inv ≫ U.toC.appTop

private def kummerFunctionRing {U : Object} {g : Γ(U.scheme, ⊤)} (hg : IsUnit g) :
    KummerRing →+* Γ(U.scheme, ⊤) := LaurentPolynomial.eval₂ (kummerConst U).hom hg.unit

private def kummerFunction {U : Object} {g : Γ(U.scheme, ⊤)} (hg : IsUnit g) :
    U.scheme ⟶ kummerTorus :=
  U.scheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (kummerFunctionRing hg))

private theorem kummerFunction_overC {U : Object} {g : Γ(U.scheme, ⊤)} (hg : IsUnit g) :
    kummerFunction hg ≫ kummerTorusToC = U.toC := by
  have h : CommRingCat.ofHom (LaurentPolynomial.C : ℂ →+* KummerRing) ≫
      CommRingCat.ofHom (kummerFunctionRing hg) = kummerConst U := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact LaurentPolynomial.eval₂_C _ _ a
  unfold kummerFunction
  rw [Category.assoc, ← Spec.map_comp, h, kummerConst, Spec.map_comp,
    ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

private def kummerFunctionMorphism {U : Object} (hU : TrivialAction U)
    {g : Γ(U.scheme, ⊤)} (hg : IsUnit g) : Morphism U kummerTrivialTorus where
  hom := kummerFunction hg
  overC := kummerFunction_overC hg
  equivariant η := by
    rw [hU η, kummerTrivialTorus_trivial η]
    change 𝟙 _ ≫ kummerFunction hg = kummerFunction hg ≫ 𝟙 _
    simp

variable {U : Object} (hU : TrivialAction U) (g : Γ(U.scheme, ⊤)) (hg : IsUnit g) (m : ℕ+)

/-- The Kummer cover is the fibre product of the unit `g` and the `m`-th power map. -/
def kummerCover : Object := pullbackObject (kummerFunctionMorphism hU hg) (kummerPowerMorphism m)

/-- The projection which forgets the chosen root of `g`. -/
def kummerMap : Morphism (kummerCover hU g hg m) U :=
  pullbackFst (kummerFunctionMorphism hU hg) (kummerPowerMorphism m)

/-- The projection is finite by base change of the power map. -/
theorem kummerMap_isFinite : IsFinite (kummerMap hU g hg m).hom := by
  change IsFinite (schemeReductionMap (pullback (kummerFunction hg) (kummerPower m)) ≫
    pullback.fst (kummerFunction hg) (kummerPower m))
  have : IsFinite (kummerPower m) := kummerPower_isFinite m
  have := schemeReductionMap_isClosedImmersion (pullback (kummerFunction hg) (kummerPower m))
  infer_instance

private theorem kummer_geometricallyReduced {X Y : Scheme} (f : X ⟶ Y)
    [IsFinite f] [Etale f] : GeometricallyReduced f := by
  constructor
  intro K _ y Z a b h
  have : IsFinite b := MorphismProperty.of_isPullback h (inferInstance : IsFinite f)
  have : Etale b := MorphismProperty.of_isPullback h (inferInstance : Etale f)
  have : IsAffine Z := isAffine_of_isAffineHom b
  let φ := ((Scheme.ΓSpecIso (.of K)).inv ≫ b.appTop).hom
  have hb : b.appTop.hom.Etale := (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mp ‹Etale b›
  have hφ : φ.Etale := RingHom.Etale.respectsIso.2 _
    (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv hb
  let s7KummerFiberAlgebra : Algebra K Γ(Z, ⊤) := φ.toAlgebra
  have : Algebra.Etale K Γ(Z, ⊤) := hφ
  have : _root_.IsReduced Γ(Z, ⊤) := Algebra.FormallyUnramified.isReduced_of_field K _
  exact isReduced_of_isAffine_isReduced Z

/-- The projection is étale. The fibre product is already reduced. -/
theorem kummerMap_etale : Etale (kummerMap hU g hg m).hom := by
  have : Etale (kummerPower m) := kummerPower_etale m
  have : IsFinite (kummerPower m) := kummerPower_isFinite m
  have : GeometricallyReduced (kummerPower m) := kummer_geometricallyReduced _
  have : IsReduced U.scheme := U.reduced
  have : LocallyOfFiniteType U.toC := U.locally_finite_type
  have : IsLocallyNoetherian U.scheme := LocallyOfFiniteType.isLocallyNoetherian U.toC
  let P := pullback (kummerFunction hg) (kummerPower m)
  have : IsReduced P := inferInstanceAs (IsReduced (pullback (kummerFunction hg) (kummerPower m)))
  have : IsIso (schemeReductionMap P) := by
    let i := schemeReductionMap P
    let j := schemeReductionLift (𝟙 P)
    have : IsClosedImmersion i := schemeReductionMap_isClosedImmersion P
    have hji : j ≫ i = 𝟙 P := schemeReductionLift_fac _
    exact ⟨j, (cancel_mono i).mp (by rw [Category.assoc, hji, Category.comp_id, Category.id_comp]), hji⟩
  change Etale (schemeReductionMap P ≫ pullback.fst (kummerFunction hg) (kummerPower m))
  infer_instance

private def kummerCoord : Morphism (kummerCover hU g hg m) (kummerDeckTorus m) :=
  pullbackSnd (kummerFunctionMorphism hU hg) (kummerPowerMorphism m)

private abbrev kummerWeight (m : ℕ+) : Fin 1 → ℚ := fun _ => -1 / (m : ℚ)

private def kummerLineRing : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] KummerRing :=
  MvPolynomial.aeval (fun _ => kummerT)

private def kummerTorusInclusion (m : ℕ+) :
    Morphism (kummerDeckTorus m) (rationalAffineObject (kummerWeight m)) where
  hom := Spec.map (CommRingCat.ofHom kummerLineRing.toRingHom)
  overC := by
    change Spec.map (CommRingCat.ofHom kummerLineRing.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 1) ℂ))) = kummerTorusToC
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact kummerLineRing.commutes a
  equivariant η := by
    rw [kummerDeckTorus_action]
    have hq : kummerWeight m = fun _ => ((-1 : ℤ) : ℚ) / (m : ℕ) := by
      funext i
      simp
    rw [hq, rationalAffineObject_common_level]
    change Spec.map (CommRingCat.ofHom (kummerScaleRing (η.val m)⁻¹)) ≫
      Spec.map (CommRingCat.ofHom kummerLineRing.toRingHom) =
      Spec.map (CommRingCat.ofHom kummerLineRing.toRingHom) ≫
      (algebraSpecAction (finiteDiagonalAlgebraAction m (fun _ : Fin 1 => -(-1 : ℤ)))
        (finiteRootProjection m η)).asIso.hom
    rw [algebraSpecAction_hom, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    have h : (kummerScaleHom (η.val m)⁻¹).comp kummerLineRing =
        kummerLineRing.comp (polynomialDiagonalAction (fun _ : Fin 1 => -(-1 : ℤ)) (η.val m)⁻¹) := by
      apply MvPolynomial.algHom_ext
      intro i
      change kummerScaleRing (η.val m)⁻¹ (kummerLineRing (MvPolynomial.X i)) = _
      simp only [AlgHom.comp_apply, kummerLineRing, polynomialDiagonalAction, MvPolynomial.aeval_X,
        neg_neg, zpow_one, map_mul, MvPolynomial.aeval_C, kummerScaleRing_T,
        LaurentPolynomial.C_eq_algebraMap]
    exact congrArg AlgHom.toRingHom h

private theorem kummerTorusInclusion_isOpenImmersion (m : ℕ+) :
    IsOpenImmersion (kummerTorusInclusion m).hom := by
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  have he : (algebraMap ℂ[X] KummerRing).comp e.toRingHom = kummerLineRing.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change Polynomial.toLaurent (e (MvPolynomial.C a)) = kummerLineRing (MvPolynomial.C a)
      rw [show e (MvPolynomial.C a) = Polynomial.C a from e.commutes a,
        Polynomial.toLaurent_C, kummerLineRing, MvPolynomial.aeval_C, LaurentPolynomial.C_eq_algebraMap]
    · intro i
      change Polynomial.toLaurent (e (MvPolynomial.X i)) = kummerLineRing (MvPolynomial.X i)
      rw [show e (MvPolynomial.X i) = Polynomial.X from MvPolynomial.eval₂_X ..,
        Polynomial.toLaurent_X, kummerLineRing, MvPolynomial.aeval_X]
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom kummerLineRing.toRingHom))
  rw [← he, CommRingCat.ofHom_comp, Spec.map_comp]
  have := IsOpenImmersion.of_isLocalization (S := KummerRing) (Polynomial.X : ℂ[X])
  have : IsIso (CommRingCat.ofHom e.toRingHom) := inferInstanceAs (IsIso e.toRingEquiv.toCommRingCatIso.hom)
  infer_instance

section KummerPoints

variable {R : Type} [Field R] [Algebra ℂ R]

/-- Evaluate a global section by pulling it back along a point. -/
def kummerFunctionValue (x : U.Points R) : R :=
  (x.hom.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) g

private def kummerTorusValue (x : Spec (.of R) ⟶ kummerTorus) : R :=
  Spec.preimage x kummerT

omit [Algebra ℂ R] in
private theorem kummerTorusHom_ext {x y : Spec (.of R) ⟶ kummerTorus}
    (hC : x ≫ kummerTorusToC = y ≫ kummerTorusToC)
    (hT : kummerTorusValue x = kummerTorusValue y) : x = y := by
  apply Spec.preimage_injective
  apply CommRingCat.hom_ext
  apply kummerRing_hom_ext
  · intro a
    have h := congrArg (fun f : Spec (.of R) ⟶ Spec (.of ℂ) => Spec.preimage f a) hC
    simp only [kummerTorusToC, Spec.preimage_comp, Spec.preimage_map] at h
    exact h
  · exact hT

omit [Algebra ℂ R] in
@[simp] private theorem kummerTorusValue_power (x : Spec (.of R) ⟶ kummerTorus) :
    kummerTorusValue (x ≫ kummerPower m) = kummerTorusValue x ^ (m : ℕ) := by
  rw [kummerTorusValue, kummerPower, Spec.preimage_comp, Spec.preimage_map]
  change (Spec.preimage x).hom (kummerPowerRing m kummerT) = (Spec.preimage x).hom kummerT ^ (m : ℕ)
  rw [kummerPowerRing_T, map_pow]

@[simp] private theorem kummerTorusValue_function (x : U.Points R) :
    kummerTorusValue (x.hom ≫ kummerFunction hg) = kummerFunctionValue g x := by
  unfold kummerTorusValue kummerFunction
  rw [Scheme.toSpecΓ_naturality_assoc, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp, Spec.preimage_map]
  change (x.hom.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) (kummerFunctionRing hg kummerT) = _
  have hT : kummerFunctionRing hg kummerT = g := by
    simp only [kummerFunctionRing, kummerT, LaurentPolynomial.eval₂_T, zpow_one,
      IsUnit.unit_spec]
  rw [hT, kummerFunctionValue]

private def kummerTorusFromUnit (z : Rˣ) : Spec (.of R) ⟶ kummerTorus :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (algebraMap ℂ R) z))

@[simp] private theorem kummerTorusFromUnit_value (z : Rˣ) :
    kummerTorusValue (kummerTorusFromUnit z) = (z : R) := by
  rw [kummerTorusValue, kummerTorusFromUnit, Spec.preimage_map]
  change LaurentPolynomial.eval₂ (algebraMap ℂ R) z kummerT = (z : R)
  simp only [kummerT, LaurentPolynomial.eval₂_T, zpow_one]

private theorem kummerTorusFromUnit_overC (z : Rˣ) :
    kummerTorusFromUnit z ≫ kummerTorusToC = Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
  unfold kummerTorusFromUnit
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact LaurentPolynomial.eval₂_C _ _ a

private abbrev KummerPairs (R : Type) [Field R] [Algebra ℂ R] :=
  {p : U.Points R × R // p.2 ^ (m : ℕ) = kummerFunctionValue g p.1}

include hg in
private theorem kummerPair_unit (p : KummerPairs g m R) : IsUnit p.1.2 := by
  apply (isUnit_pow_iff m.ne_zero).mp
  rw [p.2]
  exact hg.map (p.1.1.hom.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

private def kummerPairTorus (p : KummerPairs g m R) : Spec (.of R) ⟶ kummerTorus :=
  kummerTorusFromUnit (kummerPair_unit g hg m p).unit

private theorem kummerPairTorus_value (p : KummerPairs g m R) :
    kummerTorusValue (kummerPairTorus g hg m p) = p.1.2 := by
  rw [kummerPairTorus, kummerTorusFromUnit_value, IsUnit.unit_spec]

private theorem kummerPair_condition (p : KummerPairs g m R) :
    p.1.1.hom ≫ kummerFunction hg = kummerPairTorus g hg m p ≫ kummerPower m := by
  apply kummerTorusHom_ext
  · have hPower : kummerPower m ≫ kummerTorusToC = kummerTorusToC :=
      (kummerPowerMorphism m).overC
    rw [Category.assoc, kummerFunction_overC, p.1.1.overC, Category.assoc, hPower,
      kummerPairTorus, kummerTorusFromUnit_overC]
  · rw [kummerTorusValue_function, kummerTorusValue_power, kummerPairTorus_value]
    exact p.2.symm

private def kummerPointOfPair (p : KummerPairs g m R) : (kummerCover hU g hg m).Points R where
  hom := reducedPullbackLift (kummerFunction hg) (kummerPower m) p.1.1.hom
    (kummerPairTorus g hg m p) (kummerPair_condition g hg m p)
  overC := by
    rw [← (kummerMap hU g hg m).overC, ← Category.assoc]
    change (reducedPullbackLift (kummerFunction hg) (kummerPower m) p.1.1.hom
      (kummerPairTorus g hg m p) (kummerPair_condition g hg m p) ≫
      reducedPullbackFst (kummerFunction hg) (kummerPower m)) ≫ U.toC = _
    rw [reducedPullbackLift_fst]
    exact p.1.1.overC

private theorem kummerPointOfPair_fst (p : KummerPairs g m R) :
    (kummerPointOfPair hU g hg m p).hom ≫ (kummerMap hU g hg m).hom = p.1.1.hom :=
  reducedPullbackLift_fst ..

private theorem kummerPointOfPair_snd (p : KummerPairs g m R) :
    (kummerPointOfPair hU g hg m p).hom ≫ (kummerCoord hU g hg m).hom =
      kummerPairTorus g hg m p :=
  reducedPullbackLift_snd ..

/-- Points of the cover are a base point and a root of the evaluated unit. -/
def kummerPointsEquiv : (kummerCover hU g hg m).Points R ≃
    {p : U.Points R × R // p.2 ^ (m : ℕ) = kummerFunctionValue g p.1} where
  toFun y := ⟨(y.map (kummerMap hU g hg m),
      kummerTorusValue (y.hom ≫ (kummerCoord hU g hg m).hom)), by
    have h := congrArg (fun f => kummerTorusValue (y.hom ≫ f))
      (pullback_comm (kummerFunctionMorphism hU hg) (kummerPowerMorphism m))
    change kummerTorusValue (y.hom ≫ (kummerMap hU g hg m).hom ≫ kummerFunction hg) =
      kummerTorusValue (y.hom ≫ (kummerCoord hU g hg m).hom ≫ kummerPower m) at h
    simp only [← Category.assoc] at h
    change kummerTorusValue ((y.map (kummerMap hU g hg m)).hom ≫ kummerFunction hg) = _ at h
    rw [kummerTorusValue_function, kummerTorusValue_power] at h
    exact h.symm⟩
  invFun := kummerPointOfPair hU g hg m
  left_inv y := by
    apply Object.Points.ext
    apply pullback_hom_ext (kummerFunctionMorphism hU hg) (kummerPowerMorphism m)
    · exact kummerPointOfPair_fst hU g hg m _
    · change (kummerPointOfPair hU g hg m _).hom ≫ (kummerCoord hU g hg m).hom =
        y.hom ≫ (kummerCoord hU g hg m).hom
      rw [kummerPointOfPair_snd]
      apply kummerTorusHom_ext
      · have hC : (kummerCoord hU g hg m).hom ≫ kummerTorusToC =
            (kummerCover hU g hg m).toC := (kummerCoord hU g hg m).overC
        rw [kummerPairTorus, kummerTorusFromUnit_overC, Category.assoc, hC, y.overC]
      · exact kummerPairTorus_value g hg m _
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Object.Points.ext
      exact kummerPointOfPair_fst hU g hg m p
    · change kummerTorusValue ((kummerPointOfPair hU g hg m p).hom ≫
        (kummerCoord hU g hg m).hom) = p.1.2
      rw [kummerPointOfPair_snd, kummerPairTorus_value]

@[simp] theorem kummerPointsEquiv_fst (y : (kummerCover hU g hg m).Points R) :
    (kummerPointsEquiv hU g hg m y).val.1 = y.map (kummerMap hU g hg m) := rfl

private theorem kummerPointsEquiv_snd (y : (kummerCover hU g hg m).Points R) :
    (kummerPointsEquiv hU g hg m y).val.2 = affinePointsEquiv (kummerWeight m) R
      ((y.map (kummerCoord hU g hg m)).map (kummerTorusInclusion m)) 0 := by
  let z := (y.map (kummerCoord hU g hg m)).map (kummerTorusInclusion m)
  have h := congrArg
    (fun f : Spec (.of R) ⟶ Spec (.of (MvPolynomial (Fin 1) ℂ)) =>
      Spec.preimage f (MvPolynomial.X 0))
    (specOverAlgHom_map z.hom z.overC)
  rw [Spec.preimage_map] at h
  change kummerTorusValue (y.hom ≫ (kummerCoord hU g hg m).hom) =
    (CommRingCat.ofHom (specOverAlgHom z.hom z.overC).toRingHom) (MvPolynomial.X 0)
  rw [h]
  change _ = Spec.preimage ((y.hom ≫ (kummerCoord hU g hg m).hom) ≫
    Spec.map (CommRingCat.ofHom kummerLineRing.toRingHom)) (MvPolynomial.X 0)
  rw [Spec.preimage_comp, Spec.preimage_map]
  change kummerTorusValue (y.hom ≫ (kummerCoord hU g hg m).hom) =
    (Spec.preimage (y.hom ≫ (kummerCoord hU g hg m).hom)).hom (kummerLineRing (MvPolynomial.X 0))
  simp only [kummerLineRing, MvPolynomial.aeval_X]
  rfl

private theorem kummerTorusValue_scale (x : Spec (.of R) ⟶ kummerTorus)
    (hx : x ≫ kummerTorusToC = Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) (a : ℂˣ) :
    kummerTorusValue (x ≫ Spec.map (CommRingCat.ofHom (kummerScaleRing a))) =
      algebraMap ℂ R (a : ℂ) * kummerTorusValue x := by
  have h := congrArg (fun f : Spec (.of R) ⟶ Spec (.of ℂ) => Spec.preimage f (a : ℂ)) hx
  simp only [kummerTorusToC, Spec.preimage_comp, Spec.preimage_map] at h
  change (Spec.preimage x).hom (LaurentPolynomial.C (a : ℂ)) = algebraMap ℂ R (a : ℂ) at h
  rw [kummerTorusValue, Spec.preimage_comp, Spec.preimage_map]
  change (Spec.preimage x).hom (kummerScaleRing a kummerT) =
    algebraMap ℂ R (a : ℂ) * (Spec.preimage x).hom kummerT
  rw [kummerScaleRing_T, map_mul, h]

private theorem kummerPointsEquiv_action_equation (η : CompatibleRoots ℂ)
    (y : (kummerCover hU g hg m).Points R) :
    ((algebraMap ℂ R (η.val m : ℂ))⁻¹ * (kummerPointsEquiv hU g hg m y).val.2) ^ (m : ℕ) =
      kummerFunctionValue g (kummerPointsEquiv hU g hg m y).val.1 := by
  have h : (algebraMap ℂ R (η.val m : ℂ)) ^ (m : ℕ) = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, η.property.1 m, Units.val_one, map_one]
  rw [mul_pow, inv_pow, h, inv_one, one_mul]
  exact (kummerPointsEquiv hU g hg m y).property

/-- On the root coordinate the deck transformation multiplies by the inverse root of unity. -/
theorem kummerPointsEquiv_action (η : CompatibleRoots ℂ) (y : (kummerCover hU g hg m).Points R) :
    kummerPointsEquiv hU g hg m (pointAction η y) =
      ⟨((kummerPointsEquiv hU g hg m y).val.1,
        (algebraMap ℂ R (η.val m : ℂ))⁻¹ * (kummerPointsEquiv hU g hg m y).val.2),
        kummerPointsEquiv_action_equation hU g hg m η y⟩ := by
  apply Subtype.ext
  apply Prod.ext
  · change (pointAction η y).map (kummerMap hU g hg m) = y.map (kummerMap hU g hg m)
    rw [pointAction_map]
    apply Object.Points.ext
    change (y.map (kummerMap hU g hg m)).hom ≫ (U.action η).asIso.hom = _
    rw [hU η]
    exact Category.comp_id _
  · change kummerTorusValue ((y.hom ≫ ((kummerCover hU g hg m).action η).asIso.hom) ≫
      (kummerCoord hU g hg m).hom) = _
    rw [Category.assoc, (kummerCoord hU g hg m).equivariant η, ← Category.assoc,
      kummerDeckTorus_action, kummerTorusValue_scale]
    · rw [Units.val_inv_eq_inv_val, map_inv₀]
      rfl
    · have hC : (kummerCoord hU g hg m).hom ≫ kummerTorusToC =
          (kummerCover hU g hg m).toC := (kummerCoord hU g hg m).overC
      rw [Category.assoc, hC, y.overC]

end KummerPoints

section KummerCharts

open MotivicDuality.Section2.Labelled

private def kummerChartEmbedding (c : Chart U) :
    Morphism (pullbackObject c.u (kummerMap hU g hg m))
      (rationalAffineObject (Fin.append c.q (fun _ : Fin 1 => -(1 : ℚ) / (m : ℚ)))) :=
  rationalAffinePair c.q _
    (c.f.comp (pullbackFst c.u (kummerMap hU g hg m)))
    ((kummerTorusInclusion m).comp
      ((kummerCoord hU g hg m).comp (pullbackSnd c.u (kummerMap hU g hg m))))

private theorem kummerChartEmbedding_isClosedImmersion (c : Chart U) :
    IsClosedImmersion (kummerChartEmbedding hU g hg m c).hom := by
  let π := kummerMap hU g hg m
  let w := fun _ : Fin 1 => -(1 : ℚ) / (m : ℚ)
  let F := kummerChartEmbedding hU g hg m c
  let l := rationalAffineLeft c.q w
  let r := rationalAffineRight c.q w
  let a := pullbackFst c.u π
  let b := pullbackSnd c.u π
  let j := kummerTorusInclusion m
  let z := kummerCoord hU g hg m
  have hl : F.hom ≫ l.hom = a.hom ≫ c.f.hom :=
    rationalAffinePairMap_fst c.q w (c.f.comp a) (j.comp (z.comp b))
  have hr : F.hom ≫ r.hom = b.hom ≫ z.hom ≫ j.hom := by
    rw [← Category.assoc]
    exact rationalAffinePairMap_snd c.q w (c.f.comp a) (j.comp (z.comp b))
  change IsClosedImmersion F.hom
  apply (IsClosedImmersion.iff_isFinite_and_mono F.hom).mpr
  constructor
  · have hπ : IsFinite π.hom := kummerMap_isFinite hU g hg m
    have ha : IsFinite a.hom := by
      change IsFinite
        (schemeReductionMap (pullback c.u.hom π.hom) ≫ pullback.fst c.u.hom π.hom)
      have hr : IsClosedImmersion (schemeReductionMap (pullback c.u.hom π.hom)) :=
        schemeReductionMap_isClosedImmersion _
      infer_instance
    have hlsep : IsSeparated l.hom := by
      have h : IsSeparated (l.hom ≫ (rationalAffineObject c.q).toC) := by
        rw [l.overC]
        exact (rationalAffineObject (Fin.append c.q w)).separated
      exact IsSeparated.of_comp _ (rationalAffineObject c.q).toC
    have hFl : IsFinite (F.hom ≫ l.hom) := by
      rw [hl]
      infer_instance
    exact IsFinite.of_comp F.hom l.hom
  · have hj : IsOpenImmersion j.hom := kummerTorusInclusion_isOpenImmersion m
    constructor
    intro T s t hst
    have h₁ : s ≫ a.hom = t ≫ a.hom := by
      apply (cancel_mono c.f.hom).mp
      simpa only [Category.assoc, hl] using congrArg (fun u => u ≫ l.hom) hst
    apply pullback_hom_ext c.u π h₁
    apply pullback_hom_ext (kummerFunctionMorphism hU hg) (kummerPowerMorphism m)
    · change (s ≫ b.hom) ≫ π.hom = (t ≫ b.hom) ≫ π.hom
      rw [Category.assoc, Category.assoc, ← pullback_comm c.u π,
        ← Category.assoc, ← Category.assoc, h₁]
    · change (s ≫ b.hom) ≫ z.hom = (t ≫ b.hom) ≫ z.hom
      apply (cancel_mono j.hom).mp
      simpa only [Category.assoc, hr] using congrArg (fun u => u ≫ r.hom) hst

private def kummerChartReweight {Y : Object} {n : ℕ} {q q' : Fin n → ℚ}
    (e : q = q') (f : Morphism Y (rationalAffineObject q)) : Morphism Y (rationalAffineObject q') :=
  e ▸ f

private theorem kummerChartReweight_closed {Y : Object} {n : ℕ} {q q' : Fin n → ℚ}
    (e : q = q') (f : Morphism Y (rationalAffineObject q)) (hf : IsClosedImmersion f.hom) :
    IsClosedImmersion (kummerChartReweight e f).hom := by
  subst q'
  exact hf

private theorem kummerChartReweight_frame {Y : Object} {n : ℕ} {q q' : Fin n → ℚ}
    (e : q = q') (f : Morphism Y (rationalAffineObject q)) (p : Y.Points VFU) :
    frame (kummerChartReweight e f) p = frame f p := by
  subst q'
  rfl

/-- The pullback chart adjoins the root coordinate to the coordinates on the base chart. -/
def kummerChart (c : Chart U) (_hc : ∀ i, c.q i = 0) : Chart (kummerCover hU g hg m) where
  U := pullbackObject c.u (kummerMap hU g hg m)
  u := pullbackSnd c.u (kummerMap hU g hg m)
  n := c.n + 1
  q := Fin.snoc c.q (-(1 : ℚ) / (m : ℚ))
  f := kummerChartReweight (Fin.append_right_eq_snoc c.q _) (kummerChartEmbedding hU g hg m c)
  closed := kummerChartReweight_closed _ _ (kummerChartEmbedding_isClosedImmersion hU g hg m c)

/-- The projection from a pullback chart to the base chart. -/
def kummerChartBase (c : Chart U) (hc : ∀ i, c.q i = 0) :
    Morphism (kummerChart hU g hg m c hc).U c.U :=
  pullbackFst c.u (kummerMap hU g hg m)

/-- The two projections of a point in the pullback chart agree over the base. -/
theorem kummerChart_comm (c : Chart U) (hc : ∀ i, c.q i = 0)
    (p : (kummerChart hU g hg m c hc).U.Points VFU) :
    (p.map (kummerChartBase hU g hg m c hc)).map c.u =
      (p.map (kummerChart hU g hg m c hc).u).map (kummerMap hU g hg m) := by
  let π := kummerMap hU g hg m
  apply Object.Points.ext
  change (p.hom ≫ (pullbackFst c.u π).hom) ≫ c.u.hom =
    (p.hom ≫ (pullbackSnd c.u π).hom) ≫ π.hom
  rw [Category.assoc, Category.assoc, pullback_comm]

/-- Compatible points of the base chart and the Kummer cover have a unique joint lift. -/
theorem kummerChart_unique (c : Chart U) (hc : ∀ i, c.q i = 0)
    (w : (kummerCover hU g hg m).Points VFU) (x : c.U.Points VFU)
    (hx : x.map c.u = w.map (kummerMap hU g hg m)) :
    ∃! p : (kummerChart hU g hg m c hc).U.Points VFU,
      p.map (kummerChartBase hU g hg m c hc) = x ∧ p.map (kummerChart hU g hg m c hc).u = w :=
  existsUnique_pullbackPoint c.u (kummerMap hU g hg m) x w hx

/-- The lifts of a point to the pullback chart are indexed by the lifts of its image to the base chart. -/
theorem kummerChart_unique_iff (c : Chart U) (hc : ∀ i, c.q i = 0)
    (w : (kummerCover hU g hg m).Points VFU) :
    (∃! p : (kummerChart hU g hg m c hc).U.Points VFU, p.map (kummerChart hU g hg m c hc).u = w) ↔
      ∃! x : c.U.Points VFU, x.map c.u = w.map (kummerMap hU g hg m) := by
  constructor
  · rintro ⟨p, hp, hu⟩
    refine ⟨p.map (kummerChartBase hU g hg m c hc), ?_, ?_⟩
    · change (p.map (kummerChartBase hU g hg m c hc)).map c.u = w.map (kummerMap hU g hg m)
      rw [kummerChart_comm, hp]
    · intro x hx
      obtain ⟨q, hq, _⟩ := kummerChart_unique hU g hg m c hc w x hx
      exact hq.1.symm.trans (congrArg (fun y => y.map (kummerChartBase hU g hg m c hc)) (hu q hq.2))
  · rintro ⟨x, hx, hu⟩
    obtain ⟨p, hp, hpu⟩ := kummerChart_unique hU g hg m c hc w x hx
    refine ⟨p, hp.2, fun q hq => hpu q ⟨hu _ ?_, hq⟩⟩
    change (q.map (kummerChartBase hU g hg m c hc)).map c.u = w.map (kummerMap hU g hg m)
    rw [kummerChart_comm, hq]

theorem kummerChart_image (c : Chart U) (hc : ∀ i, c.q i = 0)
    (p : (kummerChart hU g hg m c hc).U.Points VFU) :
    ∃ x : c.U.Points VFU, x.map c.u =
      (p.map (kummerChart hU g hg m c hc).u).map (kummerMap hU g hg m) :=
  ⟨p.map (kummerChartBase hU g hg m c hc), kummerChart_comm hU g hg m c hc p⟩

/-- The frame appends the root multiplied by the uniformizer to the power `-1/m`. -/
theorem frame_kummerChart (c : Chart U) (hc : ∀ i, c.q i = 0)
    (p : (kummerChart hU g hg m c hc).U.Points VFU) (x : c.U.Points VFU)
    (hx : p.map (kummerChartBase hU g hg m c hc) = x) :
    frame (kummerChart hU g hg m c hc).f p =
      Fin.snoc (frame c.f x)
        (tPow (-(1 : ℚ) / (m : ℚ)) *
          (kummerPointsEquiv hU g hg m (p.map (kummerChart hU g hg m c hc).u)).val.2) := by
  let a := pullbackFst c.u (kummerMap hU g hg m)
  let b := pullbackSnd c.u (kummerMap hU g hg m)
  let z := kummerCoord hU g hg m
  let j := kummerTorusInclusion m
  have hleft : frame (c.f.comp a) p = frame c.f x :=
    (frame_comp c.f a p).trans (congrArg (frame c.f) hx)
  have hright : frame (j.comp (z.comp b)) p 0 =
      tPow (-(1 : ℚ) / (m : ℚ)) * (kummerPointsEquiv hU g hg m (p.map b)).val.2 := by
    calc
      _ = frame j (p.map (z.comp b)) 0 := congrFun (frame_comp j (z.comp b) p) 0
      _ = frame j ((p.map b).map z) 0 :=
        congrArg (fun y => frame j y 0) (Object.Points.map_comp p b z).symm
      _ = _ := by
        rw [kummerPointsEquiv_snd]
        rfl
  change frame (kummerChartReweight
    (Fin.append_right_eq_snoc c.q (fun _ : Fin 1 => -(1 : ℚ) / (m : ℚ)))
    (kummerChartEmbedding hU g hg m c)) p = _
  rw [kummerChartReweight_frame, kummerChartEmbedding, frame_pair, Fin.append_right_eq_snoc,
    hleft, hright]
  rfl

end KummerCharts

/-- A regular function is a unit on the open complement of its zero locus. -/
theorem kummerOpen_isUnit {X V S : Object} (T : MotivicDuality.Section5.OpenClosedPair X V S)
    (f : Γ(X.scheme, ⊤)) (hS : Set.range T.i.hom = (↑(X.scheme.basicOpen f) : Set X.scheme)ᶜ) :
    IsUnit (T.j.hom.appTop f) := by
  apply V.scheme.toLocallyRingedSpace.toRingedSpace.isUnit_of_isUnit_germ ⊤
  intro x hx
  apply (V.scheme.mem_basicOpen (T.j.hom.appTop f) x hx).mp
  rw [← Scheme.preimage_basicOpen_top]
  change T.j.hom x ∈ X.scheme.basicOpen f
  have hx' := Set.mem_range_self (f := T.j.hom) x
  rwa [T.range_j, hS, compl_compl] at hx'

end MotivicDuality.Section7
