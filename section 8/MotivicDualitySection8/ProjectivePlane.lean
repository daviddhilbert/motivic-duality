import MotivicDualitySection3.ProjectiveSpace
import MotivicDualitySection2.TwistedPoints
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# The projective plane with a diagonal action

The cube roots of unity scale the first two homogeneous coordinates and fix the third.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open Classical AlgebraicGeometry CategoryTheory
open MotivicDuality.Section2 MotivicDuality.Section3
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open MvPolynomial HomogeneousLocalization HomogeneousIdeal

attribute [local instance] MvPolynomial.gradedAlgebra

open private projectiveToC projectiveObject_proper projectiveReduced projectiveConstants
  projectiveChart projectiveBasicOpenCover projectiveChart_toC projectiveCoordinate
  projectiveCoordinate_self chartConstant projectiveChartEquiv projectiveChartEquiv_X
  projectiveChartEquiv_C from MotivicDualitySection3.ProjectiveSpace

abbrev planeGrading := MvPolynomial.homogeneousSubmodule (Fin 3) ℂ

abbrev planeToC : Proj planeGrading ⟶ Spec (.of ℂ) := projectiveToC 3

/-- The standard chart where the coordinate indexed by `i` is invertible. -/
abbrev planeChart (i : Fin 3) : Spec (.of (Away planeGrading (X i))) ⟶ Proj planeGrading :=
  projectiveChart 3 i

instance planeChart_isOpenImmersion (i : Fin 3) : IsOpenImmersion (planeChart i) := by
  change IsOpenImmersion (Proj.awayι planeGrading (X i) (isHomogeneous_X ℂ i) Nat.one_pos)
  infer_instance

abbrev planeCoordinateOpen (i : Fin 3) : (Proj planeGrading).Opens :=
  Proj.basicOpen planeGrading (X i)

theorem planeBasicOpenCover : ⨆ i : Fin 3, planeCoordinateOpen i = ⊤ :=
  projectiveBasicOpenCover 3

theorem planeChart_range (i : Fin 3) :
    Set.range (planeChart i) = (planeCoordinateOpen i : Set _) :=
  congrArg TopologicalSpace.Opens.carrier
    (Proj.opensRange_awayι planeGrading (X i) (isHomogeneous_X ℂ i) Nat.one_pos)

abbrev planeChartConstant (i : Fin 3) : ℂ →+* Away planeGrading (X i) := chartConstant i

abbrev planeCoordinate (i j : Fin 3) : Away planeGrading (X i) := projectiveCoordinate i j

theorem planeCoordinate_self (i : Fin 3) : planeCoordinate i i = 1 :=
  projectiveCoordinate_self i

abbrev planeChartEquiv (i : Fin 3) :
    MvPolynomial {j : Fin 3 // j ≠ i} ℂ ≃+* Away planeGrading (X i) := projectiveChartEquiv i

theorem planeChartEquiv_X (i : Fin 3) (j : {j : Fin 3 // j ≠ i}) :
    planeChartEquiv i (X j) = planeCoordinate i j.1 := projectiveChartEquiv_X i j

theorem planeChartEquiv_C (i : Fin 3) (c : ℂ) :
    planeChartEquiv i (C c) = planeChartConstant i c := projectiveChartEquiv_C i c

@[reassoc] theorem planeChart_toC (i : Fin 3) :
    planeChart i ≫ planeToC = Spec.map (CommRingCat.ofHom (planeChartConstant i)) :=
  projectiveChart_toC 3 i

/-- The dehomogenization of a degree-`d` polynomial on the chart where `X i` is invertible. -/
abbrev planeChartFraction (i : Fin 3) {d : ℕ} (p : MvPolynomial (Fin 3) ℂ)
    (hp : p.IsHomogeneous d) : Away planeGrading (X i) :=
  Away.mk planeGrading (isHomogeneous_X ℂ i) d p (by simpa using hp)

theorem planeCoordinate_eq_fraction (i j : Fin 3) :
    planeCoordinate i j = planeChartFraction i (X j) (isHomogeneous_X ℂ j) := rfl

theorem planeChart_mem_basicOpen_iff (i : Fin 3) {d : ℕ} (hd : 0 < d)
    (p : MvPolynomial (Fin 3) ℂ) (hp : p.IsHomogeneous d)
    (x : PrimeSpectrum (Away planeGrading (X i))) :
    planeChart i x ∈ Proj.basicOpen planeGrading p ↔ planeChartFraction i p hp ∉ x.asIdeal := by
  change x ∈ Proj.awayι planeGrading (X i) (isHomogeneous_X ℂ i) Nat.one_pos ⁻¹ᵁ
    Proj.basicOpen planeGrading p ↔ _
  rw [Proj.awayι_preimage_basicOpen _ (isHomogeneous_X ℂ i) Nat.one_pos hp hd, PrimeSpectrum.mem_basicOpen]
  have h : Away.isLocalizationElem (isHomogeneous_X ℂ i) hp = planeChartFraction i p hp := by
    apply val_injective
    simp [Away.isLocalizationElem, Away.val_mk]
  rw [h]

/-- The scalar attached to a homogeneous coordinate. -/
def planeScalar (ζ : ℂˣ) (i : Fin 3) : ℂˣ := if i = 2 then 1 else ζ

private def planePolynomialHom (ζ : ℂˣ) : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  aeval fun i => C (planeScalar ζ i : ℂ) * X i

/-- Substitution of the scaled coordinates preserves total degree. -/
def planePolynomialGraded (ζ : ℂˣ) : planeGrading →+*ᵍ planeGrading where
  __ := (planePolynomialHom ζ).toRingHom
  map_mem {d p} hp := by
    change (planePolynomialHom ζ p).IsHomogeneous d
    simpa only [planePolynomialHom, one_mul] using
      (show p.IsHomogeneous d from hp).aeval _ (fun i => isHomogeneous_C_mul_X (planeScalar ζ i : ℂ) i)

@[simp] theorem planePolynomialGraded_X (ζ : ℂˣ) (i : Fin 3) :
    planePolynomialGraded ζ (X i) = C (planeScalar ζ i : ℂ) * X i := by
  change planePolynomialHom ζ (X i) = _
  exact aeval_X _ _

@[simp] theorem planePolynomialGraded_C (ζ : ℂˣ) (c : ℂ) :
    planePolynomialGraded ζ (C c) = C c := by
  change planePolynomialHom ζ (C c) = _
  exact algHom_C _ _

private theorem planePolynomialGraded_one : planePolynomialGraded 1 = GradedRingHom.id planeGrading := by
  apply GradedRingHom.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, planeScalar]

private theorem planePolynomialGraded_mul (ζ ξ : ℂˣ) :
    planePolynomialGraded (ζ * ξ) = (planePolynomialGraded ξ).comp (planePolynomialGraded ζ) := by
  apply GradedRingHom.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, planePolynomialGraded_X, hp, GradedRingHom.comp_apply, planePolynomialGraded_C]
    by_cases hi : i = 2 <;> simp [planeScalar, hi, mul_assoc, mul_left_comm]

theorem planePolynomialGraded_irrelevant (ζ : ℂˣ) :
    planeGrading₊ ≤ planeGrading₊.map (planePolynomialGraded ζ) := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro d hd p hp
  change p ∈ (planeGrading₊.map (planePolynomialGraded ζ)).toIdeal
  have h := HomogeneousIdeal.mem_irrelevant_of_mem planeGrading hd ((planePolynomialGraded ζ⁻¹).map_mem hp)
  have hmap := Ideal.mem_map_of_mem (planePolynomialGraded ζ).toRingHom h
  have he : planePolynomialGraded ζ (planePolynomialGraded ζ⁻¹ p) = p := by
    have hh := congrArg (fun F : planeGrading →+*ᵍ planeGrading => F p) (planePolynomialGraded_mul ζ⁻¹ ζ)
    simpa [planePolynomialGraded_one] using hh.symm
  exact he ▸ hmap

/-- The projective automorphism induced by substitution of scaled coordinates. -/
def planeMap (ζ : ℂˣ) : Proj planeGrading ⟶ Proj planeGrading :=
  Proj.map (planePolynomialGraded ζ) (planePolynomialGraded_irrelevant ζ)

theorem planeMap_apply (ζ : ℂˣ) (x : Proj planeGrading) :
    (planeMap ζ x : ProjectiveSpectrum planeGrading) =
      ProjectiveSpectrum.comapFun (planePolynomialGraded ζ) (planePolynomialGraded_irrelevant ζ) x :=
  rfl

private theorem planeMap_one : planeMap 1 = 𝟙 _ := by
  unfold planeMap
  simpa only [planePolynomialGraded_one] using Proj.map_id (𝒜 := planeGrading)

private theorem planeMap_mul (ζ ξ : ℂˣ) : planeMap (ζ * ξ) = planeMap ξ ≫ planeMap ζ := by
  unfold planeMap
  simpa only [planePolynomialGraded_mul] using
    Proj.map_comp (planePolynomialGraded ζ) (planePolynomialGraded ξ)
      (planePolynomialGraded_irrelevant ζ) (planePolynomialGraded_irrelevant ξ)

private def planeActions : ℂˣ →* Aut (Proj planeGrading) where
  toFun ζ := Aut.of
    { hom := planeMap ζ
      inv := planeMap ζ⁻¹
      hom_inv_id := by rw [← planeMap_mul, inv_mul_cancel, planeMap_one]
      inv_hom_id := by rw [← planeMap_mul, mul_inv_cancel, planeMap_one] }
  map_one' := by
    apply Aut.ext
    apply CategoryTheory.Iso.ext
    exact planeMap_one
  map_mul' ζ ξ := by
    apply Aut.ext
    apply CategoryTheory.Iso.ext
    exact planeMap_mul ζ ξ

private def planeFiniteAction : rootsOfUnity 3 ℂ →* Aut (Proj planeGrading) :=
  planeActions.comp (Subgroup.subtype _)

private theorem planeMap_coordinateOpen (ζ : ℂˣ) (i : Fin 3) :
    planeMap ζ ⁻¹ᵁ planeCoordinateOpen i = planeCoordinateOpen i := by
  rw [planeMap, planeCoordinateOpen, Proj.map_preimage_basicOpen, planePolynomialGraded_X, Proj.basicOpen_mul]
  have h : IsUnit (C (planeScalar ζ i : ℂ) : MvPolynomial (Fin 3) ℂ) :=
    (planeScalar ζ i).isUnit.map C
  obtain ⟨r, hr⟩ := h
  have htop : Proj.basicOpen planeGrading (C (planeScalar ζ i : ℂ)) = ⊤ := by
    refine top_unique ?_
    nth_rw 1 [← Proj.basicOpen_one planeGrading]
    rw [show (1 : MvPolynomial (Fin 3) ℂ) = C (planeScalar ζ i : ℂ) * ↑r⁻¹ by
      rw [← hr, Units.mul_inv]]
    rw [Proj.basicOpen_mul]
    exact inf_le_left
  rw [htop, top_inf_eq]

private theorem planeMap_toC (ζ : ℂˣ) : planeMap ζ ≫ planeToC = planeToC := by
  let f := planePolynomialGraded ζ
  let hf := planePolynomialGraded_irrelevant ζ
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s => ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f, planeMap]
  have h := Proj.awayι_comp_map f hf s.1.2 s.2.1 s.2.2
  rw [← Category.assoc, h]
  change (_ ≫ _) ≫ (Proj.toSpecZero planeGrading ≫ _) = _ ≫ (Proj.toSpecZero planeGrading ≫ _)
  simp only [Category.assoc, Proj.awayι_toSpecZero_assoc]
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change Away.map f s.2 (fromZeroRingHom planeGrading _ (projectiveConstants (Fin 3) c)) =
    fromZeroRingHom planeGrading _ (projectiveConstants (Fin 3) c)
  unfold fromZeroRingHom
  apply val_injective
  simp [Away.map, HomogeneousLocalization.map_mk, projectiveConstants, f]

/-- The projective plane with the action `ζ [X : Y : Z] = [ζ X : ζ Y : Z]` of the cube roots of unity. -/
def weightedPlane : Object where
  scheme := Proj planeGrading
  toC := planeToC
  locally_finite_type := letI := projectiveObject_proper 3; inferInstance
  compact := letI := projectiveObject_proper 3; QuasiCompact.compactSpace_of_compactSpace planeToC
  separated := letI := projectiveObject_proper 3; inferInstance
  reduced := projectiveReduced 3
  action := planeFiniteAction.comp (finiteRootProjection 3)
  overC := fun η => planeMap_toC (η.val 3)
  finite_level := ⟨3, planeFiniteAction, rfl⟩
  good x := by
    have hx : x ∈ (⨆ i : Fin 3, planeCoordinateOpen i) := planeBasicOpenCover.symm ▸ trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    refine ⟨planeCoordinateOpen i, Proj.isAffineOpen_basicOpen _ _ (isHomogeneous_X ℂ i) Nat.one_pos, fun η => ?_⟩
    change x ∈ planeMap (η.val 3) ⁻¹ᵁ planeCoordinateOpen i
    rwa [planeMap_coordinateOpen]

instance weightedPlane_isProper : IsProper weightedPlane.toC := projectiveObject_proper 3

theorem weightedPlane_action_hom (η : CompatibleRoots ℂ) :
    (weightedPlane.action η).asIso.hom = planeMap (η.val 3) := rfl

theorem weightedPlane_schemePointAction (η : CompatibleRoots ℂ) (x : weightedPlane.scheme) :
    schemePointAction weightedPlane.action η x = planeMap (η.val 3) x := rfl

private theorem planeAction_denominator (ζ : ℂˣ) (i : Fin 3) :
    X i = planePolynomialGraded ζ (X i) * C (((planeScalar ζ i)⁻¹ : ℂˣ) : ℂ) := by
  rw [planePolynomialGraded_X, mul_right_comm, ← map_mul, (planeScalar ζ i).mul_inv, map_one, one_mul]

/-- The diagonal substitution on the degree-zero localization for a standard chart. -/
def planeChartAction (ζ : ℂˣ) (i : Fin 3) : Away planeGrading (X i) →+* Away planeGrading (X i) :=
  (awayMap planeGrading (isHomogeneous_C _ _) (planeAction_denominator ζ i)).comp
    (Away.map (planePolynomialGraded ζ) (X i))

universe u

private theorem awayι_comp_map_of_mul {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (f : 𝒜 →+*ᵍ 𝒜) (hf : 𝒜₊ ≤ 𝒜₊.map f)
    {x c : A} (hx : x ∈ 𝒜 1) (hc : c ∈ 𝒜 0) (h : x = f x * c) :
    Proj.awayι 𝒜 x hx Nat.one_pos ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom ((awayMap 𝒜 hc h).comp (Away.map f x))) ≫ Proj.awayι 𝒜 x hx Nat.one_pos := by
  have h₁ := Proj.SpecMap_awayMap_awayι 𝒜 (f.map_mem hx) Nat.one_pos hc h
  have h₂ := Proj.awayι_comp_map f hf Nat.one_pos x hx
  refine (congrArg (fun g => g ≫ Proj.map f hf) h₁.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun g => _ ≫ g) h₂).trans ?_
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem planeChart_planeMap (ζ : ℂˣ) (i : Fin 3) :
    planeChart i ≫ planeMap ζ =
      Spec.map (CommRingCat.ofHom (planeChartAction ζ i)) ≫ planeChart i :=
  awayι_comp_map_of_mul (planePolynomialGraded ζ) (planePolynomialGraded_irrelevant ζ)
    (isHomogeneous_X ℂ i) (isHomogeneous_C _ _) (planeAction_denominator ζ i)

@[simp] theorem planeChartAction_constant (ζ : ℂˣ) (i : Fin 3) (c : ℂ) :
    planeChartAction ζ i (planeChartConstant i c) = planeChartConstant i c := by
  unfold planeChartAction
  change awayMap planeGrading (isHomogeneous_C _ _) (planeAction_denominator ζ i)
    (Away.map (planePolynomialGraded ζ) (X i)
      (fromZeroRingHom planeGrading _ (projectiveConstants (Fin 3) c))) = _
  have h : Away.map (planePolynomialGraded ζ) (X i)
      (fromZeroRingHom planeGrading _ (projectiveConstants (Fin 3) c)) =
      fromZeroRingHom planeGrading _ (projectiveConstants (Fin 3) c) := by
    apply val_injective
    simp [Away.map, fromZeroRingHom, HomogeneousLocalization.map_mk, projectiveConstants]
  rw [h, awayMap_fromZeroRingHom]
  rfl

theorem planeChartAction_coordinate (ζ : ℂˣ) (i j : Fin 3) :
    planeChartAction ζ i (planeCoordinate i j) =
      planeChartConstant i ((planeScalar ζ j * (planeScalar ζ i)⁻¹ : ℂˣ) : ℂ) * planeCoordinate i j := by
  change awayMap planeGrading (isHomogeneous_C _ _) (planeAction_denominator ζ i)
      (Away.map (planePolynomialGraded ζ) (X i)
        (Away.mk _ (isHomogeneous_X ℂ i) 1 (X j) (by simpa using isHomogeneous_X ℂ j))) =
    fromZeroRingHom planeGrading _ (projectiveConstants _ _) *
      Away.mk _ (isHomogeneous_X ℂ i) 1 (X j) (by simpa using isHomogeneous_X ℂ j)
  rw [Away.map_mk, awayMap_mk]
  apply val_injective
  simp only [Away.val_mk, val_mul]
  let d : Submonoid.powers (X (R := ℂ) i) := ⟨(X i) ^ 1, 1, rfl⟩
  change Localization.mk (planePolynomialGraded ζ (X j) * C (((planeScalar ζ i)⁻¹ : ℂˣ) : ℂ) ^ 1)
      d =
    Localization.mk (C ((planeScalar ζ j * (planeScalar ζ i)⁻¹ : ℂˣ) : ℂ)) 1 *
      Localization.mk (X j) d
  rw [Localization.mk_mul, one_mul]
  congr 1
  rw [pow_one, planePolynomialGraded_X, Units.val_mul, map_mul]
  ring

/-! ### Points -/

section Points

variable {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']

/-- Evaluate a degree-zero fraction at a tuple where its denominator is a unit. -/
def planeEvaluateAway (v : Fin 3 → R) (f : MvPolynomial (Fin 3) ℂ) (hf : IsUnit (aeval v f)) :
    Away planeGrading f →+* R :=
  (Localization.awayLift (aeval v).toRingHom f hf).comp (algebraMap (Away planeGrading f) (Localization.Away f))

theorem planeEvaluateAway_mk (v : Fin 3 → R) {f : MvPolynomial (Fin 3) ℂ} (hu : IsUnit (aeval v f))
    {d : ℕ} (hf : f ∈ planeGrading d) (n : ℕ) (p : MvPolynomial (Fin 3) ℂ) (hp : p ∈ planeGrading (n • d)) :
    planeEvaluateAway v f hu (Away.mk planeGrading hf n p hp) * aeval v f ^ n = aeval v p := by
  obtain ⟨u, h⟩ := hu
  have h' : aeval v f * (↑(u⁻¹) : R) = 1 := by rw [← h, Units.mul_inv]
  change Localization.awayLift (aeval v).toRingHom f (isUnit_iff_exists_inv.mpr ⟨_, h'⟩)
    (Localization.mk p ⟨f ^ n, n, rfl⟩) * aeval v f ^ n = _
  rw [Localization.awayLift_mk _ _ _ _ h']
  change (aeval v p * (↑(u⁻¹) : R) ^ n) * aeval v f ^ n = _
  rw [mul_assoc, ← mul_pow, mul_comm (↑(u⁻¹) : R), h', one_pow, mul_one]

private theorem planeEvaluateAway_awayMap (v : Fin 3 → R)
    {f g x : MvPolynomial (Fin 3) ℂ} {d e : ℕ} (hf : f ∈ planeGrading d) (hg : g ∈ planeGrading e)
    (hx : x = f * g) (hu : IsUnit (aeval v f)) (hux : IsUnit (aeval v x)) :
    (planeEvaluateAway v x hux).comp (awayMap planeGrading hg hx) = planeEvaluateAway v f hu := by
  apply RingHom.ext
  intro a
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective planeGrading hf a
  simp only [RingHom.comp_apply, awayMap_mk]
  apply (hux.pow n).mul_right_cancel
  rw [planeEvaluateAway_mk]
  simp only [hx, map_mul, map_pow, mul_pow, ← mul_assoc, planeEvaluateAway_mk]

theorem planeEvaluateAway_coordinate (v : Fin 3 → R) (i j : Fin 3) (hi : IsUnit (v i)) :
    planeEvaluateAway v (X i) (by simpa using hi) (planeCoordinate i j) * v i = v j := by
  change planeEvaluateAway v (X i) _ (Away.mk planeGrading (isHomogeneous_X ℂ i) 1 (X j)
    (by simpa using isHomogeneous_X ℂ j)) * v i = v j
  simpa only [aeval_X, pow_one] using planeEvaluateAway_mk v (by simpa using hi)
    (isHomogeneous_X ℂ i) 1 (X j) (by simpa using isHomogeneous_X ℂ j)

theorem planeEvaluateAway_constant (v : Fin 3 → R) (i : Fin 3) (hi : IsUnit (v i)) (c : ℂ) :
    planeEvaluateAway v (X i) (by simpa using hi) (planeChartConstant i c) = algebraMap ℂ R c := by
  change planeEvaluateAway v (X i) _ (Away.mk planeGrading (isHomogeneous_X ℂ i) 0 (C c) (by simp)) =
    algebraMap ℂ R c
  simpa only [pow_zero, mul_one, aeval_C] using planeEvaluateAway_mk v (by simpa using hi)
    (isHomogeneous_X ℂ i) 0 (C c) (by simp)

omit [Algebra ℂ R] in
private theorem planeChart_ringHom_ext {i : Fin 3}
    {f g : Away planeGrading (X i) →+* R}
    (hc : ∀ c, f (planeChartConstant i c) = g (planeChartConstant i c))
    (hX : ∀ j, f (planeCoordinate i j) = g (planeCoordinate i j)) : f = g := by
  apply (RingHom.cancel_right (planeChartEquiv i).surjective).mp
  apply MvPolynomial.ringHom_ext
  · intro c
    change f (planeChartEquiv i (C c)) = g (planeChartEquiv i (C c))
    rw [planeChartEquiv_C, hc]
  · intro j
    change f (planeChartEquiv i (X j)) = g (planeChartEquiv i (X j))
    rw [planeChartEquiv_X, hX]

/-- The point with homogeneous coordinates `v` and unit coordinate `v i`. -/
def planePoint (v : Fin 3 → R) (i : Fin 3) (hi : IsUnit (v i)) : weightedPlane.Points R where
  hom := Spec.map (CommRingCat.ofHom (planeEvaluateAway v (X i) (by simpa using hi))) ≫ planeChart i
  overC := by
    change (_ ≫ planeChart i) ≫ planeToC = _
    rw [Category.assoc, planeChart_toC, ← Spec.map_comp]
    congr 1
    ext c
    exact planeEvaluateAway_constant v i hi c

theorem planePoint_hom (v : Fin 3 → R) (i : Fin 3) (hi : IsUnit (v i)) :
    (planePoint v i hi).hom =
      Spec.map (CommRingCat.ofHom (planeEvaluateAway v (X i) (by simpa using hi))) ≫ planeChart i := rfl

private theorem planePoint_changeChart (v : Fin 3 → R) (i j : Fin 3)
    (hi : IsUnit (v i)) (hj : IsUnit (v j)) :
    planePoint v i hi = planePoint v j hj := by
  let f : MvPolynomial (Fin 3) ℂ := X i * X j
  have hfi : f = X i * X j := rfl
  have hfj : f = X j * X i := mul_comm _ _
  have hu : IsUnit (aeval v f) := by simpa [f] using hi.mul hj
  apply Object.Points.ext
  have hcomp (k : Fin 3) {g : MvPolynomial (Fin 3) ℂ} (hg : g ∈ planeGrading 1)
      (hfg : f = X k * g) (hk : IsUnit (v k)) :
      (planePoint v k hk).hom =
        Spec.map (CommRingCat.ofHom (planeEvaluateAway v f hu)) ≫
          Proj.awayι planeGrading f (hfg ▸ SetLike.mul_mem_graded (isHomogeneous_X ℂ k) hg) (by decide) := by
    rw [planePoint_hom, ← Proj.SpecMap_awayMap_awayι planeGrading (isHomogeneous_X ℂ k) Nat.one_pos hg hfg,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      planeEvaluateAway_awayMap v (isHomogeneous_X ℂ k) hg hfg (by simpa using hk) hu]
    rfl
  exact (hcomp i (isHomogeneous_X ℂ j) hfi hi).trans (hcomp j (isHomogeneous_X ℂ i) hfj hj).symm
private theorem planePoint_eval_eq {v w : Fin 3 → R} {i : Fin 3} {hi : IsUnit (v i)} {hj : IsUnit (w i)}
    (h : planePoint v i hi = planePoint w i hj) :
    planeEvaluateAway v (X i) (by simpa using hi) = planeEvaluateAway w (X i) (by simpa using hj) := by
  have he := congrArg Object.Points.hom h
  simp only [planePoint_hom] at he
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (planeChart i)).mp he))

/-- A projective point lands in a standard chart precisely when its corresponding coordinate is a unit. -/
theorem planePoint_in_chart_iff (v : Fin 3 → R) (i j : Fin 3) (hi : IsUnit (v i)) :
    Set.range (planePoint v i hi).hom ⊆ ((show weightedPlane.scheme.Opens from planeCoordinateOpen j) : Set _) ↔
      IsUnit (v j) := by
  let f := planeEvaluateAway v (X i) (by simpa using hi)
  have hpre : (planePoint v i hi).hom ⁻¹ᵁ planeCoordinateOpen j = PrimeSpectrum.basicOpen (f (planeCoordinate i j)) := by
    ext p
    change (planeChart i) (PrimeSpectrum.comap f p) ∈ Proj.basicOpen planeGrading (X j) ↔
      f (planeCoordinate i j) ∉ p.asIdeal
    rw [planeChart_mem_basicOpen_iff i Nat.one_pos (X j) (isHomogeneous_X ℂ j)]
    rfl
  have heq : (planePoint v i hi).hom ⁻¹ᵁ planeCoordinateOpen j = ⊤ ↔ IsUnit (f (planeCoordinate i j)) := by
    rw [hpre]
    simpa only [iSup_singleton, Ideal.span_singleton_eq_top] using
      (PrimeSpectrum.iSup_basicOpen_eq_top_iff' (s := {f (planeCoordinate i j)}))
  have hval : f (planeCoordinate i j) * v i = v j := planeEvaluateAway_coordinate v i j hi
  rw [Set.range_subset_iff, ← hval]
  constructor
  · intro h
    exact (heq.mp (eq_top_iff.mpr fun p _ => h p)).mul hi
  · intro h p
    have hp := heq.mpr (isUnit_of_mul_isUnit_left h)
    exact show p ∈ (planePoint v i hi).hom ⁻¹ᵁ planeCoordinateOpen j from hp ▸ trivial

/-- Two homogeneous coordinate tuples describe the same point precisely when they differ by a unit. -/
theorem planePoint_eq_iff (v w : Fin 3 → R) (i j : Fin 3) (hi : IsUnit (v i)) (hj : IsUnit (w j)) :
    planePoint v i hi = planePoint w j hj ↔ ∃ u : Rˣ, ∀ k, w k = u * v k := by
  constructor
  · intro he
    have hw : IsUnit (w i) := by
      apply (planePoint_in_chart_iff w j i hj).mp
      rw [← he]
      exact (planePoint_in_chart_iff v i i hi).mpr hi
    have h := planePoint_eval_eq (he.trans (planePoint_changeChart w j i hj hw))
    let u := hw.unit * hi.unit⁻¹
    have hu : (u : R) * v i = w i := by
      rw [← hi.unit_spec, ← hw.unit_spec]
      change ((hw.unit * hi.unit⁻¹ * hi.unit : Rˣ) : R) = _
      simp
    refine ⟨u, fun k => ?_⟩
    let a := planeEvaluateAway w (X i) (by simpa using hw) (planeCoordinate i k)
    have ha : a * v i = v k := by
      dsimp only [a]
      rw [← h]
      exact planeEvaluateAway_coordinate v i k hi
    calc
      w k = a * w i := (planeEvaluateAway_coordinate w i k hw).symm
      _ = a * ((u : R) * v i) := congrArg (a * ·) hu.symm
      _ = u * v k := by rw [mul_left_comm, ha]
  · rintro ⟨u, hu⟩
    have hw : IsUnit (w i) := hu i ▸ u.isUnit.mul hi
    rw [planePoint_changeChart w j i hj hw]
    have he : planeEvaluateAway v (X i) (by simpa using hi) = planeEvaluateAway w (X i) (by simpa using hw) := by
      apply planeChart_ringHom_ext
      · intro c
        rw [planeEvaluateAway_constant v i hi, planeEvaluateAway_constant w i hw]
      · intro k
        apply hw.mul_right_cancel
        let a := planeEvaluateAway v (X i) (by simpa using hi) (planeCoordinate i k)
        let b := planeEvaluateAway w (X i) (by simpa using hw) (planeCoordinate i k)
        change a * w i = b * w i
        calc
          a * w i = u * (a * v i) := by rw [hu i, mul_left_comm]
          _ = w k := by rw [show a * v i = v k from planeEvaluateAway_coordinate v i k hi, ← hu k]
          _ = b * w i := (planeEvaluateAway_coordinate w i k hw).symm
    exact Object.Points.ext (by simp only [planePoint_hom, he])

/-- Over a local ring every point has homogeneous coordinates with a unit entry. -/
theorem exists_planePoint [IsLocalRing R] (x : weightedPlane.Points R) : ∃ v i hi, x = planePoint v i hi := by
  have hc : x.closedImage ∈ (⨆ i : Fin 3, planeCoordinateOpen i) := planeBasicOpenCover.symm ▸ trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hc
  have h : Set.range x.hom ⊆ Set.range (planeChart i) := by
    rw [planeChart_range]
    rintro _ ⟨p, rfl⟩
    exact (IsLocalRing.specializes_closedPoint p).mem_open
      ((planeCoordinateOpen i).isOpen.preimage x.hom.continuous) hi
  let L := IsOpenImmersion.lift (planeChart i) x.hom h
  have hL : L ≫ planeChart i = x.hom := IsOpenImmersion.lift_fac _ _ _
  let f := (Spec.preimage L).hom
  have hf : Spec.map (CommRingCat.ofHom f) = L := Spec.map_preimage L
  have hc' : ∀ c, f (planeChartConstant i c) = algebraMap ℂ R c := by
    have he : Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom (planeChartConstant i)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
      rw [hf, ← planeChart_toC, ← Category.assoc, hL]
      exact x.overC
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at he
    exact fun c => congrArg (fun F : CommRingCat.of ℂ ⟶ CommRingCat.of R => F.hom c) (Spec.map_injective he)
  let v (j : Fin 3) := f (planeCoordinate i j)
  have hvi : v i = 1 := by simp [v, planeCoordinate_self]
  have hv : IsUnit (v i) := hvi ▸ isUnit_one
  refine ⟨v, i, hv, Object.Points.ext ?_⟩
  have he : planeEvaluateAway v (X i) (by simpa using hv) = f := by
    apply planeChart_ringHom_ext
    · intro c
      rw [planeEvaluateAway_constant v i hv, hc']
    · intro j
      simpa only [hvi, mul_one] using planeEvaluateAway_coordinate v i j hv
  rw [planePoint_hom, he, hf, hL]

/-- Changing the coefficient ring applies the algebra map to each coordinate. -/
theorem planePoint_baseChange (v : Fin 3 → R) (i : Fin 3) (hi : IsUnit (v i)) (φ : R →ₐ[ℂ] R') :
    (planePoint v i hi).baseChange φ = planePoint (φ ∘ v) i (hi.map φ) := by
  have he : φ.toRingHom.comp (planeEvaluateAway v (X i) (by simpa using hi)) =
      planeEvaluateAway (φ ∘ v) (X i) (by simpa using hi.map φ) := by
    apply planeChart_ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        planeEvaluateAway_constant v i hi, planeEvaluateAway_constant (φ ∘ v) i (hi.map φ), AlgHom.commutes]
    · intro j
      apply (hi.map φ).mul_right_cancel
      have h := congrArg φ (planeEvaluateAway_coordinate v i j hi)
      rw [map_mul] at h
      exact h.trans (planeEvaluateAway_coordinate (φ ∘ v) i j (hi.map φ)).symm
  apply Object.Points.ext
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (planePoint v i hi).hom =
    (planePoint (φ ∘ v) i (hi.map φ)).hom
  rw [planePoint_hom, planePoint_hom, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]

private theorem planePoint_action_scalars (η : CompatibleRoots ℂ) (v : Fin 3 → R) (i : Fin 3) (hi : IsUnit (v i)) :
    pointAction η (planePoint v i hi) =
      planePoint (fun j => algebraMap ℂ R (planeScalar (η.val 3) j : ℂ) * v j) i
        (((planeScalar (η.val 3) i).isUnit.map (algebraMap ℂ R)).mul hi) := by
  let ζ := η.val 3
  let r (j : Fin 3) := algebraMap ℂ R (planeScalar ζ j : ℂ)
  let w (j : Fin 3) := r j * v j
  have hw : IsUnit (w i) := ((planeScalar ζ i).isUnit.map (algebraMap ℂ R)).mul hi
  let f := planeEvaluateAway v (X i) (by simpa using hi)
  let g := planeEvaluateAway w (X i) (by simpa using hw)
  have he : f.comp (planeChartAction ζ i) = g := by
    apply planeChart_ringHom_ext
    · intro c
      rw [RingHom.comp_apply, planeChartAction_constant, show f (planeChartConstant i c) = algebraMap ℂ R c from
        planeEvaluateAway_constant v i hi c]
      exact (planeEvaluateAway_constant w i hw c).symm
    · intro j
      let q := algebraMap ℂ R ((planeScalar ζ j * (planeScalar ζ i)⁻¹ : ℂˣ) : ℂ)
      have hq : q * r i = r j := by
        change algebraMap ℂ R (((planeScalar ζ j * (planeScalar ζ i)⁻¹ : ℂˣ) : ℂ)) *
          algebraMap ℂ R (planeScalar ζ i : ℂ) = _
        rw [← map_mul]
        have hmul : planeScalar ζ j * (planeScalar ζ i)⁻¹ * planeScalar ζ i = planeScalar ζ j := by
          rw [mul_assoc, inv_mul_cancel, mul_one]
        exact congrArg (fun u : ℂˣ => algebraMap ℂ R (u : ℂ)) hmul
      rw [RingHom.comp_apply, planeChartAction_coordinate, map_mul]
      apply hw.mul_right_cancel
      change (f (planeChartConstant i _) * f (planeCoordinate i j)) * (r i * v i) = _
      rw [show f (planeChartConstant i _) = q from planeEvaluateAway_constant v i hi _]
      calc
        (q * f (planeCoordinate i j)) * (r i * v i) = (q * r i) * (f (planeCoordinate i j) * v i) := by ring
        _ = w j := by rw [hq, show f (planeCoordinate i j) * v i = v j from planeEvaluateAway_coordinate v i j hi]
        _ = g (planeCoordinate i j) * w i := (planeEvaluateAway_coordinate w i j hw).symm
  apply Object.Points.ext
  change (planePoint v i hi).hom ≫ (weightedPlane.action η).asIso.hom = (planePoint w i hw).hom
  simp only [planePoint_hom, weightedPlane_action_hom, Category.assoc, planeChart_planeMap]
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, he]

/-- The cube root `η₃` multiplies the first two coordinates and fixes the third. -/
theorem planePoint_action (η : CompatibleRoots ℂ) (v : Fin 3 → R) (i : Fin 3) (hi : IsUnit (v i)) :
    pointAction η (planePoint v i hi) =
      planePoint ![algebraMap ℂ R (η.val 3 : ℂˣ) * v 0, algebraMap ℂ R (η.val 3 : ℂˣ) * v 1, v 2] i
        (by
          fin_cases i
          · exact ((η.val 3 : ℂˣ).isUnit.map (algebraMap ℂ R)).mul hi
          · exact ((η.val 3 : ℂˣ).isUnit.map (algebraMap ℂ R)).mul hi
          · exact hi) := by
  have he : ![algebraMap ℂ R (η.val 3 : ℂˣ) * v 0, algebraMap ℂ R (η.val 3 : ℂˣ) * v 1, v 2] =
      fun j => algebraMap ℂ R (planeScalar (η.val 3) j : ℂ) * v j := by
    funext j
    fin_cases j <;> simp [planeScalar]
  convert planePoint_action_scalars η v i hi using 2

end Points

end MotivicDuality.Section8
