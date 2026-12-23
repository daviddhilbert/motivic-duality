import MotivicDualitySection8.Basic
import MotivicDualitySection8.ProjectivePlane
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-!
# The projective residue curve

The cubic `XY(X+Y)=Z^3` compactifies the affine level curve by three fixed points.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open Classical AlgebraicGeometry CategoryTheory
open MotivicDuality.Section2 MotivicDuality.Section3
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open MvPolynomial HomogeneousLocalization TopologicalSpace

attribute [local instance] Object.reduced MvPolynomial.gradedAlgebra

/-- The homogeneous equation of the projective residue curve. -/
def cubicPoly : MvPolynomial (Fin 3) ℂ := X 0 * X 1 * (X 0 + X 1) - X 2 ^ 3

theorem cubicPoly_homogeneous : cubicPoly.IsHomogeneous 3 := by
  exact (((isHomogeneous_X ℂ (0 : Fin 3)).mul (isHomogeneous_X ℂ 1)).mul
    ((isHomogeneous_X ℂ 0).add (isHomogeneous_X ℂ 1))).sub (isHomogeneous_X_pow 2 3)

@[simp] theorem aeval_cubicPoly {R : Type*} [CommRing R] [Algebra ℂ R] (v : Fin 3 → R) :
    aeval v cubicPoly = v 0 * v 1 * (v 0 + v 1) - v 2 ^ 3 := by
  simp [cubicPoly]

def residueSet : Set (Proj planeGrading) :=
  {x | cubicPoly ∈ (x : ProjectiveSpectrum planeGrading).asHomogeneousIdeal}

theorem residueSet_isClosed : IsClosed residueSet := by
  have h : residueSet = ProjectiveSpectrum.zeroLocus planeGrading {cubicPoly} := by
    ext x
    change cubicPoly ∈ (x : ProjectiveSpectrum planeGrading).asHomogeneousIdeal ↔
      (x : ProjectiveSpectrum planeGrading) ∈ ProjectiveSpectrum.zeroLocus planeGrading {cubicPoly}
    rw [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    rfl
  rw [h]
  exact ProjectiveSpectrum.isClosed_zeroLocus planeGrading {cubicPoly}

private theorem planePolynomialGraded_cubic (ζ : ℂˣ) (hζ : (ζ : ℂ) ^ 3 = 1) :
    planePolynomialGraded ζ cubicPoly = cubicPoly := by
  have hC : (C (ζ : ℂ) : MvPolynomial (Fin 3) ℂ) ^ 3 = 1 := by
    rw [← map_pow, hζ, map_one]
  rw [cubicPoly, map_sub, map_mul, map_mul, map_add, map_pow]
  simp only [planePolynomialGraded_X, planeScalar, Fin.reduceEq, ite_false, ite_true, Units.val_one, map_one, one_mul]
  linear_combination (X 0 * X 1 * (X 0 + X 1)) * hC

theorem residueSet_invariant : weightedPlane.Invariant residueSet := by
  intro η x
  have hζ : ((η.val (3 : ℕ+) : ℂˣ) : ℂ) ^ 3 = 1 := by
    simpa using congrArg Units.val (η.property.1 3)
  change planePolynomialGraded (η.val 3) cubicPoly ∈
    (x : ProjectiveSpectrum planeGrading).asHomogeneousIdeal ↔
    cubicPoly ∈ (x : ProjectiveSpectrum planeGrading).asHomogeneousIdeal
  rw [planePolynomialGraded_cubic _ hζ]

/-- The reduced projective curve `XY(X+Y)=Z^3` with its induced action. -/
def residueCurve : Object :=
  subsetObject weightedPlane residueSet residueSet_isClosed.isLocallyClosed residueSet_invariant

/-- The inclusion of the projective residue curve in the weighted plane. -/
def residueInclusion : Morphism residueCurve weightedPlane :=
  subsetInclusion weightedPlane residueSet residueSet_isClosed.isLocallyClosed residueSet_invariant

theorem residueInclusion_range : Set.range residueInclusion.hom = residueSet :=
  subsetInclusion_range _ _ _ _

instance residueInclusion_isClosedImmersion : IsClosedImmersion residueInclusion.hom := by
  have : IsImmersion residueInclusion.hom := subsetInclusion_immersion _ _ _ _
  exact IsClosedImmersion.of_isPreimmersion _ (residueInclusion_range.symm ▸ residueSet_isClosed)

instance residueCurve_isProper : IsProper residueCurve.toC := by
  rw [← residueInclusion.overC]
  have := weightedPlane_isProper
  infer_instance

/-- The equation of the curve on the chart with denominator `X i`. -/
def cubicOnChart (i : Fin 3) : Away planeGrading (X i) :=
  Away.mk planeGrading (isHomogeneous_X ℂ i) 3 cubicPoly cubicPoly_homogeneous

theorem planeChart_mem_residueSet (i : Fin 3) (x : PrimeSpectrum (Away planeGrading (X i))) :
    planeChart i x ∈ residueSet ↔ cubicOnChart i ∈ x.asIdeal := by
  exact not_iff_not.mp (planeChart_mem_basicOpen_iff i (by decide : 0 < 3) cubicPoly cubicPoly_homogeneous x)

theorem cubicOnChart_eq (i : Fin 3) :
    cubicOnChart i = planeCoordinate i 0 * planeCoordinate i 1 *
      (planeCoordinate i 0 + planeCoordinate i 1) - planeCoordinate i 2 ^ 3 := by
  apply HomogeneousLocalization.val_injective
  simp only [cubicOnChart, val_sub, val_mul, val_add, val_pow,
    planeCoordinate_eq_fraction, planeChartFraction, Away.val_mk, pow_one]
  rw [Localization.add_mk_self, Localization.mk_mul, Localization.mk_mul, Localization.mk_pow]
  let d : Submonoid.powers (X (R := ℂ) i) := ⟨X i, 1, pow_one _⟩
  change Localization.mk (_ - _) (d ^ 3) = Localization.mk _ ((d * d) * d) - Localization.mk _ (d ^ 3)
  rw [show d * d * d = d ^ 3 by simp [pow_succ]]
  exact map_sub (Localization.mkAddMonoidHom (d ^ 3)) _ _

abbrev cubicChartRing (i : Fin 3) := Away planeGrading (X i) ⧸ Ideal.span {cubicOnChart i}

private def chartQuotientMap (i : Fin 3) (I : Ideal (Away planeGrading (X i))) :
    Spec (.of (Away planeGrading (X i) ⧸ I)) ⟶ Spec (.of (Away planeGrading (X i))) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

private instance chartQuotientMap_isClosedImmersion (i : Fin 3) (I : Ideal (Away planeGrading (X i))) :
    IsClosedImmersion (chartQuotientMap i I) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

private theorem chartQuotientMap_range (i : Fin 3) (I : Ideal (Away planeGrading (X i))) :
    Set.range (chartQuotientMap i I) = PrimeSpectrum.zeroLocus (I : Set _) := by
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]

def residueChart (i : Fin 3) : Spec (.of (cubicChartRing i)) ⟶ weightedPlane.scheme :=
  chartQuotientMap i (Ideal.span {cubicOnChart i}) ≫ planeChart i

instance residueChart_isImmersion (i : Fin 3) : IsImmersion (residueChart i) := by
  unfold residueChart
  infer_instance

theorem residueChart_range (i : Fin 3) :
    Set.range (residueChart i) = residueSet ∩ (planeCoordinateOpen i : Set (Proj planeGrading)) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(planeChart_mem_residueSet i _).mpr ?_, ?_⟩
    · change Ideal.Quotient.mk (Ideal.span {cubicOnChart i}) (cubicOnChart i) ∈ y.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
      exact y.asIdeal.zero_mem
    · rw [← planeChart_range]
      exact Set.mem_range_self _
  · rintro ⟨hx, hi⟩
    rw [← planeChart_range] at hi
    obtain ⟨y, rfl⟩ := hi
    have hy : y ∈ Set.range (chartQuotientMap i (Ideal.span {cubicOnChart i})) := by
      rw [chartQuotientMap_range, PrimeSpectrum.zeroLocus_span, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
      exact (planeChart_mem_residueSet i y).mp hx
    obtain ⟨z, rfl⟩ := hy
    exact ⟨z, rfl⟩

def residueOpen (i : Fin 3) : residueCurve.scheme.Opens :=
  residueInclusion.hom ⁻¹ᵁ planeCoordinateOpen i

theorem residueOpen_range (i : Fin 3) :
    Set.range ((residueOpen i).ι ≫ residueInclusion.hom) = Set.range (residueChart i) := by
  rw [residueChart_range]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨residueInclusion_range ▸ Set.mem_range_self y.1, y.2⟩
  · rintro ⟨hx, hi⟩
    obtain ⟨y, rfl⟩ := residueInclusion_range.symm ▸ hx
    exact ⟨⟨y, hi⟩, rfl⟩

private def residueLift {Y : Object} (f : Morphism Y weightedPlane)
    (hf : Set.range f.hom ⊆ residueSet) : Morphism Y residueCurve where
  hom := reducedImmersionLift residueInclusion.hom f.hom (residueInclusion_range.symm ▸ hf)
  overC := by
    rw [← residueInclusion.overC, ← Category.assoc, reducedImmersionLift_fac, f.overC]
  equivariant η := by
    apply (cancel_mono residueInclusion.hom).mp
    rw [Category.assoc, reducedImmersionLift_fac, Category.assoc, residueInclusion.equivariant,
      ← Category.assoc, reducedImmersionLift_fac, f.equivariant]

private theorem residueLift_fac {Y : Object} (f : Morphism Y weightedPlane)
    (hf : Set.range f.hom ⊆ residueSet) :
    (residueLift f hf).hom ≫ residueInclusion.hom = f.hom :=
  reducedImmersionLift_fac _ _ (residueInclusion_range.symm ▸ hf)

private theorem range_planePoint_subset_residueSet {R : Type} [CommRing R] [Algebra ℂ R]
    (v : Fin 3 → R) (i : Fin 3) (hi : IsUnit (v i))
    (hv : v 0 * v 1 * (v 0 + v 1) = v 2 ^ 3) :
    Set.range (planePoint v i hi).hom ⊆ residueSet := by
  rintro _ ⟨p, rfl⟩
  change planeChart i (PrimeSpectrum.comap (planeEvaluateAway v (X i) (by simpa using hi)) p) ∈ residueSet
  rw [planeChart_mem_residueSet]
  have he := planeEvaluateAway_mk v (f := X i) (by simpa using hi)
    (isHomogeneous_X ℂ i) 3 cubicPoly cubicPoly_homogeneous
  change planeEvaluateAway v (X i) _ (cubicOnChart i) * aeval v (X i) ^ 3 = aeval v cubicPoly at he
  have he' : planeEvaluateAway v (X i) (by simpa using hi) (cubicOnChart i) = 0 := by
    apply (hi.pow 3).mul_right_cancel
    simpa only [aeval_X, aeval_cubicPoly, hv, sub_self, zero_mul] using he
  change planeEvaluateAway v (X i) (by simpa using hi) (cubicOnChart i) ∈ (p : PrimeSpectrum R).asIdeal
  rw [he']
  exact Ideal.zero_mem _

private def residuePointOfEquation {R : Type} [CommRing R] [Algebra ℂ R] [_root_.IsReduced R]
    (v : Fin 3 → R) (i : Fin 3) (hi : IsUnit (v i))
    (hv : v 0 * v 1 * (v 0 + v 1) = v 2 ^ 3) : residueCurve.Points R where
  hom := reducedImmersionLift residueInclusion.hom (planePoint v i hi).hom
    (residueInclusion_range.symm ▸ range_planePoint_subset_residueSet v i hi hv)
  overC := by
    rw [← residueInclusion.overC, ← Category.assoc, reducedImmersionLift_fac, (planePoint v i hi).overC]

private theorem residuePointOfEquation_map {R : Type} [CommRing R] [Algebra ℂ R] [_root_.IsReduced R]
    (v : Fin 3 → R) (i : Fin 3) (hi : IsUnit (v i)) (hv : v 0 * v 1 * (v 0 + v 1) = v 2 ^ 3) :
    (residuePointOfEquation v i hi hv).map residueInclusion = planePoint v i hi :=
  Object.Points.ext (reducedImmersionLift_fac _ _
    (residueInclusion_range.symm ▸ range_planePoint_subset_residueSet v i hi hv))

/-- Every homogeneous coordinate representative of a point of the curve satisfies its equation. -/
theorem residueCurve_equation {R : Type} [CommRing R] [Algebra ℂ R] (x : residueCurve.Points R)
    {v : Fin 3 → R} {i : Fin 3} {hi : IsUnit (v i)}
    (h : x.map residueInclusion = planePoint v i hi) : v 0 * v 1 * (v 0 + v 1) = v 2 ^ 3 := by
  let I : Ideal (Away planeGrading (X i)) := Ideal.span {cubicOnChart i}
  let q := chartQuotientMap i I.radical
  let f := q ≫ planeChart i
  let : _root_.IsReduced (Away planeGrading (X i) ⧸ I.radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical I)
  have : IsImmersion f := by dsimp [f, q]; infer_instance
  have hf : Set.range f = Set.range (residueChart i) := by
    rw [residueChart]
    change Set.range (planeChart i ∘ q) = Set.range (planeChart i ∘ chartQuotientMap i I)
    rw [Set.range_comp, Set.range_comp, chartQuotientMap_range, chartQuotientMap_range,
      PrimeSpectrum.zeroLocus_radical]
  have hhom : x.hom ≫ residueInclusion.hom =
      Spec.map (CommRingCat.ofHom (planeEvaluateAway v (X i) (by simpa using hi))) ≫ planeChart i :=
    (congrArg Object.Points.hom h).trans (planePoint_hom v i hi)
  have hx : Set.range x.hom ⊆ Set.range (residueOpen i).ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    change (residueInclusion.hom (x.hom p) : Proj planeGrading) ∈ (planeCoordinateOpen i : Set (Proj planeGrading))
    rw [← planeChart_range]
    rw [← Scheme.Hom.comp_apply, hhom, Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  let l := IsOpenImmersion.lift (residueOpen i).ι x.hom hx
  let m := reducedImmersionLift f ((residueOpen i).ι ≫ residueInclusion.hom) ((residueOpen_range i).trans hf.symm).le
  have hm : (l ≫ m) ≫ f = x.hom ≫ residueInclusion.hom := by
    rw [Category.assoc, reducedImmersionLift_fac, ← Category.assoc, IsOpenImmersion.lift_fac]
  have hq : (l ≫ m) ≫ q =
      Spec.map (CommRingCat.ofHom (planeEvaluateAway v (X i) (by simpa using hi))) := by
    apply (cancel_mono (planeChart i)).mp
    rw [Category.assoc, ← hhom]
    exact hm
  let g := Spec.preimage (l ≫ m)
  have hg : CommRingCat.ofHom (Ideal.Quotient.mk I.radical) ≫ g =
      CommRingCat.ofHom (planeEvaluateAway v (X i) (by simpa using hi)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact hq
  have hz := congrArg (fun k : CommRingCat.of (Away planeGrading (X i)) ⟶ CommRingCat.of R =>
    k.hom (cubicOnChart i)) hg
  have hzero : Ideal.Quotient.mk I.radical (cubicOnChart i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _)))
  change g.hom (Ideal.Quotient.mk I.radical (cubicOnChart i)) =
    planeEvaluateAway v (X i) (by simpa using hi) (cubicOnChart i) at hz
  rw [hzero, map_zero] at hz
  have he := planeEvaluateAway_mk v (f := X i) (by simpa using hi)
    (isHomogeneous_X ℂ i) 3 cubicPoly cubicPoly_homogeneous
  change planeEvaluateAway v (X i) _ (cubicOnChart i) * aeval v (X i) ^ 3 = aeval v cubicPoly at he
  exact sub_eq_zero.mp (by simpa [← hz] using he.symm)

/-- Over a reduced algebra a projective point lies on the curve exactly when the cubic equation holds. -/
theorem planePoint_mem_residueCurve_iff {R : Type} [CommRing R] [Algebra ℂ R] [_root_.IsReduced R]
    (v : Fin 3 → R) (i : Fin 3) (hi : IsUnit (v i)) :
    (∃ x : residueCurve.Points R, x.map residueInclusion = planePoint v i hi) ↔
      v 0 * v 1 * (v 0 + v 1) = v 2 ^ 3 :=
  ⟨fun ⟨x, hx⟩ => residueCurve_equation x hx,
    fun hv => ⟨residuePointOfEquation v i hi hv, residuePointOfEquation_map v i hi hv⟩⟩
/-! ### The affine level chart -/

private abbrev AffinePlaneRing := MvPolynomial (Fin 2) ℂ

private def homogenizeTuple {R : Type} [CommRing R] (a : Fin 2 → R) : Fin 3 → R :=
  ![a 0, a 1, 1]

private theorem homogenizeTuple_unit {R : Type} [CommRing R] (a : Fin 2 → R) :
    IsUnit (homogenizeTuple a 2) := isUnit_one

private def levelChartPoint : weightedPlane.Points AffinePlaneRing :=
  planePoint (homogenizeTuple X) 2 (homogenizeTuple_unit X)

private def levelChartRingMap : Away planeGrading (X 2) →+* AffinePlaneRing :=
  planeEvaluateAway (homogenizeTuple X) (X 2) (by simp [homogenizeTuple])

private theorem levelChartPoint_hom :
    levelChartPoint.hom = Spec.map (CommRingCat.ofHom levelChartRingMap) ≫ planeChart 2 := rfl

private theorem levelChartRingMap_equiv :
    levelChartRingMap.comp (planeChartEquiv 2).toRingHom =
      (renameEquiv ℂ (finSuccAboveEquiv (2 : Fin 3)).symm).toRingEquiv.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change levelChartRingMap (planeChartEquiv 2 (C c)) = (renameEquiv ℂ _) (C c)
    rw [planeChartEquiv_C, renameEquiv_apply, rename_C]
    exact planeEvaluateAway_constant (homogenizeTuple X) 2 (homogenizeTuple_unit X) c
  · intro j
    obtain ⟨k, rfl⟩ := (finSuccAboveEquiv (2 : Fin 3)).surjective j
    change levelChartRingMap (planeChartEquiv 2 (X (finSuccAboveEquiv 2 k))) =
      (renameEquiv ℂ (finSuccAboveEquiv (2 : Fin 3)).symm) (X (finSuccAboveEquiv 2 k))
    rw [planeChartEquiv_X, renameEquiv_apply, rename_X, Equiv.symm_apply_apply]
    have h := planeEvaluateAway_coordinate (homogenizeTuple (X (R := ℂ))) 2
      (finSuccAboveEquiv 2 k).1 (homogenizeTuple_unit X)
    change levelChartRingMap (planeCoordinate 2 (finSuccAboveEquiv 2 k).1) * 1 =
      homogenizeTuple X (finSuccAboveEquiv 2 k).1 at h
    rw [mul_one] at h
    rw [h]
    fin_cases k <;> rfl

private def levelChartRingEquiv : Away planeGrading (X 2) ≃+* AffinePlaneRing :=
  (planeChartEquiv 2).symm.trans (renameEquiv ℂ (finSuccAboveEquiv (2 : Fin 3)).symm).toRingEquiv

private theorem levelChartRingEquiv_toRingHom : levelChartRingEquiv.toRingHom = levelChartRingMap := by
  apply (RingHom.cancel_right (planeChartEquiv 2).surjective).mp
  change levelChartRingEquiv.toRingHom.comp (planeChartEquiv 2).toRingHom =
    levelChartRingMap.comp (planeChartEquiv 2).toRingHom
  rw [levelChartRingMap_equiv]
  apply RingHom.ext
  intro a
  change (renameEquiv ℂ (finSuccAboveEquiv (2 : Fin 3)).symm) ((planeChartEquiv 2).symm (planeChartEquiv 2 a)) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

private instance levelChartPoint_isOpenImmersion : IsOpenImmersion levelChartPoint.hom := by
  rw [levelChartPoint_hom, ← levelChartRingEquiv_toRingHom]
  change IsOpenImmersion (Spec.map levelChartRingEquiv.toCommRingCatIso.hom ≫ planeChart 2)
  infer_instance

private theorem levelChartPoint_range : Set.range levelChartPoint.hom = (planeCoordinateOpen 2 : Set (Proj planeGrading)) := by
  rw [levelChartPoint_hom, ← levelChartRingEquiv_toRingHom, ← planeChart_range]
  change Set.range (planeChart 2 ∘ Spec.map levelChartRingEquiv.toCommRingCatIso.hom) = _
  rw [Set.range_comp, (Spec.map levelChartRingEquiv.toCommRingCatIso.hom).surjective.range_eq, Set.image_univ]

private theorem levelChartRingMap_cubic : levelChartRingMap (cubicOnChart 2) = triplePoly - 1 := by
  have h := planeEvaluateAway_mk (homogenizeTuple (X (R := ℂ))) (f := X 2) (by simp [homogenizeTuple])
    (isHomogeneous_X ℂ (2 : Fin 3)) 3 cubicPoly cubicPoly_homogeneous
  have he : levelChartRingMap (cubicOnChart 2) * aeval (homogenizeTuple (X (R := ℂ))) (X 2) ^ 3 =
      aeval (homogenizeTuple (X (R := ℂ))) cubicPoly := h
  rw [aeval_cubicPoly, aeval_X] at he
  change levelChartRingMap (cubicOnChart 2) * 1 ^ 3 = triplePoly - 1 ^ 3 at he
  simpa using he

private theorem levelChartPoint_mem_residueSet (p : scalingPlane.scheme) :
    levelChartPoint.hom p ∈ residueSet ↔ p ∈ levelSet := by
  change planeChart 2 (PrimeSpectrum.comap levelChartRingMap p) ∈ residueSet ↔ _
  rw [planeChart_mem_residueSet]
  change levelChartRingMap (cubicOnChart 2) ∈ (p : PrimeSpectrum AffinePlaneRing).asIdeal ↔ _
  rw [levelChartRingMap_cubic, levelSet, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  rfl

private theorem affineToPlane_point {R : Type} [CommRing R] [Algebra ℂ R] (x : scalingPlane.Points R) :
    x.hom ≫ levelChartPoint.hom =
      (planePoint (homogenizeTuple (affinePointsEquiv scalingWeight R x)) 2 (homogenizeTuple_unit _)).hom := by
  let a := affinePointsEquiv scalingWeight R x
  have hx : Spec.map (CommRingCat.ofHom (aeval (R := ℂ) a).toRingHom) = x.hom :=
    congrArg Object.Points.hom ((affinePointsEquiv scalingWeight R).symm_apply_apply x)
  rw [← hx]
  change (levelChartPoint.baseChange (aeval (R := ℂ) a)).hom = _
  rw [levelChartPoint, planePoint_baseChange]
  congr 2
  funext j
  fin_cases j <;> simp [homogenizeTuple, a]

private def affineToPlane : Morphism scalingPlane weightedPlane where
  hom := levelChartPoint.hom
  overC := by
    rw [levelChartPoint.overC]
    rfl
  equivariant η := by
    let u : scalingPlane.Points AffinePlaneRing := ⟨𝟙 _, Category.id_comp _⟩
    have hu : u.hom ≫ levelChartPoint.hom = levelChartPoint.hom := Category.id_comp _
    have he := affineToPlane_point (pointAction η u)
    have hh := congrArg Object.Points.hom
      (planePoint_action η (homogenizeTuple (affinePointsEquiv scalingWeight AffinePlaneRing u)) 2 (homogenizeTuple_unit _))
    have ht : homogenizeTuple (affinePointsEquiv scalingWeight AffinePlaneRing (pointAction η u)) =
          ![algebraMap ℂ AffinePlaneRing (η.val 3 : ℂˣ) *
            affinePointsEquiv scalingWeight AffinePlaneRing u 0,
            algebraMap ℂ AffinePlaneRing (η.val 3 : ℂˣ) *
            affinePointsEquiv scalingWeight AffinePlaneRing u 1, 1] := by
      funext j
      fin_cases j
      · simpa [homogenizeTuple] using affinePointsEquiv_action (q := scalingWeight) 3 (fun _ => 1) (fun _ => rfl) η u 0
      · simpa [homogenizeTuple] using affinePointsEquiv_action (q := scalingWeight) 3 (fun _ => 1) (fun _ => rfl) η u 1
      · rfl
    calc
      _ = (pointAction η u).hom ≫ levelChartPoint.hom := by simp [pointAction, u]
      _ = _ := he
      _ = (pointAction η
          (planePoint (homogenizeTuple (affinePointsEquiv scalingWeight AffinePlaneRing u)) 2 (homogenizeTuple_unit _))).hom := by
        refine (congrArg Object.Points.hom ?_).trans hh.symm
        apply (planePoint_eq_iff _ _ _ _ _ _).mpr
        refine ⟨1, fun j => ?_⟩
        simpa [homogenizeTuple] using congrFun ht.symm j
      _ = _ := by
        change (planePoint _ _ _).hom ≫ (weightedPlane.action η).asIso.hom = _
        rw [← affineToPlane_point u, hu]

private def levelPlaneInclusion : Morphism levelCurve weightedPlane := affineToPlane.comp levelInclusion

private instance levelPlaneInclusion_isImmersion : IsImmersion levelPlaneInclusion.hom :=
  inferInstanceAs (IsImmersion (levelInclusion.hom ≫ levelChartPoint.hom))

private theorem levelPlaneInclusion_range : Set.range levelPlaneInclusion.hom = Set.range (residueChart 2) := by
  rw [residueChart_range]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(levelChartPoint_mem_residueSet _).mpr (levelInclusion_range ▸ Set.mem_range_self y),
      levelChartPoint_range ▸ Set.mem_range_self _⟩
  · rintro ⟨hx, hi⟩
    obtain ⟨p, rfl⟩ := levelChartPoint_range.symm ▸ hi
    obtain ⟨y, rfl⟩ := levelInclusion_range.symm ▸ (levelChartPoint_mem_residueSet p).mp hx
    exact ⟨y, rfl⟩

private theorem levelPlaneInclusion_subset : Set.range levelPlaneInclusion.hom ⊆ residueSet := by
  rw [levelPlaneInclusion_range, residueChart_range]
  exact Set.inter_subset_left

/-- Embed the affine level curve in the cubic by `(X, Y) ↦ [X : Y : 1]`. -/
def levelToResidue : Morphism levelCurve residueCurve :=
  residueLift levelPlaneInclusion levelPlaneInclusion_subset

private theorem levelToResidue_fac :
    levelToResidue.hom ≫ residueInclusion.hom = levelPlaneInclusion.hom :=
  residueLift_fac _ levelPlaneInclusion_subset

private def levelOpenIso : levelCurve.scheme ≅ (residueOpen 2).toScheme :=
  reducedImmersionIso levelPlaneInclusion.hom ((residueOpen 2).ι ≫ residueInclusion.hom)
    (levelPlaneInclusion_range.trans (residueOpen_range 2).symm)

private theorem levelToResidue_eq :
    levelToResidue.hom = levelOpenIso.hom ≫ (residueOpen 2).ι := by
  apply (cancel_mono residueInclusion.hom).mp
  rw [levelToResidue_fac, Category.assoc]
  exact (reducedImmersionIso_fac _ _ (levelPlaneInclusion_range.trans (residueOpen_range 2).symm)).symm

instance levelToResidue_isOpenImmersion : IsOpenImmersion levelToResidue.hom := by
  rw [levelToResidue_eq]
  infer_instance

theorem levelToResidue_range : Set.range levelToResidue.hom = (residueOpen 2 : Set residueCurve.scheme) := by
  rw [levelToResidue_eq]
  change Set.range ((residueOpen 2).ι ∘ levelOpenIso.hom) = _
  rw [Set.range_comp, levelOpenIso.hom.surjective.range_eq, Set.image_univ, Scheme.Opens.range_ι]

theorem levelToResidue_point {R : Type} [CommRing R] [Algebra ℂ R] (x : levelCurve.Points R) :
    let a := affinePointsEquiv scalingWeight R (x.map levelInclusion)
    (x.map levelToResidue).map residueInclusion = planePoint ![a 0, a 1, 1] 2 isUnit_one := by
  apply Object.Points.ext
  change (x.hom ≫ levelToResidue.hom) ≫ residueInclusion.hom = _
  rw [Category.assoc, levelToResidue_fac]
  change x.hom ≫ levelInclusion.hom ≫ levelChartPoint.hom = _
  rw [← Category.assoc]
  exact affineToPlane_point (x.map levelInclusion)

/-! ### Smoothness on the charts where `X` or `Y` is nonzero -/

section Smoothness

open scoped Polynomial
open Polynomial

private abbrev ResidueLine := ℂ[X]

/-- The equation on either of the charts where `X` or `Y` is invertible, regarded as monic in `q`. -/
private def residuePolynomialQ : ResidueLine[X] :=
  Polynomial.X ^ 3 - Polynomial.C ((Polynomial.X : ResidueLine) * (1 + Polynomial.X))

/-- The same equation regarded as monic in `u`. -/
private def residuePolynomialU : ResidueLine[X] :=
  Polynomial.X ^ 2 + Polynomial.X - Polynomial.C ((Polynomial.X : ResidueLine) ^ 3)

private theorem residuePolynomialQ_monic : residuePolynomialQ.Monic :=
  monic_X_pow_sub_C _ (by decide)

private theorem residuePolynomialU_monic : residuePolynomialU.Monic := by
  unfold residuePolynomialU
  rw [add_sub_assoc]
  apply monic_X_pow_add
  exact (degree_X_sub_C_le _).trans_lt (by norm_num)

private def residueEtalePair (f : ResidueLine[X]) (hf : f.Monic) : StandardEtalePair ResidueLine where
  f := f
  monic_f := hf
  g := f.derivative
  cond := ⟨1, 0, 1, by rw [mul_one, mul_zero, add_zero, pow_one]⟩

private abbrev ResidueAffineRing := AdjoinRoot residuePolynomialQ
private abbrev residueU : ResidueAffineRing := AdjoinRoot.of _ (Polynomial.X : ResidueLine)
private abbrev residueQ : ResidueAffineRing := AdjoinRoot.root _

private theorem residueAffineRelation : residueQ ^ 3 = residueU * (1 + residueU) := by
  apply sub_eq_zero.mp
  change AdjoinRoot.mk residuePolynomialQ Polynomial.X ^ 3 -
    AdjoinRoot.mk residuePolynomialQ (Polynomial.C Polynomial.X) * (1 + AdjoinRoot.mk residuePolynomialQ (Polynomial.C Polynomial.X)) = 0
  rw [← map_one (AdjoinRoot.mk residuePolynomialQ), ← map_add, ← map_mul, ← map_pow, ← map_sub,
    ← map_one (Polynomial.C : ResidueLine →+* ResidueLine[X]), ← map_add, ← map_mul]
  exact AdjoinRoot.mk_self (f := residuePolynomialQ)

private theorem residueAffineRing_isReduced : _root_.IsReduced ResidueAffineRing := by
  let I : Ideal ResidueLine := Ideal.span {Polynomial.X}
  have hI : I.IsPrime := Ideal.isPrime_span_singleton_of_prime prime_X
  have hdeg : residuePolynomialQ.natDegree = 3 := natDegree_X_pow_sub_C
  have hE : residuePolynomialQ.IsEisensteinAt I := by
    refine residuePolynomialQ_monic.isEisensteinAt_of_mem_of_notMem hI.ne_top ?_ ?_
    · intro n hn
      have hn3 : n ≠ 3 := ne_of_lt (hdeg ▸ hn)
      by_cases hn0 : n = 0
      · subst n
        rw [residuePolynomialQ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right hn3, coeff_C_zero, zero_sub]
        exact I.neg_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
      · rw [residuePolynomialQ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right hn3,
          Polynomial.coeff_C, ite_eq_right hn0, sub_zero]
        exact I.zero_mem
    · rw [residuePolynomialQ, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right (by decide : (0 : ℕ) ≠ 3), coeff_C_zero, zero_sub, Ideal.neg_mem_iff,
        show I ^ 2 = Ideal.span ({(Polynomial.X : ResidueLine) ^ 2} : Set _) by simp [I, Ideal.span_singleton_pow]]
      rw [Ideal.mem_span_singleton]
      intro h
      obtain ⟨p, hp⟩ := h
      have hc := congrArg (fun f : ResidueLine => f.coeff 1) hp
      simp [mul_add, coeff_X_pow_mul'] at hc
  have hprime : Prime residuePolynomialQ :=
    (hE.irreducible hI residuePolynomialQ_monic.isPrimitive (hdeg.symm ▸ (by decide : 0 < 3))).prime
  let hP := Ideal.isPrime_span_singleton_of_prime hprime
  have : IsDomain ResidueAffineRing := (Ideal.Quotient.isDomain_iff_prime _).mpr hP
  exact isReduced_of_noZeroDivisors

private def residueSwapPolynomial : ResidueLine[X] ≃ₐ[ℂ] ResidueLine[X] :=
  (Bivariate.equivMvPolynomial ℂ).trans <|
    (MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).trans (Bivariate.equivMvPolynomial ℂ).symm

private theorem residueSwapPolynomial_X : residueSwapPolynomial Polynomial.X = Polynomial.C (Polynomial.X : ResidueLine) := by
  apply (Bivariate.equivMvPolynomial ℂ).injective
  simp [residueSwapPolynomial, MvPolynomial.renameEquiv_apply]

private theorem residueSwapPolynomial_C_X : residueSwapPolynomial (Polynomial.C (Polynomial.X : ResidueLine)) = Polynomial.X := by
  apply (Bivariate.equivMvPolynomial ℂ).injective
  simp [residueSwapPolynomial, MvPolynomial.renameEquiv_apply]

private theorem residueSwapPolynomial_residuePolynomialQ :
    residueSwapPolynomial residuePolynomialQ = -residuePolynomialU := by
  rw [residuePolynomialQ, residuePolynomialU, map_sub, map_pow, residueSwapPolynomial_X]
  simp only [map_mul, map_add, map_one, residueSwapPolynomial_C_X, map_pow]
  ring

private def residueSwapQuotient : ResidueAffineRing ≃ₐ[ℂ] AdjoinRoot residuePolynomialU :=
  Ideal.quotientEquivAlg _ _ residueSwapPolynomial (by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {residuePolynomialU} = Ideal.span {residueSwapPolynomial residuePolynomialQ}
    rw [residueSwapPolynomial_residuePolynomialQ, Ideal.span_singleton_neg])

private theorem residueSwapQuotient_mk (p : ResidueLine[X]) :
    residueSwapQuotient (AdjoinRoot.mk residuePolynomialQ p) =
      AdjoinRoot.mk residuePolynomialU (residueSwapPolynomial p) :=
  rfl

private abbrev residueJacobianQ : ResidueAffineRing :=
  AdjoinRoot.mk _ residuePolynomialQ.derivative

private abbrev residueJacobianU : ResidueAffineRing :=
  residueSwapQuotient.symm (AdjoinRoot.mk residuePolynomialU residuePolynomialU.derivative)

private theorem residueJacobianQ_eq : residueJacobianQ = 3 * residueQ ^ 2 := by
  have hd : residuePolynomialQ.derivative = 3 * Polynomial.X ^ 2 := by
    rw [residuePolynomialQ, derivative_sub, derivative_C, sub_zero, derivative_X_pow]
    norm_num [Polynomial.C_ofNat]
  change AdjoinRoot.mk residuePolynomialQ _ = 3 * AdjoinRoot.mk residuePolynomialQ Polynomial.X ^ 2
  rw [hd, map_mul, map_pow, map_ofNat]

private theorem residueJacobianU_eq : residueJacobianU = 1 + 2 * residueU := by
  apply residueSwapQuotient.injective
  rw [AlgEquiv.apply_symm_apply]
  change AdjoinRoot.mk _ (derivative residuePolynomialU) = residueSwapQuotient (AdjoinRoot.mk _ (1 + 2 * Polynomial.C Polynomial.X))
  rw [residueSwapQuotient_mk, map_add, map_one, map_mul, map_ofNat, residueSwapPolynomial_C_X]
  congr 1
  rw [residuePolynomialU, derivative_sub, derivative_C, sub_zero, derivative_add, derivative_X_pow, derivative_X]
  norm_num [Polynomial.C_ofNat]
  ring

/-- The partial derivatives generate the unit ideal, using `(1 + 2u)² - 4q³ = 1`. -/
private theorem residueJacobians_span : Ideal.span {residueJacobianQ, residueJacobianU} = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  let I : Ideal ResidueAffineRing := Ideal.span {residueJacobianQ, residueJacobianU}
  have hQ : residueJacobianQ ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hU : residueJacobianU ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have h3 : IsUnit (3 : ResidueAffineRing) := by
    rw [← map_ofNat (algebraMap ℂ ResidueAffineRing) 3]
    exact (show (3 : ℂ) ≠ 0 by norm_num).isUnit.map _
  have hq : residueQ ^ 3 ∈ I := by
    rw [residueJacobianQ_eq] at hQ
    have hq2 : residueQ ^ 2 ∈ I := (I.unit_mul_mem_iff_mem h3).mp hQ
    rw [pow_succ]
    exact I.mul_mem_right _ hq2
  have h4 : (4 : ResidueAffineRing) * residueQ ^ 3 ∈ I := I.mul_mem_left _ hq
  have hh : residueJacobianU * residueJacobianU ∈ I := I.mul_mem_left _ hU
  have h : residueJacobianU * residueJacobianU - 4 * residueQ ^ 3 = 1 := by
    rw [residueJacobianU_eq, residueAffineRelation]
    ring
  exact h ▸ I.sub_mem hh h4

private theorem residueLine_standardSmooth : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ ResidueLine := by
  let h : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ (MvPolynomial (Fin 1) ℂ) := inferInstance
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1))

private theorem residueEtale_standardSmooth (P : StandardEtalePair ResidueLine) :
    Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ
      (Localization.Away (AdjoinRoot.mk P.f P.g)) := by
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ ResidueLine := residueLine_standardSmooth
  let : Algebra.Etale ResidueLine (Localization.Away (AdjoinRoot.mk P.f P.g)) :=
    Algebra.Etale.of_equiv P.equivAwayAdjoinRoot
  let : Algebra.IsStandardSmoothOfRelativeDimension 0 ResidueLine
      (Localization.Away (AdjoinRoot.mk P.f P.g)) :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  exact Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 ℂ ResidueLine _

private theorem residueAffineRing_smooth : SmoothOfRelativeDimension 1
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ ResidueAffineRing))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  change RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap ℂ ResidueAffineRing)
  refine ⟨{residueJacobianQ, residueJacobianU}, residueJacobians_span, ?_⟩
  intro t ht
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  rcases ht with rfl | ht
  · exact residueEtale_standardSmooth (residueEtalePair _ residuePolynomialQ_monic)
  · have ht' : t = residueJacobianU := ht
    subst t
    let e : Localization.Away residueJacobianU ≃ₐ[ℂ]
        Localization.Away (AdjoinRoot.mk residuePolynomialU residuePolynomialU.derivative) :=
      IsLocalization.algEquivOfAlgEquiv _ _ residueSwapQuotient
        (by rw [Submonoid.map_powers, show residueSwapQuotient residueJacobianU = _ from
          residueSwapQuotient.apply_symm_apply _])
    let : Algebra.IsStandardSmoothOfRelativeDimension 1 ℂ
        (Localization.Away (AdjoinRoot.mk residuePolynomialU residuePolynomialU.derivative)) :=
      residueEtale_standardSmooth (residueEtalePair _ residuePolynomialU_monic)
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 e.symm

/-- With `X` or `Y` as pivot, `u` is the ratio of the other coordinate to the pivot and `q` is the ratio of `Z` to the pivot. -/
private def residueChartPolynomial (i : Fin 3) : ResidueLine[X] ≃+* Away planeGrading (MvPolynomial.X i) :=
  ((Bivariate.equivMvPolynomial ℂ).trans (MvPolynomial.renameEquiv ℂ (finSuccAboveEquiv i))).toRingEquiv.trans
    (planeChartEquiv i)

private theorem residueChartPolynomial_X (i : Fin 3) :
    residueChartPolynomial i Polynomial.X = planeCoordinate i ((finSuccAboveEquiv i) 1).1 := by
  change planeChartEquiv i (MvPolynomial.renameEquiv ℂ (finSuccAboveEquiv i) (Bivariate.equivMvPolynomial ℂ Polynomial.X)) = _
  rw [Bivariate.equivMvPolynomial_X, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, planeChartEquiv_X]

private theorem residueChartPolynomial_C_X (i : Fin 3) :
    residueChartPolynomial i (Polynomial.C (Polynomial.X : ResidueLine)) = planeCoordinate i ((finSuccAboveEquiv i) 0).1 := by
  change planeChartEquiv i (MvPolynomial.renameEquiv ℂ (finSuccAboveEquiv i) (Bivariate.equivMvPolynomial ℂ (Polynomial.C Polynomial.X))) = _
  rw [Bivariate.equivMvPolynomial_C_X, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, planeChartEquiv_X]

private theorem residueChartPolynomial_map (i : Fin 3) (hi : i ≠ 2) :
    residueChartPolynomial i residuePolynomialQ = -cubicOnChart i := by
  simp only [residuePolynomialQ, map_sub, map_pow, map_mul, map_add, map_one, residueChartPolynomial_X,
    residueChartPolynomial_C_X]
  have h : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
  rcases h with rfl | rfl
  · change planeCoordinate 0 2 ^ 3 - planeCoordinate 0 1 * (1 + planeCoordinate 0 1) = _
    rw [cubicOnChart_eq, planeCoordinate_self]
    ring
  · change planeCoordinate 1 2 ^ 3 - planeCoordinate 1 0 * (1 + planeCoordinate 1 0) = _
    rw [cubicOnChart_eq, planeCoordinate_self]
    ring

private def residueAffineChartEquiv (i : Fin 3) (hi : i ≠ 2) : ResidueAffineRing ≃+* cubicChartRing i :=
  Ideal.quotientEquiv _ _ (residueChartPolynomial i) (by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {cubicOnChart i} = Ideal.span {residueChartPolynomial i residuePolynomialQ}
    rw [residueChartPolynomial_map i hi, Ideal.span_singleton_neg])

private theorem residueAffineChartEquiv_algebraMap (i : Fin 3) (hi : i ≠ 2) (c : ℂ) :
    residueAffineChartEquiv i hi (algebraMap ℂ ResidueAffineRing c) =
      Ideal.Quotient.mk _ (planeChartConstant i c) := by
  change Ideal.Quotient.mk _ (residueChartPolynomial i (Polynomial.C (Polynomial.C c))) = _
  congr 1
  change planeChartEquiv i (MvPolynomial.renameEquiv ℂ (finSuccAboveEquiv i) (Bivariate.equivMvPolynomial ℂ (Polynomial.C (Polynomial.C c)))) = _
  rw [Bivariate.equivMvPolynomial_C_C, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C, planeChartEquiv_C]

/-- The affine equation on either of the first two charts already defines a reduced scheme. -/
private theorem residueChart_isReduced (i : Fin 3) (hi : i ≠ 2) : _root_.IsReduced (cubicChartRing i) := by
  have := residueAffineRing_isReduced
  exact isReduced_of_injective (residueAffineChartEquiv i hi).symm.toRingHom (residueAffineChartEquiv i hi).symm.injective

/-- The affine equation presents the open subscheme of the reduced cubic on the first two charts. -/
private def residueOpenIso (i : Fin 3) (hi : i ≠ 2) : Spec (.of (cubicChartRing i)) ≅ (residueOpen i) := by
  have := residueChart_isReduced i hi
  exact reducedImmersionIso (residueChart i) ((residueOpen i).ι ≫ residueInclusion.hom) (residueOpen_range i).symm

private theorem residueOpenIso_fac (i : Fin 3) (hi : i ≠ 2) :
    (residueOpenIso i hi).hom ≫ ((residueOpen i).ι ≫ residueInclusion.hom) = residueChart i := by
  have := residueChart_isReduced i hi
  exact reducedImmersionIso_fac (residueChart i) ((residueOpen i).ι ≫ residueInclusion.hom) (residueOpen_range i).symm

/-- The first two standard charts cover the cubic, since `X=Y=0` would force `Z=0`. -/
private theorem residueOpen_exists (x : residueCurve.scheme) : ∃ i : Fin 3, i ≠ 2 ∧ x ∈ residueOpen i := by
  by_cases h0 : x ∈ residueOpen 0
  · exact ⟨0, by decide, h0⟩
  by_cases h1 : x ∈ residueOpen 1
  · exact ⟨1, by decide, h1⟩
  let y : ProjectiveSpectrum planeGrading := residueInclusion.hom x
  let I := y.asHomogeneousIdeal.toIdeal
  have hX : MvPolynomial.X 0 ∈ I := Classical.not_not.mp h0
  have hY : MvPolynomial.X 1 ∈ I := Classical.not_not.mp h1
  have hC : cubicPoly ∈ I := (show residueInclusion.hom x ∈ residueSet from
    residueInclusion_range ▸ Set.mem_range_self x)
  have hZ : MvPolynomial.X 2 ∈ I := by
    apply y.isPrime.mem_of_pow_mem 3
    rw [show MvPolynomial.X (R := ℂ) (2 : Fin 3) ^ 3 =
      MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1) - cubicPoly by
      unfold cubicPoly
      ring]
    exact I.sub_mem (I.mul_mem_right _ (I.mul_mem_right _ hX)) hC
  have hy : (y : Proj planeGrading) ∈ ⨆ i : Fin 3, planeCoordinateOpen i := planeBasicOpenCover.symm ▸ trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  change MvPolynomial.X i ∉ I at hi
  exact False.elim (hi (by fin_cases i <;> assumption))

private theorem residueChart_smooth (i : Fin 3) (hi : i ≠ 2) :
    SmoothOfRelativeDimension 1 (residueChart i ≫ weightedPlane.toC) := by
  rw [residueChart, Category.assoc]
  change SmoothOfRelativeDimension 1 (chartQuotientMap i _ ≫ planeChart i ≫ planeToC)
  rw [planeChart_toC]
  have h : (Ideal.Quotient.mk (Ideal.span {cubicOnChart i})).comp (planeChartConstant i) =
      (residueAffineChartEquiv i hi).toRingHom.comp (algebraMap ℂ ResidueAffineRing) :=
    RingHom.ext fun c => (residueAffineChartEquiv_algebraMap i hi c).symm
  rw [chartQuotientMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h, CommRingCat.ofHom_comp, Spec.map_comp]
  change SmoothOfRelativeDimension 1 (Spec.map (residueAffineChartEquiv i hi).toCommRingCatIso.hom ≫ _)
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1)]
  exact residueAffineRing_smooth

instance residueCurve_smooth : SmoothOfRelativeDimension 1 residueCurve.toC := by
  have hcover : (⨆ i : {i : Fin 3 // i ≠ 2}, residueOpen i.1) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi, hx⟩ := residueOpen_exists x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hx⟩
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension 1) _ hcover]
  rintro ⟨i, hi⟩
  have he : (residueOpenIso i hi).hom ≫ (residueOpen i).ι ≫ residueCurve.toC =
      residueChart i ≫ weightedPlane.toC := by
    rw [← residueInclusion.overC, ← Category.assoc (residueOpen i).ι, ← Category.assoc, residueOpenIso_fac]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension 1)
    (residueOpenIso i hi).hom ((residueOpen i).ι ≫ residueCurve.toC)).mp
      (he.symm ▸ residueChart_smooth i hi)

end Smoothness

instance levelCurve_smooth : SmoothOfRelativeDimension 1 levelCurve.toC := by
  rw [← levelToResidue.overC]
  exact IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) residueCurve_smooth levelToResidue.hom

/-! ### The three points at infinity -/

/-- The homogeneous coordinates of the points at infinity. -/
def infinityVector : Fin 3 → Fin 3 → ℂ := ![![1, 0, 0], ![0, 1, 0], ![1, -1, 0]]

/-- A unit coordinate in each of the chosen representatives. -/
def infinityPivot : Fin 3 → Fin 3 := ![0, 1, 0]

private theorem infinityPivot_unit (k : Fin 3) : IsUnit (infinityVector k (infinityPivot k)) := by
  fin_cases k <;> exact isUnit_one

private theorem infinityVector_equation (k : Fin 3) :
    infinityVector k 0 * infinityVector k 1 * (infinityVector k 0 + infinityVector k 1) = infinityVector k 2 ^ 3 := by
  fin_cases k <;> norm_num [infinityVector]

private def infinityPlanePoint (k : Fin 3) : weightedPlane.Points ℂ :=
  planePoint (infinityVector k) (infinityPivot k) (infinityPivot_unit k)

private theorem infinityPlanePoint_fixed (η : CompatibleRoots ℂ) (k : Fin 3) :
    pointAction η (infinityPlanePoint k) = infinityPlanePoint k := by
  symm
  rw [infinityPlanePoint, planePoint_action]
  apply (planePoint_eq_iff _ _ _ _ _ _).mpr
  refine ⟨η.val 3, fun j => ?_⟩
  fin_cases j
  · simp
  · simp
  · fin_cases k <;> simp [infinityVector]

private def infinityPlaneMorphism (k : Fin 3) : Morphism pt weightedPlane where
  hom := (infinityPlanePoint k).hom
  overC := (infinityPlanePoint k).overC
  equivariant η := by
    rw [pt_trivial]
    change (𝟙 _) ≫ (infinityPlanePoint k).hom = (pointAction η (infinityPlanePoint k)).hom
    rw [Category.id_comp]
    exact (congrArg Object.Points.hom (infinityPlanePoint_fixed η k)).symm

private theorem infinityPlaneMorphism_range (k : Fin 3) : Set.range (infinityPlaneMorphism k).hom ⊆ residueSet :=
  range_planePoint_subset_residueSet (infinityVector k) (infinityPivot k) (infinityPivot_unit k) (infinityVector_equation k)

/-- The corresponding equivariant inclusion of a point into the curve. -/
def infinityPoint (k : Fin 3) : Morphism pt residueCurve :=
  residueLift (infinityPlaneMorphism k) (infinityPlaneMorphism_range k)

instance infinityPoint_isClosedImmersion (k : Fin 3) : IsClosedImmersion (infinityPoint k).hom := by
  let : IsClosedImmersion ((infinityPoint k).hom ≫ residueCurve.toC) := by
    rw [(infinityPoint k).overC]
    infer_instance
  exact IsClosedImmersion.of_comp _ residueCurve.toC

/-- The points at infinity have coordinates `[1:0:0]`, `[0:1:0]`, and `[1:-1:0]`. -/
theorem infinityPoint_coords (k : Fin 3) :
    (⟨(infinityPoint k).hom, (infinityPoint k).overC⟩ : residueCurve.Points ℂ).map residueInclusion =
      planePoint (infinityVector k) (infinityPivot k) (infinityPivot_unit k) := by
  apply Object.Points.ext
  change (infinityPoint k).hom ≫ residueInclusion.hom = (infinityPlaneMorphism k).hom
  exact residueLift_fac (infinityPlaneMorphism k) (infinityPlaneMorphism_range k)

private def infinityImage (k : Fin 3) : residueCurve.scheme := (infinityPoint k).hom (IsLocalRing.closedPoint ℂ)

private theorem infinityPoint_range (k : Fin 3) : Set.range (infinityPoint k).hom = {infinityImage k} := by
  have : Subsingleton pt.scheme := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact congrArg (infinityPoint k).hom (Subsingleton.elim p (IsLocalRing.closedPoint ℂ))
  · rintro rfl
    exact Set.mem_range_self _

private theorem planePoint_closedPoint_mem {F : Type} [Field F] [Algebra ℂ F]
    (v : Fin 3 → F) (i j : Fin 3) (hi : IsUnit (v i)) :
    (planePoint v i hi).hom (IsLocalRing.closedPoint F) ∈ planeCoordinateOpen j ↔ IsUnit (v j) := by
  rw [← planePoint_in_chart_iff v i j hi]
  refine ⟨fun hx => ?_, fun hx => hx (Set.mem_range_self _)⟩
  rintro _ ⟨p, rfl⟩
  rwa [Subsingleton.elim p (IsLocalRing.closedPoint F)]

private theorem infinityImage_mem_iff (k j : Fin 3) :
    infinityImage k ∈ residueOpen j ↔ IsUnit (infinityVector k j) := by
  have he := congrArg Object.Points.hom (infinityPoint_coords k)
  change (infinityPoint k).hom ≫ residueInclusion.hom = _ at he
  change ((infinityPoint k).hom ≫ residueInclusion.hom) (IsLocalRing.closedPoint ℂ) ∈ planeCoordinateOpen j ↔ _
  rw [he]
  exact planePoint_closedPoint_mem (infinityVector k) (infinityPivot k) j (infinityPivot_unit k)

private theorem infinityImage_injective : Function.Injective infinityImage := by
  intro k l h
  have h0 : IsUnit (infinityVector k 0) ↔ IsUnit (infinityVector l 0) := by
    rw [← infinityImage_mem_iff, ← infinityImage_mem_iff, h]
  have h1 : IsUnit (infinityVector k 1) ↔ IsUnit (infinityVector l 1) := by
    rw [← infinityImage_mem_iff, ← infinityImage_mem_iff, h]
  fin_cases k <;> fin_cases l <;> simp_all [infinityVector]

/-- The three points at infinity are distinct. -/
theorem infinityPoint_injective : Function.Injective infinityPoint := by
  intro k l hk
  apply infinityImage_injective
  exact congrArg (fun f : Morphism pt residueCurve => f.hom (IsLocalRing.closedPoint ℂ)) hk

/-- The three closed point images are pairwise disjoint. -/
theorem infinityPoint_ranges_disjoint {k l : Fin 3} (h : k ≠ l) :
    Disjoint (Set.range (infinityPoint k).hom) (Set.range (infinityPoint l).hom) := by
  rw [infinityPoint_range, infinityPoint_range]
  exact Set.disjoint_singleton.mpr (fun he => h (infinityImage_injective he))

private theorem infinityVector_classify {F : Type} [Field F] [Algebra ℂ F]
    (v : Fin 3 → F) (i : Fin 3) (hi : IsUnit (v i)) (hz : v 2 = 0)
    (hxy : v 0 * v 1 * (v 0 + v 1) = 0) :
    ∃ (k : Fin 3) (u : Fˣ), ∀ j, v j = u * algebraMap ℂ F (infinityVector k j) := by
  have hu : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h
    fin_cases i
    · exact (isUnit_iff_ne_zero.mp hi) h.1
    · exact (isUnit_iff_ne_zero.mp hi) h.2
    · exact (isUnit_iff_ne_zero.mp hi) hz
  have hcases : v 0 = 0 ∨ v 1 = 0 ∨ v 0 + v 1 = 0 := by
    simpa only [mul_eq_zero, or_assoc] using hxy
  rcases hcases with h0 | h1 | h01
  · let a := isUnit_iff_ne_zero.mpr (hu.resolve_left fun h => h h0)
    refine ⟨1, a.unit, fun j => ?_⟩
    fin_cases j <;> simp [infinityVector, hz, h0]
  · let a := isUnit_iff_ne_zero.mpr (hu.resolve_right fun h => h h1)
    refine ⟨0, a.unit, fun j => ?_⟩
    fin_cases j <;> simp [infinityVector, hz, h1]
  · have h1 : v 1 = -v 0 := by linear_combination h01
    have h0 : v 0 ≠ 0 := by
      intro h
      rw [h, neg_zero] at h1
      exact (hu.resolve_left fun hn => hn h) h1
    let a := isUnit_iff_ne_zero.mpr h0
    refine ⟨2, a.unit, fun j => ?_⟩
    fin_cases j <;> simp [infinityVector, hz, h1]

/-- The missing points in the affine chart are exactly the three points at infinity. -/
theorem range_levelToResidue_compl :
    (Set.range levelToResidue.hom)ᶜ = ⋃ k, Set.range (infinityPoint k).hom := by
  ext x
  constructor
  · intro hx
    let F : Type := residueCurve.scheme.residueField x
    let s : Spec (.of F) ⟶ residueCurve.scheme := residueCurve.scheme.fromSpecResidueField x
    let : Algebra ℂ F := (Spec.preimage (s ≫ residueCurve.toC)).hom.toAlgebra
    let p : residueCurve.Points F := ⟨s, (Spec.map_preimage _).symm⟩
    have hp : p.hom (IsLocalRing.closedPoint F) = x := Scheme.fromSpecResidueField_apply _ _
    obtain ⟨v, i, hi, hv⟩ := exists_planePoint (p.map residueInclusion)
    have hz : v 2 = 0 := by
      by_contra hn
      apply hx
      rw [levelToResidue_range]
      change residueInclusion.hom x ∈ planeCoordinateOpen 2
      rw [← hp]
      change (p.map residueInclusion).hom (IsLocalRing.closedPoint F) ∈ planeCoordinateOpen 2
      rw [hv, planePoint_closedPoint_mem]
      exact isUnit_iff_ne_zero.mpr hn
    have he := residueCurve_equation p hv
    rw [hz, zero_pow (by decide : 3 ≠ 0)] at he
    obtain ⟨k, u, hu⟩ := infinityVector_classify v i hi hz he
    let φ : ℂ →ₐ[ℂ] F := Algebra.ofId ℂ F
    let q : residueCurve.Points ℂ := ⟨(infinityPoint k).hom, (infinityPoint k).overC⟩
    have hq : (q.baseChange φ).map residueInclusion = p.map residueInclusion := by
      rw [← Object.Points.map_baseChange, infinityPoint_coords k, hv, planePoint_baseChange]
      exact (planePoint_eq_iff _ _ _ _ _ _).mpr ⟨u, hu⟩
    have heq : (q.baseChange φ).hom = p.hom :=
      (cancel_mono residueInclusion.hom).mp (congrArg Object.Points.hom hq)
    refine Set.mem_iUnion.mpr ⟨k, ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) (IsLocalRing.closedPoint F), ?_⟩⟩
    exact (congrArg (fun g : Spec (.of F) ⟶ residueCurve.scheme => g (IsLocalRing.closedPoint F)) heq).trans hp
  · intro hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    rw [infinityPoint_range] at hk
    have he : x = infinityImage k := hk
    rw [he, Set.mem_compl_iff, levelToResidue_range]
    change ¬ (infinityImage k ∈ residueOpen 2)
    rw [infinityImage_mem_iff]
    fin_cases k <;> simp [infinityVector]

/-- The affine part is indexed by `none` and the points at infinity by `some k`. -/
def residuePiece : Option (Fin 3) → Object
  | none => levelCurve
  | some _ => pt

def residuePieceInclusion : (k : Option (Fin 3)) → Morphism (residuePiece k) residueCurve
  | none => levelToResidue
  | some k => infinityPoint k

instance residuePieceInclusion_isImmersion (k : Option (Fin 3)) : IsImmersion (residuePieceInclusion k).hom := by
  cases k with
  | none => exact inferInstanceAs (IsImmersion levelToResidue.hom)
  | some k => exact inferInstanceAs (IsImmersion (infinityPoint k).hom)

/-- Each point of the projective cubic belongs to a unique piece of the four-piece partition. -/
theorem residueCurve_partition (x : residueCurve.scheme) :
    ∃! k : Option (Fin 3), x ∈ Set.range (residuePieceInclusion k).hom := by
  by_cases hx : x ∈ Set.range levelToResidue.hom
  · refine ⟨none, hx, ?_⟩
    rintro (_ | k) hk
    · rfl
    · have h : x ∈ ⋃ j, Set.range (infinityPoint j).hom := Set.mem_iUnion.mpr ⟨k, hk⟩
      rw [← range_levelToResidue_compl] at h
      exact (h hx).elim
  · have h : x ∈ ⋃ j, Set.range (infinityPoint j).hom := range_levelToResidue_compl ▸ hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
    refine ⟨some k, hk, ?_⟩
    rintro (_ | l) hl
    · exact (hx hl).elim
    · congr 1
      by_contra hn
      exact Set.disjoint_left.mp (infinityPoint_ranges_disjoint hn) hl hk

/-- The projective residue curve has the class of the affine level curve plus three points. -/
theorem objectClass_residueCurve : objectClass residueCurve = objectClass levelCurve + 3 := by
  rw [objectClass_finite_immersed_partition residueCurve residuePiece residuePieceInclusion residueCurve_partition,
    Fintype.sum_option]
  simp [residuePiece, objectClass_unit pt inferInstance]

end MotivicDuality.Section8
