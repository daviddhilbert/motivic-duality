import MotivicDualitySection3.SmoothProper
import FubiniTheorems.Corollaries.VarietyImmersionPartitions
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Projective spaces

Projective space with the trivial action is smooth of pure dimension `r` and proper, and its class is
`1 + L + ... + L ^ r`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev grading (σ : Type*) := homogeneousSubmodule σ ℂ

private def projectiveConstants (σ : Type*) : ℂ ≃+* grading σ 0 where
  toFun c := ⟨C c, isHomogeneous_C σ c⟩
  invFun p := p.1.coeff 0
  left_inv _ := coeff_zero_C _
  right_inv p := Subtype.ext (by
    change C (p.1.coeff 0) = p.1
    rw [← homogeneousComponent_zero]
    exact homogeneousComponent_eq_self p.2)
  map_mul' c d := Subtype.ext (map_mul C c d)
  map_add' c d := Subtype.ext (map_add C c d)

private abbrev Chart (σ : Type*) (i : σ) := Away (grading σ) (X i)

private def chartConstant {σ : Type*} (i : σ) : ℂ →+* Chart σ i :=
  (fromZeroRingHom (grading σ) (.powers (X i))).comp (projectiveConstants σ).toRingHom

/-- The ratio `X j / X i` on the standard chart `D₊(X i)`. -/
private def projectiveCoordinate {σ : Type*} (i j : σ) : Chart σ i :=
  Away.mk (grading σ) (isHomogeneous_X ℂ i) 1 (X j) (by simpa using isHomogeneous_X ℂ j)

private theorem projectiveCoordinate_self {σ : Type*} (i : σ) : projectiveCoordinate i i = 1 := by
  apply val_injective
  simp only [projectiveCoordinate, Away.val_mk, pow_one, val_one]
  have := Localization.mk_self (⟨X i, ⟨1, pow_one _⟩⟩ : Submonoid.powers (X (R := ℂ) i))
  exact this

private def chartMap {σ : Type*} (i : σ) : MvPolynomial {j : σ // j ≠ i} ℂ →+* Chart σ i :=
  eval₂Hom (chartConstant i) fun j => projectiveCoordinate i j.1

private theorem chartMap_X {σ : Type*} (i : σ) (j : {j : σ // j ≠ i}) :
    chartMap i (X j) = projectiveCoordinate i j.1 := eval₂Hom_X' _ _ _

/-- Dehomogenization sends the distinguished variable to one. -/
private def chartEvaluate {σ : Type*} (i : σ) : MvPolynomial σ ℂ →+*
    MvPolynomial {j : σ // j ≠ i} ℂ :=
  eval₂Hom C fun j => if h : j = i then 1 else X ⟨j, h⟩

private theorem chartEvaluate_self {σ : Type*} (i : σ) : chartEvaluate i (X i) = 1 := by
  simp [chartEvaluate]

private def chartReverse {σ : Type*} (i : σ) : Chart σ i →+* MvPolynomial {j : σ // j ≠ i} ℂ :=
  (Localization.awayLift (chartEvaluate i) (X i)
    (by rw [chartEvaluate_self]; exact isUnit_one)).comp (algebraMap (Chart σ i) _)

private theorem chartReverse_frac {σ : Type*} (i : σ) (n : ℕ) (p : MvPolynomial σ ℂ)
    (hp : p ∈ grading σ (n • (1 : ℕ))) :
    chartReverse i (Away.mk (grading σ) (isHomogeneous_X ℂ i) n p hp) = chartEvaluate i p := by
  change (Localization.awayLift (chartEvaluate i) (X i)
    (by rw [chartEvaluate_self]; exact isUnit_one))
    (Localization.mk p ⟨(X i) ^ n, ⟨n, rfl⟩⟩) = _
  simpa using Localization.awayLift_mk (chartEvaluate i) (X i) p 1
    (by simp [chartEvaluate_self]) n

private theorem chartReverse_chartMap {σ : Type*} (i : σ) :
    (chartReverse i).comp (chartMap i) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change chartReverse i (chartMap i (C c)) = C c
    rw [chartMap, eval₂Hom_C]
    change chartReverse i (Away.mk (grading σ) (isHomogeneous_X ℂ i) 0 (C c)
      (by simp)) = C c
    rw [chartReverse_frac]
    exact eval₂Hom_C _ _ _
  · intro j
    change chartReverse i (chartMap i (X j)) = X j
    rw [chartMap_X, projectiveCoordinate, chartReverse_frac]
    simp [chartEvaluate, j.2]

private theorem projectiveVariables_adjoin {σ : Type*} :
    Algebra.adjoin (grading σ 0) (Set.range (X : σ → MvPolynomial σ ℂ)) = ⊤ := by
  rw [← top_le_iff]
  intro p hp
  clear hp
  let S := Algebra.adjoin (grading σ 0) (Set.range (X : σ → MvPolynomial σ ℂ))
  change p ∈ S
  induction p using MvPolynomial.induction_on with
  | C c => exact S.algebraMap_mem (projectiveConstants σ c)
  | add p q hp hq => exact S.add_mem hp hq
  | mul_X p j hp => exact S.mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)

private theorem projectiveCoordinate_prod {σ : Type*} [Fintype σ] (i : σ) (a : σ → ℕ)
    (n : ℕ) (hn : ∑ j, a j = n)
    (h : ∏ j, (X (R := ℂ) j) ^ a j ∈ grading σ (n • (1 : ℕ))) :
    ∏ j, projectiveCoordinate i j ^ a j =
      Away.mk (grading σ) (isHomogeneous_X ℂ i) n (∏ j, X j ^ a j) h := by
  apply val_injective
  change (algebraMap (Chart σ i) (Localization.Away (X (R := ℂ) i))) (∏ j, projectiveCoordinate i j ^ a j) = _
  rw [map_prod]
  simp only [map_pow, HomogeneousLocalization.algebraMap_apply, projectiveCoordinate, Away.val_mk,
    Localization.mk_pow, Localization.mk_prod]
  congr 1
  apply Subtype.ext
  simp [Finset.prod_pow_eq_pow_sum, hn]

private theorem chartMap_surjective {σ : Type*} [Fintype σ] (i : σ) :
    Function.Surjective (chartMap i) := by
  let S : Subalgebra (grading σ 0) (Chart σ i) :=
    { (chartMap i).range.toSubsemiring with
      algebraMap_mem' := by
        intro c
        obtain ⟨d, rfl⟩ := (projectiveConstants σ).surjective c
        exact ⟨C d, eval₂Hom_C _ _ _⟩ }
  have hcoord (j : σ) : projectiveCoordinate i j ∈ S := by
    by_cases h : j = i
    · subst j
      rw [projectiveCoordinate_self]
      exact S.one_mem
    · exact ⟨X ⟨j, h⟩, chartMap_X i ⟨j, h⟩⟩
  have htop : ⊤ ≤ S.toSubmodule := by
    rw [← Away.span_mk_prod_pow_eq_top (isHomogeneous_X ℂ i) X projectiveVariables_adjoin
      (fun _ => 1) (isHomogeneous_X ℂ), Submodule.span_le]
    rintro _ ⟨n, a, ha, rfl⟩
    change _ ∈ S
    rw [← projectiveCoordinate_prod i a n (by simpa using ha)]
    exact S.prod_mem (fun j _ => S.pow_mem (hcoord j) _)
  intro z
  exact htop (show z ∈ (⊤ : Submodule (grading σ 0) (Chart σ i)) from trivial)

/-- The coordinate ring of `D₊(X i)` is polynomial in the remaining ratios. -/
private def projectiveChartEquiv {σ : Type*} [Fintype σ] (i : σ) :
    MvPolynomial {j : σ // j ≠ i} ℂ ≃+* Chart σ i :=
  RingEquiv.ofBijective (chartMap i) ⟨
    (show Function.LeftInverse (chartReverse i) (chartMap i) from
      fun p => RingHom.congr_fun (chartReverse_chartMap i) p).injective,
    chartMap_surjective i⟩

private theorem projectiveChartEquiv_X {σ : Type*} [Fintype σ] (i : σ) (j : {j : σ // j ≠ i}) :
    projectiveChartEquiv i (X j) = projectiveCoordinate i j.1 :=
  by simpa [projectiveChartEquiv] using chartMap_X i j

private theorem projectiveChartEquiv_C {σ : Type*} [Fintype σ] (i : σ) (c : ℂ) :
    projectiveChartEquiv i (C c) = chartConstant i c :=
  by simp [projectiveChartEquiv, chartMap]

/-! ### The projective scheme over `ℂ` -/

private abbrev projectiveGrading (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin n) ℂ

private abbrev projectiveScheme (n : ℕ) := Proj (projectiveGrading n)

private def projectiveToC (n : ℕ) : projectiveScheme n ⟶ Spec (.of ℂ) :=
  Proj.toSpecZero (projectiveGrading n) ≫
    Spec.map (CommRingCat.ofHom (projectiveConstants (Fin n)).toRingHom)

private theorem projectiveFiniteType (n : ℕ) :
    Algebra.FiniteType (projectiveGrading n 0) (MvPolynomial (Fin n) ℂ) := by
  let : IsScalarTower ℂ (projectiveGrading n 0) (MvPolynomial (Fin n) ℂ) :=
    IsScalarTower.of_algebraMap_eq' (R := ℂ) (S := projectiveGrading n 0)
      (A := MvPolynomial (Fin n) ℂ) rfl
  exact Algebra.FiniteType.of_restrictScalars_finiteType ℂ (projectiveGrading n 0) _

private theorem projectiveObject_proper (n : ℕ) : IsProper (projectiveToC n) := by
  let := projectiveFiniteType n
  change IsProper (Proj.toSpecZero (projectiveGrading n) ≫
    Spec.map (projectiveConstants (Fin n)).toCommRingCatIso.hom)
  infer_instance

private theorem projectiveReduced (n : ℕ) : AlgebraicGeometry.IsReduced (projectiveScheme n) := by
  let (x : projectiveScheme n) : _root_.IsReduced
      ((projectiveScheme n).presheaf.stalk x) := by
    let p := (x : ProjectiveSpectrum (projectiveGrading n)).asHomogeneousIdeal.toIdeal
    have : p.IsPrime := (x : ProjectiveSpectrum (projectiveGrading n)).isPrime
    have : _root_.IsReduced (AtPrime (projectiveGrading n) p) :=
      isReduced_of_injective (algebraMap (AtPrime (projectiveGrading n) p) (Localization.AtPrime p))
        (HomogeneousLocalization.val_injective p.primeCompl)
    exact isReduced_of_injective (Proj.stalkIso (projectiveGrading n) x).hom.hom
      (Proj.stalkIso (projectiveGrading n) x).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk _

private def projectiveObject (n : ℕ) : Object where
  scheme := projectiveScheme n
  toC := projectiveToC n
  locally_finite_type := letI := projectiveObject_proper n; inferInstance
  compact := letI := projectiveObject_proper n; QuasiCompact.compactSpace_of_compactSpace (projectiveToC n)
  separated := letI := projectiveObject_proper n; inferInstance
  reduced := projectiveReduced n
  action := 1
  overC := fun _ => Category.id_comp _
  finite_level := ⟨1, 1, by ext; rfl⟩
  good := fun x => by
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    exact ⟨U, hU, fun _ => hx⟩

private theorem projectiveObject_trivial (n : ℕ) : TrivialAction (projectiveObject n) :=
  fun _ => rfl

private def projectiveChart (n : ℕ) (i : Fin n) :
    Spec (.of (Away (projectiveGrading n) (MvPolynomial.X i))) ⟶ projectiveScheme n :=
  Proj.awayι (projectiveGrading n) _ (MvPolynomial.isHomogeneous_X ℂ i) Nat.one_pos

private theorem projectiveBasicOpenCover (n : ℕ) :
    ⨆ i : Fin n, Proj.basicOpen (projectiveGrading n) (MvPolynomial.X i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, MvPolynomial.isHomogeneous_X ℂ i⟩)
    projectiveVariables_adjoin

@[reassoc]
private theorem projectiveChart_toC (n : ℕ) (i : Fin n) :
    projectiveChart n i ≫ projectiveToC n =
      Spec.map (CommRingCat.ofHom ((fromZeroRingHom (projectiveGrading n)
        (Submonoid.powers (MvPolynomial.X i))).comp (projectiveConstants (Fin n)).toRingHom)) := by
  rw [projectiveToC, projectiveChart, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]

private theorem projectiveObject_smooth (r : ℕ) :
    SmoothOfRelativeDimension r (projectiveObject (r + 1)).toC := by
  change SmoothOfRelativeDimension r (projectiveToC (r + 1))
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension r) _
    (projectiveBasicOpenCover (r + 1))]
  intro i
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension r)
    (Proj.basicOpenIsoSpec (projectiveGrading (r + 1)) _
      (MvPolynomial.isHomogeneous_X ℂ i) Nat.one_pos).inv, ← Category.assoc,
    Proj.basicOpenIsoSpec_inv_ι]
  change SmoothOfRelativeDimension r (projectiveChart (r + 1) i ≫ projectiveToC (r + 1))
  have hcomp : ((fromZeroRingHom (projectiveGrading (r + 1))
      (Submonoid.powers (MvPolynomial.X i))).comp (projectiveConstants (Fin (r + 1))).toRingHom) =
      (projectiveChartEquiv i).toRingHom.comp (MvPolynomial.C : ℂ →+* MvPolynomial {j : Fin (r + 1) // j ≠ i} ℂ) :=
    RingHom.ext fun c => (projectiveChartEquiv_C i c).symm
  rw [projectiveChart_toC, hcomp, CommRingCat.ofHom_comp, Spec.map_comp]
  change SmoothOfRelativeDimension r (Spec.map (projectiveChartEquiv i).toCommRingCatIso.hom ≫ _)
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension r)]
  have hcard : Nat.card {j : Fin (r + 1) // j ≠ i} = r := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp
  apply (congrArg (fun d => SmoothOfRelativeDimension d
    (Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial {j : Fin (r + 1) // j ≠ i} ℂ))))
      hcard).mp
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension _)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [CommRingCat.hom_ofHom, ← MvPolynomial.algebraMap_eq,
    RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial _ _

/-! ### The affine cells and their classes -/

private theorem affineSpace_ringClass (n : ℕ) :
    K0.ringClass (rationalAffineObject (fun _ : Fin n => (0 : ℚ))) =
      modifiedAffineLineClass ^ n := by
  have h := congrArg (Ideal.Quotient.mk linearActionIdeal ∘ DiagonalConstructible.toVarietyRing)
    (DiagonalConstructible.affineSpace_class n (fun _ => 0))
  simp only [Function.comp_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_pow, DiagonalConstructible.affineLine, DiagonalConstructible.toVarietyRing_affineSpace] at h
  exact h

private theorem affineSpace_trivial (n : ℕ) :
    TrivialAction (rationalAffineObject (fun _ : Fin n => (0 : ℚ))) := by
  intro η
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  change Spec.map (CommRingCat.ofHom (rationalPolynomialAction (fun _ : Fin n => -(0 : ℚ)) η⁻¹).toRingHom) =
    𝟙 _
  have h0 : rationalPolynomialHom (fun _ : Fin n => -(0 : ℚ)) η⁻¹ = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [rationalPolynomialHom]
  have h : (rationalPolynomialAction (fun _ : Fin n => -(0 : ℚ)) η⁻¹).toRingHom = RingHom.id _ :=
    congrArg AlgHom.toRingHom h0
  rw [h]
  exact Spec.map_id _

private abbrev chartVariables {n : ℕ} (i : Fin n) := {j : Fin n // j ≠ i}

private def cellVariable {n : ℕ} (i : Fin n) (k : Fin i.val) : chartVariables i :=
  ⟨k.castLE i.isLt.le, fun h => (Nat.ne_of_lt k.isLt) (congrArg Fin.val h)⟩

private theorem cellVariable_injective {n : ℕ} (i : Fin n) :
    Function.Injective (cellVariable i) :=
  fun _ _ h => Fin.ext (congrArg (fun j : chartVariables i => j.val.val) h)

private theorem mem_range_cellVariable {n : ℕ} (i : Fin n) (j : chartVariables i) :
    j ∈ Set.range (cellVariable i) ↔ j.val < i := by
  constructor
  · rintro ⟨k, rfl⟩
    exact k.isLt
  · intro hj
    exact ⟨⟨j.val.val, hj⟩, Subtype.ext (Fin.ext rfl)⟩

/-- Set the coordinates above the chosen homogeneous coordinate to zero. -/
private def cellProjection {n : ℕ} (i : Fin n) :
    MvPolynomial (chartVariables i) ℂ →ₐ[ℂ] MvPolynomial (Fin i.val) ℂ :=
  MvPolynomial.killCompl (cellVariable_injective i)

private theorem cellProjection_surjective {n : ℕ} (i : Fin n) :
    Function.Surjective (cellProjection i) :=
  fun f => ⟨MvPolynomial.rename (cellVariable i) f,
    MvPolynomial.killCompl_rename_app (cellVariable_injective i) f⟩

/-- A chart point lies on the cell precisely when all the higher variables vanish. -/
private theorem mem_range_cellProjection {n : ℕ} (i : Fin n)
    (x : PrimeSpectrum (MvPolynomial (chartVariables i) ℂ)) :
    x ∈ Set.range (PrimeSpectrum.comap (cellProjection i).toRingHom) ↔
      ∀ j : chartVariables i, i < j.val → MvPolynomial.X j ∈ x.asIdeal := by
  constructor
  · rintro ⟨y, rfl⟩ j hj
    change cellProjection i (MvPolynomial.X j) ∈ y.asIdeal
    rw [cellProjection, MvPolynomial.killCompl, MvPolynomial.aeval_X,
      dite_eq_right (mt (mem_range_cellVariable i j).mp (not_lt_of_gt hj))]
    exact y.asIdeal.zero_mem
  · intro hx
    let ρ := MvPolynomial.rename (R := ℂ) (cellVariable i)
    let q := Ideal.Quotient.mkₐ ℂ x.asIdeal
    have h : (q.comp ρ).comp (cellProjection i) = q := by
      apply MvPolynomial.algHom_ext
      intro j
      by_cases hj : j.val < i
      · obtain ⟨k, rfl⟩ := (mem_range_cellVariable i j).mpr hj
        rw [AlgHom.comp_apply, AlgHom.comp_apply, ← MvPolynomial.rename_X,
          cellProjection, MvPolynomial.killCompl_rename_app]
      · simp only [AlgHom.comp_apply, cellProjection, MvPolynomial.killCompl,
          MvPolynomial.aeval_X, dite_eq_right (mt (mem_range_cellVariable i j).mp hj), map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr
          (hx j (lt_of_le_of_ne (le_of_not_gt hj) (Ne.symm j.property)))).symm
    refine ⟨PrimeSpectrum.comap ρ.toRingHom x, ?_⟩
    ext f
    change ρ (cellProjection i f) ∈ x.asIdeal ↔ f ∈ x.asIdeal
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
    exact congrArg (· = 0) (DFunLike.congr_fun h f) |>.to_iff

private abbrev projectiveChartRing {n : ℕ} (i : Fin n) := Chart (Fin n) i

private abbrev cellRingMap {n : ℕ} (i : Fin n) :=
  (cellProjection i).toRingHom.comp (projectiveChartEquiv i).symm.toRingHom

private def cellEmbedding {n : ℕ} (i : Fin n) :
    Spec (.of (MvPolynomial (Fin i.val) ℂ)) ⟶ projectiveScheme n :=
  Spec.map (CommRingCat.ofHom (cellRingMap i)) ≫
    projectiveChart n i

private theorem cellEmbedding_immersion {n : ℕ} (i : Fin n) :
    IsImmersion (cellEmbedding i) := by
  let : IsClosedImmersion (Spec.map
      (CommRingCat.ofHom (cellRingMap i))) :=
    IsClosedImmersion.spec_of_surjective _
      ((cellProjection_surjective i).comp (projectiveChartEquiv i).symm.surjective)
  let : IsOpenImmersion (projectiveChart n i) := by
    unfold projectiveChart
    infer_instance
  unfold cellEmbedding
  infer_instance

private abbrev coordinateOpen {n : ℕ} (j : Fin n) : (projectiveScheme n).Opens :=
  Proj.basicOpen (projectiveGrading n) (MvPolynomial.X j)

private theorem chart_mem_coordinateOpen_iff {n : ℕ} (i : Fin n) (j : chartVariables i)
    (x : PrimeSpectrum (projectiveChartRing i)) :
    projectiveChart n i x ∈ coordinateOpen j.val ↔
      MvPolynomial.X j ∉ (PrimeSpectrum.comap (projectiveChartEquiv i).toRingHom x).asIdeal := by
  change x ∈ projectiveChart n i ⁻¹ᵁ coordinateOpen j.val ↔ _
  rw [projectiveChart, Proj.awayι_preimage_basicOpen _ (MvPolynomial.isHomogeneous_X ℂ i)
    Nat.zero_lt_one (MvPolynomial.isHomogeneous_X ℂ j.val) Nat.zero_lt_one, PrimeSpectrum.mem_basicOpen]
  change _ ↔ (projectiveChartEquiv i) (MvPolynomial.X j) ∉ x.asIdeal
  rw [projectiveChartEquiv_X]
  have heq : Away.isLocalizationElem (MvPolynomial.isHomogeneous_X ℂ i)
      (MvPolynomial.isHomogeneous_X ℂ j.val) = projectiveCoordinate i j.val := by
    apply HomogeneousLocalization.val_injective
    simp [Away.isLocalizationElem, projectiveCoordinate, Away.val_mk]
  rw [heq]

private theorem cellEmbedding_range {n : ℕ} (i : Fin n) (x : projectiveScheme n) :
    x ∈ Set.range (cellEmbedding i) ↔
      x ∈ coordinateOpen i ∧ ∀ j : Fin n, i < j → x ∉ coordinateOpen j := by
  have hchart : Set.range (projectiveChart n i) = (coordinateOpen i : Set _) := by
    exact congrArg TopologicalSpace.Opens.carrier
      (Proj.opensRange_awayι (projectiveGrading n) (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X ℂ i) Nat.one_pos)
  have hpre (y : PrimeSpectrum (projectiveChartRing i)) :
      y ∈ Set.range (Spec.map (CommRingCat.ofHom
        (cellRingMap i))) ↔
      ∀ j : Fin n, i < j → projectiveChart n i y ∉ coordinateOpen j := by
    let z := PrimeSpectrum.comap (projectiveChartEquiv i).toRingHom y
    have hz : PrimeSpectrum.comap ((projectiveChartEquiv i).symm).toRingHom z = y := by
      ext a
      change (projectiveChartEquiv i) ((projectiveChartEquiv i).symm a) ∈ y.asIdeal ↔ _
      rw [RingEquiv.apply_symm_apply]
    have hr : (y ∈ Set.range (Spec.map (CommRingCat.ofHom
        (cellRingMap i)))) ↔
        z ∈ Set.range (PrimeSpectrum.comap (cellProjection i).toRingHom) := by
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨w, ?_⟩
        ext f
        change cellProjection i f ∈ w.asIdeal ↔ (projectiveChartEquiv i) f ∈ y.asIdeal
        rw [← hw]
        change _ ↔ cellProjection i ((projectiveChartEquiv i).symm ((projectiveChartEquiv i) f)) ∈ w.asIdeal
        rw [RingEquiv.symm_apply_apply]
      · rintro ⟨w, hw⟩
        refine ⟨w, ?_⟩
        rw [← hz, ← hw]
        rfl
    rw [hr, mem_range_cellProjection]
    constructor
    · intro h j hij hj
      exact (chart_mem_coordinateOpen_iff i
        ⟨j, ne_of_gt hij⟩ y).mp hj (h ⟨j, ne_of_gt hij⟩ hij)
    · intro h j hij
      exact Classical.not_not.mp (mt
        (chart_mem_coordinateOpen_iff i j y).mpr (h j.val hij))
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨?_, (hpre _).mp (Set.mem_range_self y)⟩
    change projectiveChart n i _ ∈ (coordinateOpen i : Set (projectiveScheme n))
    rw [← hchart]
    exact Set.mem_range_self _
  · rintro ⟨hx, h⟩
    change x ∈ (coordinateOpen i : Set (projectiveScheme n)) at hx
    rw [← hchart] at hx
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨w, hw⟩ := (hpre y).mpr h
    exact ⟨w, congrArg (projectiveChart n i) hw⟩

/-- Each point belongs to the cell indexed by its last nonvanishing coordinate. -/
private theorem cells_partition {n : ℕ}
    (x : projectiveScheme n) :
    ∃! i : Fin n, x ∈ Set.range (cellEmbedding i) := by
  simp_rw [cellEmbedding_range]
  let indices := Finset.univ.filter (fun i : Fin n => x ∈ coordinateOpen i)
  have hmem (i : Fin n) : i ∈ indices ↔ x ∈ coordinateOpen i := by
    simp [indices]
  have h : indices.Nonempty := by
    have hx : x ∈ (⨆ i : Fin n, coordinateOpen i) := (projectiveBasicOpenCover n).symm ▸ trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i, (hmem i).mpr hi⟩
  refine ⟨indices.max' h, ⟨(hmem _).mp (indices.max'_mem h), ?_⟩, ?_⟩
  · intro j hj hj'
    exact (not_lt_of_ge (indices.le_max' _ ((hmem j).mpr hj'))) hj
  · rintro j ⟨hj, hmax⟩
    exact le_antisymm (indices.le_max' _ ((hmem j).mpr hj))
      (le_of_not_gt fun hlt => hmax _ hlt ((hmem _).mp (indices.max'_mem h)))

private def projectiveCell {n : ℕ} (i : Fin n) : Object :=
  rationalAffineObject (fun _ : Fin i.val => (0 : ℚ))

private def projectiveCellInclusion {n : ℕ} (i : Fin n) :
    Morphism (projectiveCell i) (projectiveObject n) where
  hom := cellEmbedding i
  overC := by
    change cellEmbedding i ≫ projectiveToC n =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : ℂ →+* MvPolynomial (Fin i.val) ℂ))
    rw [cellEmbedding, Category.assoc, projectiveChart_toC, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 1
    ext c : 2
    change cellProjection i ((projectiveChartEquiv i).symm (chartConstant i c)) = C c
    rw [← projectiveChartEquiv_C i c, RingEquiv.symm_apply_apply, MvPolynomial.algHom_C]
    rfl
  equivariant h := by
    have hcell : (projectiveCell i).action h = 1 := affineSpace_trivial i.val h
    simp [hcell, projectiveObject_trivial n h]

/-- Projective space of dimension `r` with the trivial action, as an equivariant variety. -/
theorem exists_projectiveSpace (r : ℕ) : ∃ W : Object, TrivialAction W ∧
    SmoothOfRelativeDimension r W.toC ∧ IsProper W.toC ∧
    K0.ringClass W = ∑ q ∈ Finset.range (r + 1), modifiedAffineLineClass ^ q := by
  refine ⟨projectiveObject (r + 1), projectiveObject_trivial _, projectiveObject_smooth r,
    projectiveObject_proper _, ?_⟩
  let (i : Fin (r + 1)) : IsImmersion (projectiveCellInclusion i).hom :=
    cellEmbedding_immersion i
  have h := objectClass_finite_immersed_partition (projectiveObject (r + 1))
    projectiveCell projectiveCellInclusion cells_partition
  change Ideal.Quotient.mk linearActionIdeal (objectClass (projectiveObject (r + 1))) = _
  rw [h, map_sum]
  change (∑ i : Fin (r + 1), K0.ringClass (projectiveCell i)) = _
  simp_rw [projectiveCell, affineSpace_ringClass]
  exact Fin.sum_univ_eq_sum_range (fun q => modifiedAffineLineClass ^ q) (r + 1)

end MotivicDuality.Section3
