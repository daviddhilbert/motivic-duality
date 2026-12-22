import MotivicDualitySection2.NearbyTubeIndependence
import MotivicDualitySection2.SmoothTubeGlobal
import MotivicDualitySection2.TwistedPoints
import HilbertMathlib.Foundation.Polyhedra.RationalSeries
import FubiniTheorems.Corollaries.VarietyImmersionFactorizations
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.AdjoinRoot

/-! # Truncated arcs and the nearby class -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8 DiamondIntegral.Section8.Hm Labelled
open scoped AlgebraicGeometry BigOperators

section Pullback

variable {m : ℕ} {U : Object}

/-- Pull back a polynomial on the ambient affine space to a regular function on the chart. -/
def arcPullback {q : Fin m → ℚ} (e : Morphism U (rationalAffineObject q)) :
    MvPolynomial (Fin m) ℂ →+* Γ(U.scheme, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) ℂ))).inv ≫ e.hom.appTop).hom

private theorem arcPullback_surjective {q : Fin m → ℚ}
    (e : Morphism U (rationalAffineObject q)) [IsClosedImmersion e.hom] :
    Function.Surjective (arcPullback e) := by
  let nearbyArcsAffine : IsAffine (rationalAffineObject q).scheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (Fin m) ℂ))))
  exact (IsClosedImmersion.isAffine_surjective_of_isAffine e.hom).2.comp
    (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) ℂ))).inv).2

private theorem arcEmbedding_range {q : Fin m → ℚ}
    (e : Morphism U (rationalAffineObject q)) [IsClosedImmersion e.hom] :
    Set.range e.hom = PrimeSpectrum.zeroLocus (embeddingIdeal e : Set _) := by
  let nearbyArcsAffine : IsAffine (rationalAffineObject q).scheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (Fin m) ℂ))))
  let nearbyArcsAffineU : IsAffine U.scheme :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine e.hom).1
  let pull := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) ℂ))).inv ≫ e.hom.appTop
  have h : Spec.map pull = U.scheme.isoSpec.inv ≫ e.hom := by
    rw [Spec.map_comp, ← Scheme.isoSpec_inv_naturality e.hom]
    congr 1
    exact (Scheme.isoSpec_Spec_inv _).symm
  calc
    Set.range e.hom = Set.range (Spec.map pull) := by
      rw [h]
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨U.scheme.isoSpec.hom y, by rw [Scheme.Hom.comp_apply, Scheme.hom_inv_apply]; rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨U.scheme.isoSpec.inv y, rfl⟩
    _ = _ := range_comap_of_surjective _ _ (arcPullback_surjective e)

private theorem arcBasicOpen_eq {q : Fin m → ℚ} (g : MvPolynomial (Fin m) ℂ) :
    (↑((rationalAffineObject q).scheme.basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) ℂ))).inv g)) : Set (rationalAffineObject q).scheme)ᶜ =
        PrimeSpectrum.zeroLocus {g} := by
  rw [← Scheme.zeroLocus_singleton]
  change (Spec (CommRingCat.of (MvPolynomial (Fin m) ℂ))).zeroLocus _ = _
  simpa only [Set.image_singleton] using
    (Spec_zeroLocus_eq_zeroLocus (R := CommRingCat.of (MvPolynomial (Fin m) ℂ)) {g})

end Pullback

section Equations

variable {m : ℕ} {U : Object}

/-- The index of the degree-`k` coefficient in coordinate `i`. -/
def jetIndex (n : ℕ+) (i : Fin m) (k : Fin ((n : ℕ) + 1)) :
    Fin (m * ((n : ℕ) + 1)) :=
  finProdFinEquiv (i, k)

/-- The coefficient of order `k` has weight `k / n` at level `n`. A root of unity
`ε ∈ μ_n` therefore scales it by `ε ^ k`, acting on a jet by `φ(t) ↦ φ(ε t)`. -/
def jetWeights (m : ℕ) (n : ℕ+) : Fin (m * ((n : ℕ) + 1)) → ℚ :=
  fun j => ((finProdFinEquiv.symm j).2.val : ℚ) / (n : ℕ)

/-- The reparametrization exponent is the order of the indexed coefficient. -/
theorem jetWeights_eq (m : ℕ) (n : ℕ+) (j : Fin (m * ((n : ℕ) + 1))) :
    jetWeights m n j = ((finProdFinEquiv.symm j).2.val : ℚ) / (n : ℕ) :=
  rfl

/-- The coefficient indexed by `(i, k)` has weight `k / n`. -/
@[simp] theorem jetWeights_jetIndex (n : ℕ+) (i : Fin m) (k : Fin ((n : ℕ) + 1)) :
    jetWeights m n (jetIndex n i k) = (k.val : ℚ) / (n : ℕ) := by
  simp [jetWeights, jetIndex]

/-- Substitute the universal degree-at-most-`n` jet into a polynomial. -/
def jetPolynomial (n : ℕ+) (F : MvPolynomial (Fin m) ℂ) :
    Polynomial (MvPolynomial (Fin (m * ((n : ℕ) + 1))) ℂ) :=
  MvPolynomial.aeval (fun i =>
    ∑ k : Fin ((n : ℕ) + 1), Polynomial.monomial k.val (MvPolynomial.X (jetIndex n i k))) F

/-- The coefficients of the equations of the chart, and those prescribing the jet of the function. -/
def arcEquations (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
    (g : MvPolynomial (Fin m) ℂ) (n : ℕ+) :
    Set (MvPolynomial (Fin (m * ((n : ℕ) + 1))) ℂ) :=
  {p | (∃ F ∈ embeddingIdeal e, ∃ k : Fin ((n : ℕ) + 1),
      p = (jetPolynomial n F).coeff k) ∨
    ∃ k : Fin ((n : ℕ) + 1), p = (jetPolynomial n g).coeff k - (if k.val = (n : ℕ) then 1 else 0)}

/-- The vanishing locus of the truncated chart equations and of `g(φ(t)) - t^n`. -/
def arcLocus (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
    (g : MvPolynomial (Fin m) ℂ) (n : ℕ+) :
    Set (rationalAffineObject (jetWeights m n)).scheme :=
  PrimeSpectrum.zeroLocus (arcEquations e g n)

/-- The jet equations cut out a closed subset of coefficient space. -/
theorem arcLocus_isClosed (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
    (g : MvPolynomial (Fin m) ℂ) (n : ℕ+) : IsClosed (arcLocus e g n) :=
  PrimeSpectrum.isClosed_zeroLocus _

/-- Ideal membership of all coefficients characterizes the jet locus on spectrum points. -/
theorem mem_arcLocus_iff (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
    (g : MvPolynomial (Fin m) ℂ) (n : ℕ+)
    (x : (rationalAffineObject (jetWeights m n)).scheme) :
    x ∈ arcLocus e g n ↔
      (∀ F ∈ embeddingIdeal e, ∀ k : Fin ((n : ℕ) + 1),
        (jetPolynomial n F).coeff k ∈ x.asIdeal) ∧
      (∀ k : Fin ((n : ℕ) + 1),
        (jetPolynomial n g).coeff k - (if k.val = (n : ℕ) then 1 else 0) ∈ x.asIdeal) := by
  change arcEquations e g n ⊆ x.asIdeal ↔ _
  constructor
  · intro h
    exact ⟨fun F hF k => h (Or.inl ⟨F, hF, k, rfl⟩), fun k => h (Or.inr ⟨k, rfl⟩)⟩
  · rintro ⟨hF, hg⟩ p (⟨F, hF', k, rfl⟩ | ⟨k, rfl⟩)
    · exact hF F hF' k
    · exact hg k

/-- The constant coefficient is obtained by keeping only the centre coordinates. -/
theorem jetPolynomial_coeff_zero (n : ℕ+) (F : MvPolynomial (Fin m) ℂ) :
    (jetPolynomial n F).coeff 0 = MvPolynomial.rename (fun i => jetIndex n i 0) F := by
  let A := MvPolynomial (Fin (m * ((n : ℕ) + 1))) ℂ
  let j : MvPolynomial (Fin m) ℂ →ₐ[ℂ] Polynomial A :=
    MvPolynomial.aeval (fun i =>
      ∑ k : Fin ((n : ℕ) + 1), Polynomial.monomial k.val (MvPolynomial.X (jetIndex n i k)))
  let c : Polynomial A →ₐ[ℂ] A := Polynomial.aevalTower (AlgHom.id ℂ A) 0
  have hc (p : Polynomial A) : c p = p.coeff 0 := Polynomial.eval₂_at_zero _
  have h : c.comp j = MvPolynomial.rename (fun i => jetIndex n i 0) := by
    apply MvPolynomial.algHom_ext
    intro i
    change c (MvPolynomial.aeval _ (MvPolynomial.X i)) = _
    rw [MvPolynomial.aeval_X, hc, MvPolynomial.rename_X, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (0 : Fin ((n : ℕ) + 1))]
    · simp
    · intro k _ hk
      have hk' : k.val ≠ 0 := fun h => hk (Fin.ext h)
      simp [Polynomial.coeff_monomial, hk']
    · simp
  exact (hc (j F)).symm.trans (AlgHom.congr_fun h F)

private def jetExponent (n : ℕ+) (j : Fin (m * ((n : ℕ) + 1))) : ℤ :=
  (finProdFinEquiv.symm j).2.val

private theorem jetPolynomial_diagonal (n : ℕ+) (F : MvPolynomial (Fin m) ℂ)
    (ζ : ℂˣ) (k : ℕ) :
    polynomialDiagonalAction (jetExponent n) ζ ((jetPolynomial n F).coeff k) =
      (jetPolynomial n F).coeff k * MvPolynomial.C (ζ : ℂ) ^ k := by
  let A := MvPolynomial (Fin (m * ((n : ℕ) + 1))) ℂ
  let j : MvPolynomial (Fin m) ℂ →ₐ[ℂ] Polynomial A :=
    MvPolynomial.aeval (fun i =>
      ∑ k : Fin ((n : ℕ) + 1), Polynomial.monomial k.val (MvPolynomial.X (jetIndex n i k)))
  let r : A := MvPolynomial.C (ζ : ℂ)
  let D : A →ₐ[ℂ] A := polynomialDiagonalAction (jetExponent n) ζ
  let s : Polynomial A →ₐ[ℂ] Polynomial A :=
    Polynomial.aevalTower (Polynomial.CAlgHom (R := ℂ) (A := A)) (Polynomial.C r * Polynomial.X)
  have hs (p : Polynomial A) : s p = p.comp (Polynomial.C r * Polynomial.X) := rfl
  have h : (Polynomial.mapAlgHom D).comp j = s.comp j := by
    apply MvPolynomial.algHom_ext
    intro i
    change Polynomial.mapAlgHom D (j (MvPolynomial.X i)) = s (j (MvPolynomial.X i))
    dsimp only [j]
    rw [MvPolynomial.aeval_X]
    simp only [map_sum, Polynomial.mapAlgHom_monomial]
    apply Finset.sum_congr rfl
    intro l _
    have hD : D (MvPolynomial.X (jetIndex n i l)) =
        r ^ l.val * MvPolynomial.X (jetIndex n i l) := by
      dsimp only [D, polynomialDiagonalAction]
      rw [MvPolynomial.aeval_X]
      simp [jetExponent, jetIndex, r]
    rw [hD, hs, Polynomial.monomial_comp, mul_pow, ← (Polynomial.C : A →+* Polynomial A).map_pow,
      ← mul_assoc, ← (Polynomial.C : A →+* Polynomial A).map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, mul_comm (r ^ l.val)]
  calc
    D ((j F).coeff k) = (Polynomial.mapAlgHom D (j F)).coeff k :=
      (Polynomial.coeff_mapAlgHom_apply _ _ _).symm
    _ = (s (j F)).coeff k := congrArg (fun p : Polynomial A => p.coeff k) (AlgHom.congr_fun h F)
    _ = (j F).coeff k * r ^ k := by rw [hs, Polynomial.comp_C_mul_X_coeff]

private theorem jet_action_hom (n : ℕ+) (η : CompatibleRoots ℂ) :
    (((rationalAffineObject (jetWeights m n)).action η).asIso.hom) =
      Spec.map (CommRingCat.ofHom (polynomialDiagonalAction (jetExponent n) (η.val n)).toRingHom) := by
  rw [show jetWeights m n = fun j => (jetExponent n j : ℚ) / (n : ℕ) by
    funext j; simp only [jetWeights, jetExponent, Int.cast_natCast], rationalAffineObject_common_level]
  change (algebraSpecAction (finiteDiagonalAlgebraAction n (fun j => -jetExponent n j))
    (finiteRootProjection n η)).asIso.hom = _
  rw [algebraSpecAction_hom]
  change Spec.map (CommRingCat.ofHom
    (polynomialDiagonalAction (fun j => -jetExponent n j) (η.val n)⁻¹).toRingHom) = _
  rw [polynomialDiagonalAction_neg_inv]

private theorem jet_function_equation_diagonal (n : ℕ+) (g : MvPolynomial (Fin m) ℂ)
    (ζ : rootsOfUnity (n : ℕ) ℂ) (k : Fin ((n : ℕ) + 1)) :
    polynomialDiagonalAction (jetExponent n) ζ.val
        ((jetPolynomial n g).coeff k - (if k.val = (n : ℕ) then 1 else 0)) =
      ((jetPolynomial n g).coeff k - (if k.val = (n : ℕ) then 1 else 0)) *
        MvPolynomial.C (ζ.val : ℂ) ^ k.val := by
  rw [map_sub, jetPolynomial_diagonal]
  by_cases hk : k.val = (n : ℕ)
  · have hζ : (ζ.val : ℂ) ^ (n : ℕ) = 1 := (mem_rootsOfUnity' _ _).mp ζ.property
    rw [ite_eq_left hk, map_one, hk, ← map_pow, hζ, map_one, mul_one, mul_one]
  · simp [hk]

/-- Reparametrization preserves the jet equations, including the prescribed top coefficient. -/
theorem arcLocus_invariant (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
    (g : MvPolynomial (Fin m) ℂ) (n : ℕ+) :
    (rationalAffineObject (jetWeights m n)).Invariant (arcLocus e g n) := by
  intro η x
  unfold schemePointAction
  rw [jet_action_hom]
  let ζ := finiteRootProjection n η
  change PrimeSpectrum (MvPolynomial (Fin (m * ((n : ℕ) + 1))) ℂ) at x
  change PrimeSpectrum.comap (polynomialDiagonalAction (jetExponent n) ζ.val).toRingHom x
    ∈ arcLocus e g n ↔ _
  refine (mem_arcLocus_iff e g n _).trans (Iff.trans ?_ (mem_arcLocus_iff e g n x).symm)
  have hu (k : ℕ) : IsUnit (MvPolynomial.C (σ := Fin (m * ((n : ℕ) + 1))) (ζ.val : ℂ) ^ k) :=
    (ζ.val.isUnit.map MvPolynomial.C).pow k
  have hF (F : MvPolynomial (Fin m) ℂ) (k : Fin ((n : ℕ) + 1)) :
      polynomialDiagonalAction (jetExponent n) ζ.val ((jetPolynomial n F).coeff k) ∈ x.asIdeal ↔
        (jetPolynomial n F).coeff k ∈ x.asIdeal := by
    rw [jetPolynomial_diagonal, Ideal.mul_unit_mem_iff_mem _ (hu k.val)]
  have hg (k : Fin ((n : ℕ) + 1)) :
      polynomialDiagonalAction (jetExponent n) ζ.val
          ((jetPolynomial n g).coeff k - (if k.val = (n : ℕ) then 1 else 0)) ∈ x.asIdeal ↔
        (jetPolynomial n g).coeff k - (if k.val = (n : ℕ) then 1 else 0) ∈ x.asIdeal := by
    rw [jet_function_equation_diagonal, Ideal.mul_unit_mem_iff_mem _ (hu k.val)]
  exact and_congr (forall_congr' fun F => forall_congr' fun _ => forall_congr' (hF F)) (forall_congr' hg)

/-- The reduced variety of jets in the chart with the prescribed value of the function. -/
def arcObject (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
    (g : MvPolynomial (Fin m) ℂ) (n : ℕ+) : Object :=
  subsetObject (rationalAffineObject (jetWeights m n)) (arcLocus e g n)
    (arcLocus_isClosed e g n).isLocallyClosed (arcLocus_invariant e g n)

/-- The coefficient coordinates of the reduced jet variety. -/
def arcInclusion (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
    (g : MvPolynomial (Fin m) ℂ) (n : ℕ+) :
    Morphism (arcObject e g n) (rationalAffineObject (jetWeights m n)) :=
  subsetInclusion (rationalAffineObject (jetWeights m n)) (arcLocus e g n)
    (arcLocus_isClosed e g n).isLocallyClosed (arcLocus_invariant e g n)

/-- The coefficient inclusion has image precisely the jet locus. -/
theorem arcInclusion_range (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
    (g : MvPolynomial (Fin m) ℂ) (n : ℕ+) :
    Set.range (arcInclusion e g n).hom = arcLocus e g n :=
  subsetInclusion_range _ _ _ _

/-- The reduced jet variety is closed in its coefficient space. -/
instance nearbyArcsInclusion_isClosedImmersion
    (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
    (g : MvPolynomial (Fin m) ℂ) (n : ℕ+) :
    IsClosedImmersion (arcInclusion e g n).hom := by
  have nearbyArcsInclusion_isImmersion : IsImmersion (arcInclusion e g n).hom :=
    subsetInclusion_immersion _ _ _ _
  apply IsClosedImmersion.of_isPreimmersion
  rw [arcInclusion_range]
  exact arcLocus_isClosed e g n

private theorem arcTuple_closedImage (n : ℕ+) (a : Fin (m * ((n : ℕ) + 1)) → ℂ) :
    ((affinePointsEquiv (jetWeights m n) ℂ).symm a).closedImage = complexTupleSpectrumPoint a := by
  change (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) a).toRingHom))
    (IsLocalRing.closedPoint ℂ) = _
  apply PrimeSpectrum.ext
  ext F
  change MvPolynomial.aeval a F ∈ IsLocalRing.maximalIdeal ℂ ↔
    F ∈ RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id ℂ) a)
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, RingHom.mem_ker]
  rfl

/-- The complex coefficient tuples of the jet variety are exactly the solutions of its equations. -/
theorem arcObject_point_coords_iff (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
    (g : MvPolynomial (Fin m) ℂ) (n : ℕ+) (a : Fin (m * ((n : ℕ) + 1)) → ℂ) :
    a ∈ embeddedPoints (arcInclusion e g n) ℂ ↔
      (∀ F ∈ embeddingIdeal e, ∀ k : Fin ((n : ℕ) + 1),
        MvPolynomial.aeval a ((jetPolynomial n F).coeff k) = 0) ∧
      (∀ k : Fin ((n : ℕ) + 1),
        MvPolynomial.aeval a ((jetPolynomial n g).coeff k) = if k.val = (n : ℕ) then 1 else 0) := by
  let w := (affinePointsEquiv (jetWeights m n) ℂ).symm a
  have h : a ∈ embeddedPoints (arcInclusion e g n) ℂ ↔ w.closedImage ∈ arcLocus e g n := by
    rw [← arcInclusion_range]
    constructor
    · rintro ⟨z, hz⟩
      have hw : z.map (arcInclusion e g n) = w :=
        (affinePointsEquiv (jetWeights m n) ℂ).injective
          (hz.trans ((affinePointsEquiv (jetWeights m n) ℂ).apply_symm_apply a).symm)
      exact ⟨z.closedImage, by rw [← hw]; rfl⟩
    · intro hw
      have hr : Set.range w.hom ⊆ Set.range (arcInclusion e g n).hom := by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
        exact hw
      have nearbyArcsPointTarget_reduced : IsReduced (arcObject e g n).scheme :=
        (arcObject e g n).reduced
      obtain ⟨f, hf, _⟩ := reduced_immersion_lift (arcInclusion e g n).hom w.hom hr
      have hc : f ≫ (arcObject e g n).toC = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := by
        rw [← (arcInclusion e g n).overC, ← Category.assoc, hf]
        exact w.overC
      let z : (arcObject e g n).Points ℂ := ⟨f, hc⟩
      have hz : z.map (arcInclusion e g n) = w := Object.Points.ext hf
      refine ⟨z, ?_⟩
      change affinePointsEquiv (jetWeights m n) ℂ (z.map (arcInclusion e g n)) = a
      rw [hz]
      exact (affinePointsEquiv (jetWeights m n) ℂ).apply_symm_apply a
  rw [h, show w.closedImage = complexTupleSpectrumPoint a from arcTuple_closedImage n a,
    mem_arcLocus_iff]
  change ((∀ F ∈ embeddingIdeal e, ∀ k : Fin ((n : ℕ) + 1),
        MvPolynomial.aeval a ((jetPolynomial n F).coeff k) = 0) ∧
      (∀ k : Fin ((n : ℕ) + 1),
        MvPolynomial.aeval a
          ((jetPolynomial n g).coeff k - (if k.val = (n : ℕ) then 1 else 0)) = 0)) ↔ _
  refine and_congr Iff.rfl (forall_congr' fun k => ?_)
  rw [map_sub, sub_eq_zero]
  by_cases hk : k.val = (n : ℕ) <;> simp [hk]

end Equations
section Centres

variable {m : ℕ} {U : Object}
variable (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
  (g : MvPolynomial (Fin m) ℂ) (n : ℕ+)

private def arcCentreProjection :
    Morphism (arcObject e g n) (rationalAffineObject (0 : Fin m → ℚ)) :=
  (labelMap (jetWeights m n) (fun i : Fin m => jetIndex n i 0)
    (by intro i; simp)).comp (arcInclusion e g n)

private theorem arcCentreProjection_hom :
    (arcCentreProjection e g n).hom = (arcInclusion e g n).hom ≫
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.rename (R := ℂ) (fun i : Fin m => jetIndex n i 0)).toRingHom) :=
  rfl

private theorem arcCentreProjection_mem {x : (arcObject e g n).scheme}
    {F : MvPolynomial (Fin m) ℂ}
    (hF : (jetPolynomial n F).coeff 0 ∈ ((arcInclusion e g n).hom x).asIdeal) :
    F ∈ ((arcCentreProjection e g n).hom x).asIdeal := by
  rw [arcCentreProjection_hom, Scheme.Hom.comp_apply]
  change MvPolynomial.rename (R := ℂ) (fun i : Fin m => jetIndex n i 0) F ∈
    ((arcInclusion e g n).hom x).asIdeal
  rwa [jetPolynomial_coeff_zero] at hF

variable [IsClosedImmersion e.hom]

private theorem arcCentreProjection_range :
    Set.range (arcCentreProjection e g n).hom ⊆ Set.range e.hom := by
  rw [arcEmbedding_range e]
  rintro _ ⟨x, rfl⟩
  have hx := (arcInclusion_range e g n).le (Set.mem_range_self x)
  intro F hF
  exact arcCentreProjection_mem e g n ((mem_arcLocus_iff e g n _).mp hx |>.1 F hF 0)

/-- The evaluation of an arc at zero, as a point of its affine chart. -/
def arcCentreU : Morphism (arcObject e g n) U :=
  e.factorThrough (arcCentreProjection e g n) (arcCentreProjection_range e g n)

/-- The centre has the constant coefficients as its ambient affine coordinates. -/
theorem arcCentreU_comp :
    (arcCentreU e g n).hom ≫ e.hom = (arcInclusion e g n).hom ≫
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.rename (R := ℂ) (fun i : Fin m => jetIndex n i 0)).toRingHom) :=
  (Morphism.factorThrough_fac e _ _).trans (arcCentreProjection_hom e g n)

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))
  (u : Morphism U X) (hg : arcPullback e g = u.hom.appTop f)

include hg in
private theorem arcCentre_range :
    Set.range (u.comp (arcCentreU e g n)).hom ⊆ Set.range (nearbyZeroInclusion hX f).hom := by
  rw [nearbyZeroInclusion_range]
  rintro _ ⟨x, rfl⟩
  have hx := (arcInclusion_range e g n).le (Set.mem_range_self x)
  have hz := (mem_arcLocus_iff e g n _).mp hx |>.2 0
  have hcoeff : (jetPolynomial n g).coeff 0 ∈ ((arcInclusion e g n).hom x).asIdeal := by
    simpa only [Fin.val_zero, ite_eq_right n.ne_zero.symm, sub_zero] using hz
  have hmem := arcCentreProjection_mem e g n hcoeff
  have hfac : e.hom ((arcCentreU e g n).hom x) = (arcCentreProjection e g n).hom x :=
    congrArg (fun a : (arcObject e g n).scheme ⟶ (rationalAffineObject (0 : Fin m → ℚ)).scheme =>
      a x) (Morphism.factorThrough_fac e _ _)
  change u.hom ((arcCentreU e g n).hom x) ∉ X.scheme.basicOpen f
  rw [← SetLike.mem_coe, ← Set.mem_preimage]
  change (arcCentreU e g n).hom x ∉ (u.hom ⁻¹ᵁ X.scheme.basicOpen f : Set U.scheme)
  rw [Scheme.preimage_basicOpen_top, ← hg]
  let s := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) ℂ))).inv g
  change (arcCentreU e g n).hom x ∉ (U.scheme.basicOpen (e.hom.appTop s) : Set U.scheme)
  rw [← Scheme.preimage_basicOpen_top]
  change e.hom ((arcCentreU e g n).hom x) ∈
    (↑((rationalAffineObject (0 : Fin m → ℚ)).scheme.basicOpen s) : Set _)ᶜ
  rw [hfac, arcBasicOpen_eq g]
  exact Set.singleton_subset_iff.mpr hmem

/-- The centre of an arc as a morphism to the reduced zero locus of the function. -/
def arcCentre : Morphism (arcObject e g n) (nearbyZero hX f) :=
  (nearbyZeroInclusion hX f).factorThrough (u.comp (arcCentreU e g n))
    (arcCentre_range e g n hX f u hg)

/-- Including the centre in the ambient variety agrees with evaluation at zero in the chart. -/
theorem arcCentre_comp :
    (arcCentre e g n hX f u hg).hom ≫ (nearbyZeroInclusion hX f).hom =
      (arcCentreU e g n).hom ≫ u.hom :=
  Morphism.factorThrough_fac _ _ _

end Centres

section ArcClasses

variable {X : Object}

private theorem arcChartWeights_eq_zero (P : TubePresentation X)
    (hP : ∀ α i, P.b α i = 0) (α : P.ι) : P.q α = 0 := by
  funext i
  change P.q α i = 0
  rw [P.hb α i, hP α i, Int.cast_zero, zero_div]

private def arcRetargetEmbedding {m : ℕ} {U : Object} {q r : Fin m → ℚ}
    (h : q = r) (e : Morphism U (rationalAffineObject q)) :
    Morphism U (rationalAffineObject r) := by
  refine ⟨?_, ?_, ?_⟩
  · exact e.hom
  · exact e.overC
  · subst r
    exact e.equivariant

/-- The embedding of a zero-weight chart into affine space with trivial action. -/
def arcChartEmbedding (P : TubePresentation X) (hP : ∀ α i, P.b α i = 0) (α : P.ι) :
    Morphism (P.U α) (rationalAffineObject (0 : Fin (P.m α) → ℚ)) :=
  arcRetargetEmbedding (arcChartWeights_eq_zero P hP α) (P.emb α)

private theorem arcRetargetEmbedding_isClosed {m : ℕ} {U : Object} {q r : Fin m → ℚ}
    (h : q = r) (e : Morphism U (rationalAffineObject q)) (he : IsClosedImmersion e.hom) :
    IsClosedImmersion (arcRetargetEmbedding h e).hom := by
  subst r
  exact he

/-- The zero-weight affine chart embedding remains a closed immersion. -/
theorem arcChartEmbedding_isClosed (P : TubePresentation X) (hP : ∀ α i, P.b α i = 0)
    (α : P.ι) : IsClosedImmersion (arcChartEmbedding P hP α).hom :=
  arcRetargetEmbedding_isClosed (arcChartWeights_eq_zero P hP α) (P.emb α) (P.emb_closed α)

/-- The unweighted embedding uses the same pullback on polynomials as the original chart. -/
theorem arcChartEmbedding_pullback (P : TubePresentation X) (hP : ∀ α i, P.b α i = 0)
    (α : P.ι) (g : MvPolynomial (Fin (P.m α)) ℂ) :
    arcPullback (arcChartEmbedding P hP α) g = arcPullback (P.emb α) g :=
  rfl

/-- Chart polynomials with a proof that they pull back to the chosen regular function. -/
structure ArcPolynomialRepresentatives (P : TubePresentation X) (f : Γ(X.scheme, ⊤)) where
  polynomial : ∀ α, MvPolynomial (Fin (P.m α)) ℂ
  represents : ∀ α, arcPullback (P.emb α) (polynomial α) = (P.incl α).hom.appTop f

/-- Every chart admits a polynomial representative of the restricted regular function. -/
theorem exists_arcPolynomialRepresentatives (P : TubePresentation X) (f : Γ(X.scheme, ⊤)) :
    Nonempty (ArcPolynomialRepresentatives P f) := by
  have h (α : P.ι) : ∃ g, arcPullback (P.emb α) g = (P.incl α).hom.appTop f := by
    let nearbyArcsOriginalClosed := P.emb_closed α
    exact arcPullback_surjective (P.emb α) _
  choose g hg using h
  exact ⟨⟨g, hg⟩⟩

attribute [local instance] TubePresentation.fintype

private theorem arcCentre_preimage_constructible {U A : Object} (p : Morphism A U)
    {D : Set U.scheme} (hD : IsConstructible D) : IsConstructible (p.hom ⁻¹' D) := by
  let nearbyArcsNoetherian := A.noetherian
  exact hD.preimage p.hom.continuous (fun _ _ _ _ _ _ => NoetherianSpace.isCompact _)

private theorem arcCentre_preimage_invariant {U A : Object} (p : Morphism A U)
    {D : Set U.scheme} (hD : U.Invariant D) : A.Invariant (p.hom ⁻¹' D) := by
  intro η x
  change p.hom (schemePointAction A.action η x) ∈ D ↔ p.hom x ∈ D
  have h := congrArg (fun a : A.scheme ⟶ U.scheme => a x) (p.equivariant η)
  change p.hom (schemePointAction A.action η x) = schemePointAction U.action η (p.hom x) at h
  rw [h]
  exact hD η (p.hom x)

/-- The class over the zero locus of arcs with the prescribed order and leading coefficient. -/
def arcClass (hX : TrivialAction X) (P : TubePresentation X) (hP : ∀ α i, P.b α i = 0)
    (f : Γ(X.scheme, ⊤)) (g : ArcPolynomialRepresentatives P f) (n : ℕ+) :
    K0 (nearbyZero hX f) :=
  ∑ α, let e := arcChartEmbedding P hP α
       letI _nearbyArcsClosed : IsClosedImmersion e.hom := arcChartEmbedding_isClosed P hP α
       let p := arcCentreU e (g.polynomial α) n
       K0.constructibleCls
         ⟨arcObject e (g.polynomial α) n,
          arcCentre e (g.polynomial α) n hX f (P.incl α)
            ((arcChartEmbedding_pullback P hP α _).trans (g.represents α))⟩
         (p.hom ⁻¹' P.C α) (arcCentre_preimage_constructible p (P.C_constructible α))
         (arcCentre_preimage_invariant p (P.C_invariant α))

/-- The coefficients of the motivic zeta series, normalized by the relative dimension. -/
def zetaCoeff (hX : TrivialAction X) (P : TubePresentation X) (hP : ∀ α i, P.b α i = 0)
    (f : Γ(X.scheme, ⊤)) (g : ArcPolynomialRepresentatives P f) (d : ℕ) :
    ℕ → RS (nearbyZero hX f) :=
  fun n => if hn : n = 0 then 0 else
    (↑(Lunit⁻¹ ^ (n * d)) : Rloc) • RS.ofK0 _ (arcClass hX P hP f g ⟨n, Nat.pos_of_ne_zero hn⟩)

/-- The arc class is independent of the charts and polynomial representatives. -/
def ArcClassIndependent (X : Object) (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) : Prop :=
  ∀ (P : TubePresentation X) (hP : ∀ α i, P.b α i = 0) (g : ArcPolynomialRepresentatives P f)
    (P' : TubePresentation X) (hP' : ∀ α i, P'.b α i = 0) (g' : ArcPolynomialRepresentatives P' f)
    (n : ℕ+), arcClass hX P hP f g n = arcClass hX P' hP' f g' n

end ArcClasses

/-- The complex algebra of polynomials in the jet parameter modulo its `(n + 1)`-st power. -/
abbrev arcJetRing (n : ℕ+) : Type :=
  AdjoinRoot ((Polynomial.X : Polynomial ℂ) ^ ((n : ℕ) + 1))

/-- The class of the jet parameter in the truncated polynomial algebra. -/
def arcJetT (n : ℕ+) : arcJetRing n := AdjoinRoot.root _

private theorem arcJetT_pow_succ (n : ℕ+) : arcJetT n ^ ((n : ℕ) + 1) = 0 := by
  rw [arcJetT, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

private def arcJetCoeffs (n : ℕ+) (p : arcJetRing n) (k : Fin ((n : ℕ) + 1)) : ℂ :=
  (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow (R := ℂ) ((n : ℕ) + 1)) p).coeff k

private theorem arcJetCoeffs_mk (n : ℕ+) (p : Polynomial ℂ) (k : Fin ((n : ℕ) + 1)) :
    arcJetCoeffs n (AdjoinRoot.mk _ p) k = p.coeff k := by
  rw [arcJetCoeffs, AdjoinRoot.modByMonicHom_mk, Polynomial.modByMonic_eq_sub_mul_div,
    Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le_of_gt k.isLt), sub_zero]

private def arcJetExpansion (n : ℕ+) (a : Fin ((n : ℕ) + 1) → ℂ) : arcJetRing n :=
  AdjoinRoot.mk _ (∑ k : Fin ((n : ℕ) + 1), Polynomial.monomial (k : ℕ) (a k))

private theorem arcJetExpansion_eq_sum (n : ℕ+) (a : Fin ((n : ℕ) + 1) → ℂ) :
    arcJetExpansion n a = ∑ k, algebraMap ℂ (arcJetRing n) (a k) * arcJetT n ^ (k : ℕ) := by
  rw [arcJetExpansion, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
    AdjoinRoot.mk_X]
  rfl

private theorem arcJetExpansion_coeffs (n : ℕ+) (p : arcJetRing n) :
    arcJetExpansion n (arcJetCoeffs n p) = p := by
  induction p using AdjoinRoot.induction_on with
  | ih p =>
    simp_rw [arcJetExpansion, arcJetCoeffs, AdjoinRoot.modByMonicHom_mk]
    rw [Polynomial.sum_modByMonic_coeff (Polynomial.monic_X_pow (R := ℂ) ((n : ℕ) + 1))
      (n := (n : ℕ) + 1) (by simp)]
    simpa only [AdjoinRoot.modByMonicHom_mk] using
      (AdjoinRoot.mk_leftInverse (Polynomial.monic_X_pow (R := ℂ) ((n : ℕ) + 1))
        (AdjoinRoot.mk _ p))

private theorem arcJetCoeffs_expansion (n : ℕ+) (a : Fin ((n : ℕ) + 1) → ℂ) :
    arcJetCoeffs n (arcJetExpansion n a) = a := by
  funext k
  rw [arcJetExpansion, arcJetCoeffs_mk, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_monomial, Fin.val_inj]

private theorem arcJetCoeffs_injective (n : ℕ+) : Function.Injective (arcJetCoeffs n) :=
  Function.LeftInverse.injective (arcJetExpansion_coeffs n)

private theorem arcJetCoeffs_zero (n : ℕ+) (k : Fin ((n : ℕ) + 1)) :
    arcJetCoeffs n 0 k = 0 := by simp [arcJetCoeffs]

private theorem arcJetCoeffs_top (n : ℕ+) (k : Fin ((n : ℕ) + 1)) :
    arcJetCoeffs n (arcJetT n ^ (n : ℕ)) k = if k.val = (n : ℕ) then 1 else 0 := by
  rw [arcJetT, ← AdjoinRoot.mk_X, ← map_pow, arcJetCoeffs_mk, Polynomial.coeff_X_pow]

/-- The algebra map that sends the jet parameter to zero. -/
def arcJetAtZero (n : ℕ+) : arcJetRing n →ₐ[ℂ] ℂ :=
  AdjoinRoot.liftAlgHom _ (AlgHom.id ℂ ℂ) 0 (by simp)

/-- Reparametrization of the truncated polynomial algebra by `t ↦ ε t`. -/
def arcJetScale (n : ℕ+) (ε : ℂ) : arcJetRing n →ₐ[ℂ] arcJetRing n :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℂ _) (algebraMap ℂ _ ε * arcJetT n) (by
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, mul_pow, arcJetT_pow_succ, mul_zero])

private theorem arcJetAtZero_expansion (n : ℕ+) (a : Fin ((n : ℕ) + 1) → ℂ) :
    arcJetAtZero n (arcJetExpansion n a) = a 0 := by
  rw [arcJetExpansion_eq_sum, map_sum, Finset.sum_eq_single 0]
  · rw [Fin.val_zero, pow_zero, mul_one, AlgHom.commutes]
    rfl
  · intro k _ hk
    have hk' : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
    simp [arcJetAtZero, arcJetT, AdjoinRoot.liftAlgHom_root, zero_pow hk']
  · simp

private theorem arcJetScale_t (n : ℕ+) (ε : ℂ) :
    arcJetScale n ε (arcJetT n) = algebraMap ℂ _ ε * arcJetT n :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem arcJetScale_expansion (n : ℕ+) (ε : ℂ) (a : Fin ((n : ℕ) + 1) → ℂ) :
    arcJetScale n ε (arcJetExpansion n a) =
      arcJetExpansion n (fun k => ε ^ (k : ℕ) * a k) := by
  rw [arcJetExpansion_eq_sum, arcJetExpansion_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, AlgHom.commutes, map_pow, arcJetScale_t, mul_pow, map_mul, map_pow]
  ring

private def arcJetTupleEquiv (m : ℕ) (n : ℕ+) :
    (Fin (m * ((n : ℕ) + 1)) → ℂ) ≃ (Fin m → arcJetRing n) where
  toFun a i := arcJetExpansion n (fun k => a (jetIndex n i k))
  invFun a j := let ik := finProdFinEquiv.symm j; arcJetCoeffs n (a ik.1) ik.2
  left_inv a := by
    funext j
    change arcJetCoeffs n (arcJetExpansion n _) _ = _
    rw [arcJetCoeffs_expansion]
    exact congrArg a (finProdFinEquiv.apply_symm_apply j)
  right_inv a := by
    funext i
    change arcJetExpansion n _ = _
    have h (k : Fin ((n : ℕ) + 1)) : finProdFinEquiv.symm (jetIndex n i k) = (i, k) :=
      finProdFinEquiv.symm_apply_apply (i, k)
    simp_rw [h]
    exact arcJetExpansion_coeffs n (a i)

private theorem arcJetTuple_aeval_coeff {m : ℕ} (n : ℕ+)
    (a : Fin (m * ((n : ℕ) + 1)) → ℂ) (F : MvPolynomial (Fin m) ℂ)
    (k : Fin ((n : ℕ) + 1)) :
    arcJetCoeffs n (MvPolynomial.aeval (arcJetTupleEquiv m n a) F) k =
      MvPolynomial.aeval a ((jetPolynomial n F).coeff k) := by
  let lift := (AdjoinRoot.mkₐ ((Polynomial.X : Polynomial ℂ) ^ ((n : ℕ) + 1))).comp
    (Polynomial.mapAlgHom (MvPolynomial.aeval (R := ℂ) a))
  have h : MvPolynomial.aeval (arcJetTupleEquiv m n a) =
      lift.comp (MvPolynomial.aeval (R := ℂ) (fun i => ∑ j : Fin ((n : ℕ) + 1),
        Polynomial.monomial j.val (MvPolynomial.X (jetIndex n i j)))) := by
    ext i
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
    change arcJetExpansion n _ = AdjoinRoot.mk _ (Polynomial.mapAlgHom _ _)
    rw [arcJetExpansion, map_sum]
    simp [Polynomial.mapAlgHom]
  rw [h]
  change arcJetCoeffs n (AdjoinRoot.mk _ (Polynomial.mapAlgHom _ (jetPolynomial n F))) k = _
  rw [arcJetCoeffs_mk, Polynomial.coeff_mapAlgHom_apply]

section ArcPointComparison

variable {m : ℕ} {U : Object} (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
variable [IsClosedImmersion e.hom] (g : MvPolynomial (Fin m) ℂ) (n : ℕ+)

private theorem arcJetTuple_mem_iff (a : Fin (m * ((n : ℕ) + 1)) → ℂ) :
    a ∈ embeddedPoints (arcInclusion e g n) ℂ ↔
      arcJetTupleEquiv m n a ∈ embeddedPoints e (arcJetRing n) ∧
      MvPolynomial.aeval (arcJetTupleEquiv m n a) g = arcJetT n ^ (n : ℕ) := by
  rw [arcObject_point_coords_iff, mem_embeddedPoints_iff]
  constructor
  · rintro ⟨hF, hg⟩
    refine ⟨fun F h => arcJetCoeffs_injective n (funext fun k => ?_),
      arcJetCoeffs_injective n (funext fun k => ?_)⟩
    · rw [arcJetTuple_aeval_coeff, arcJetCoeffs_zero]
      exact hF F h k
    · rw [arcJetTuple_aeval_coeff, arcJetCoeffs_top]
      exact hg k
  · rintro ⟨hF, hg⟩
    refine ⟨fun F h k => ?_, fun k => ?_⟩
    · rw [← arcJetTuple_aeval_coeff, hF F h, arcJetCoeffs_zero]
    · rw [← arcJetTuple_aeval_coeff, hg, arcJetCoeffs_top]

private def arcJetEmbeddedEquiv :
    embeddedPoints (arcInclusion e g n) ℂ ≃
      {a : embeddedPoints e (arcJetRing n) //
        MvPolynomial.aeval a.val g = arcJetT n ^ (n : ℕ)} where
  toFun a := ⟨⟨arcJetTupleEquiv m n a.val, ((arcJetTuple_mem_iff e g n _).mp a.property).1⟩,
    ((arcJetTuple_mem_iff e g n _).mp a.property).2⟩
  invFun a := ⟨(arcJetTupleEquiv m n).symm a.val.val, by
    rw [arcJetTuple_mem_iff, Equiv.apply_symm_apply]
    exact ⟨a.val.property, a.property⟩⟩
  left_inv a := Subtype.ext ((arcJetTupleEquiv m n).symm_apply_apply a.val)
  right_inv a := Subtype.ext (Subtype.ext ((arcJetTupleEquiv m n).apply_symm_apply a.val.val))

set_option maxHeartbeats 1000000 in
/-- Complex points of the arc variety are jets whose polynomial value is the prescribed power of the parameter. -/
def arcObject_points :
    (arcObject e g n).Points ℂ ≃
      {x : U.Points (arcJetRing n) //
        MvPolynomial.aeval (affinePointsEquiv 0 (arcJetRing n) (x.map e)) g =
          arcJetT n ^ (n : ℕ)} :=
  (embeddedPointsEquiv (arcInclusion e g n) ℂ).trans <|
    (arcJetEmbeddedEquiv e g n).trans <|
      ((embeddedPointsEquiv e (arcJetRing n)).subtypeEquivOfSubtype
        (p := fun a : embeddedPoints e (arcJetRing n) =>
          MvPolynomial.aeval (R := ℂ) a.val g = arcJetT n ^ (n : ℕ))).symm

set_option maxHeartbeats 1000000 in
private theorem arcObject_points_coords (x : (arcObject e g n).Points ℂ) :
    affinePointsEquiv 0 (arcJetRing n) ((arcObject_points e g n x).val.map e) =
      arcJetTupleEquiv m n
        (affinePointsEquiv (jetWeights m n) ℂ (x.map (arcInclusion e g n))) := by
  change ((embeddedPointsEquiv e (arcJetRing n))
    ((embeddedPointsEquiv e (arcJetRing n)).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

end ArcPointComparison

private theorem arcAffine_aeval_spec {l : ℕ} {q : Fin l → ℚ}
    {R : Type} [CommRing R] [Algebra ℂ R] (x : (rationalAffineObject q).Points R) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (affinePointsEquiv q R x)).toRingHom) =
      x.hom := by
  have h : MvPolynomial.aeval (affinePointsEquiv q R x) = specOverAlgHom x.hom x.overC := by
    ext i
    rw [MvPolynomial.aeval_X]
    rfl
  rw [h, specOverAlgHom_map]

private theorem arcAffine_baseChange {l : ℕ} {q : Fin l → ℚ}
    {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']
    (x : (rationalAffineObject q).Points R) (φ : R →ₐ[ℂ] R') (i : Fin l) :
    affinePointsEquiv q R' (x.baseChange φ) i = φ (affinePointsEquiv q R x i) := by
  have h : MvPolynomial.aeval (affinePointsEquiv q R' (x.baseChange φ)) =
      φ.comp (MvPolynomial.aeval (affinePointsEquiv q R x)) := by
    apply specMapAlgHom_injective
    dsimp only
    rw [arcAffine_aeval_spec, specMapAlgHom_comp, arcAffine_aeval_spec]
    rfl
  simpa using AlgHom.congr_fun h (MvPolynomial.X i)

section ArcPointCompatibility

variable {m : ℕ} {U : Object} (e : Morphism U (rationalAffineObject (0 : Fin m → ℚ)))
variable [IsClosedImmersion e.hom] (g : MvPolynomial (Fin m) ℂ) (n : ℕ+)

private theorem arcCentreU_coords (x : (arcObject e g n).Points ℂ) (i : Fin m) :
    affinePointsEquiv 0 ℂ ((x.map (arcCentreU e g n)).map e) i =
      affinePointsEquiv (jetWeights m n) ℂ (x.map (arcInclusion e g n)) (jetIndex n i 0) := by
  have h : MvPolynomial.aeval (affinePointsEquiv 0 ℂ ((x.map (arcCentreU e g n)).map e)) =
      (MvPolynomial.aeval
        (affinePointsEquiv (jetWeights m n) ℂ (x.map (arcInclusion e g n)))).comp
        (MvPolynomial.rename (R := ℂ) (fun i : Fin m => jetIndex n i 0)) := by
    apply specMapAlgHom_injective
    dsimp only
    rw [arcAffine_aeval_spec, specMapAlgHom_comp, arcAffine_aeval_spec]
    change (x.hom ≫ (arcCentreU e g n).hom) ≫ e.hom =
      (x.hom ≫ (arcInclusion e g n).hom) ≫ _
    rw [Category.assoc, Category.assoc, arcCentreU_comp]
  simpa using AlgHom.congr_fun h (MvPolynomial.X i)

/-- The centre map evaluates the corresponding jet at parameter zero. -/
theorem arcObject_points_centre (x : (arcObject e g n).Points ℂ) :
    x.map (arcCentreU e g n) = (arcObject_points e g n x).val.baseChange (arcJetAtZero n) := by
  apply (embeddedPointsEquiv e ℂ).injective
  apply Subtype.ext
  funext i
  change affinePointsEquiv 0 ℂ ((x.map (arcCentreU e g n)).map e) i =
    affinePointsEquiv 0 ℂ (((arcObject_points e g n x).val.baseChange (arcJetAtZero n)).map e) i
  rw [← Object.Points.map_baseChange, arcAffine_baseChange, arcObject_points_coords,
    arcCentreU_coords]
  exact (arcJetAtZero_expansion n (fun k =>
    affinePointsEquiv (jetWeights m n) ℂ (x.map (arcInclusion e g n)) (jetIndex n i k))).symm

/-- On arcs, a compatible root system acts by scaling the jet parameter by its level-`n` root. -/
theorem arcObject_points_action (η : CompatibleRoots ℂ) (x : (arcObject e g n).Points ℂ) :
    (arcObject_points e g n (pointAction η x)).val =
      (arcObject_points e g n x).val.baseChange (arcJetScale n (η.val n : ℂ)) := by
  apply (embeddedPointsEquiv e (arcJetRing n)).injective
  apply Subtype.ext
  funext i
  change affinePointsEquiv 0 (arcJetRing n)
      ((arcObject_points e g n (pointAction η x)).val.map e) i =
    affinePointsEquiv 0 (arcJetRing n)
      (((arcObject_points e g n x).val.baseChange (arcJetScale n (η.val n : ℂ))).map e) i
  rw [← Object.Points.map_baseChange, arcAffine_baseChange, arcObject_points_coords,
    arcObject_points_coords]
  change arcJetExpansion n _ = arcJetScale n (η.val n : ℂ) (arcJetExpansion n _)
  rw [arcJetScale_expansion]
  congr 1
  funext k
  let b (j : Fin (m * ((n : ℕ) + 1))) : ℤ := ((finProdFinEquiv.symm j).2.val : ℤ)
  have hb (j : Fin (m * ((n : ℕ) + 1))) : jetWeights m n j = (b j : ℚ) / (n : ℕ) := by
    simp only [b, jetWeights, Int.cast_natCast]
  rw [pointAction_map, affinePointsEquiv_action n b hb]
  have hbk : b (jetIndex n i k) = (k.val : ℤ) := by
    exact congrArg (fun p : Fin m × Fin ((n : ℕ) + 1) => (p.2.val : ℤ))
      (finProdFinEquiv.symm_apply_apply (i, k))
  rw [hbk, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

/-- Each `n`-th root acts by reparametrization for every compatible lift. -/
theorem arcObject_points_action_atRoot (ε : rootsOfUnity (n : ℕ) ℂ) :
    (∃ η : CompatibleRoots ℂ, finiteRootProjection n η = ε) ∧
      ∀ η : CompatibleRoots ℂ, finiteRootProjection n η = ε →
        ∀ x : (arcObject e g n).Points ℂ,
          (arcObject_points e g n (pointAction η x)).val =
            (arcObject_points e g n x).val.baseChange (arcJetScale n (ε.val : ℂ)) := by
  refine ⟨finiteRootProjection_surjective n ε, ?_⟩
  intro η hη x
  have h : η.val n = ε.val := congrArg Subtype.val hη
  rw [arcObject_points_action, h]

omit [IsClosedImmersion e.hom] in
private theorem arcPoint_eval_eq {R : Type} [CommRing R] [Algebra ℂ R] {X : Object}
    (u : Morphism U X) (f : Γ(X.scheme, ⊤))
    (hg : arcPullback e g = u.hom.appTop f) (x : U.Points R) :
    MvPolynomial.aeval (affinePointsEquiv 0 R (x.map e)) g =
      ((x.map u).hom.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) f := by
  let α : MvPolynomial (Fin m) ℂ →ₐ[ℂ] R :=
    MvPolynomial.aeval (affinePointsEquiv 0 R (x.map e))
  have h : CommRingCat.ofHom α.toRingHom =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin m) ℂ))).inv ≫
        (x.hom ≫ e.hom).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom := by
    rw [← show Spec.map (CommRingCat.ofHom α.toRingHom) = x.hom ≫ e.hom from
      arcAffine_aeval_spec (x.map e), Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  change CommRingCat.ofHom α.toRingHom g = _
  rw [h, Scheme.Hom.comp_appTop, ← Category.assoc, CommRingCat.comp_apply]
  change (x.hom.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) (arcPullback e g) = _
  rw [hg]
  change _ = ((x.hom ≫ u.hom).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) f
  rw [Scheme.Hom.comp_appTop, Category.assoc]
  rfl

/-- If the polynomial represents the original function, the jet condition is evaluation of that function. -/
def arcObject_points_f {X : Object} (u : Morphism U X) (f : Γ(X.scheme, ⊤))
    (hg : arcPullback e g = u.hom.appTop f) :
    (arcObject e g n).Points ℂ ≃
      {x : U.Points (arcJetRing n) //
        ((x.map u).hom.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (arcJetRing n))).hom) f =
          arcJetT n ^ (n : ℕ)} :=
  (arcObject_points e g n).trans (Equiv.subtypeEquivRight fun x => by
    rw [arcPoint_eval_eq e g u f hg])

/-- The centre in the zero locus maps to the parameter-zero point of the original variety. -/
theorem arcObject_points_centre_f {X : Object} (hX : TrivialAction X) (u : Morphism U X)
    (f : Γ(X.scheme, ⊤)) (hg : arcPullback e g = u.hom.appTop f)
    (x : (arcObject e g n).Points ℂ) :
    (x.map (arcCentre e g n hX f u hg)).map (nearbyZeroInclusion hX f) =
      ((arcObject_points_f e g n u f hg x).val.baseChange (arcJetAtZero n)).map u := by
  change (x.map (arcCentre e g n hX f u hg)).map (nearbyZeroInclusion hX f) =
    ((arcObject_points e g n x).val.baseChange (arcJetAtZero n)).map u
  rw [← arcObject_points_centre e g n x]
  apply Object.Points.ext
  change (x.hom ≫ (arcCentre e g n hX f u hg).hom) ≫ (nearbyZeroInclusion hX f).hom =
    (x.hom ≫ (arcCentreU e g n).hom) ≫ u.hom
  rw [Category.assoc, Category.assoc, arcCentre_comp]

end ArcPointCompatibility

section Limits

variable {M : Type*} [AddCommGroup M] [Module Rloc M]

/-- The coefficient of degree `k` when a polynomial multiplies a module-valued series. -/
def seriesConv (Q : Polynomial Rloc) (Z : ℕ → M) (k : ℕ) : M :=
  ∑ i ∈ Finset.range (k + 1), Q.coeff i • Z (k - i)

/-- A module-valued series has limit `c` when clearing a dagger denominator produces
a numerator of at most the denominator's degree and with top coefficient
equal to the denominator's leading coefficient times `c`. -/
def HasLimitM (A : Rlocˣ) (Z : ℕ → M) (c : M) : Prop :=
  ∃ Q ∈ RationalSeries.daggerDenominators A,
    (∀ k, Q.natDegree < k → seriesConv Q Z k = 0) ∧
    seriesConv Q Z Q.natDegree = Q.leadingCoeff • c

private theorem seriesConv_mul (P Q : Polynomial Rloc) (Z : ℕ → M) (k : ℕ) :
    seriesConv (P * Q) Z k = seriesConv P (seriesConv Q Z) k := by
  let nearbyArcsOppositeModule : Module Rlocᵐᵒᵖ M :=
    Module.compHom M (RingEquiv.toOpposite Rloc).symm.toRingHom
  let nearbyArcsCentralScalar : IsCentralScalar Rloc M := ⟨fun _ _ => rfl⟩
  let i : Rloc →+* TrivSqZeroExt Rloc M := TrivSqZeroExt.inlHom Rloc M
  let z (Z : ℕ → M) : PowerSeries (TrivSqZeroExt Rloc M) :=
    PowerSeries.mk fun n => TrivSqZeroExt.inr (Z n)
  have h (Q : Polynomial Rloc) (Z : ℕ → M) :
      (Q.map i : PowerSeries (TrivSqZeroExt Rloc M)) * z Z = z (seriesConv Q Z) := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.coeff_coe, Polynomial.coeff_map, z, PowerSeries.coeff_mk,
      i, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.inl_mul_inr,
      seriesConv, TrivSqZeroExt.inr_sum]
  have he := calc
    z (seriesConv (P * Q) Z) = ((P * Q).map i : PowerSeries _) * z Z := (h _ _).symm
    _ = (P.map i : PowerSeries _) * ((Q.map i : PowerSeries _) * z Z) := by
      rw [Polynomial.map_mul, Polynomial.coe_mul, mul_assoc]
    _ = z (seriesConv P (seriesConv Q Z)) := by rw [h, h]
  exact TrivSqZeroExt.inr_injective (R := Rloc) <|
    by simpa only [z, PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff k) he

private theorem seriesConv_eq_zero_of_lt (Q : Polynomial Rloc) {Z : ℕ → M} {d k : ℕ}
    (hZ : ∀ j, d < j → Z j = 0) (hk : Q.natDegree + d < k) :
    seriesConv Q Z k = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hd : Q.natDegree < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd, zero_smul]
  · rw [hZ (k - i) (by omega), smul_zero]

private theorem seriesConv_natDegree_add (Q : Polynomial Rloc) {Z : ℕ → M} {d : ℕ}
    (hZ : ∀ j, d < j → Z j = 0) :
    seriesConv Q Z (Q.natDegree + d) = Q.leadingCoeff • Z d := by
  unfold seriesConv
  rw [Finset.sum_eq_single Q.natDegree]
  · rw [Nat.add_sub_cancel_left, Polynomial.coeff_natDegree]
  · intro i hi hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hZ _ (by omega), smul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_smul]
  · simp

private theorem seriesConv_add (Q : Polynomial Rloc) (Z W : ℕ → M) (k : ℕ) :
    seriesConv Q (Z + W) k = seriesConv Q Z k + seriesConv Q W k := by
  simp only [seriesConv, Pi.add_apply, smul_add, Finset.sum_add_distrib]

private theorem seriesConv_smul (Q : Polynomial Rloc) (r : Rloc) (Z : ℕ → M) (k : ℕ) :
    seriesConv Q (r • Z) k = r • seriesConv Q Z k := by
  simp only [seriesConv, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- A rational series with values in a module has at most one limit. -/
theorem HasLimitM.unique {A : Rlocˣ} {Z : ℕ → M} {c c' : M}
    (h : HasLimitM A Z c) (h' : HasLimitM A Z c') : c = c' := by
  obtain ⟨Q, hQ, hz, hc⟩ := h
  obtain ⟨Q', hQ', hz', hc'⟩ := h'
  have hleft : seriesConv (Q * Q') Z (Q.natDegree + Q'.natDegree) =
      (Q.leadingCoeff * Q'.leadingCoeff) • c' := by
    rw [seriesConv_mul, seriesConv_natDegree_add Q hz', hc', mul_smul]
  have hright : seriesConv (Q * Q') Z (Q.natDegree + Q'.natDegree) =
      (Q.leadingCoeff * Q'.leadingCoeff) • c := by
    rw [mul_comm Q Q', add_comm Q.natDegree, seriesConv_mul,
      seriesConv_natDegree_add Q' hz, hc, smul_comm, mul_smul]
  exact ((RationalSeries.isUnit_leadingCoeff A hQ).mul
    (RationalSeries.isUnit_leadingCoeff A hQ')).smul_left_cancel.mp
    (hright.symm.trans hleft)

/-- The sum of two module-valued rational series has the sum of their limits. -/
theorem HasLimitM.add {A : Rlocˣ} {Z W : ℕ → M} {c d : M}
    (h : HasLimitM A Z c) (h' : HasLimitM A W d) : HasLimitM A (Z + W) (c + d) := by
  rcases subsingleton_or_nontrivial Rloc with hR | hR
  · have nearbyArcsSubsingletonModule : Subsingleton M := Module.subsingleton Rloc M
    exact ⟨1, one_mem _, fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  obtain ⟨Q, hQ, hz, hc⟩ := h
  obtain ⟨Q', hQ', hw, hd⟩ := h'
  have hdeg := RationalSeries.natDegree_mul_of_mem A hQ hQ'
  refine ⟨Q * Q', mul_mem hQ hQ', ?_, ?_⟩
  · intro k hk
    rw [hdeg] at hk
    rw [seriesConv_add, mul_comm Q Q', seriesConv_mul,
      seriesConv_eq_zero_of_lt Q' hz (by omega), mul_comm Q' Q, seriesConv_mul,
      seriesConv_eq_zero_of_lt Q hw hk, add_zero]
  · rw [hdeg, seriesConv_add, mul_comm Q Q', add_comm Q.natDegree, seriesConv_mul,
      seriesConv_natDegree_add Q' hz, hc, smul_comm Q'.leadingCoeff,
      mul_comm Q' Q, add_comm Q'.natDegree, seriesConv_mul,
      seriesConv_natDegree_add Q hw, hd,
      RationalSeries.leadingCoeff_mul_of_mem A hQ hQ', smul_add]
    simp only [mul_smul]

/-- Scalar multiplication carries the limit to the same scalar multiple. -/
theorem HasLimitM.smul {A : Rlocˣ} {Z : ℕ → M} {c : M} (h : HasLimitM A Z c) (r : Rloc) :
    HasLimitM A (r • Z) (r • c) := by
  obtain ⟨Q, hQ, hZ, hc⟩ := h
  exact ⟨Q, hQ, fun k hk => by rw [seriesConv_smul, hZ k hk, smul_zero],
    by rw [seriesConv_smul, hc, smul_comm]⟩

/-- A linear map carries the limit to the image of the limit. -/
theorem HasLimitM.map {N : Type*} [AddCommGroup N] [Module Rloc N]
    {A : Rlocˣ} {Z : ℕ → M} {c : M} (h : HasLimitM A Z c) (f : M →ₗ[Rloc] N) :
    HasLimitM A (f ∘ Z) (f c) := by
  obtain ⟨Q, hQ, hZ, hc⟩ := h
  have hmap (k : ℕ) : seriesConv Q (f ∘ Z) k = f (seriesConv Q Z k) := by
    simp [seriesConv, map_sum]
  exact ⟨Q, hQ, fun k hk => by rw [hmap, hZ k hk, map_zero],
    by rw [hmap, hc, map_smul]⟩

private theorem seriesConv_coeff (Q : Polynomial Rloc) (φ : PowerSeries Rloc) (k : ℕ) :
    seriesConv Q (PowerSeries.coeff · φ) k = PowerSeries.coeff k ((Q : PowerSeries Rloc) * φ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [seriesConv, Polynomial.coeff_coe, smul_eq_mul]

/-- The module limit on the coefficient ring agrees with the formal power series limit. -/
theorem hasLimit_iff_hasLimitM (A : Rlocˣ) (φ : PowerSeries Rloc) (c : Rloc) :
    RationalSeries.HasLimit A φ c ↔ HasLimitM A (PowerSeries.coeff · φ) c := by
  constructor
  · rintro ⟨P, Q, hQ, h, hdeg, hc⟩
    refine ⟨Q, hQ, fun k hk => ?_, ?_⟩
    · rw [seriesConv_coeff, h, Polynomial.coeff_coe,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk)]
    · rw [seriesConv_coeff, h, Polynomial.coeff_coe, hc, smul_eq_mul, mul_comm]
  · rintro ⟨Q, hQ, hZ, hc⟩
    classical
    let v : Fin (Q.natDegree + 1) → Rloc := fun k => seriesConv Q (PowerSeries.coeff · φ) k
    refine ⟨Polynomial.ofFn (Q.natDegree + 1) v, Q, hQ, ?_, ?_, ?_⟩
    · ext k
      rw [Polynomial.coeff_coe, ← seriesConv_coeff]
      by_cases hk : k < Q.natDegree + 1
      · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hk]
      · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega), hZ k (by omega)]
    · exact Nat.lt_succ_iff.mp (Polynomial.ofFn_natDegree_lt (by omega) v)
    · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self _)]
      exact hc.trans (mul_comm _ _)

/-- A ring-valued rational series has the corresponding limit after applying a linear map. -/
theorem HasLimitM.of_ring {A : Rlocˣ} {φ : PowerSeries Rloc} {c : Rloc}
    (h : RationalSeries.HasLimit A φ c) (f : Rloc →ₗ[Rloc] M) :
    HasLimitM A (fun k => f (PowerSeries.coeff k φ)) (f c) :=
  ((hasLimit_iff_hasLimitM A φ c).mp h).map f

/-- The series for the fraction with numerator `A ^ e * T ^ r` and denominator
`1 - A ^ e * T ^ r`, multiplied by a module element `v`, has limit `-v`. -/
theorem HasLimitM.factor (A : Rlocˣ) (e : ℤ) {r : ℕ} (hr : 0 < r) (v : M) :
    HasLimitM A
      (fun k => PowerSeries.coeff k
        (((Polynomial.C (↑(A ^ e) : Rloc) * Polynomial.X ^ r : Polynomial Rloc) : PowerSeries Rloc) *
          PowerSeries.invOfUnit (RationalSeries.daggerFactor A e r : PowerSeries Rloc) 1) • v)
      (-v) := by
  let P : Polynomial Rloc := Polynomial.C (↑(A ^ e) : Rloc) * Polynomial.X ^ r
  let Q := RationalSeries.daggerFactor A e r
  let φ := (P : PowerSeries Rloc) * PowerSeries.invOfUnit (Q : PowerSeries Rloc) 1
  have hφ : RationalSeries.HasLimit A φ (-1) := by
    rcases subsingleton_or_nontrivial Rloc with hR | hR
    · exact RationalSeries.hasLimit_of_subsingleton A φ (-1)
    have hdeg : Q.natDegree = r := RationalSeries.natDegree_daggerFactor A e hr
    refine RationalSeries.hasLimit_of_fraction A (P := P) (Q := Q)
      (RationalSeries.daggerFactor_mem A e hr) ?_ ?_ ?_
    · have hc : PowerSeries.constantCoeff (Q : PowerSeries Rloc) = ↑(1 : Rlocˣ) := by
        simp [Q, RationalSeries.daggerFactor, hr.ne']
      change (Q : PowerSeries Rloc) * ((P : PowerSeries Rloc) *
        PowerSeries.invOfUnit (Q : PowerSeries Rloc) 1) = (P : PowerSeries Rloc)
      rw [mul_left_comm, PowerSeries.mul_invOfUnit _ _ hc, mul_one]
    · rw [hdeg]
      exact Polynomial.natDegree_C_mul_X_pow_le _ _
    · rw [hdeg, RationalSeries.leadingCoeff_daggerFactor A e hr]
      simp [P]
  simpa [P, Q, φ] using HasLimitM.of_ring hφ (LinearMap.toSpanSingleton Rloc M v)

end Limits

section NearbyClass

variable {X : Object} (hX : TrivialAction X)
  (P : TubePresentation X) (hP : ∀ α i, P.b α i = 0)
  (f : Γ(X.scheme, ⊤)) (g : ArcPolynomialRepresentatives P f) (d : ℕ)

/-- The nearby class is the negative of the zeta series limit at infinity. -/
def psi (h : ∃ c, HasLimitM Lunit (zetaCoeff hX P hP f g d) c) : RS (nearbyZero hX f) :=
  -h.choose

/-- The first nearby-cycle comparison formula, including existence of the limit. -/
def Prop23FirstFormula (X : Object) (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (d : ℕ)
    [SmoothOfRelativeDimension d X.toC] : Prop :=
  ∀ (P : TubePresentation X) (hP : ∀ α i, P.b α i = 0) (g : ArcPolynomialRepresentatives P f)
    (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f))
    (hc : c.cover = nearbyZeroCoordinates hX f a),
    HasLimitM Lunit (zetaCoeff hX P hP f g d)
      (-RS.ofK0 _ (volB c (KVF.cls (nearbyTube hX f a c hc))))

end NearbyClass

end MotivicDuality.Section2
