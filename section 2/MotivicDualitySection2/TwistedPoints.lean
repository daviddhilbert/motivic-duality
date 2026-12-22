import MotivicDualitySection2.VarietyPoints
import FubiniTheorems.Decomposition.RationalAffineVarieties
import FubiniTheorems.Decomposition.LinearAffineActions
import FubiniTheorems.Fubini.NativeMixedCoordinateMaps

/-! # Twisted points of an equivariant closed subvariety of affine space -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section6
open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4

namespace MotivicDuality.Section2

open Labelled (𝕌 VFU S_base)

variable {n : ℕ} {q : Fin n → ℚ} {X Y : Object}

private def affinePointEval (q : Fin n → ℚ) {R : Type} [CommRing R] [Algebra ℂ R]
    (x : (rationalAffineObject q).Points R) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] R :=
  specOverAlgHom x.hom x.overC

private theorem affinePointEval_spec (q : Fin n → ℚ) {R : Type} [CommRing R] [Algebra ℂ R]
    (x : (rationalAffineObject q).Points R) :
    Spec.map (CommRingCat.ofHom (affinePointEval q x).toRingHom) = x.hom :=
  specOverAlgHom_map x.hom x.overC

private def affinePointOfEval (q : Fin n → ℚ) {R : Type} [CommRing R] [Algebra ℂ R]
    (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] R) : (rationalAffineObject q).Points R where
  hom := Spec.map (CommRingCat.ofHom φ.toRingHom)
  overC := by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) = _
    rw [← Spec.map_comp]
    congr 1
    ext c
    exact φ.commutes c

/-- A point of rational affine space is determined by its coordinates. -/
def affinePointsEquiv (q : Fin n → ℚ) (R : Type) [CommRing R] [Algebra ℂ R] :
    (rationalAffineObject q).Points R ≃ (Fin n → R) where
  toFun x i := affinePointEval q x (MvPolynomial.X i)
  invFun a := affinePointOfEval q (MvPolynomial.aeval a)
  left_inv x := by
    apply Object.Points.ext
    have h : MvPolynomial.aeval (R := ℂ) (fun i => affinePointEval q x (MvPolynomial.X i)) =
        affinePointEval q x := by
      ext i
      exact MvPolynomial.aeval_X _ _
    change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) _).toRingHom) = x.hom
    rw [h, affinePointEval_spec]
  right_inv a := by
    have h : affinePointEval q (affinePointOfEval q (MvPolynomial.aeval a)) =
        MvPolynomial.aeval (R := ℂ) a := by
      apply specMapAlgHom_injective
      exact affinePointEval_spec q (affinePointOfEval q (MvPolynomial.aeval a))
    funext i
    change affinePointEval q (affinePointOfEval q (MvPolynomial.aeval a)) (MvPolynomial.X i) = a i
    rw [h, MvPolynomial.aeval_X]

/-- Coordinate tuples of points mapped into affine space by the given morphism. -/
def embeddedPoints (f : Morphism Y (rationalAffineObject q)) (R : Type)
    [CommRing R] [Algebra ℂ R] : Set (Fin n → R) :=
  Set.range (fun x : Y.Points R => affinePointsEquiv q R (x.map f))

/-- The defining ideal is the kernel of the pullback on global sections. -/
def embeddingIdeal (f : Morphism Y (rationalAffineObject q)) : Ideal (MvPolynomial (Fin n) ℂ) :=
  RingHom.ker (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) ℂ))).inv ≫
    f.hom.appTop).hom)

section ClosedEmbedding

local instance : IsAffine (rationalAffineObject q).scheme := by
  change IsAffine (Spec (CommRingCat.of (MvPolynomial (Fin n) ℂ)))
  infer_instance

private theorem embeddingIsAffine (f : Morphism Y (rationalAffineObject q))
    [IsClosedImmersion f.hom] : IsAffine Y.scheme :=
  (IsClosedImmersion.isAffine_surjective_of_isAffine f.hom).1

variable (f : Morphism Y (rationalAffineObject q)) [IsClosedImmersion f.hom]

attribute [local instance] chartAlgebra

private def embeddingPullback : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y.scheme, ⊤) := by
  letI := embeddingIsAffine f
  refine specOverAlgHom ((isAffineOpen_top Y.scheme).fromSpec ≫ f.hom) ?_
  change ((isAffineOpen_top Y.scheme).fromSpec ≫ f.hom) ≫ (rationalAffineObject q).toC =
    Spec.map (chartToC Y ⊤)
  rw [Category.assoc, f.overC, chartToC_spec Y (isAffineOpen_top Y.scheme)]

private theorem embeddingPullback_spec :
    Spec.map (CommRingCat.ofHom (embeddingPullback f).toRingHom) =
      (by
        letI := embeddingIsAffine f
        exact (isAffineOpen_top Y.scheme).fromSpec ≫ f.hom) := by
  unfold embeddingPullback
  exact specOverAlgHom_map _ _

private theorem embeddingPullback_toRingHom :
    (embeddingPullback f).toRingHom =
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) ℂ))).inv ≫ f.hom.appTop).hom := by
  let _ := embeddingIsAffine f
  apply congrArg CommRingCat.Hom.hom
  apply Spec.map_injective
  change Spec.map (CommRingCat.ofHom (embeddingPullback f).toRingHom) = _
  rw [embeddingPullback_spec, Spec.map_comp, ← Scheme.isoSpec_Spec_inv,
    IsAffineOpen.fromSpec_top]
  exact (Scheme.isoSpec_inv_naturality f.hom).symm

private abbrev embeddingCoordinates : AffineCoordinates Y where
  m := 1
  U _ := ⊤
  affine _ := by
    let _ := embeddingIsAffine f
    exact isAffineOpen_top Y.scheme
  cover x := ⟨0, trivial⟩
  n _ := n
  coord _ i := embeddingPullback f (MvPolynomial.X i)
  generates _ := by
    have h : MvPolynomial.aeval (R := ℂ) (fun i => embeddingPullback f (MvPolynomial.X i)) =
        embeddingPullback f := by
      ext i
      exact MvPolynomial.aeval_X _ _
    rw [h]
    change Function.Surjective (embeddingPullback f).toRingHom
    rw [embeddingPullback_toRingHom]
    exact (IsClosedImmersion.isAffine_surjective_of_isAffine f.hom).2.comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (Fin n) ℂ))).inv).2

private theorem embeddingCoordinates_polynomialMap (j : Fin 1) :
    (embeddingCoordinates f).polynomialMap j = embeddingPullback f := by
  ext i
  exact MvPolynomial.aeval_X _ _

private theorem embeddingCoordinates_inChart {R : Type} [CommRing R] [Algebra ℂ R]
    (x : Y.Points R) : (embeddingCoordinates f).InChart (0 : Fin 1) x :=
  fun _ _ => trivial

private theorem embeddingCoordinates_coords {R : Type} [CommRing R] [Algebra ℂ R]
    (x : Y.Points R) :
    (embeddingCoordinates f).coords (0 : Fin 1) x (embeddingCoordinates_inChart f x) =
      affinePointsEquiv q R (x.map f) := by
  let c := embeddingCoordinates f
  have h : (c.eval (0 : Fin 1) x (embeddingCoordinates_inChart f x)).comp (embeddingPullback f) =
      affinePointEval q (x.map f) := by
    apply specMapAlgHom_injective
    change Spec.map (CommRingCat.ofHom ((c.eval (0 : Fin 1) x _).comp
      (embeddingPullback f)).toRingHom) = Spec.map (CommRingCat.ofHom (affinePointEval q _).toRingHom)
    rw [specMapAlgHom_comp, embeddingPullback_spec, affinePointEval_spec, ← Category.assoc]
    exact congrArg (fun m => m ≫ f.hom)
      (c.eval_spec (0 : Fin 1) x (embeddingCoordinates_inChart f x))
  funext i
  exact AlgHom.congr_fun h (MvPolynomial.X i)

private theorem embeddedPoints_eq_chartZeroSet (R : Type) [CommRing R] [Algebra ℂ R] :
    embeddedPoints f R = (embeddingCoordinates f).zeroSet (0 : Fin 1) R := by
  let c := embeddingCoordinates f
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    change affinePointsEquiv q R (x.map f) ∈ c.zeroSet (0 : Fin 1) R
    rw [← embeddingCoordinates_coords f x]
    exact (c.chartEquiv (0 : Fin 1) R ⟨x, embeddingCoordinates_inChart f x⟩).property
  · intro ha
    let x := (c.chartEquiv (0 : Fin 1) R).symm ⟨a, ha⟩
    refine ⟨x.val, ?_⟩
    change affinePointsEquiv q R (x.val.map f) = a
    rw [← embeddingCoordinates_coords f x.val]
    exact congrArg Subtype.val ((c.chartEquiv (0 : Fin 1) R).apply_symm_apply ⟨a, ha⟩)

/-- Embedded points are exactly the tuples where the defining ideal vanishes. -/
theorem mem_embeddedPoints_iff {R : Type} [CommRing R] [Algebra ℂ R] (a : Fin n → R) :
    a ∈ embeddedPoints f R ↔
      ∀ p ∈ embeddingIdeal f, MvPolynomial.aeval (R := ℂ) a p = 0 := by
  rw [embeddedPoints_eq_chartZeroSet f R]
  change (embeddingCoordinates f).relations (0 : Fin 1) ≤ _ ↔ _
  unfold AffineCoordinates.relations
  rw [embeddingCoordinates_polynomialMap, embeddingPullback_toRingHom]
  rfl

/-- A closed embedding gives a bijection from points to their coordinate image. -/
def embeddedPointsEquiv (R : Type) [CommRing R] [Algebra ℂ R] :
    Y.Points R ≃ embeddedPoints f R :=
  Equiv.ofBijective (fun x => ⟨affinePointsEquiv q R (x.map f), ⟨x, rfl⟩⟩) (by
    constructor
    · intro x y h
      apply Object.Points.ext
      apply (cancel_mono f.hom).mp
      exact congrArg Object.Points.hom ((affinePointsEquiv q R).injective (congrArg Subtype.val h))
    · rintro ⟨a, x, rfl⟩
      exact ⟨x, rfl⟩)

/-- The coordinate image over the ambient field is definable. -/
def embeddedPointsDefSet :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {a | a.1 ∈ embeddedPoints f VFU}
  definable := by
    rw [embeddedPoints_eq_chartZeroSet f VFU]
    exact ((embeddingCoordinates f).vfPoints (0 : Fin 1)).definable

/-- Embedded points whose coordinates lie in the ambient valuation ring form a definable set. -/
def embeddedIntegralPointsDefSet :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {a | a.1 ∈ embeddedPoints f VFU ∧ ∀ i, a.1 i ∈ 𝒪U}
  definable := by
    simp only [embeddedPoints_eq_chartZeroSet f VFU, mem_𝒪U_iff]
    exact ((embeddingCoordinates f).integralPoints (0 : Fin 1)).definable

/-- An ambient point extends over the valuation ring exactly when its embedded coordinates do. -/
theorem embeddedPoint_integral_iff (x : Y.Points VFU) :
    (∀ i, affinePointsEquiv q VFU (x.map f) i ∈ 𝒪U) ↔
      ∃ y : Y.Points 𝒪U, y.baseChange ambientIntegralInclusion = x := by
  let c := embeddingCoordinates f
  let hx := embeddingCoordinates_inChart f x
  rw [← embeddingCoordinates_coords f x]
  have hφ : Function.Injective ambientIntegralInclusion := Subtype.val_injective
  have h := c.inChart_extension_iff (0 : Fin 1) ambientIntegralInclusion hφ x hx
  constructor
  · intro ha
    obtain ⟨y, _, hy⟩ := h.mpr fun i => ⟨⟨c.coords (0 : Fin 1) x hx i, ha i⟩, rfl⟩
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩ i
    obtain ⟨a, ha⟩ := h.mp ⟨y, embeddingCoordinates_inChart f y, hy⟩ i
    exact ha ▸ a.property

/-- An embedded field tuple is integral exactly when it comes from a valuation-ring point. -/
theorem embeddedTuple_integral_iff {y : Fin n → VFU} (hy : y ∈ embeddedPoints f VFU) :
    (∀ i, y i ∈ 𝒪U) ↔ ∃ x : Y.Points 𝒪U,
      affinePointsEquiv q VFU ((x.baseChange ambientIntegralInclusion).map f) = y := by
  obtain ⟨x, rfl⟩ := hy
  change (∀ i, affinePointsEquiv q VFU (x.map f) i ∈ 𝒪U) ↔ _
  rw [embeddedPoint_integral_iff f x]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [ha]⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (embeddedPointsEquiv f VFU).injective (Subtype.ext ha)⟩

end ClosedEmbedding

section PointAction

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Act on a point by composing it with the object's automorphism. -/
def pointAction (g : CompatibleRoots ℂ) (x : X.Points R) : X.Points R where
  hom := x.hom ≫ (X.action g).asIso.hom
  overC := by rw [Category.assoc, X.overC, x.overC]

/-- The identity root system fixes every point. -/
@[simp] theorem pointAction_one (x : X.Points R) : pointAction 1 x = x := by
  apply Object.Points.ext
  simp [pointAction]

/-- The action of a product is the composition of the point actions. -/
theorem pointAction_mul (g h : CompatibleRoots ℂ) (x : X.Points R) :
    pointAction (g * h) x = pointAction g (pointAction h x) := by
  apply Object.Points.ext
  change x.hom ≫ (X.action (g * h)).asIso.hom =
    (x.hom ≫ (X.action h).asIso.hom) ≫ (X.action g).asIso.hom
  rw [map_mul, Category.assoc]
  rfl

/-- An equivariant morphism commutes with the point action. -/
theorem pointAction_map (g : CompatibleRoots ℂ) (x : X.Points R) (f : Morphism X Y) :
    (pointAction g x).map f = pointAction g (x.map f) := by
  apply Object.Points.ext
  change (x.hom ≫ (X.action g).asIso.hom) ≫ f.hom =
    (x.hom ≫ f.hom) ≫ (Y.action g).asIso.hom
  rw [Category.assoc, Category.assoc, f.equivariant]

/-- On points the root acts by the coordinate exponents `b`. The scheme action
pulls back through the inverse root with the negated polynomial weights. -/
theorem affinePointsEquiv_action (N : ℕ+) (b : Fin n → ℤ)
    (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) (g : CompatibleRoots ℂ)
    (x : (rationalAffineObject q).Points R) (i : Fin n) :
    affinePointsEquiv q R (pointAction g x) i =
      algebraMap ℂ R (((g.val N) ^ b i : ℂˣ) : ℂ) * affinePointsEquiv q R x i := by
  change affinePointEval q (pointAction g x) (MvPolynomial.X i) =
    _ * affinePointEval q x (MvPolynomial.X i)
  have h : affinePointEval q (pointAction g x) =
      (affinePointEval q x).comp (polynomialDiagonalAction b (g.val N)) := by
    apply specMapAlgHom_injective
    dsimp only
    rw [specMapAlgHom_comp, affinePointEval_spec, affinePointEval_spec]
    change x.hom ≫ ((rationalAffineObject q).action g).asIso.hom = _
    have ha : ((rationalAffineObject q).action g).asIso.hom =
        Spec.map (CommRingCat.ofHom (polynomialDiagonalAction b (g.val N)).toRingHom) := by
      rw [show q = fun i => (b i : ℚ) / (N : ℕ) from funext hb,
        rationalAffineObject_common_level]
      change (algebraSpecAction (finiteDiagonalAlgebraAction N (fun j => -b j))
        (finiteRootProjection N g)).asIso.hom = _
      rw [algebraSpecAction_hom]
      change Spec.map (CommRingCat.ofHom
        (polynomialDiagonalAction (fun j => -b j) (g.val N)⁻¹).toRingHom) = _
      rw [polynomialDiagonalAction_neg_inv]
    rw [ha]
  rw [h]
  simp [polynomialDiagonalAction]

/-- On the embedded variety, the level projection determines the action on points. -/
theorem pointAction_eq_of_level_eq (f : Morphism Y (rationalAffineObject q))
    [IsClosedImmersion f.hom] (N : ℕ+) (b : Fin n → ℤ)
    (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) {g h : CompatibleRoots ℂ}
    (hg : g.val N = h.val N) (x : Y.Points R) : pointAction g x = pointAction h x := by
  apply Object.Points.ext
  apply (cancel_mono f.hom).mp
  change ((pointAction g x).map f).hom = ((pointAction h x).map f).hom
  rw [pointAction_map, pointAction_map]
  apply congrArg Object.Points.hom
  apply (affinePointsEquiv q R).injective
  funext i
  rw [affinePointsEquiv_action N b hb, affinePointsEquiv_action N b hb, hg]

end PointAction

/-- Over the ambient field the coordinate scalars are integer powers in the field. -/
theorem affinePointsEquiv_action_ambient (N : ℕ+) (b : Fin n → ℤ)
    (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) (g : CompatibleRoots ℂ)
    (x : (rationalAffineObject q).Points VFU) (i : Fin n) :
    affinePointsEquiv q VFU (pointAction g x) i =
      (algebraMap ℂ VFU (g.val N : ℂ)) ^ b i * affinePointsEquiv q VFU x i := by
  rw [affinePointsEquiv_action N b hb, Units.val_zpow_eq_zpow_val, map_zpow₀]

/-- Every ambient root of unity is the image of a compatible complex root system at this level. -/
theorem exists_rootPointAction_lift (N : ℕ+) {ζ : VFU} (hζ : ζ ^ (N : ℕ) = 1) :
    ∃ g : CompatibleRoots ℂ, algebraMap ℂ VFU (g.val N : ℂ) = ζ := by
  let : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  obtain ⟨k, _, hk⟩ :=
    ((windingRootSystem_primitive N).map_of_injective
      (algebraMap ℂ VFU).injective).eq_pow_of_pow_eq_one hζ
  refine ⟨windingRootSystem ^ k, ?_⟩
  change algebraMap ℂ VFU ((finiteRootProjection N (windingRootSystem ^ k)).val : ℂ) = ζ
  rw [map_pow]
  change algebraMap ℂ VFU (((windingRootSystem.val N) ^ k : ℂˣ) : ℂ) = ζ
  simpa using hk

/-- The point permutation from a compatible lift of an ambient root of unity. -/
def pointActionAtRoot (X : Object) (N : ℕ+) {ζ : VFU} (hζ : ζ ^ (N : ℕ) = 1) :
    X.Points VFU ≃ X.Points VFU :=
  let g := Classical.choose (exists_rootPointAction_lift N hζ)
  { toFun := pointAction g
    invFun := pointAction g⁻¹
    left_inv := fun x => by rw [← pointAction_mul, inv_mul_cancel, pointAction_one]
    right_inv := fun x => by rw [← pointAction_mul, mul_inv_cancel, pointAction_one] }

/-- On a variety embedded at this level, any compatible lift gives the same point action. -/
theorem pointActionAtRoot_apply (f : Morphism Y (rationalAffineObject q))
    [IsClosedImmersion f.hom] (N : ℕ+) (b : Fin n → ℤ)
    (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) {ζ : VFU} (hζ : ζ ^ (N : ℕ) = 1)
    (g : CompatibleRoots ℂ) (hg : algebraMap ℂ VFU (g.val N : ℂ) = ζ) (x : Y.Points VFU) :
    pointActionAtRoot Y N hζ x = pointAction g x := by
  change pointAction (Classical.choose (exists_rootPointAction_lift N hζ)) x = pointAction g x
  apply pointAction_eq_of_level_eq f N b hb _ x
  apply Units.ext
  apply (algebraMap ℂ VFU).injective
  exact (Classical.choose_spec (exists_rootPointAction_lift N hζ)).trans hg.symm

/-- The embedded point set is stable under the diagonal action of ambient roots of unity. -/
theorem embeddedPoints_action (f : Morphism Y (rationalAffineObject q)) (N : ℕ+)
    (b : Fin n → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ))
    {ζ : VFU} (hζ : ζ ^ (N : ℕ) = 1) {y : Fin n → VFU} (hy : y ∈ embeddedPoints f VFU) :
    (fun i => ζ ^ b i * y i) ∈ embeddedPoints f VFU := by
  obtain ⟨g, hg⟩ := exists_rootPointAction_lift N hζ
  obtain ⟨x, rfl⟩ := hy
  refine ⟨pointAction g x, ?_⟩
  funext i
  change affinePointsEquiv q VFU ((pointAction g x).map f) i = _
  rw [pointAction_map, affinePointsEquiv_action_ambient N b hb, hg]

/-- The image of the Puiseux uniformizer in the ambient field. -/
abbrev twistUniformizer : VFU := DiamondIntegral.Section8.Milnor.tN ambient

/-- The ambient uniformizer is nonzero. -/
theorem twistUniformizer_ne_zero : twistUniformizer ≠ 0 :=
  (map_ne_zero _).mpr DiamondIntegral.Section8.PuiseuxValues.tSeries_ne_zero

private theorem twistRoot_ne_zero {N : ℕ+} {s : VFU}
    (hs : s ^ (N : ℕ) = twistUniformizer) : s ≠ 0 := by
  rintro rfl
  exact twistUniformizer_ne_zero (hs.symm.trans (zero_pow N.ne_zero))

/-- Coordinates obtained by multiplying embedded coordinates by powers of a root of the uniformizer. -/
def twistedSet (f : Morphism Y (rationalAffineObject q)) (N : ℕ+) (b : Fin n → ℤ) :
    Set (Fin n → VFU) :=
  {z | ∃ s y, s ^ (N : ℕ) = twistUniformizer ∧ y ∈ embeddedPoints f VFU ∧
    ∀ i, z i = s ^ (b i) * y i}

/-- Twisted coordinates with a representative whose original coordinates are integral. -/
def twistedIntegralSet (f : Morphism Y (rationalAffineObject q)) (N : ℕ+) (b : Fin n → ℤ) :
    Set (Fin n → VFU) :=
  {z | ∃ s y, s ^ (N : ℕ) = twistUniformizer ∧ y ∈ embeddedPoints f VFU ∧
    (∀ i, y i ∈ 𝒪U) ∧ ∀ i, z i = s ^ (b i) * y i}

private theorem twistRoot_definable {m : ℕ} (k : Fin m) (N : ℕ+) :
    (rawMixedSpace (M := 𝕌) m 0).Definable S_base.real
      {u | u.1 k ^ (N : ℕ) = twistUniformizer} := by
  let p : MvPolynomial (Fin m) ℂ := MvPolynomial.X k ^ (N : ℕ)
  let pU := MvPolynomial.map (ambientComplexFieldHom ambient.e) p
  have hp := SpecialTransformations.Section5.mvPolynomialCode_definable (m := 0)
    (S := S_base.real) pU (DiamondIntegral.Section8.Milnor.fN_coeff_mem ambient p)
  change @Set.DefinableFun 𝕌 LRV (CanonicalStructure.normalize (M := 𝕌)) (Fin m ⊕ Fin 0)
    S_base.real (SpecialTransformations.Section5.mvPolynomialCode (m := 0) pU) at hp
  rw [SpecialTransformations.Section4.canonical_normalize_eq ambient.hc] at hp
  have ht : S_base.real.DefinableFun LRV (fun _ : Fin m ⊕ Fin 0 → 𝕌 => twistUniformizer.val) :=
    LRV.definableFun_const _ (DiamondIntegral.Section8.Milnor.tN_mem ambient)
  have h := hp.ofPred_eq ht
  convert mixedValues_preimage_definable _ h using 1
  ext u
  have he : SpecialTransformations.Section5.mvPolynomialCode pU (mixedValues u) =
      (u.1 k ^ (N : ℕ) : VFU).val := by
    rw [SpecialTransformations.Section5.mvPolynomialCode_eq pU _ u.1 (fun _ => rfl)]
    simp [pU, p]
  simp only [Set.mem_ofPred_eq, he]
  exact Subtype.ext_iff

private theorem twistCleared_iff (s y z : VFU) (hs : s ≠ 0) (a : ℤ) :
    z * s ^ (-a).toNat = s ^ a.toNat * y ↔ z = s ^ a * y := by
  cases a with
  | ofNat a => simp
  | negSucc a =>
    simp only [Int.neg_negSucc, Int.toNat_natCast, Int.toNat_negSucc, pow_zero, one_mul,
      zpow_negSucc, mul_comm ((s ^ (a + 1))⁻¹), ← div_eq_mul_inv]
    exact (eq_div_iff (pow_ne_zero _ hs)).symm

private theorem twistProjection_definable {n : ℕ}
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (N : ℕ+) (b : Fin n → ℤ) :
    GammaGroundDefinable ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)
      {z | ∃ (s : VFU) (y : (rawMixedSpace (M := 𝕌) n 0).Carrier),
        s ^ (N : ℕ) = twistUniformizer ∧ y ∈ D.carrier ∧ ∀ i, z.1 i = s ^ (b i) * y.1 i} := by
  let m := n + n + 1
  let P := rawMixedSpace (M := 𝕌) m 0
  let zIndex (i : Fin n) : Fin m := (Fin.castAdd n i).castSucc
  let yIndex (i : Fin n) : Fin m := (Fin.natAdd n i).castSucc
  let sIndex : Fin m := Fin.last (n + n)
  let condition (u : P.Carrier) (i : Fin n) : Prop :=
    u.1 (zIndex i) * u.1 sIndex ^ (-b i).toNat = u.1 sIndex ^ (b i).toNat * u.1 (yIndex i)
  have hpoly (i : Fin n) : P.Definable S_base.real {u | condition u i} := by
    have h := ambientPolynomial_zero_definable
      (MvPolynomial.X (zIndex i) * MvPolynomial.X sIndex ^ (-b i).toNat -
        MvPolynomial.X sIndex ^ (b i).toNat * MvPolynomial.X (yIndex i))
    convert h using 1
    ext u
    change condition u i ↔ _
    simp only [condition, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, sub_eq_zero]
    rfl
  have hall : P.Definable S_base.real {u | ∀ i, condition u i} := by
    change S_base.real.Definable LRV (P.preimage _)
    have h := (P.definable_domain S_base.real).inter (Set.definable_iInter_of_finite hpoly)
    convert h using 1
    ext u
    by_cases hu : u ∈ P.domain <;> simp [Space.preimage, hu]
  let yProjection := universalMixedCoordinateMap S_base.real yIndex (id : Fin 0 → Fin 0)
  let zProjection := universalMixedCoordinateMap S_base.real zIndex (id : Fin 0 → Fin 0)
  have hy := D.definable.preimage yProjection
  have h := ((GammaGroundDefinable.of_real (twistRoot_definable sIndex N)).inter
    (hy.inter (GammaGroundDefinable.of_real hall))).image zProjection
  refine h.congr ?_
  intro z
  change (∃ u : P.Carrier, (u.1 sIndex ^ (N : ℕ) = twistUniformizer ∧
    (u.1 ∘ yIndex, u.2) ∈ D.carrier ∧ (∀ i, condition u i)) ∧ (u.1 ∘ zIndex, u.2) = z) ↔ _
  constructor
  · rintro ⟨u, ⟨hs, hy, he⟩, hz⟩
    refine ⟨u.1 sIndex, (u.1 ∘ yIndex, u.2), hs, hy, fun i => ?_⟩
    rw [← hz]
    exact (twistCleared_iff _ _ _ (twistRoot_ne_zero hs) (b i)).mp (he i)
  · rintro ⟨s, y, hs, hy, he⟩
    let u : P.Carrier := (Fin.snoc (Fin.append z.1 y.1) s, z.2)
    have hUs : u.1 sIndex = s := by
      change @Fin.snoc (n + n) (fun _ => VFU) (Fin.append z.1 y.1) s (Fin.last (n + n)) = s
      rw [Fin.snoc_last]
    have hUy (i : Fin n) : u.1 (yIndex i) = y.1 i := by
      simp only [u, yIndex, Fin.snoc_castSucc, Fin.append_right]
    have hUz (i : Fin n) : u.1 (zIndex i) = z.1 i := by
      simp only [u, zIndex, Fin.snoc_castSucc, Fin.append_left]
    refine ⟨u, ⟨by rw [hUs]; exact hs, ?_, ?_⟩, Prod.ext (funext hUz) rfl⟩
    · rwa [show (u.1 ∘ yIndex, u.2) = y from Prod.ext (funext hUy) (Subsingleton.elim _ _)]
    · intro i
      simpa only [condition, hUs, hUy, hUz] using
        (twistCleared_iff s (y.1 i) (z.1 i) (twistRoot_ne_zero hs) (b i)).mpr (he i)

/-- The definable set of twisted ambient field points. -/
def twistedDefSet (f : Morphism Y (rationalAffineObject q)) [IsClosedImmersion f.hom]
    (N : ℕ+) (b : Fin n → ℤ) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {z | z.1 ∈ twistedSet f N b}
  definable := by
    refine (twistProjection_definable (embeddedPointsDefSet f) N b).congr ?_
    intro z
    constructor
    · rintro ⟨s, y, hs, hy, hz⟩
      exact ⟨s, y.1, hs, hy, hz⟩
    · rintro ⟨s, y, hs, hy, hz⟩
      exact ⟨s, (y, Fin.elim0), hs, hy, hz⟩

/-- The definable set of twisted points represented by integral points. -/
def twistedIntegralDefSet (f : Morphism Y (rationalAffineObject q)) [IsClosedImmersion f.hom]
    (N : ℕ+) (b : Fin n → ℤ) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {z | z.1 ∈ twistedIntegralSet f N b}
  definable := by
    refine (twistProjection_definable (embeddedIntegralPointsDefSet f) N b).congr ?_
    intro z
    constructor
    · rintro ⟨s, y, hs, ⟨hy, hi⟩, hz⟩
      exact ⟨s, y.1, hs, hy, hi, hz⟩
    · rintro ⟨s, y, hs, hy, hi, hz⟩
      exact ⟨s, (y, Fin.elim0), hs, ⟨hy, hi⟩, hz⟩

private theorem unityRoot_ne_zero {N : ℕ+} {ζ : VFU}
    (hζ : ζ ^ (N : ℕ) = 1) : ζ ≠ 0 := by
  rintro rfl
  exact one_ne_zero (hζ.symm.trans (zero_pow N.ne_zero))

private theorem scale_twist_cancel {s ζ : VFU} (hζ : ζ ≠ 0) (k : ℤ) (a : VFU) :
    (ζ * s) ^ k * (ζ ^ (-k) * a) = s ^ k * a := by
  rw [mul_zpow, zpow_neg]
  calc
    _ = (ζ ^ k * (ζ ^ k)⁻¹) * (s ^ k * a) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ (zpow_ne_zero k hζ), one_mul]

/-- Two representatives yield the same coordinates exactly when a root of unity relates them. -/
theorem twisted_fibre_iff (N : ℕ+) (b : Fin n → ℤ) {s s' : VFU}
    {y y' : Fin n → VFU}
    (hs : s ^ (N : ℕ) = twistUniformizer) (hs' : s' ^ (N : ℕ) = twistUniformizer) :
    (∀ i, s ^ b i * y i = s' ^ b i * y' i) ↔
      ∃ ζ : VFU, ζ ^ (N : ℕ) = 1 ∧ s' = ζ * s ∧ ∀ i, y' i = ζ ^ (-b i) * y i := by
  constructor
  · intro h
    have hs0 := twistRoot_ne_zero hs
    have hζ : (s' / s) ^ (N : ℕ) = 1 := by
      rw [div_pow, hs', hs, div_self twistUniformizer_ne_zero]
    have hζs : s' = s' / s * s := (div_mul_cancel₀ s' hs0).symm
    refine ⟨s' / s, hζ, hζs, fun i => ?_⟩
    have hi : y i = (s' / s) ^ b i * y' i := by
      apply mul_left_cancel₀ (zpow_ne_zero (b i) hs0)
      calc
        _ = s' ^ b i * y' i := h i
        _ = (s' / s * s) ^ b i * y' i := congrArg (fun a : VFU => a ^ b i * y' i) hζs
        _ = _ := by rw [mul_zpow, mul_comm ((s' / s) ^ b i) (s ^ b i), mul_assoc]
    rw [zpow_neg, hi, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ (unityRoot_ne_zero hζ)),
      one_mul]
  · rintro ⟨ζ, hζ, rfl, hy⟩ i
    rw [hy i, scale_twist_cancel (unityRoot_ne_zero hζ)]

private theorem pointActionAtRoot_symm_coords (f : Morphism Y (rationalAffineObject q))
    (N : ℕ+) (b : Fin n → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ))
    {ζ : VFU} (hζ : ζ ^ (N : ℕ) = 1) (x : Y.Points VFU) (i : Fin n) :
    affinePointsEquiv q VFU (((pointActionAtRoot Y N hζ).symm x).map f) i =
      ζ ^ (-b i) * affinePointsEquiv q VFU (x.map f) i := by
  let g := Classical.choose (exists_rootPointAction_lift N hζ)
  have hg : algebraMap ℂ VFU (g.val N : ℂ) = ζ :=
    Classical.choose_spec (exists_rootPointAction_lift N hζ)
  have hg' : algebraMap ℂ VFU (g⁻¹.val N : ℂ) = ζ⁻¹ := by
    change algebraMap ℂ VFU ((finiteRootProjection N g⁻¹).val : ℂ) = ζ⁻¹
    rw [map_inv]
    change algebraMap ℂ VFU (((g.val N)⁻¹ : ℂˣ) : ℂ) = ζ⁻¹
    rw [Units.val_inv_eq_inv_val, map_inv₀, hg]
  change affinePointsEquiv q VFU ((pointAction g⁻¹ x).map f) i = _
  rw [pointAction_map, affinePointsEquiv_action_ambient N b hb, hg', inv_zpow']

/-- Two representatives differ by a root on the uniformizer and its inverse action on the variety. -/
theorem twisted_fibre_iff_action (f : Morphism Y (rationalAffineObject q))
    [IsClosedImmersion f.hom] (N : ℕ+) (b : Fin n → ℤ)
    (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) {s s' : VFU}
    (hs : s ^ (N : ℕ) = twistUniformizer) (hs' : s' ^ (N : ℕ) = twistUniformizer)
    (x x' : Y.Points VFU) :
    (∀ i, s ^ b i * affinePointsEquiv q VFU (x.map f) i =
      s' ^ b i * affinePointsEquiv q VFU (x'.map f) i) ↔
      ∃ (ζ : VFU) (hζ : ζ ^ (N : ℕ) = 1), s' = ζ * s ∧
        x' = (pointActionAtRoot Y N hζ).symm x := by
  rw [twisted_fibre_iff N b hs hs']
  constructor
  · rintro ⟨ζ, hζ, hss, hy⟩
    refine ⟨ζ, hζ, hss, ?_⟩
    apply (embeddedPointsEquiv f VFU).injective
    apply Subtype.ext
    funext i
    exact (hy i).trans (pointActionAtRoot_symm_coords f N b hb hζ x i).symm
  · rintro ⟨ζ, hζ, hss, rfl⟩
    exact ⟨ζ, hζ, hss, pointActionAtRoot_symm_coords f N b hb hζ x⟩

private theorem card_ambient_unity_roots (N : ℕ+) :
    Nat.card {ζ : VFU // ζ ^ (N : ℕ) = 1} = (N : ℕ) := by
  let : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  let e : rootsOfUnity (N : ℕ) VFU ≃ {ζ : VFU // ζ ^ (N : ℕ) = 1} :=
    (rootsOfUnityEquivNthRoots VFU N).trans
      (Equiv.subtypeEquivRight (fun _ => Polynomial.mem_nthRoots N.pos))
  rw [← Nat.card_congr e]
  exact ((windingRootSystem_primitive N).map_of_injective
    (algebraMap ℂ VFU).injective).card_rootsOfUnity

section Representatives

variable (f : Morphism Y (rationalAffineObject q))

/-- All pairs representing a given twisted tuple. -/
def twistedRepresentatives (N : ℕ+) (b : Fin n → ℤ)
    (z : Fin n → VFU) : Set (VFU × (Fin n → VFU)) :=
  {p | p.1 ^ (N : ℕ) = twistUniformizer ∧ p.2 ∈ embeddedPoints f VFU ∧
    ∀ i, z i = p.1 ^ b i * p.2 i}

/-- Every twisted tuple has exactly as many representatives as the positive level. -/
theorem twistedRepresentatives_card (N : ℕ+) (b : Fin n → ℤ)
    (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ))
    {z : Fin n → VFU}
    (hz : z ∈ twistedSet f N b) :
    Nat.card (twistedRepresentatives f N b z) = (N : ℕ) := by
  obtain ⟨s, y, hs, hy, hz⟩ := hz
  let rep (ζ : {ζ : VFU // ζ ^ (N : ℕ) = 1}) : twistedRepresentatives f N b z :=
    ⟨(ζ.1 * s, fun i => ζ.1 ^ (-b i) * y i), by
      refine ⟨by rw [mul_pow, ζ.2, hs, one_mul], ?_, fun i => ?_⟩
      · have hinv : ζ.1⁻¹ ^ (N : ℕ) = 1 := by rw [inv_pow, ζ.2, inv_one]
        simpa only [inv_zpow, zpow_neg] using embeddedPoints_action f N b hb hinv hy
      · rw [scale_twist_cancel (unityRoot_ne_zero ζ.2), hz i]⟩
  have hrep : Function.Bijective rep := by
    constructor
    · intro ζ η h
      apply Subtype.ext
      exact mul_right_cancel₀ (twistRoot_ne_zero hs)
        (congrArg (fun p : twistedRepresentatives f N b z => p.1.1) h)
    · rintro ⟨⟨s', y'⟩, hs', _, hz'⟩
      obtain ⟨ζ, hζ, hζs, hζy⟩ := (twisted_fibre_iff N b hs hs').mp
        (fun i => (hz i).symm.trans (hz' i))
      refine ⟨⟨ζ, hζ⟩, Subtype.ext (Prod.ext hζs.symm ?_)⟩
      exact funext fun i => (hζy i).symm
  rw [← Nat.card_congr (Equiv.ofBijective rep hrep), card_ambient_unity_roots]

end Representatives

/-- Every ambient root of unity is the image of a unit of the valuation ring. -/
theorem rootOfUnity_isIntegralUnit (N : ℕ+) {ζ : VFU} (hζ : ζ ^ (N : ℕ) = 1) :
    ∃ u : 𝒪Uˣ, ((u : 𝒪U) : VFU) = ζ := by
  obtain ⟨g, hg⟩ := exists_rootPointAction_lift N hζ
  refine ⟨Units.map (algebraMap ℂ 𝒪U).toMonoidHom (g.val N), ?_⟩
  change ((algebraMap ℂ 𝒪U (g.val N : ℂ) : 𝒪U) : VFU) = ζ
  exact hg

private theorem root_zpow_mul_mem_iff (N : ℕ+) {ζ : VFU} (hζ : ζ ^ (N : ℕ) = 1)
    (k : ℤ) (a : VFU) : ζ ^ k * a ∈ 𝒪U ↔ a ∈ 𝒪U := by
  obtain ⟨u, rfl⟩ := rootOfUnity_isIntegralUnit N hζ
  let v : Valuation VFU DiamondIntegral.Section8.Closed.ValueGroup := Valued.v
  have hv : v ((u : 𝒪U) : VFU) = 1 :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers v)).mp u.isUnit
  change ((u : 𝒪U) : VFU) ^ k * a ∈ v.valuationSubring ↔ a ∈ v.valuationSubring
  rw [Valuation.mem_valuationSubring_iff, Valuation.mem_valuationSubring_iff, map_mul,
    map_zpow₀, hv, one_zpow, one_mul]

/-- A twisted point is integral precisely when the coordinates of the given representative are integral. -/
theorem mem_twistedIntegralSet_iff (f : Morphism Y (rationalAffineObject q)) (N : ℕ+)
    (b : Fin n → ℤ) {s : VFU} {y z : Fin n → VFU}
    (hs : s ^ (N : ℕ) = twistUniformizer) (hy : y ∈ embeddedPoints f VFU)
    (hz : ∀ i, z i = s ^ b i * y i) :
    z ∈ twistedIntegralSet f N b ↔ ∀ i, y i ∈ 𝒪U := by
  constructor
  · rintro ⟨s', y', hs', _, hi, hz'⟩
    obtain ⟨ζ, hζ, _, he⟩ := (twisted_fibre_iff N b hs' hs).mp
      (fun i => (hz' i).symm.trans (hz i))
    intro i
    rw [he i]
    exact (root_zpow_mul_mem_iff N hζ _ _).mpr (hi i)
  · intro hi
    exact ⟨s, y, hs, hy, hi, hz⟩

private theorem exists_twistRoot (N : ℕ+) : ∃ s : VFU, s ^ (N : ℕ) = twistUniformizer := by
  let _ : IsAlgClosed VFU := VFAlgClosed.isAlgClosed_vfType
  exact IsAlgClosed.exists_pow_nat_eq twistUniformizer N.pos

/-- With zero weights, twisting gives the original embedded field points. -/
theorem twistedSet_zero (f : Morphism Y (rationalAffineObject q)) (N : ℕ+) :
    twistedSet f N 0 = embeddedPoints f VFU := by
  ext z
  constructor
  · rintro ⟨s, y, _, hy, hz⟩
    have h : z = y := funext fun i => by simpa only [Pi.zero_apply, zpow_zero, one_mul] using hz i
    exact h ▸ hy
  · intro hz
    obtain ⟨s, hs⟩ := exists_twistRoot N
    exact ⟨s, z, hs, hz, fun i => by simp⟩

/-- With zero weights, the integral twist gives the original integral coordinate tuples. -/
theorem twistedIntegralSet_zero (f : Morphism Y (rationalAffineObject q)) (N : ℕ+) :
    twistedIntegralSet f N 0 = {y | y ∈ embeddedPoints f VFU ∧ ∀ i, y i ∈ 𝒪U} := by
  ext z
  constructor
  · rintro ⟨s, y, _, hy, hi, hz⟩
    have h : z = y := funext fun i => by simpa only [Pi.zero_apply, zpow_zero, one_mul] using hz i
    exact h ▸ ⟨hy, hi⟩
  · rintro ⟨hz, hi⟩
    obtain ⟨s, hs⟩ := exists_twistRoot N
    exact ⟨s, z, hs, hz, hi, fun i => by simp⟩

end MotivicDuality.Section2
