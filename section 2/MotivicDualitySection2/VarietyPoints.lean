import MotivicDualitySection2.LabelledPresentation
import MotivicDualitySection2.ConstructibleBases
import FubiniTheorems.Decomposition.AffinePresentationEquations
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Algebra-valued points and definable coordinate charts of varieties -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open scoped AlgebraicGeometry
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

namespace DiamondIntegral.Section5.EquivariantVariety

/-- An algebra-valued point of a variety over the complex numbers. -/
@[ext] structure Object.Points (X : Object) (R : Type) [CommRing R] [Algebra ℂ R] where
  hom : Spec (.of R) ⟶ X.scheme
  overC : hom ≫ X.toC = Spec.map (CommRingCat.ofHom (algebraMap ℂ R))

namespace Object.Points

variable {X Y Z : Object} {R R' R'' : Type}
variable [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']
variable [CommRing R''] [Algebra ℂ R'']

/-- Apply a morphism of varieties to a point. -/
def map (x : X.Points R) (g : Morphism X Y) : Y.Points R where
  hom := x.hom ≫ g.hom
  overC := by rw [Category.assoc, g.overC, x.overC]

/-- Extend the ring of definition of a point. -/
def baseChange (x : X.Points R) (φ : R →ₐ[ℂ] R') : X.Points R' where
  hom := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x.hom
  overC := by
    rw [Category.assoc, x.overC, ← Spec.map_comp]
    congr 1
    ext a
    exact φ.commutes a

/-- The identity morphism fixes all points. -/
@[simp] theorem map_id (x : X.Points R) : x.map (Morphism.id X) = x := by
  ext
  exact Category.comp_id _

/-- Applying successive maps agrees with applying their composite. -/
theorem map_comp (x : X.Points R) (g : Morphism X Y) (h : Morphism Y Z) :
    (x.map g).map h = x.map (h.comp g) := by
  ext
  exact Category.assoc _ _ _

/-- Base change along the identity fixes all points. -/
@[simp] theorem baseChange_id (x : X.Points R) : x.baseChange (AlgHom.id ℂ R) = x := by
  ext
  change Spec.map (𝟙 (CommRingCat.of R)) ≫ x.hom = x.hom
  simp

/-- Successive base changes agree with base change along the composite. -/
theorem baseChange_comp (x : X.Points R) (φ : R →ₐ[ℂ] R') (ψ : R' →ₐ[ℂ] R'') :
    (x.baseChange φ).baseChange ψ = x.baseChange (ψ.comp φ) := by
  ext
  change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x.hom) =
      Spec.map (CommRingCat.ofHom (ψ.comp φ).toRingHom) ≫ x.hom
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

/-- Applying a morphism commutes with changing the ring of definition. -/
theorem map_baseChange (x : X.Points R) (g : Morphism X Y) (φ : R →ₐ[ℂ] R') :
    (x.map g).baseChange φ = (x.baseChange φ).map g := by
  ext
  exact (Category.assoc _ _ _).symm

/-- The image of the closed point of a local ring. -/
def closedImage [IsLocalRing R] (x : X.Points R) : X.scheme :=
  x.hom (IsLocalRing.closedPoint R)

end Object.Points
end DiamondIntegral.Section5.EquivariantVariety

namespace MotivicDuality.Section2

/-- Pullback of complex constants to the sections on an open. -/
def chartToC (X : Object) (U : X.scheme.Opens) : CommRingCat.of ℂ ⟶ Γ(X.scheme, U) :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.toC.appLE ⊤ U (by rw [Scheme.Hom.preimage_top]; exact le_top)

/-- The algebra structure on an open is induced by the structure map of the variety. -/
@[instance_reducible] def chartAlgebra (X : Object) (U : X.scheme.Opens) :
    Algebra ℂ Γ(X.scheme, U) :=
  (chartToC X U).hom.toAlgebra

attribute [local instance] chartAlgebra

/-- The affine chart structure map pulls back constants by the chart algebra map. -/
theorem chartToC_spec (X : Object) {U : X.scheme.Opens} (hU : IsAffineOpen U) :
    Spec.map (chartToC X U) = hU.fromSpec ≫ X.toC := by
  simpa only [chartToC, Spec.map_comp, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] using
    IsAffineOpen.SpecMap_appLE_fromSpec X.toC (isAffineOpen_top _) hU
      (by rw [Scheme.Hom.preimage_top]; exact le_top)

private theorem chart_finiteType (X : Object) {U : X.scheme.Opens} (hU : IsAffineOpen U) :
    Algebra.FiniteType ℂ Γ(X.scheme, U) := by
  have := X.locally_finite_type
  have h : LocallyOfFiniteType (Spec.map (chartToC X U)) := by
    rw [chartToC_spec X hU]
    infer_instance
  exact RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h)

/-- A finite affine open cover equipped with polynomial generators for each chart. -/
structure AffineCoordinates (X : Object) where
  m : ℕ
  U : Fin m → X.scheme.Opens
  affine : ∀ i, IsAffineOpen (U i)
  cover : ∀ x : X.scheme, ∃ i, x ∈ U i
  n : Fin m → ℕ
  coord : ∀ i, Fin (n i) → Γ(X.scheme, U i)
  generates : ∀ i, Function.Surjective (MvPolynomial.aeval (R := ℂ) (coord i))

namespace AffineCoordinates

variable {X : Object} (c : AffineCoordinates X)

/-- The map evaluating coordinate polynomials as sections of the chart. -/
def polynomialMap (i : Fin c.m) : MvPolynomial (Fin (c.n i)) ℂ →ₐ[ℂ] Γ(X.scheme, c.U i) :=
  MvPolynomial.aeval (R := ℂ) (c.coord i)

/-- Every section of a chart is a polynomial in its generators. -/
theorem polynomialMap_surjective (i : Fin c.m) : Function.Surjective (c.polynomialMap i) :=
  c.generates i

/-- The ideal of relations of the chart coordinates. -/
def relations (i : Fin c.m) : Ideal (MvPolynomial (Fin (c.n i)) ℂ) :=
  RingHom.ker (c.polynomialMap i).toRingHom

/-- A finite set of generators of the chart's ideal of relations. -/
def relationGenerators (i : Fin c.m) : Finset (MvPolynomial (Fin (c.n i)) ℂ) :=
  Classical.choose ((c.relations i).fg_of_isNoetherianRing)

/-- The finite list of relations generates the whole ideal. -/
theorem relationGenerators_span (i : Fin c.m) :
    Ideal.span (c.relationGenerators i : Set _) = c.relations i :=
  Classical.choose_spec ((c.relations i).fg_of_isNoetherianRing)

variable {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']

/-- A point is in a chart when its scheme morphism has image in that open. -/
def InChart (i : Fin c.m) (x : X.Points R) : Prop :=
  Set.range x.hom ⊆ c.U i

/-- Over a local ring, chart membership is determined by the closed point. -/
theorem inChart_iff_closedImage [IsLocalRing R] (i : Fin c.m) (x : X.Points R) :
    c.InChart i x ↔ x.closedImage ∈ c.U i := by
  refine ⟨fun h => h (Set.mem_range_self _), ?_⟩
  rintro h _ ⟨p, rfl⟩
  exact (IsLocalRing.specializes_closedPoint p).mem_open
    ((c.U i).isOpen.preimage x.hom.continuous) h

/-- Every point over a local ring belongs to a chart. -/
theorem exists_inChart [IsLocalRing R] (x : X.Points R) : ∃ i, c.InChart i x := by
  obtain ⟨i, hi⟩ := c.cover x.closedImage
  exact ⟨i, (c.inChart_iff_closedImage i x).mpr hi⟩

/-- Changing the ring of definition preserves chart membership. -/
theorem inChart_baseChange (i : Fin c.m) (x : X.Points R) (hx : c.InChart i x)
    (φ : R →ₐ[ℂ] R') : c.InChart i (x.baseChange φ) := by
  rintro _ ⟨p, rfl⟩
  exact hx (Set.mem_range_self ((Spec.map (CommRingCat.ofHom φ.toRingHom)) p))

/-- Pulling back the chart along the point gives the whole spectrum. -/
theorem inChart_top (i : Fin c.m) (x : X.Points R) (hx : c.InChart i x) :
    ⊤ ≤ x.hom ⁻¹ᵁ c.U i :=
  fun p _ => hx (Set.mem_range_self p)

private def lift (i : Fin c.m) (x : X.Points R) (hx : c.InChart i x) :
    Spec (.of R) ⟶ Spec Γ(X.scheme, c.U i) :=
  IsOpenImmersion.lift (c.affine i).fromSpec x.hom (by
    rw [IsAffineOpen.range_fromSpec]
    exact hx)

private theorem lift_spec (i : Fin c.m) (x : X.Points R) (hx : c.InChart i x) :
    c.lift i x hx ≫ (c.affine i).fromSpec = x.hom :=
  IsOpenImmersion.lift_fac _ _ _

/-- Evaluation of all regular functions on a chart at an algebra-valued point. -/
def eval (i : Fin c.m) (x : X.Points R) (hx : c.InChart i x) :
    Γ(X.scheme, c.U i) →ₐ[ℂ] R :=
  specOverAlgHom (c.lift i x hx) (by
    change c.lift i x hx ≫ Spec.map (chartToC X (c.U i)) = _
    rw [chartToC_spec X (c.affine i), ← Category.assoc, c.lift_spec, x.overC])

/-- The spectrum of the evaluation map recovers the point on the chart. -/
theorem eval_spec (i : Fin c.m) (x : X.Points R) (hx : c.InChart i x) :
    Spec.map (CommRingCat.ofHom (c.eval i x hx).toRingHom) ≫ (c.affine i).fromSpec = x.hom := by
  rw [eval, specOverAlgHom_map, c.lift_spec]

/-- Evaluation is the point's pullback on sections followed by the global-sections isomorphism. -/
theorem eval_toRingHom (i : Fin c.m) (x : X.Points R) (hx : c.InChart i x) :
    (c.eval i x hx).toRingHom =
      (x.hom.appLE (c.U i) ⊤ (c.inChart_top i x hx) ≫
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom := by
  apply congrArg CommRingCat.Hom.hom
  apply Spec.map_injective
  apply (cancel_mono (c.affine i).fromSpec).mp
  change Spec.map (CommRingCat.ofHom (c.eval i x hx).toRingHom) ≫ (c.affine i).fromSpec = _
  rw [c.eval_spec, Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec x.hom (c.affine i) (isAffineOpen_top _) (c.inChart_top i x hx),
    IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

/-- Evaluation of regular functions commutes with changing the ring of definition. -/
theorem eval_baseChange (i : Fin c.m) (x : X.Points R) (hx : c.InChart i x)
    (φ : R →ₐ[ℂ] R') :
    c.eval i (x.baseChange φ) (c.inChart_baseChange i x hx φ) = φ.comp (c.eval i x hx) := by
  apply specMapAlgHom_injective
  apply (cancel_mono (c.affine i).fromSpec).mp
  change Spec.map (CommRingCat.ofHom (c.eval i (x.baseChange φ) _).toRingHom) ≫
      (c.affine i).fromSpec = Spec.map (CommRingCat.ofHom (φ.comp (c.eval i x hx)).toRingHom) ≫
      (c.affine i).fromSpec
  rw [c.eval_spec, specMapAlgHom_comp, Category.assoc, c.eval_spec]
  rfl

/-- The tuple obtained by evaluating the chosen coordinates. -/
def coords (i : Fin c.m) (x : X.Points R) (hx : c.InChart i x) : Fin (c.n i) → R :=
  fun j => c.eval i x hx (c.coord i j)

/-- Evaluating a polynomial on the tuple agrees with evaluating its chart section. -/
theorem aeval_coords (i : Fin c.m) (x : X.Points R) (hx : c.InChart i x) :
    MvPolynomial.aeval (R := ℂ) (c.coords i x hx) = (c.eval i x hx).comp (c.polynomialMap i) := by
  ext j
  simp [coords, polynomialMap]

/-- Changing the ring of definition applies the ring map to each coordinate. -/
theorem coords_baseChange (i : Fin c.m) (x : X.Points R) (hx : c.InChart i x)
    (φ : R →ₐ[ℂ] R') :
    c.coords i (x.baseChange φ) (c.inChart_baseChange i x hx φ) =
      fun j => φ (c.coords i x hx j) := by
  funext j
  exact AlgHom.congr_fun (c.eval_baseChange i x hx φ) (c.coord i j)

/-- The set of tuples vanishing on the ideal of relations. -/
def zeroSet (i : Fin c.m) (R : Type) [CommRing R] [Algebra ℂ R] : Set (Fin (c.n i) → R) :=
  {a | c.relations i ≤ RingHom.ker (MvPolynomial.aeval (R := ℂ) a).toRingHom}

/-- The zero set is cut out by the finite list of relations. -/
theorem mem_zeroSet_iff (i : Fin c.m) (a : Fin (c.n i) → R) :
    a ∈ c.zeroSet i R ↔ ∀ p ∈ c.relationGenerators i, MvPolynomial.aeval (R := ℂ) a p = 0 := by
  change c.relations i ≤ _ ↔ _
  rw [← c.relationGenerators_span, Ideal.span_le]
  rfl

private def chartAlgebraEquiv (i : Fin c.m) :
    {x : X.Points R // c.InChart i x} ≃ (Γ(X.scheme, c.U i) →ₐ[ℂ] R) where
  toFun x := c.eval i x.1 x.2
  invFun φ := by
    let x : X.Points R := ⟨Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (c.affine i).fromSpec, by
      rw [Category.assoc, ← chartToC_spec X (c.affine i), ← Spec.map_comp]
      congr 1
      ext a
      exact φ.commutes a⟩
    refine ⟨x, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact IsAffineOpen.range_fromSpec (c.affine i) ▸ Set.mem_range_self
      (Spec.map (CommRingCat.ofHom φ.toRingHom) p)
  left_inv x := by
    apply Subtype.ext
    apply Object.Points.ext
    exact c.eval_spec i x.1 x.2
  right_inv φ := by
    apply specMapAlgHom_injective
    apply (cancel_mono (c.affine i).fromSpec).mp
    exact c.eval_spec i _ _

private def algebraZeroSetEquiv (i : Fin c.m) :
    (Γ(X.scheme, c.U i) →ₐ[ℂ] R) ≃ c.zeroSet i R where
  toFun φ := ⟨fun j => φ (c.coord i j), by
    have h : MvPolynomial.aeval (R := ℂ) (fun j => φ (c.coord i j)) = φ.comp (c.polynomialMap i) := by
      ext j
      simp [polynomialMap]
    change c.relations i ≤ RingHom.ker (MvPolynomial.aeval (R := ℂ) _).toRingHom
    rw [h]
    intro p hp
    change φ (c.polynomialMap i p) = 0
    rw [show c.polynomialMap i p = 0 from hp, map_zero]⟩
  invFun a := AlgHom.liftOfSurjective (c.polynomialMap i) (c.polynomialMap_surjective i)
    (MvPolynomial.aeval (R := ℂ) a.1) a.2
  left_inv φ := by
    apply AlgHom.ext
    intro a
    obtain ⟨p, rfl⟩ := c.polynomialMap_surjective i a
    rw [AlgHom.liftOfSurjective_apply]
    have h : MvPolynomial.aeval (R := ℂ) (fun j => φ (c.coord i j)) = φ.comp (c.polynomialMap i) := by
      ext j
      simp [polynomialMap]
    exact AlgHom.congr_fun h p
  right_inv a := by
    apply Subtype.ext
    funext j
    change AlgHom.liftOfSurjective (c.polynomialMap i) (c.polynomialMap_surjective i)
      (MvPolynomial.aeval (R := ℂ) a.1) a.2 (c.coord i j) = a.1 j
    rw [← MvPolynomial.aeval_X (R := ℂ) (c.coord i) j]
    change AlgHom.liftOfSurjective (c.polynomialMap i) (c.polynomialMap_surjective i)
      (MvPolynomial.aeval (R := ℂ) a.1) a.2 (c.polynomialMap i (MvPolynomial.X j)) = a.1 j
    rw [AlgHom.liftOfSurjective_apply, MvPolynomial.aeval_X (R := ℂ)]

/-- Coordinates identify the points of the chart with the zero set of its relations. -/
def chartEquiv (i : Fin c.m) (R : Type) [CommRing R] [Algebra ℂ R] :
    {x : X.Points R // c.InChart i x} ≃ c.zeroSet i R :=
  (c.chartAlgebraEquiv i).trans (c.algebraZeroSetEquiv i)

/-- The affine chart equivalence sends a point to its evaluated coordinates. -/
@[simp] theorem chartEquiv_apply (i : Fin c.m) (x : X.Points R) (hx : c.InChart i x) :
    (c.chartEquiv i R ⟨x, hx⟩).1 = c.coords i x hx := rfl

/-- Coordinates distinguish points in the same chart. -/
theorem coords_injective (i : Fin c.m) :
    Function.Injective (fun x : {x : X.Points R // c.InChart i x} => c.coords i x.1 x.2) := by
  intro x y h
  exact (c.chartEquiv i R).injective (Subtype.ext h)

end AffineCoordinates

/-- A prescribed finite affine open cover admits coordinate generators. -/
theorem exists_affineCoordinates_of_cover (X : Object) {m : ℕ} (U : Fin m → X.scheme.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ∀ x : X.scheme, ∃ i, x ∈ U i) :
    ∃ c : AffineCoordinates X, ∃ h : c.m = m, ∀ i : Fin m, c.U (Fin.cast h.symm i) = U i := by
  have hgen (i : Fin m) : ∃ n : ℕ, ∃ a : Fin n → Γ(X.scheme, U i),
      Function.Surjective (MvPolynomial.aeval (R := ℂ) a) := by
    let := chart_finiteType X (hU i)
    obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
      (inferInstance : Algebra.FiniteType ℂ Γ(X.scheme, U i))
    refine ⟨n, fun j => φ (MvPolynomial.X j), ?_⟩
    have he : MvPolynomial.aeval (R := ℂ) (fun j => φ (MvPolynomial.X j)) = φ := by
      ext j
      exact MvPolynomial.aeval_X (R := ℂ) _ j
    rw [he]
    exact hφ
  choose n a ha using hgen
  exact ⟨⟨m, U, hU, hcov, n, a, ha⟩, rfl, fun _ => rfl⟩

/-- Every variety has a finite affine open cover equipped with coordinates. -/
theorem exists_affineCoordinates (X : Object) : Nonempty (AffineCoordinates X) := by
  classical
  let := X.compact
  choose U hU hmem using fun x : X.scheme =>
    exists_isAffineOpen_mem_and_subset (X := X.scheme) (x := x) (U := ⊤) (by trivial)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X.scheme))
    (fun x => (U x).isOpen) (by intro x _; exact Set.mem_iUnion.mpr ⟨x, (hmem x).1⟩)
  let e := Fintype.equivFin {x // x ∈ s}
  obtain ⟨c, _, _⟩ := exists_affineCoordinates_of_cover X (fun i => U (e.symm i).1)
    (fun i => hU (e.symm i).1) (by
      intro x
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
      obtain ⟨hy, hxy⟩ := Set.mem_iUnion.mp hy
      exact ⟨e ⟨y, hy⟩, by simpa using hxy⟩)
  exact ⟨c⟩

/-- A finite Boolean formula in polynomial unit tests. -/
inductive UnitCondition (σ : Type) where
  | truth
  | falsity
  | unit (p : MvPolynomial σ ℂ)
  | and (p q : UnitCondition σ)
  | or (p q : UnitCondition σ)
  | not (p : UnitCondition σ)

/-- Evaluate a Boolean formula in polynomial unit tests on a tuple. -/
def UnitCondition.eval {σ R : Type} [CommRing R] [Algebra ℂ R] (a : σ → R) :
    UnitCondition σ → Prop
  | .truth => True
  | .falsity => False
  | .unit p => IsUnit (MvPolynomial.aeval a p)
  | .and p q => p.eval a ∧ q.eval a
  | .or p q => p.eval a ∨ q.eval a
  | .not p => ¬p.eval a

namespace AffineCoordinates

variable {X : Object} (c : AffineCoordinates X) (i : Fin c.m)
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

private theorem preimage_basicOpen_of_point (x : X.Points R) (hx : c.InChart i x)
    (f : Γ(X.scheme, c.U i)) :
    x.hom ⁻¹ᵁ X.scheme.basicOpen f = PrimeSpectrum.basicOpen (c.eval i x hx f) := by
  rw [← c.eval_spec i x hx, Scheme.Hom.comp_preimage,
    (c.affine i).fromSpec_preimage_basicOpen]
  rfl

/-- An in-chart point lands in a principal open precisely when the section evaluates to a unit. -/
theorem inChart_basicOpen_iff (x : X.Points R) (hx : c.InChart i x)
    (f : Γ(X.scheme, c.U i)) :
    Set.range x.hom ⊆ X.scheme.basicOpen f ↔ IsUnit (c.eval i x hx f) := by
  rw [Set.range_subset_iff]
  have h : x.hom ⁻¹ᵁ X.scheme.basicOpen f = ⊤ ↔ IsUnit (c.eval i x hx f) := by
    rw [c.preimage_basicOpen_of_point i x hx]
    simpa only [iSup_singleton, Ideal.span_singleton_eq_top] using
      (PrimeSpectrum.iSup_basicOpen_eq_top_iff' (s := {c.eval i x hx f}))
  rw [← h]
  exact ⟨fun hp => eq_top_iff.mpr fun z _ => hp z, fun hp z =>
    show z ∈ x.hom ⁻¹ᵁ X.scheme.basicOpen f from hp ▸ trivial⟩

/-- The closed image of a local point belongs to a principal open exactly when the polynomial is a unit there. -/
theorem closedImage_mem_basicOpen_iff [IsLocalRing R] (x : X.Points R) (hx : c.InChart i x)
    (p : MvPolynomial (Fin (c.n i)) ℂ) :
    x.closedImage ∈ X.scheme.basicOpen (c.polynomialMap i p) ↔
      IsUnit (MvPolynomial.aeval (c.coords i x hx) p) := by
  change IsLocalRing.closedPoint R ∈ x.hom ⁻¹ᵁ X.scheme.basicOpen (c.polynomialMap i p) ↔ _
  rw [c.preimage_basicOpen_of_point i x hx, PrimeSpectrum.mem_basicOpen, c.aeval_coords, AlgHom.comp_apply]
  exact IsLocalRing.notMem_maximalIdeal

/-- Constructible membership of closed images, in a fixed chart, is a finite Boolean combination of unit tests. -/
theorem exists_unitCondition_closedImage {C : Set X.scheme} (hC : IsConstructible C) :
    ∃ F : UnitCondition (Fin (c.n i)),
      ∀ (R : Type) [CommRing R] [Algebra ℂ R] [IsLocalRing R]
        (x : X.Points R) (hx : c.InChart i x),
        x.closedImage ∈ C ↔ F.eval (c.coords i x hx) := by
  let A := Γ(X.scheme, c.U i)
  let f : PrimeSpectrum A → X.scheme := (c.affine i).fromSpec
  let P (D : Set (PrimeSpectrum A)) : Prop :=
    ∃ F : UnitCondition (Fin (c.n i)),
      ∀ (R : Type) [CommRing R] [Algebra ℂ R] [IsLocalRing R]
        (x : X.Points R) (hx : c.InChart i x),
        Spec.map (CommRingCat.ofHom (c.eval i x hx).toRingHom)
          (IsLocalRing.closedPoint R) ∈ D ↔ F.eval (c.coords i x hx)
  have hOr (D E : Set (PrimeSpectrum A)) : P D → P E → P (D ∪ E) := by
    rintro ⟨F, hF⟩ ⟨G, hG⟩
    refine ⟨.or F G, fun R _ _ _ x hx => ?_⟩
    exact or_congr (hF R x hx) (hG R x hx)
  have hUnit (s : A) : P (PrimeSpectrum.basicOpen s) := by
    obtain ⟨p, hp⟩ := c.polynomialMap_surjective i s
    refine ⟨.unit p, fun R _ _ _ x hx => ?_⟩
    change Spec.map (CommRingCat.ofHom (c.eval i x hx).toRingHom)
      (IsLocalRing.closedPoint R) ∈ PrimeSpectrum.basicOpen s ↔
        IsUnit (MvPolynomial.aeval (c.coords i x hx) p)
    rw [c.aeval_coords i x hx, AlgHom.comp_apply, hp, PrimeSpectrum.mem_basicOpen]
    exact IsLocalRing.notMem_maximalIdeal
  have hc : IsConstructible (f ⁻¹' C) :=
    hC.preimage_of_isOpenEmbedding (c.affine i).fromSpec.isOpenEmbedding
  have h : P (f ⁻¹' C) := by
    refine IsConstructible.empty_union_induction (p := fun D _ => P D) ?_ ?_ ?_ hc
    · intro D ho hcompact
      obtain ⟨t, ht, rfl⟩ :=
        (isCompact_open_iff_eq_finite_iUnion_of_isTopologicalBasis
          (fun r : A => (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)))
          PrimeSpectrum.isTopologicalBasis_basic_opens PrimeSpectrum.isCompact_basicOpen D).mp
            ⟨hcompact.isCompact, ho⟩
      clear hcompact ho
      induction t, ht using Set.Finite.induction_on with
      | empty =>
        refine ⟨.falsity, fun R _ _ _ x hx => ?_⟩
        simp [UnitCondition.eval]
      | insert ha ht ih =>
        rw [Set.biUnion_insert]
        exact hOr _ _ (hUnit _) ih
    · intro D _ E _ hD hE
      exact hOr D E hD hE
    · rintro D _ ⟨F, hF⟩
      exact ⟨.not F, fun R _ _ _ x hx => not_congr (hF R x hx)⟩
  obtain ⟨F, hF⟩ := h
  refine ⟨F, fun R _ _ _ x hx => ?_⟩
  have hfactor : f (Spec.map (CommRingCat.ofHom (c.eval i x hx).toRingHom)
      (IsLocalRing.closedPoint R)) = x.closedImage := by
    change (Spec.map (CommRingCat.ofHom (c.eval i x hx).toRingHom) ≫ (c.affine i).fromSpec)
      (IsLocalRing.closedPoint R) = _
    rw [c.eval_spec]
    rfl
  have hFx := hF R x hx
  change f (Spec.map (CommRingCat.ofHom (c.eval i x hx).toRingHom)
    (IsLocalRing.closedPoint R)) ∈ C ↔ _ at hFx
  rwa [hfactor] at hFx

/-- A point descends through an injective algebra map in its chart exactly when its coordinates do. -/
theorem inChart_extension_iff (φ : R →ₐ[ℂ] S) (hφ : Function.Injective φ)
    (x : X.Points S) (hx : c.InChart i x) :
    (∃ y : X.Points R, c.InChart i y ∧ y.baseChange φ = x) ↔
      ∀ j, c.coords i x hx j ∈ Set.range φ := by
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    exact ⟨c.coords i y hy j, (congrFun (c.coords_baseChange i y hy φ) j).symm⟩
  · intro h
    choose a ha using h
    have hmap : φ.comp (MvPolynomial.aeval a) = MvPolynomial.aeval (c.coords i x hx) := by
      ext j
      simpa using ha j
    have hax : a ∈ c.zeroSet i R := by
      intro p hp
      apply hφ
      have hxzero : c.coords i x hx ∈ c.zeroSet i S := by
        rw [← c.chartEquiv_apply i x hx]
        exact (c.chartEquiv i S ⟨x, hx⟩).property
      change φ ((MvPolynomial.aeval a) p) = φ 0
      rw [← AlgHom.comp_apply, hmap, map_zero]
      exact hxzero hp
    let y := (c.chartEquiv i R).symm ⟨a, hax⟩
    have hy : c.coords i y.val y.property = a := by
      change (c.chartEquiv i R y).val = a
      rw [Equiv.apply_symm_apply]
    refine ⟨y.val, y.property, ?_⟩
    have he : (⟨y.val.baseChange φ, c.inChart_baseChange i y.val y.property φ⟩ :
        {x : X.Points S // c.InChart i x}) = ⟨x, hx⟩ := by
      apply (c.chartEquiv i S).injective
      apply Subtype.ext
      change c.coords i (y.val.baseChange φ) (c.inChart_baseChange i y.val y.property φ) =
        c.coords i x hx
      rw [c.coords_baseChange i y.val y.property φ, hy]
      exact funext ha
    exact congrArg Subtype.val he

end AffineCoordinates

/-- A point over the fraction field of a valuation ring has at most one integral extension. -/
theorem _root_.DiamondIntegral.Section5.EquivariantVariety.Object.Points.baseChange_injective
    {X : Object} {O K : Type} [CommRing O] [IsDomain O] [ValuationRing O]
    [Field K] [Algebra ℂ O] [Algebra O K] [Algebra ℂ K] [IsScalarTower ℂ O K]
    [IsFractionRing O K] :
    Function.Injective (fun x : X.Points O => x.baseChange (IsScalarTower.toAlgHom ℂ O K)) := by
  intro x y h
  let φ := IsScalarTower.toAlgHom ℂ O K
  let q : ValuativeCommSq X.toC :=
    { R := O
      K := K
      i₁ := (x.baseChange φ).hom
      i₂ := Spec.map (CommRingCat.ofHom (algebraMap ℂ O))
      commSq := ⟨by
        change (Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ x.hom) ≫ X.toC = _
        rw [Category.assoc, x.overC]⟩ }
  let lx : q.commSq.LiftStruct := ⟨x.hom, rfl, x.overC⟩
  let ly : q.commSq.LiftStruct := ⟨y.hom, congrArg Object.Points.hom h.symm, y.overC⟩
  let : IsSeparated X.toC := X.separated
  let : Subsingleton q.commSq.LiftStruct := IsSeparated.valuativeCriterion X.toC q
  exact Object.Points.ext (congrArg CommSq.LiftStruct.l (Subsingleton.elim lx ly))


namespace AffineCoordinates

variable {X : Object} (c : AffineCoordinates X)
variable {O K : Type} [CommRing O] [IsDomain O] [ValuationRing O]
  [Field K] [Algebra ℂ O] [Algebra O K] [Algebra ℂ K] [IsScalarTower ℂ O K] [IsFractionRing O K]

/-- A fraction field point extends over a valuation ring precisely when some chart has integral coordinates. -/
theorem exists_extension_iff (x : X.Points K) :
    (∃ y : X.Points O, y.baseChange (IsScalarTower.toAlgHom ℂ O K) = x) ↔
      ∃ (i : Fin c.m) (hx : c.InChart i x), ∀ j, c.coords i x hx j ∈ Set.range (algebraMap O K) := by
  let φ := IsScalarTower.toAlgHom ℂ O K
  have hφ : Function.Injective φ := IsFractionRing.injective O K
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨i, hy⟩ := c.exists_inChart y
    exact ⟨i, c.inChart_baseChange i y hy φ,
      (c.inChart_extension_iff i φ hφ _ _).mp ⟨y, hy, rfl⟩⟩
  · rintro ⟨i, hx, h⟩
    obtain ⟨y, _, hy⟩ := (c.inChart_extension_iff i φ hφ x hx).mpr h
    exact ⟨y, hy⟩

end AffineCoordinates

namespace AffineCoordinates

variable {X Y : Object}

/-- Polynomial presentations of a chart map on a finite cover by principal opens. -/
structure ChartFractions (c : AffineCoordinates X) (d : AffineCoordinates Y)
    (g : Morphism X Y) (i : Fin c.m) (k : Fin d.m) where
  /-- The number of principal opens used. -/
  count : ℕ
  /-- The polynomials defining the principal opens. -/
  denom : Fin count → MvPolynomial (Fin (c.n i)) ℂ
  /-- The polynomial numerators of the target coordinates. -/
  numer : Fin count → Fin (d.n k) → MvPolynomial (Fin (c.n i)) ℂ
  /-- A common denominator exponent for the target coordinates on each principal open. -/
  exponent : Fin count → ℕ
  /-- The unit tests detect membership in the target chart. -/
  inChart_iff {R : Type} [CommRing R] [Algebra ℂ R] [IsLocalRing R]
    (x : X.Points R) (hx : c.InChart i x) :
    d.InChart k (x.map g) ↔
      ∃ l, IsUnit (MvPolynomial.aeval (c.coords i x hx) (denom l))
  /-- Each target coordinate satisfies the corresponding cleared-denominator equation. -/
  equation {R : Type} [CommRing R] [Algebra ℂ R]
    (x : X.Points R) (hx : c.InChart i x) (hy : d.InChart k (x.map g))
    (l : Fin count) (hl : IsUnit (MvPolynomial.aeval (c.coords i x hx) (denom l)))
    (j : Fin (d.n k)) :
    d.coords k (x.map g) hy j * MvPolynomial.aeval (c.coords i x hx) (denom l) ^ exponent l =
      MvPolynomial.aeval (c.coords i x hx) (numer l j)

private theorem finiteBasicOpenCover (X : Object) (U V : X.scheme.Opens) (hU : IsAffineOpen U) :
    ∃ q : ℕ, ∃ f : Fin q → Γ(X.scheme, U),
      (∀ l, X.scheme.basicOpen (f l) ≤ U ⊓ V) ∧
      ∀ x : X.scheme, x ∈ U ⊓ V ↔ ∃ l, x ∈ X.scheme.basicOpen (f l) := by
  let := X.locally_finite_type
  let := X.compact
  let := LocallyOfFiniteType.isLocallyNoetherian X.toC
  let : AlgebraicGeometry.IsNoetherian X.scheme := ⟨⟩
  let F := {f : Γ(X.scheme, U) // X.scheme.basicOpen f ≤ U ⊓ V}
  have hcover : (↑(U ⊓ V) : Set X.scheme) ⊆
      ⋃ f : F, (↑(X.scheme.basicOpen f.val) : Set X.scheme) := by
    intro x hx
    obtain ⟨f, hf, hxf⟩ := hU.exists_basicOpen_le (V := U ⊓ V) ⟨x, hx⟩ hx.1
    exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hxf⟩
  obtain ⟨t, ht⟩ := (NoetherianSpace.isCompact (↑(U ⊓ V) : Set X.scheme)).elim_finite_subcover
    (fun f : F => (↑(X.scheme.basicOpen f.val) : Set X.scheme))
    (fun f => (X.scheme.basicOpen f.val).isOpen) hcover
  let e := (Fintype.equivFin ↥t).symm
  refine ⟨Fintype.card ↥t, fun l => (e l).val.val, fun l => (e l).val.property, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp (ht hx)
    obtain ⟨hft, hxf⟩ := Set.mem_iUnion.mp hf
    refine ⟨e.symm ⟨f, hft⟩, ?_⟩
    change x ∈ (↑(X.scheme.basicOpen (e (e.symm ⟨f, hft⟩)).val.val) : Set X.scheme)
    simpa only [Equiv.apply_symm_apply] using hxf
  · rintro ⟨l, hl⟩
    exact (e l).val.property hl

private theorem commonDenominator (X : Scheme) (U : X.Opens) (hU : IsAffineOpen U)
    (f : Γ(X, U)) {q : ℕ} (s : Fin q → Γ(X, X.basicOpen f)) :
    ∃ N : ℕ, ∃ p : Fin q → Γ(X, U), ∀ j,
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op) (p j) =
        s j * (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) ^ N := by
  choose n a h using fun j => exists_eq_pow_mul_of_isAffineOpen X U hU f (s j)
  let N := Finset.univ.sup n
  refine ⟨N, fun j => a j * f ^ (N - n j), fun j => ?_⟩
  have hn : n j ≤ N := Finset.le_sup (Finset.mem_univ j)
  let res := X.presheaf.map (homOfLE (X.basicOpen_le f)).op
  change res (a j * f ^ (N - n j)) = s j * (res f) ^ N
  rw [map_mul, map_pow, show res (a j) = (res f) ^ n j * s j from h j]
  rw [mul_comm ((res f) ^ n j) (s j), mul_assoc, ← pow_add, Nat.add_sub_of_le hn]

private theorem eval_pullback_basicOpen (c : AffineCoordinates X) (d : AffineCoordinates Y)
    (g : Morphism X Y) (i : Fin c.m) (k : Fin d.m)
    {R : Type} [CommRing R] [Algebra ℂ R]
    (x : X.Points R) (hy : d.InChart k (x.map g))
    (f : Γ(X.scheme, c.U i))
    (hf : X.scheme.basicOpen f ≤ g.hom ⁻¹ᵁ d.U k)
    (hx' : (⊤ : (Spec (.of R)).Opens) ≤ x.hom ⁻¹ᵁ X.scheme.basicOpen f)
    (j : Fin (d.n k)) :
    ((x.hom.appLE (X.scheme.basicOpen f) ⊤ hx') ≫ (Scheme.ΓSpecIso (.of R)).hom)
      (g.hom.appLE (d.U k) (X.scheme.basicOpen f) hf (d.coord k j)) =
      d.coords k (x.map g) hy j := by
  have hytop : (⊤ : (Spec (.of R)).Opens) ≤ (x.map g).hom ⁻¹ᵁ d.U k :=
    fun y _ => hy ⟨y, rfl⟩
  have he := RingHom.congr_fun (d.eval_toRingHom k (x.map g) hy) (d.coord k j)
  change d.coords k (x.map g) hy j =
    ((x.map g).hom.appLE (d.U k) ⊤ hytop ≫ (Scheme.ΓSpecIso (.of R)).hom)
      (d.coord k j) at he
  rw [he]
  rw [← CommRingCat.comp_apply, ← Category.assoc, Scheme.Hom.appLE_comp_appLE]
  rfl

private theorem eval_restrict_basicOpen (c : AffineCoordinates X) (i : Fin c.m)
    {R : Type} [CommRing R] [Algebra ℂ R]
    (x : X.Points R) (hx : c.InChart i x)
    (f : Γ(X.scheme, c.U i))
    (hx' : (⊤ : (Spec (.of R)).Opens) ≤ x.hom ⁻¹ᵁ X.scheme.basicOpen f)
    (s : Γ(X.scheme, c.U i)) :
    (x.hom.appLE (X.scheme.basicOpen f) ⊤ hx' ≫ (Scheme.ΓSpecIso (.of R)).hom)
      (X.scheme.presheaf.map (homOfLE (X.scheme.basicOpen_le f)).op s) =
      c.eval i x hx s := by
  have hxtop : (⊤ : (Spec (.of R)).Opens) ≤ x.hom ⁻¹ᵁ c.U i := fun y _ => hx ⟨y, rfl⟩
  have he := RingHom.congr_fun (c.eval_toRingHom i x hx) s
  change c.eval i x hx s =
    (x.hom.appLE (c.U i) ⊤ hxtop ≫ (Scheme.ΓSpecIso (.of R)).hom) s at he
  rw [he]
  rw [← CommRingCat.comp_apply, ← Category.assoc, Scheme.Hom.map_appLE]

/-- On the preimage of a target chart, the target coordinates are given by finitely many fractions. -/
def coords_morphism (c : AffineCoordinates X) (d : AffineCoordinates Y)
    (g : Morphism X Y) (i : Fin c.m) (k : Fin d.m) : c.ChartFractions d g i k := by
  have hcover := finiteBasicOpenCover X (c.U i) (g.hom ⁻¹ᵁ d.U k) (c.affine i)
  let q := Classical.choose hcover
  let f := Classical.choose (Classical.choose_spec hcover)
  have hf := Classical.choose_spec (Classical.choose_spec hcover)
  let hle (l : Fin q) := (hf.1 l).trans inf_le_right
  let s (l : Fin q) (j : Fin (d.n k)) :=
    g.hom.appLE (d.U k) (X.scheme.basicOpen (f l)) (hle l) (d.coord k j)
  have hfrac := fun l : Fin q => commonDenominator X.scheme (c.U i) (c.affine i) (f l) (s l)
  let N (l : Fin q) := Classical.choose (hfrac l)
  let p (l : Fin q) := Classical.choose (Classical.choose_spec (hfrac l))
  have hp (l : Fin q) := Classical.choose_spec (Classical.choose_spec (hfrac l))
  let H (l : Fin q) := Classical.choose (c.polynomialMap_surjective i (f l))
  have hH (l : Fin q) : c.polynomialMap i (H l) = f l :=
    Classical.choose_spec (c.polynomialMap_surjective i (f l))
  let P (l : Fin q) (j : Fin (d.n k)) := Classical.choose (c.polynomialMap_surjective i (p l j))
  have hP (l : Fin q) (j : Fin (d.n k)) : c.polynomialMap i (P l j) = p l j :=
    Classical.choose_spec (c.polynomialMap_surjective i (p l j))
  refine ⟨q, H, P, N, ?_, ?_⟩
  · intro R _ _ _ x hx
    rw [d.inChart_iff_closedImage]
    change g.hom x.closedImage ∈ d.U k ↔ _
    have hxU : x.closedImage ∈ c.U i := hx ⟨_, rfl⟩
    have hiff : g.hom x.closedImage ∈ d.U k ↔ x.closedImage ∈ c.U i ⊓ g.hom ⁻¹ᵁ d.U k :=
      ⟨fun h => ⟨hxU, h⟩, fun h => h.2⟩
    rw [hiff, hf.2]
    apply exists_congr
    intro l
    rw [← c.closedImage_mem_basicOpen_iff i x hx, hH]
  · intro R _ _ x hx hy l hl j
    have hl' : IsUnit (c.eval i x hx (f l)) := by
      rw [← hH l, ← AlgHom.comp_apply, ← c.aeval_coords]
      exact hl
    have hx' : (⊤ : (Spec (.of R)).Opens) ≤ x.hom ⁻¹ᵁ X.scheme.basicOpen (f l) :=
      fun y _ => (c.inChart_basicOpen_iff i x hx (f l)).mpr hl' ⟨y, rfl⟩
    let ev := x.hom.appLE (X.scheme.basicOpen (f l)) ⊤ hx' ≫ (Scheme.ΓSpecIso (.of R)).hom
    have h := congrArg (fun t => ev t) (hp l j)
    change ev (X.scheme.presheaf.map (homOfLE (X.scheme.basicOpen_le (f l))).op (p l j)) =
      ev (s l j * (X.scheme.presheaf.map (homOfLE (X.scheme.basicOpen_le (f l))).op (f l)) ^ N l) at h
    rw [map_mul, map_pow] at h
    rw [show ev (s l j) = d.coords k (x.map g) hy j from
      eval_pullback_basicOpen c d g i k x hy (f l) (hle l) hx' j,
      show ev _ = c.eval i x hx (p l j) from eval_restrict_basicOpen c i x hx (f l) hx' (p l j),
      show ev _ = c.eval i x hx (f l) from eval_restrict_basicOpen c i x hx (f l) hx' (f l)] at h
    rw [c.aeval_coords, AlgHom.comp_apply, AlgHom.comp_apply, hH, hP]
    exact h.symm

/-- The formulas between two charts on the same variety come from the identity map. -/
def coords_transition (c d : AffineCoordinates X) (i : Fin c.m) (k : Fin d.m) :
    c.ChartFractions d (Morphism.id X) i k :=
  c.coords_morphism d (Morphism.id X) i k

/-- The transition denominators detect membership in the second chart. -/
theorem inChart_iff_transition (c d : AffineCoordinates X) (i : Fin c.m) (k : Fin d.m)
    {R : Type} [CommRing R] [Algebra ℂ R] [IsLocalRing R] (x : X.Points R) (hx : c.InChart i x) :
    d.InChart k x ↔
      ∃ l, IsUnit (MvPolynomial.aeval (c.coords i x hx) ((c.coords_transition d i k).denom l)) := by
  simpa only [Object.Points.map_id] using (c.coords_transition d i k).inChart_iff x hx

end AffineCoordinates

/-! ## The ambient valuation ring and real definability -/

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section6
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section5.PuiseuxOriginal
open Labelled (𝕌 VFU RV0U S_base)

/-- The valuation ring of the ambient valued field. -/
abbrev 𝒪U : ValuationSubring VFU :=
  (Valued.v : Valuation VFU DiamondIntegral.Section8.Closed.ValueGroup).valuationSubring

private theorem ambientValue_le_iff (x y : VFU) :
    Values.vfValueHom y ≤ Values.vfValueHom x ↔
      (Valued.v : Valuation VFU DiamondIntegral.Section8.Closed.ValueGroup) x ≤ Valued.v y :=
  (Values.vf_pred_iff_gamma_le x y).symm.trans (DiamondIntegral.Section8.Closed.compatible x y)

/-- An ambient field element lies in the valuation ring exactly when its value is at least one. -/
theorem mem_𝒪U_iff (x : VFU) : x ∈ 𝒪U ↔ 1 ≤ Values.vfValueHom x := by
  simpa only [Valuation.mem_valuationSubring_iff, map_one] using (ambientValue_le_iff x 1).symm

/-- An element of the ambient valuation ring is a unit exactly when its value is one. -/
theorem isUnit_𝒪U_iff (x : 𝒪U) : IsUnit x ↔ Values.vfValueHom (x : VFU) = 1 := by
  have hv : IsUnit x ↔
      (Valued.v : Valuation VFU DiamondIntegral.Section8.Closed.ValueGroup) (x : VFU) = 1 :=
    Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers _)
  have h₁ := ambientValue_le_iff (x : VFU) 1
  have h₂ := ambientValue_le_iff 1 (x : VFU)
  simp only [map_one] at h₁ h₂
  rw [hv, le_antisymm_iff, le_antisymm_iff, ← h₂, ← h₁, and_comm]

/-- The maximal ideal of the ambient valuation ring consists of the elements of value greater than one. -/
theorem mem_maximalIdeal_𝒪U_iff (x : 𝒪U) :
    x ∈ IsLocalRing.maximalIdeal 𝒪U ↔ 1 < Values.vfValueHom (x : VFU) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_𝒪U_iff]
  exact ⟨fun h => lt_of_le_of_ne ((mem_𝒪U_iff _).mp x.property) (Ne.symm h), fun h => h.ne'⟩

/-- The complex algebra structure on the ambient field comes from its embedded complex constants. -/
instance ambientFieldComplexAlgebra : Algebra ℂ VFU := (ambientComplexFieldHom ambient.e).toAlgebra

/-- Complex constants also define a complex algebra structure on the ambient valuation ring. -/
instance ambientValuationRingComplexAlgebra : Algebra ℂ 𝒪U :=
  ((ambientComplexFieldHom ambient.e).codRestrict 𝒪U.toSubring
    (fun a => (mem_𝒪U_iff _).mpr (DiamondIntegral.Section8.Milnor.complex_value_ge ambient a))).toAlgebra

/-- The inclusion of the ambient valuation ring as a complex algebra homomorphism. -/
def ambientIntegralInclusion : 𝒪U →ₐ[ℂ] VFU where
  toRingHom := algebraMap 𝒪U VFU
  commutes' _ := rfl

/-- The ambient integral inclusion is the underlying subring inclusion. -/
@[simp] theorem ambientIntegralInclusion_apply (x : 𝒪U) : ambientIntegralInclusion x = (x : VFU) := rfl

/-- The complex algebra structures agree along the ambient valuation ring inclusion. -/
instance ambientComplexScalarTower : IsScalarTower ℂ 𝒪U VFU :=
  IsScalarTower.of_algebraMap_eq' ambientIntegralInclusion.comp_algebraMap.symm

private theorem ambientPolynomialCode_definable {n : ℕ} (H : MvPolynomial (Fin n) ℂ) :
    S_base.real.DefinableFun LRV
      (SpecialTransformations.Section5.mvPolynomialCode (m := 0)
        (MvPolynomial.map (ambientComplexFieldHom ambient.e) H)) := by
  let p := MvPolynomial.map (ambientComplexFieldHom ambient.e) H
  have hp := SpecialTransformations.Section5.mvPolynomialCode_definable (m := 0)
    (S := S_base.real) p (DiamondIntegral.Section8.Milnor.fN_coeff_mem ambient H)
  change @Set.DefinableFun 𝕌 LRV (CanonicalStructure.normalize (M := 𝕌)) (Fin n ⊕ Fin 0)
    S_base.real (SpecialTransformations.Section5.mvPolynomialCode (m := 0) p) at hp
  rw [SpecialTransformations.Section4.canonical_normalize_eq ambient.hc] at hp
  exact hp

private theorem ambientPolynomialCode_eq {n : ℕ} (H : MvPolynomial (Fin n) ℂ)
    (a : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
    SpecialTransformations.Section5.mvPolynomialCode
      (MvPolynomial.map (ambientComplexFieldHom ambient.e) H) (mixedValues a) =
      (MvPolynomial.aeval a.1 H : VFU).val := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  exact SpecialTransformations.Section5.mvPolynomialCode_eq _ _ _ (fun _ => rfl)

/-- The vanishing locus of a complex polynomial on a tuple of ambient field elements is definable. -/
theorem ambientPolynomial_zero_definable {n : ℕ} (H : MvPolynomial (Fin n) ℂ) :
    (rawMixedSpace (M := 𝕌) n 0).Definable S_base.real
      {a | MvPolynomial.aeval a.1 H = (0 : VFU)} := by
  have hzero : S_base.real.DefinableFun LRV (fun _ : Fin n ⊕ Fin 0 → 𝕌 => (0 : VFU).val) :=
    LRV.definableFun_const _ (DiamondIntegral.Section8.Milnor.zero_mem ambient)
  have h := (ambientPolynomialCode_definable H).ofPred_eq hzero
  convert mixedValues_preimage_definable _ h using 1
  ext a
  simp only [Set.mem_ofPred_eq, ambientPolynomialCode_eq]
  exact Subtype.ext_iff

private theorem rawValueLe_definable {ι : Type} {F G : (ι → 𝕌) → 𝕌}
    (hF : S_base.real.DefinableFun LRV F) (hG : S_base.real.DefinableFun LRV G) :
    S_base.real.Definable LRV {z | iLe (iRv (F z)) (iRv (G z))} := by
  let f (z : ι → 𝕌) : Fin 2 → 𝕌 := ![iRv (F z), iRv (G z)]
  have hmap : S_base.real.DefinableMap LRV f := by
    intro i
    fin_cases i
    · exact rv_scalarCode_definable hF
    · exact rv_scalarCode_definable hG
  have hrel : (∅ : Set 𝕌).Definable LRV
      {z : Fin 2 → 𝕌 | FirstOrder.Language.Structure.RelMap (L := LRV) Rel.rvLe z} :=
    Set.empty_definable_iff.mpr ⟨.rel Rel.rvLe (fun i => .var (.inl i)), rfl⟩
  exact (hrel.mono (Set.empty_subset S_base.real)).preimage_map hmap

private theorem ambientPolynomial_valueLE_definable {n : ℕ}
    (H G : MvPolynomial (Fin n) ℂ) :
    (rawMixedSpace (M := 𝕌) n 0).Definable S_base.real
      {a | Values.vfValueHom (MvPolynomial.aeval a.1 H : VFU) ≤
        Values.vfValueHom (MvPolynomial.aeval a.1 G : VFU)} := by
  have h := rawValueLe_definable (ambientPolynomialCode_definable H)
    (ambientPolynomialCode_definable G)
  convert mixedValues_preimage_definable _ h using 1
  ext a
  simp only [Set.mem_ofPred_eq, ambientPolynomialCode_eq]
  exact (Values.vf_pred_iff_gamma_le (MvPolynomial.aeval a.1 G : VFU)
    (MvPolynomial.aeval a.1 H : VFU)).symm

private theorem ambientPolynomial_value_one_definable {n : ℕ} (H : MvPolynomial (Fin n) ℂ) :
    (rawMixedSpace (M := 𝕌) n 0).Definable S_base.real
      {a | Values.vfValueHom (MvPolynomial.aeval a.1 H : VFU) = 1} := by
  have h := (ambientPolynomial_valueLE_definable H 1).inter (rawMixedSpace n 0)
    (ambientPolynomial_valueLE_definable 1 H)
  convert h using 1
  ext a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, map_one, le_antisymm_iff]

private theorem realDefinable_forall {P : Space LRV 𝕌} {ι : Type} [Finite ι]
    (f : ι → P.Carrier → Prop) (h : ∀ i, P.Definable S_base.real {x | f i x}) :
    P.Definable S_base.real {x | ∀ i, f i x} := by
  change S_base.real.Definable LRV (P.preimage _)
  have h' := (P.definable_domain S_base.real).inter (Set.definable_iInter_of_finite h)
  convert h' using 1
  ext z
  by_cases hz : z ∈ P.domain <;> simp [Space.preimage, hz]

private theorem realDefinable_exists {P : Space LRV 𝕌} {ι : Type} [Finite ι]
    (f : ι → P.Carrier → Prop) (h : ∀ i, P.Definable S_base.real {x | f i x}) :
    P.Definable S_base.real {x | ∃ i, f i x} := by
  change S_base.real.Definable LRV (P.preimage _)
  have h' := Set.definable_iUnion_of_finite h
  convert h' using 1
  ext z
  by_cases hz : z ∈ P.domain <;> simp [Space.preimage, hz]

/-! ## Definable field points, integral points, and chart maps -/

namespace AffineCoordinates

variable {X : Object} (c : AffineCoordinates X)

/-- Ambient field tuples that satisfy the relations of a chart. -/
def vfPoints (i : Fin c.m) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (c.n i) 0) where
  carrier := {a | a.1 ∈ c.zeroSet i VFU}
  definable := by
    apply GammaGroundDefinable.of_real
    have h := realDefinable_forall
      (fun (p : {p // p ∈ c.relationGenerators i})
          (a : (rawMixedSpace (M := 𝕌) (c.n i) 0).Carrier) =>
        MvPolynomial.aeval a.1 p.val = (0 : VFU))
      (fun p => ambientPolynomial_zero_definable p.val)
    convert h using 1
    ext a
    exact (c.mem_zeroSet_iff i a.1).trans
      ⟨fun h p => h p.val p.property, fun h p hp => h ⟨p, hp⟩⟩

/-- The ambient field points in a chart are identified with its definable coordinate tuples. -/
def vfPointsEquiv (i : Fin c.m) : {x : X.Points VFU // c.InChart i x} ≃ c.vfPoints i :=
  (c.chartEquiv i VFU).trans
    { toFun := fun a => ⟨(a.val, Fin.elim0), a.property⟩
      invFun := fun a => ⟨a.val.1, a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)) }

/-- The chart equivalence records the evaluated ambient field coordinates. -/
@[simp] theorem vfPointsEquiv_coords (i : Fin c.m) (x : {x : X.Points VFU // c.InChart i x}) :
    (c.vfPointsEquiv i x).val.1 = c.coords i x.val x.property := by
  cases x
  rfl

/-- The definable points of a chart with all coordinates in the ambient valuation ring. -/
def integralPoints (i : Fin c.m) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (c.n i) 0) where
  carrier := {a | a ∈ (c.vfPoints i).carrier ∧ ∀ j, 1 ≤ Values.vfValueHom (a.1 j)}
  definable := by
    have h := realDefinable_forall
      (fun (j : Fin (c.n i)) (a : (rawMixedSpace (M := 𝕌) (c.n i) 0).Carrier) =>
        1 ≤ Values.vfValueHom (a.1 j)) (fun j => by
      simpa only [map_one, MvPolynomial.aeval_X] using
        ambientPolynomial_valueLE_definable 1 (MvPolynomial.X j))
    exact (c.vfPoints i).definable.inter (GammaGroundDefinable.of_real h)

private theorem aeval_ambientIntegralInclusion {n : ℕ} (a : Fin n → 𝒪U)
    (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval (fun j => (a j : VFU)) p =
      ambientIntegralInclusion (MvPolynomial.aeval a p) := by
  have h : MvPolynomial.aeval (fun j => (a j : VFU)) =
      ambientIntegralInclusion.comp (MvPolynomial.aeval a) := by
    ext j
    simp
  exact AlgHom.congr_fun h p

/-- Chart points over the ambient valuation ring are identified with the integral tuples. -/
def integralPointsEquiv (i : Fin c.m) :
    {x : X.Points 𝒪U // c.InChart i x} ≃ c.integralPoints i :=
  (c.chartEquiv i 𝒪U).trans
    { toFun := fun a =>
        ⟨(fun j => (a.val j : VFU), Fin.elim0), by
          refine ⟨(c.mem_zeroSet_iff _ _).mpr ?_, fun j => (mem_𝒪U_iff _).mp (a.val j).property⟩
          intro p hp
          rw [aeval_ambientIntegralInclusion,
            (c.mem_zeroSet_iff _ _).mp a.property p hp, map_zero]⟩
      invFun := fun a =>
        let b (j : Fin (c.n i)) : 𝒪U := ⟨a.val.1 j, (mem_𝒪U_iff _).mpr (a.property.2 j)⟩
        ⟨b, (c.mem_zeroSet_iff _ b).mpr fun p hp => by
          apply Subtype.val_injective
          change ambientIntegralInclusion (MvPolynomial.aeval b p) = (0 : VFU)
          rw [← aeval_ambientIntegralInclusion]
          exact (c.mem_zeroSet_iff _ _).mp a.property.1 p hp⟩
      left_inv := fun _ => Subtype.ext (funext fun _ => Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)) }

/-- The integral chart equivalence records the evaluated coordinates in the ambient field. -/
theorem integralPointsEquiv_coords (i : Fin c.m) (x : {x : X.Points 𝒪U // c.InChart i x}) :
    (c.integralPointsEquiv i x).val.1 = fun j => ((c.coords i x.val x.property j : 𝒪U) : VFU) := by
  cases x
  rfl

/-- Extending an integral chart point to the ambient field preserves its tuple. -/
theorem integralPointsEquiv_baseChange (i : Fin c.m)
    (x : {x : X.Points 𝒪U // c.InChart i x}) :
    (c.integralPointsEquiv i x).val =
      (c.vfPointsEquiv i
        ⟨x.val.baseChange ambientIntegralInclusion,
          c.inChart_baseChange i x.val x.property ambientIntegralInclusion⟩).val := by
  apply Prod.ext
  · rw [c.integralPointsEquiv_coords, c.vfPointsEquiv_coords, c.coords_baseChange]
    rfl
  · exact Subsingleton.elim _ _

/-- An ambient field point extends to the valuation ring exactly when some chart has integral coordinates. -/
theorem exists_ambientIntegralExtension_iff (x : X.Points VFU) :
    (∃ y : X.Points 𝒪U, y.baseChange ambientIntegralInclusion = x) ↔
      ∃ (i : Fin c.m) (hx : c.InChart i x), ∀ j, 1 ≤ Values.vfValueHom (c.coords i x hx j) := by
  change (∃ y : X.Points 𝒪U, y.baseChange (IsScalarTower.toAlgHom ℂ 𝒪U VFU) = x) ↔ _
  have hmem (a : VFU) : a ∈ Set.range (algebraMap 𝒪U VFU) ↔ 1 ≤ Values.vfValueHom a :=
    ⟨fun ⟨r, hr⟩ => hr ▸ (mem_𝒪U_iff _).mp r.property,
      fun h => ⟨⟨a, (mem_𝒪U_iff _).mpr h⟩, rfl⟩⟩
  simpa only [hmem] using c.exists_extension_iff (O := 𝒪U) x

/-- Integral coordinates in a chart give a unique extension to the ambient valuation ring. -/
theorem existsUnique_ambientIntegralExtension_iff (x : X.Points VFU) :
    (∃! y : X.Points 𝒪U, y.baseChange ambientIntegralInclusion = x) ↔
      ∃ (i : Fin c.m) (hx : c.InChart i x), ∀ j, 1 ≤ Values.vfValueHom (c.coords i x hx j) := by
  rw [← c.exists_ambientIntegralExtension_iff]
  refine ⟨ExistsUnique.exists, ?_⟩
  rintro ⟨y, hy⟩
  refine ⟨y, hy, fun z hz => ?_⟩
  exact Object.Points.baseChange_injective (hz.trans hy.symm)

end AffineCoordinates

namespace AffineCoordinates

variable {X : Object} (c : AffineCoordinates X)

/-- The tuples of ambient field points whose first chart is the given one. -/
def vfFreshPoints (i : Fin c.m) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (c.n i) 0) where
  carrier := {a | ∃ ha : a ∈ (c.vfPoints i).carrier,
    ∀ k < i, ¬c.InChart k ((c.vfPointsEquiv i).symm ⟨a, ha⟩).val}
  definable := by
    let P := rawMixedSpace (M := 𝕌) (c.n i) 0
    let D (k : Fin c.m) := c.coords_transition c i k
    have h := realDefinable_forall
      (fun (k : {k : Fin c.m // k < i}) (a : P.Carrier) =>
        ¬∃ l : Fin (D k.val).count, MvPolynomial.aeval a.1 ((D k.val).denom l) ≠ (0 : VFU))
      (fun k => by
        have hk := realDefinable_exists
          (fun (l : Fin (D k.val).count) (a : P.Carrier) =>
            MvPolynomial.aeval a.1 ((D k.val).denom l) ≠ (0 : VFU))
          (fun l => (ambientPolynomial_zero_definable ((D k.val).denom l)).compl P)
        exact hk.compl P)
    refine ((c.vfPoints i).definable.inter (GammaGroundDefinable.of_real h)).congr ?_
    intro a
    have hm (ha : a ∈ (c.vfPoints i).carrier) (k : Fin c.m) :
        c.InChart k ((c.vfPointsEquiv i).symm ⟨a, ha⟩).val ↔
          ∃ l : Fin (D k).count, MvPolynomial.aeval a.1 ((D k).denom l) ≠ (0 : VFU) := by
      let y := (c.vfPointsEquiv i).symm ⟨a, ha⟩
      have hcoords : c.coords i y.val y.property = a.1 := by
        rw [← c.vfPointsEquiv_coords, Equiv.apply_symm_apply]
      simpa only [Object.Points.map_id, hcoords, isUnit_iff_ne_zero] using
        (D k).inChart_iff y.val y.property
    exact ⟨fun ⟨ha, hh⟩ => ⟨ha, fun k hk hmem => hh ⟨k, hk⟩ ((hm ha k).mp hmem)⟩,
      fun ⟨ha, hh⟩ => ⟨ha, fun k he => hh k.val k.property ((hm ha k.val).mpr he)⟩⟩

/-- A tuple corresponding to a chart point is fresh exactly when no earlier chart contains it. -/
theorem vfPointsEquiv_mem_vfFreshPoints (i : Fin c.m)
    (x : {x : X.Points VFU // c.InChart i x}) :
    (c.vfPointsEquiv i x).val ∈ (c.vfFreshPoints i).carrier ↔
      ∀ k < i, ¬c.InChart k x.val := by
  change (∃ ha : (c.vfPointsEquiv i x).val ∈ (c.vfPoints i).carrier,
    ∀ k < i, ¬c.InChart k ((c.vfPointsEquiv i).symm ⟨(c.vfPointsEquiv i x).val, ha⟩).val) ↔ _
  simp only [Subtype.coe_eta, Equiv.symm_apply_apply, exists_prop]
  exact and_iff_right (c.vfPointsEquiv i x).property

private theorem exists_firstChart (x : X.Points VFU) :
    ∃ i, c.InChart i x ∧ ∀ k < i, ¬c.InChart k x := by
  obtain ⟨i, hi⟩ := exists_minimal_of_wellFoundedLT
    (fun i => c.InChart i x) (c.exists_inChart x)
  exact ⟨i, hi.prop, fun k hk hkx => (not_le_of_gt hk) (hi.le_of_le hkx hk.le)⟩

private theorem firstChart_unique {x : X.Points VFU} {i k : Fin c.m}
    (hi : c.InChart i x) (hk : c.InChart k x)
    (hi' : ∀ j < i, ¬c.InChart j x) (hk' : ∀ j < k, ¬c.InChart j x) : i = k :=
  le_antisymm (le_of_not_gt fun h => hi' k h hk) (le_of_not_gt fun h => hk' i h hi)

private theorem freshPoint_pack {i k : Fin c.m} (a : c.vfFreshPoints k)
    (hi : c.InChart i ((c.vfPointsEquiv k).symm ⟨a.val, a.property.choose⟩).val)
    (hf : ∀ j < i, ¬c.InChart j ((c.vfPointsEquiv k).symm ⟨a.val, a.property.choose⟩).val) :
    (⟨i, ⟨(c.vfPointsEquiv i ⟨_, hi⟩).val, (c.vfPointsEquiv_mem_vfFreshPoints i _).mpr hf⟩⟩ :
      Σ j, c.vfFreshPoints j) = ⟨k, a⟩ := by
  let x := (c.vfPointsEquiv k).symm ⟨a.val, a.property.choose⟩
  have hk : ∀ j < k, ¬c.InChart j x.val := a.property.choose_spec
  have heq : i = k := firstChart_unique c hi x.property hf hk
  subst i
  apply congrArg (Sigma.mk k)
  apply Subtype.ext
  change (c.vfPointsEquiv k x).val = a.val
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- Ambient field points are partitioned by the first chart containing them. -/
def pointsEquiv : X.Points VFU ≃ Σ i, c.vfFreshPoints i where
  toFun x :=
    let i := (c.exists_firstChart x).choose
    let h := (c.exists_firstChart x).choose_spec
    ⟨i, ⟨(c.vfPointsEquiv i ⟨x, h.1⟩).val, (c.vfPointsEquiv_mem_vfFreshPoints i _).mpr h.2⟩⟩
  invFun a := ((c.vfPointsEquiv a.1).symm ⟨a.2.val, a.2.property.choose⟩).val
  left_inv x := by
    change ((c.vfPointsEquiv _).symm (c.vfPointsEquiv _ ⟨x, _⟩)).val = x
    rw [Equiv.symm_apply_apply]
  right_inv a := by
    rcases a with ⟨k, a⟩
    let x := (c.vfPointsEquiv k).symm ⟨a.val, a.property.choose⟩
    let h := (c.exists_firstChart x.val).choose_spec
    exact c.freshPoint_pack a h.1 h.2

end AffineCoordinates

private def unitConditionValueLocus {n : ℕ} :
    UnitCondition (Fin n) →
      GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)
  | .truth => GammaGroundDefSet.univ _ _ _
  | .falsity => GammaGroundDefSet.empty _ _ _
  | .unit p => ⟨_, GammaGroundDefinable.of_real (ambientPolynomial_value_one_definable p)⟩
  | .and p q => (unitConditionValueLocus p).inter (unitConditionValueLocus q)
  | .or p q => (unitConditionValueLocus p).union (unitConditionValueLocus q)
  | .not p => (unitConditionValueLocus p).compl

namespace AffineCoordinates

variable {X : Object} (c : AffineCoordinates X)

private theorem mem_unitConditionValueLocus {n : ℕ} (F : UnitCondition (Fin n))
    (a : (rawMixedSpace (M := 𝕌) n 0).Carrier) (b : Fin n → 𝒪U)
    (hab : a.1 = fun j => (b j : VFU)) :
    a ∈ (unitConditionValueLocus F).carrier ↔ F.eval b := by
  induction F with
  | truth => exact iff_of_true trivial trivial
  | falsity => exact Iff.rfl
  | unit p =>
    change Values.vfValueHom (MvPolynomial.aeval a.1 p : VFU) = 1 ↔
      IsUnit (MvPolynomial.aeval b p)
    rw [hab, aeval_ambientIntegralInclusion]
    exact (isUnit_𝒪U_iff _).symm
  | and p q hp hq => exact and_congr hp hq
  | or p q hp hq => exact or_congr hp hq
  | not p hp => exact not_congr hp

/-- The integral tuples in a chart whose closed images belong to a constructible set. -/
def integralReductionPoints (i : Fin c.m) (C : Set X.scheme) (hC : IsConstructible C) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (c.n i) 0) where
  carrier := {a | ∃ ha : a ∈ (c.integralPoints i).carrier,
    ((c.integralPointsEquiv i).symm ⟨a, ha⟩).val.closedImage ∈ C}
  definable := by
    obtain ⟨F, hF⟩ := c.exists_unitCondition_closedImage i hC
    apply ((c.integralPoints i).definable.inter (unitConditionValueLocus F).definable).congr
    intro a
    have h (ha : a ∈ (c.integralPoints i).carrier) :
        a ∈ (unitConditionValueLocus F).carrier ↔
          ((c.integralPointsEquiv i).symm ⟨a, ha⟩).val.closedImage ∈ C := by
      let x := (c.integralPointsEquiv i).symm ⟨a, ha⟩
      have hcoords : a.1 = fun j => ((c.coords i x.val x.property j : 𝒪U) : VFU) := by
        rw [← c.integralPointsEquiv_coords i x, Equiv.apply_symm_apply]
      exact (mem_unitConditionValueLocus F a (c.coords i x.val x.property) hcoords).trans
        (hF 𝒪U x.val x.property).symm
    exact ⟨fun ⟨ha, ha'⟩ => ⟨ha, (h ha).mp ha'⟩,
      fun ⟨ha, ha'⟩ => ⟨ha, (h ha).mpr ha'⟩⟩

/-- An integral chart point belongs to the reduction locus exactly when its closed image belongs to the base. -/
theorem integralPointsEquiv_mem_integralReductionPoints (i : Fin c.m)
    (C : Set X.scheme) (hC : IsConstructible C)
    (x : {x : X.Points 𝒪U // c.InChart i x}) :
    (c.integralPointsEquiv i x).val ∈ (c.integralReductionPoints i C hC).carrier ↔
      x.val.closedImage ∈ C := by
  change (∃ h : (c.integralPointsEquiv i x).val ∈ (c.integralPoints i).carrier,
    ((c.integralPointsEquiv i).symm ⟨(c.integralPointsEquiv i x).val, h⟩).val.closedImage ∈ C) ↔ _
  simp only [Subtype.coe_eta, Equiv.symm_apply_apply, exists_prop, and_iff_right_iff_imp]
  exact fun _ => (c.integralPointsEquiv i x).property

end AffineCoordinates

namespace AffineCoordinates

variable {X Y : Object}

/-- The graph of the map on ambient field points, expressed in the specified charts. -/
def vfGraph (c : AffineCoordinates X) (d : AffineCoordinates Y)
    (g : Morphism X Y) (i : Fin c.m) (k : Fin d.m) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (c.n i + d.n k) 0) := by
  let P := rawMixedSpace (M := 𝕌) (c.n i + d.n k) 0
  let left (z : P.Carrier) := z.1 ∘ Fin.castAdd (d.n k)
  let right (z : P.Carrier) := z.1 ∘ Fin.natAdd (c.n i)
  let graph : Set P.Carrier := {z | ∃ x : X.Points VFU, ∃ hx : c.InChart i x,
    ∃ hy : d.InChart k (x.map g), left z = c.coords i x hx ∧
      right z = d.coords k (x.map g) hy}
  refine GammaGroundDefSet.ofReal ⟨graph, ?_⟩
  let F := c.coords_morphism d g i k
  let zero (z : P.Carrier) := left z ∈ c.zeroSet i VFU
  let unit (l : Fin F.count) (z : P.Carrier) :=
    IsUnit (MvPolynomial.aeval (left z) (F.denom l))
  let clears (l : Fin F.count) (j : Fin (d.n k)) (z : P.Carrier) :=
    right z j * MvPolynomial.aeval (left z) (F.denom l) ^ F.exponent l =
      MvPolynomial.aeval (left z) (F.numer l j)
  have hgraph : graph = {z | zero z ∧ ∃ l, unit l z ∧ ∀ j, clears l j z} := by
    ext z
    constructor
    · rintro ⟨x, hx, hy, hleft, hright⟩
      have hzero : zero z := by
        change left z ∈ c.zeroSet i VFU
        rw [hleft]
        exact (c.chartEquiv i VFU ⟨x, hx⟩).property
      obtain ⟨l, hl⟩ := (F.inChart_iff x hx).mp hy
      refine ⟨hzero, l, ?_, fun j => ?_⟩
      · simpa only [unit, hleft] using hl
      · simpa only [clears, hleft, hright] using F.equation x hx hy l hl j
    · rintro ⟨hz, l, hl, hj⟩
      let x := (c.chartEquiv i VFU).symm ⟨left z, hz⟩
      have hleft : left z = c.coords i x.1 x.2 :=
        (congrArg Subtype.val ((c.chartEquiv i VFU).apply_symm_apply ⟨left z, hz⟩)).symm
      have hl' : IsUnit (MvPolynomial.aeval (c.coords i x.1 x.2) (F.denom l)) := by
        simpa only [unit, hleft] using hl
      have hy := (F.inChart_iff x.1 x.2).mpr ⟨l, hl'⟩
      refine ⟨x.1, x.2, hy, hleft, funext fun j => ?_⟩
      apply mul_right_cancel₀ (pow_ne_zero (F.exponent l) (isUnit_iff_ne_zero.mp hl'))
      exact (show _ = _ from by simpa only [clears, hleft] using hj j).trans
        (F.equation x.1 x.2 hy l hl' j).symm
  rw [hgraph]
  have hzero : P.Definable S_base.real {z | zero z} := by
    have h := realDefinable_forall (P := P)
      (fun p : ↥(c.relationGenerators i) => fun z => MvPolynomial.aeval (left z) p.1 = 0)
      (fun p => by
        simpa only [MvPolynomial.aeval_rename] using
          (ambientPolynomial_zero_definable (MvPolynomial.rename (Fin.castAdd (d.n k)) p.1)))
    convert h using 1
    ext z
    simp [zero, c.mem_zeroSet_iff]
  have hunit (l : Fin F.count) : P.Definable S_base.real {z | unit l z} := by
    have h := (ambientPolynomial_zero_definable
      (MvPolynomial.rename (Fin.castAdd (d.n k)) (F.denom l))).compl P
    convert h using 1
    ext z
    simp [unit, left, isUnit_iff_ne_zero, MvPolynomial.aeval_rename]
    rfl
  have hclears (l : Fin F.count) (j : Fin (d.n k)) :
      P.Definable S_base.real {z | clears l j z} := by
    let rename := MvPolynomial.rename (R := ℂ) (Fin.castAdd (n := c.n i) (d.n k))
    have h := ambientPolynomial_zero_definable
      (MvPolynomial.X (Fin.natAdd (c.n i) j) * rename (F.denom l) ^ F.exponent l -
        rename (F.numer l j))
    convert h using 1
    ext z
    simp [clears, left, right, rename, MvPolynomial.aeval_rename, sub_eq_zero]
    rfl
  have h := hzero.inter P <| realDefinable_exists (P := P)
    (fun l : Fin F.count => fun z => unit l z ∧ ∀ j, clears l j z) (fun l => by
      exact (hunit l).inter P (realDefinable_forall (P := P) (clears l) (hclears l)))
  exact h

/-- The graph consists precisely of the two coordinate lists of a point and its image. -/
@[simp] theorem mem_vfGraph_iff (c : AffineCoordinates X) (d : AffineCoordinates Y)
    (g : Morphism X Y) (i : Fin c.m) (k : Fin d.m)
    (z : (rawMixedSpace (M := 𝕌) (c.n i + d.n k) 0).Carrier) :
    z ∈ (c.vfGraph d g i k).carrier ↔
      ∃ x : X.Points VFU, ∃ hx : c.InChart i x, ∃ hy : d.InChart k (x.map g),
        z.1 ∘ Fin.castAdd (d.n k) = c.coords i x hx ∧
        z.1 ∘ Fin.natAdd (c.n i) = d.coords k (x.map g) hy := Iff.rfl

/-- The graph of the change of coordinates between two charts on the same variety. -/
def vfTransitionGraph (c d : AffineCoordinates X) (i : Fin c.m) (k : Fin d.m) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (c.n i + d.n k) 0) :=
  c.vfGraph d (Morphism.id X) i k

/-- The graph of chart transition records the two coordinate lists of the same point. -/
@[simp] theorem mem_vfTransitionGraph_iff (c d : AffineCoordinates X)
    (i : Fin c.m) (k : Fin d.m)
    (z : (rawMixedSpace (M := 𝕌) (c.n i + d.n k) 0).Carrier) :
    z ∈ (c.vfTransitionGraph d i k).carrier ↔
      ∃ x : X.Points VFU, ∃ hx : c.InChart i x, ∃ hy : d.InChart k x,
        z.1 ∘ Fin.castAdd (d.n k) = c.coords i x hx ∧
        z.1 ∘ Fin.natAdd (c.n i) = d.coords k x hy := by
  rw [vfTransitionGraph, mem_vfGraph_iff]
  apply exists_congr
  intro x
  rw [Object.Points.map_id]

end AffineCoordinates

end MotivicDuality.Section2
