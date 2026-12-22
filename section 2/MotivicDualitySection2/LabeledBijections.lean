import MotivicDualitySection2.RelativeConstructible
import FubiniTheorems.Decomposition.DiagonalGeometricBijections
import FubiniTheorems.Decomposition.RationalAffineCoordinateMaps

/-!
# Label-preserving constructible bijections

The library attaches a class to an invariant constructible subset of an affine space with a diagonal action
of the roots of unity, and proves that equivariant constructible bijections preserve it. Here some coordinates of
weight zero are a label, with values in an affine space with trivial action. The class is
taken over the space of labels, and label-preserving bijections preserve it.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology FirstOrder FirstOrder.Language
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
attribute [local instance] basicConstructibleCoordinate_reduced basicConstructibleCoordinate_finiteType

private theorem mor_ext {X Y : Object} {f g : Morphism X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

/-- The affine space of labels, with trivial action. -/
def labelSpace (r : ℕ) : Object := rationalAffineObject (fun _ : Fin r => (0 : ℚ))

/-- The projection to coordinates of weight zero, as an equivariant morphism to the space of labels. -/
def labelMap {n r : ℕ} (q : Fin n → ℚ) (e : Fin r → Fin n) (he : ∀ l, q (e l) = 0) :
    Morphism (rationalAffineObject q) (labelSpace r) :=
  rationalAffineCoordinateMap (fun _ => 0) q e he

theorem labelMap_hom {n r : ℕ} (q : Fin n → ℚ) (e : Fin r → Fin n) (he : ∀ l, q (e l) = 0) :
    (labelMap q e he).hom = Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) e).toRingHom) :=
  rfl

/-- The space of labels has trivial action. -/
theorem labelSpace_trivial (r : ℕ) : TrivialAction (labelSpace r) := by
  intro η
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  change Spec.map (CommRingCat.ofHom (rationalPolynomialAction (fun _ : Fin r => -(0 : ℚ)) η⁻¹).toRingHom) =
    𝟙 _
  have h0 : rationalPolynomialHom (fun _ : Fin r => -(0 : ℚ)) η⁻¹ = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [rationalPolynomialHom]
  have h : (rationalPolynomialAction (fun _ : Fin r => -(0 : ℚ)) η⁻¹).toRingHom = RingHom.id _ :=
    congrArg AlgHom.toRingHom h0
  rw [h]
  exact Spec.map_id _

/-- Structure maps which agree on every branch agree on a certified stratum. -/
private theorem certificate_comp_eq {S T J : Type} [CommRing S] [CommRing T] [Algebra ℂ S] [Algebra ℂ T]
    {A : J → Type} [∀ j, CommRing (A j)] [∀ j, Algebra ℂ (A j)] {f : ∀ j, S →ₐ[ℂ] A j}
    {a : ∀ j, T →ₐ[ℂ] A j} {X Z : Scheme} {base : X ⟶ Spec (.of S)} {F : X ⟶ Spec (.of T)}
    (c : AffineBranchCertificate A f a base F) (p : Spec (.of S) ⟶ Z) (q : Spec (.of T) ⟶ Z)
    (h : ∀ j, Spec.map (CommRingCat.ofHom (f j).toRingHom) ≫ p =
      Spec.map (CommRingCat.ofHom (a j).toRingHom) ≫ q) : base ≫ p = F ≫ q := by
  refine Scheme.Cover.hom_ext c.cover _ _ (fun k => ?_)
  rw [← Category.assoc, ← Category.assoc, ← c.input_fac, ← c.output_fac, Category.assoc,
    Category.assoc, h]

section Graph

variable {n m : ℕ} {N : ℕ+} {a : Fin n → ℤ} {b : Fin m → ℤ} {G : Set (Fin n ⊕ Fin m → ℂ)}

/-- If two structure maps agree on every branch of the graph, the two presentations of an equivariant graph
have the same class over the base. -/
theorem graph_presentations_eq {B : Object}
    (d : EquivariantGraphDecomposition N (fun i => -a i) (fun j => -b j) G)
    (p : Morphism (rationalAffineObject (fun i => (a i : ℚ) / (N : ℕ))) B)
    (q : Morphism (rationalAffineObject (fun j => (b j : ℚ) / (N : ℕ))) B)
    (h : ∀ j, Spec.map (CommRingCat.ofHom (basicGraphLeft (d.data j)).toRingHom) ≫ p.hom =
      Spec.map (CommRingCat.ofHom (basicGraphRight (d.data j)).toRingHom) ≫ q.hom) :
    K0.presentationCls ⟨_, p⟩ d.sourceRationalPresentation =
      K0.presentationCls ⟨_, q⟩ d.targetRationalPresentation := by
  let := d.source.finite
  let := d.target.finite
  have hs (i : d.source.index) : d.source.base i ≫ p.hom = d.source.output i ≫ q.hom :=
    certificate_comp_eq (d.source.certificate i) p.hom q.hom h
  let mc := fun (i : d.source.index) (j : d.target.index) =>
    (p.comp (d.sourceRationalInclusion i)).comp (d.commonToSource i j)
  have hm (i : d.source.index) (j : d.target.index) :
      mc i j = (q.comp (d.targetRationalInclusion j)).comp (d.commonToTarget i j) := by
    apply mor_ext
    change certifiedCommonLeft d.source d.target i j ≫ d.source.base i ≫ p.hom =
      certifiedCommonRight d.source d.target i j ≫ d.target.base j ≫ q.hom
    rw [hs, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ q.hom) (reducedPullback_condition _ _)
  have h1 (i : d.source.index) : K0.cls ⟨d.sourceVariety i, p.comp (d.sourceRationalInclusion i)⟩ =
      ∑ j, K0.cls ⟨d.commonVariety i j, mc i j⟩ := by
    let (j : d.target.index) : IsImmersion (d.commonToSource i j).hom := (d.common_immersions i j).1
    exact K0.cls_finite_immersed_partition ⟨d.sourceVariety i, p.comp (d.sourceRationalInclusion i)⟩
      (fun j => d.commonVariety i j) (fun j => d.commonToSource i j)
      (certifiedCommon_left_partition d.source d.target i)
  have h2 (j : d.target.index) : K0.cls ⟨d.targetVariety j, q.comp (d.targetRationalInclusion j)⟩ =
      ∑ i, K0.cls ⟨d.commonVariety i j, mc i j⟩ := by
    let (k : d.index) := d.left_immersion k
    let (i : d.source.index) : IsImmersion (d.commonToTarget i j).hom := (d.common_immersions i j).2
    simp only [hm]
    exact K0.cls_finite_immersed_partition ⟨d.targetVariety j, q.comp (d.targetRationalInclusion j)⟩
      (fun i => d.commonVariety i j) (fun i => d.commonToTarget i j)
      (certifiedCommon_right_partition
        (graph_branches_complex_compatible d.data G d.graph_contained d.forward_unique)
        (graph_branches_inverse_complex_compatible d.data G d.graph_contained d.inverse_unique)
        d.source d.target j)
  exact (Finset.sum_congr rfl fun i _ => h1 i).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => (h2 j).symm))

/-- Coordinate labels which agree on the graph agree on every branch. -/
theorem labelMap_branch {r : ℕ} (d : EquivariantGraphDecomposition N (fun i => -a i) (fun j => -b j) G)
    {qa : Fin n → ℚ} {qb : Fin m → ℚ} (e : Fin r → Fin n) (e' : Fin r → Fin m)
    (he : ∀ l, qa (e l) = 0) (he' : ∀ l, qb (e' l) = 0)
    (hG : ∀ x y, Sum.elim x y ∈ G → ∀ l, x (e l) = y (e' l)) (j : d.index) :
    Spec.map (CommRingCat.ofHom (basicGraphLeft (d.data j)).toRingHom) ≫ (labelMap qa e he).hom =
      Spec.map (CommRingCat.ofHom (basicGraphRight (d.data j)).toRingHom) ≫ (labelMap qb e' he').hom := by
  rw [labelMap_hom, labelMap_hom, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  have h := complex_points_maps_agree_after_reduction
    ((basicGraphLeft (d.data j)).comp (MvPolynomial.rename (R := ℂ) e))
    ((basicGraphRight (d.data j)).comp (MvPolynomial.rename (R := ℂ) e'))
    (by
      intro φ
      apply MvPolynomial.algHom_ext
      intro l
      have := hG _ _ (d.graph_contained j _ (basicGraphPoint_mem (d.data j) φ)) l
      simpa using this)
    (AlgHom.id ℂ _)
  simp only [AlgHom.id_comp] at h
  exact congrArg AlgHom.toRingHom h

end Graph

/-! ### Labelled diagonal constructible sets -/

/-- The class over the space of labels of an invariant constructible set, with labels the coordinates
`e` of weight zero. -/
def labelCls {r : ℕ} (X : DiagonalConstructible.Object) (e : Fin r → Fin X.arity)
    (he : ∀ l, X.weights (e l) = 0) : K0 (labelSpace r) :=
  K0.constructibleCls ⟨rationalAffineObject X.weights, labelMap X.weights e he⟩
    (complexSpectrumExtension X.domain X.definable) (complexSpectrumExtension_constructible _ _)
    (complexSpectrumExtension_invariant _ _ _ X.invariant)

private theorem labelCls_of_presentation {r : ℕ} (X : DiagonalConstructible.Object)
    (e : Fin r → Fin X.arity) (he : ∀ l, X.weights (e l) = 0) {q : Fin X.arity → ℚ} (hq : X.weights = q)
    {D : Set (PrimeSpectrum (MvPolynomial (Fin X.arity) ℂ))}
    (hD : D = complexSpectrumExtension X.domain X.definable)
    (c : ImmersedPresentation (rationalAffineObject q) D) :
    labelCls X e he = K0.presentationCls ⟨_, labelMap q e (fun l => hq ▸ he l)⟩ c := by
  subst hq
  subst hD
  exact K0.constructibleCls_eq ⟨rationalAffineObject X.weights, labelMap X.weights e he⟩ _ _ _ c

/-- **Label-preserving equivariant constructible bijections preserve the class over the space of labels.** -/
theorem labelCls_iso {r : ℕ} {X Y : DiagonalConstructible.Object} (f : DiagonalConstructible.Iso X Y)
    (e : Fin r → Fin X.arity) (e' : Fin r → Fin Y.arity) (he : ∀ l, X.weights (e l) = 0)
    (he' : ∀ l, Y.weights (e' l) = 0) (hf : ∀ (x : X.domain) l, x.val (e l) = (f.equiv x).val (e' l)) :
    labelCls X e he = labelCls Y e' he' := by
  obtain ⟨N, w, hw⟩ := rational_tuple_common_level (X.arity + Y.arity) (Fin.append X.weights Y.weights)
  let a := fun i => w (Fin.castAdd Y.arity i)
  let b := fun j => w (Fin.natAdd X.arity j)
  have hqX : X.weights = fun i => (a i : ℚ) / (N : ℕ) := by
    funext i
    simpa only [Fin.append_left] using hw (Fin.castAdd Y.arity i)
  have hqY : Y.weights = fun j => (b j : ℚ) / (N : ℕ) := by
    funext j
    simpa only [Fin.append_right] using hw (Fin.natAdd X.arity j)
  have hF : FiniteInvariant N w (framedEquivGraph X.domain Y.domain f.equiv) :=
    (rationalInvariant_iff_finite N w _).mp (by
      rw [← funext hw]
      exact f.graph_invariant)
  have hab : Fin.append a b = w := Fin.append_castAdd_natAdd (f := w)
  obtain ⟨d⟩ := complex_equivariant_bijection_decomposition (complexEquivGraph f.equiv)
    (complexEquivGraph_definable f.equiv f.graph_definable)
    (complexEquivGraph_forward_unique f.equiv) (complexEquivGraph_inverse_unique f.equiv)
    N (fun i => -a i) (fun j => -b j)
    (complexEquivGraph_finite_invariant f.equiv N a b (by simpa only [hab] using hF))
  have hsource : d.sourceLocus = complexSpectrumExtension X.domain X.definable := by
    apply constructible_eq_of_complex_points _ _ d.sourceRationalPresentation.constructible
      (complexSpectrumExtension_constructible _ _)
    intro φ
    rw [d.sourceLocus_complex, complexEquivGraph_source,
      ← complexTupleSpectrumPoint_algHom φ, complexSpectrumExtension_point]
  have htarget : d.targetLocus = complexSpectrumExtension Y.domain Y.definable := by
    apply constructible_eq_of_complex_points _ _ d.targetRationalPresentation.constructible
      (complexSpectrumExtension_constructible _ _)
    intro φ
    rw [d.targetLocus_complex, complexEquivGraph_target,
      ← complexTupleSpectrumPoint_algHom φ, complexSpectrumExtension_point]
  rw [labelCls_of_presentation X e he hqX hsource d.sourceRationalPresentation,
    labelCls_of_presentation Y e' he' hqY htarget d.targetRationalPresentation]
  apply graph_presentations_eq
  intro j
  apply labelMap_branch
  rintro x y ⟨u, hx, hy⟩ l
  have h1 : x (e l) = u.val (e l) := congrFun hx (e l)
  have h2 : y (e' l) = (f.equiv u).val (e' l) := congrFun hy (e' l)
  rw [h1, h2, hf]

end MotivicDuality.Section2
