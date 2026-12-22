import MotivicDualitySection3.FieldPoints
import MotivicDualitySection2.Localized
import MotivicDualitySection2.Pullback
import MotivicDualitySection2.ConstructibleBases

/-!
# Open-closed pairs of varieties

An open immersion `j : U → X` and the reduced closed complement `i : S → X`, for a variety `X` with trivial action. Varieties are
reduced by definition, so `S` is the complement with its reduced structure. Neither smoothness nor density is assumed, and
`U` or `S` may be empty.

The file proves that every open subset, every open immersion and every closed immersion belongs to such a pair, defines maps of pairs, shows that
a morphism `X' → X` and a pair on `X` determine a pair on `X'` with a map of pairs, and derives the base change identities on the localized
Grothendieck groups from scissors.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

/-- A subvariety of a variety with trivial action has trivial action. -/
theorem TrivialAction.of_mono {B C : Object} (hB : TrivialAction B) (i : Morphism C B) [Mono i.hom] : TrivialAction C := by
  intro g
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  apply (cancel_mono i.hom).mp
  rw [i.equivariant g, hB g]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Restriction along a composite of immersions. -/
theorem RS.restrict_restrict {B C D : Object} (i : Morphism C B) (k : Morphism D C) (l : Morphism D B) [IsImmersion i.hom]
    [IsImmersion k.hom] [IsImmersion l.hom] (h : k.hom ≫ i.hom = l.hom) (x : RS B) :
    RS.restrict k (RS.restrict i x) = RS.restrict l x := by
  have hl : l = i.comp k := Section3.morphism_ext h.symm
  have h1 : (RS.restrict k).comp (RS.restrict i) = RS.restrict l := by
    refine RS.hom_ext fun Y => ?_
    change RS.restrict k (RS.restrict i (RS.ofK0 B (K0.cls Y))) = RS.restrict l (RS.ofK0 B (K0.cls Y))
    rw [RS.restrict_ofK0, RS.restrict_ofK0, RS.restrict_ofK0, ← K0.pullback_eq_restrict k, ← K0.pullback_eq_restrict i,
      ← K0.pullback_eq_restrict l, hl, K0.pullback_comp]
    rfl
  exact DFunLike.congr_fun h1 x

end MotivicDuality.Section2

namespace MotivicDuality.Section5

open MotivicDuality.Section2
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

attribute [local instance] Object.reduced

/-- An equivariant morphism whose image lies in a subvariety factors through the subvariety. -/
def immersionLift {B C Y : Object} (i : Morphism C B) [IsImmersion i.hom] (f : Morphism Y B)
    (h : Set.range f.hom ⊆ Set.range i.hom) : Morphism Y C :=
  have hL : reducedImmersionLift i.hom f.hom h ≫ i.hom = f.hom := reducedImmersionLift_fac i.hom f.hom h
  { hom := reducedImmersionLift i.hom f.hom h
    overC := by rw [← i.overC, ← Category.assoc, hL, f.overC]
    equivariant := fun g => by
      apply (cancel_mono i.hom).mp
      rw [Category.assoc, hL, f.equivariant, Category.assoc, i.equivariant, ← Category.assoc, hL] }

theorem immersionLift_fac {B C Y : Object} (i : Morphism C B) [IsImmersion i.hom] (f : Morphism Y B)
    (h : Set.range f.hom ⊆ Set.range i.hom) : (immersionLift i f h).hom ≫ i.hom = f.hom := reducedImmersionLift_fac i.hom f.hom h

/-- An open immersion `j : U → X` and the reduced closed complement `i : S → X`, for a variety `X` with trivial action. -/
structure OpenClosedPair (X U S : Object) where
  /-- The open immersion. -/
  j : Morphism U X
  /-- The closed immersion. -/
  i : Morphism S X
  /-- The base has trivial action. -/
  trivial : TrivialAction X
  /-- `j` is an open immersion. -/
  isOpenImmersion : IsOpenImmersion j.hom
  /-- `i` is a closed immersion. -/
  isClosedImmersion : IsClosedImmersion i.hom
  /-- `U` is the complement of `S`. -/
  range_j : Set.range j.hom = (Set.range i.hom)ᶜ

namespace OpenClosedPair

variable {X U S X' U' S' : Object}

instance instOpenImmersion (T : OpenClosedPair X U S) : IsOpenImmersion T.j.hom := T.isOpenImmersion

instance instClosedImmersion (T : OpenClosedPair X U S) : IsClosedImmersion T.i.hom := T.isClosedImmersion

section Basic

variable (T : OpenClosedPair X U S)

theorem range_i : Set.range T.i.hom = (Set.range T.j.hom)ᶜ := by rw [T.range_j, compl_compl]

/-- The open part has trivial action. -/
theorem trivial_U (T : OpenClosedPair X U S) : TrivialAction U := T.trivial.of_mono T.j

/-- The closed part has trivial action. -/
theorem trivial_S (T : OpenClosedPair X U S) : TrivialAction S := T.trivial.of_mono T.i

/-- `j^* j_! = id`. -/
theorem restrict_push_j (x : RS U) : RS.restrict T.j (RS.push T.j x) = x := RS.restrict_push_self _ _

/-- `i^* i_! = id`. -/
theorem restrict_push_i (x : RS S) : RS.restrict T.i (RS.push T.i x) = x := RS.restrict_push_self _ _

/-- `i^* j_! = 0`. -/
theorem restrict_i_push_j (x : RS U) : RS.restrict T.i (RS.push T.j x) = 0 :=
  RS.restrict_push_disjoint _ _ (by rw [T.range_j]; exact disjoint_compl_right) _

/-- `j^* i_! = 0`. -/
theorem restrict_j_push_i (x : RS S) : RS.restrict T.j (RS.push T.i x) = 0 :=
  RS.restrict_push_disjoint _ _ (by rw [T.range_j]; exact disjoint_compl_left) _

/-- Scissors: `j_! j^* + i_! i^* = id`. -/
theorem scissors (x : RS X) : RS.push T.j (RS.restrict T.j x) + RS.push T.i (RS.restrict T.i x) = x :=
  RS.push_restrict_add _ _ T.range_j _

end Basic

/-! ### Existence -/

/-- The pair of a closed subset `Z` of `X` with its reduced structure, and of its open complement. -/
def ofClosedSet (hX : TrivialAction X) (Z : Set X.scheme) (hZ : IsClosed Z) :
    OpenClosedPair X (subsetObject X Zᶜ hZ.isOpen_compl.isLocallyClosed (hX.invariant _))
      (subsetObject X Z hZ.isLocallyClosed (hX.invariant _)) where
  j := subsetInclusion X Zᶜ hZ.isOpen_compl.isLocallyClosed (hX.invariant _)
  i := subsetInclusion X Z hZ.isLocallyClosed (hX.invariant _)
  trivial := hX
  isOpenImmersion :=
    have := subsetInclusion_immersion X Zᶜ hZ.isOpen_compl.isLocallyClosed (hX.invariant _)
    reduced_immersion_open_of_range _ (by rw [subsetInclusion_range]; exact hZ.isOpen_compl)
  isClosedImmersion :=
    have := subsetInclusion_immersion X Z hZ.isLocallyClosed (hX.invariant _)
    reduced_immersion_closed_of_range _ (by rw [subsetInclusion_range]; exact hZ)
  range_j := by rw [subsetInclusion_range, subsetInclusion_range]

theorem ofClosedSet_range_i (hX : TrivialAction X) (Z : Set X.scheme) (hZ : IsClosed Z) :
    Set.range (ofClosedSet hX Z hZ).i.hom = Z := subsetInclusion_range _ _ _ _

/-- Every open immersion has a reduced closed complement. -/
def ofOpen (hX : TrivialAction X) (j : Morphism U X) [IsOpenImmersion j.hom] :
    OpenClosedPair X U (subsetObject X (Set.range j.hom)ᶜ j.hom.isOpenEmbedding.isOpen_range.isClosed_compl.isLocallyClosed
      (hX.invariant _)) where
  j := j
  i := subsetInclusion X (Set.range j.hom)ᶜ j.hom.isOpenEmbedding.isOpen_range.isClosed_compl.isLocallyClosed (hX.invariant _)
  trivial := hX
  isOpenImmersion := inferInstance
  isClosedImmersion := (ofClosedSet hX _ j.hom.isOpenEmbedding.isOpen_range.isClosed_compl).isClosedImmersion
  range_j := by rw [subsetInclusion_range, compl_compl]

/-- Every closed immersion of varieties is the closed part of a pair. -/
def ofClosed (hX : TrivialAction X) (i : Morphism S X) [IsClosedImmersion i.hom] :
    OpenClosedPair X (subsetObject X (Set.range i.hom)ᶜ i.hom.isClosedEmbedding.isClosed_range.isOpen_compl.isLocallyClosed
      (hX.invariant _)) S where
  j := subsetInclusion X (Set.range i.hom)ᶜ i.hom.isClosedEmbedding.isClosed_range.isOpen_compl.isLocallyClosed (hX.invariant _)
  i := i
  trivial := hX
  isOpenImmersion := (ofClosedSet hX _ i.hom.isClosedEmbedding.isClosed_range).isOpenImmersion
  isClosedImmersion := inferInstance
  range_j := subsetInclusion_range _ _ _ _

/-! ### Maps of pairs -/

/-- A map of open-closed pairs: a morphism `p : X' → X` that maps `U'` to `U` and `S'` to `S`. Then `U'` and `S'` are the
inverse images of `U` and `S`, by `range_j'` and `range_i'`. -/
structure Map (T' : OpenClosedPair X' U' S') (T : OpenClosedPair X U S) where
  /-- The morphism `X' → X`. -/
  p : Morphism X' X
  /-- Its restriction to the open parts. -/
  pU : Morphism U' U
  /-- Its restriction to the closed parts. -/
  pS : Morphism S' S
  /-- `p j' = j p_U`. -/
  comm_j : T'.j.hom ≫ p.hom = pU.hom ≫ T.j.hom
  /-- `p i' = i p_S`. -/
  comm_i : T'.i.hom ≫ p.hom = pS.hom ≫ T.i.hom

namespace Map

variable {T' : OpenClosedPair X' U' S'} {T : OpenClosedPair X U S} (m : Map T' T)

theorem comm_j_apply (x : U'.scheme) : m.p.hom (T'.j.hom x) = T.j.hom (m.pU.hom x) :=
  congrArg (fun f : U'.scheme ⟶ X.scheme => f x) m.comm_j

theorem comm_i_apply (x : S'.scheme) : m.p.hom (T'.i.hom x) = T.i.hom (m.pS.hom x) :=
  congrArg (fun f : S'.scheme ⟶ X.scheme => f x) m.comm_i

/-- The open part of the source is the inverse image of the open part of the target. -/
theorem range_j' : Set.range T'.j.hom = m.p.hom ⁻¹' Set.range T.j.hom := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨m.pU.hom y, (m.comm_j_apply y).symm⟩
  · intro hx
    by_contra h
    obtain ⟨y, rfl⟩ := T'.range_i.symm.subset h
    exact (T.range_i.subset ⟨m.pS.hom y, rfl⟩) (m.comm_i_apply y ▸ hx)

/-- The closed part of the source is the reduced inverse image of the closed part of the target. -/
theorem range_i' : Set.range T'.i.hom = m.p.hom ⁻¹' Set.range T.i.hom := by
  rw [T'.range_i, m.range_j', T.range_i, Set.preimage_compl]

/-- A morphism `p : X' → X` with `U' = p⁻¹(U)` restricts to a map of pairs. -/
def ofRange (T' : OpenClosedPair X' U' S') (T : OpenClosedPair X U S) (p : Morphism X' X)
    (h : Set.range T'.j.hom = p.hom ⁻¹' Set.range T.j.hom) : Map T' T :=
  have hj : Set.range (p.comp T'.j).hom ⊆ Set.range T.j.hom := by
    rintro _ ⟨y, rfl⟩
    exact h.subset ⟨y, rfl⟩
  have hi : Set.range (p.comp T'.i).hom ⊆ Set.range T.i.hom := by
    rintro _ ⟨y, rfl⟩
    rw [T.range_i]
    intro hy
    exact T'.range_i.subset ⟨y, rfl⟩ (h.symm.subset hy)
  { p := p
    pU := immersionLift T.j (p.comp T'.j) hj
    pS := immersionLift T.i (p.comp T'.i) hi
    comm_j := (immersionLift_fac T.j (p.comp T'.j) hj).symm
    comm_i := (immersionLift_fac T.i (p.comp T'.i) hi).symm }

@[simp] theorem ofRange_p (T' : OpenClosedPair X' U' S') (T : OpenClosedPair X U S) (p : Morphism X' X)
    (h : Set.range T'.j.hom = p.hom ⁻¹' Set.range T.j.hom) : (ofRange T' T p h).p = p := rfl

/-- A map of pairs is determined by the morphism `X' → X`. -/
theorem ext_p {m m' : Map T' T} (h : m.p = m'.p) : m = m' := by
  obtain ⟨p, pU, pS, hj, hi⟩ := m
  obtain ⟨p', pU', pS', hj', hi'⟩ := m'
  obtain rfl : p = p' := h
  obtain rfl : pU = pU' := Section3.morphism_ext ((cancel_mono T.j.hom).mp (hj.symm.trans hj'))
  obtain rfl : pS = pS' := Section3.morphism_ext ((cancel_mono T.i.hom).mp (hi.symm.trans hi'))
  rfl

/-! ### Base change -/

/-- `p_! j'_! = j_! (p_U)_!`. -/
theorem push_push_j (x : RS U') : RS.push m.p (RS.push T'.j x) = RS.push T.j (RS.push m.pU x) := by
  rw [← RS.push_comp, ← RS.push_comp]
  exact congrArg (fun f => RS.push f x) (Section3.morphism_ext m.comm_j)

/-- `p_! i'_! = i_! (p_S)_!`. -/
theorem push_push_i (x : RS S') : RS.push m.p (RS.push T'.i x) = RS.push T.i (RS.push m.pS x) := by
  rw [← RS.push_comp, ← RS.push_comp]
  exact congrArg (fun f => RS.push f x) (Section3.morphism_ext m.comm_i)

theorem push_scissors (x : RS X') :
    RS.push m.p x = RS.push T.j (RS.push m.pU (RS.restrict T'.j x)) + RS.push T.i (RS.push m.pS (RS.restrict T'.i x)) := by
  conv_lhs => rw [← T'.scissors x]
  rw [map_add, push_push_j, push_push_i]

/-- Base change `i^* p_! = (p_S)_! i'^*`. -/
theorem restrict_i_push (x : RS X') : RS.restrict T.i (RS.push m.p x) = RS.push m.pS (RS.restrict T'.i x) := by
  rw [push_scissors, map_add, T.restrict_i_push_j, T.restrict_push_i, zero_add]

/-- Base change `j^* p_! = (p_U)_! j'^*`. -/
theorem restrict_j_push (x : RS X') : RS.restrict T.j (RS.push m.p x) = RS.push m.pU (RS.restrict T'.j x) := by
  rw [push_scissors, map_add, T.restrict_push_j, T.restrict_j_push_i, add_zero]

section Immersion

variable [IsImmersion m.p.hom]

instance isImmersion_pU : IsImmersion m.pU.hom := by
  have : IsImmersion (m.pU.hom ≫ T.j.hom) := by rw [← m.comm_j]; infer_instance
  exact IsImmersion.of_comp _ T.j.hom

instance isImmersion_pS : IsImmersion m.pS.hom := by
  have : IsImmersion (m.pS.hom ≫ T.i.hom) := by rw [← m.comm_i]; infer_instance
  exact IsImmersion.of_comp _ T.i.hom

/-- `(v_S)^* i^* = i'^* v^*`. -/
theorem restrict_restrict_i (x : RS X) : RS.restrict m.pS (RS.restrict T.i x) = RS.restrict T'.i (RS.restrict m.p x) := by
  have : IsImmersion (T.i.comp m.pS).hom := inferInstanceAs (IsImmersion (m.pS.hom ≫ T.i.hom))
  rw [RS.restrict_restrict T.i m.pS (T.i.comp m.pS) rfl, RS.restrict_restrict m.p T'.i (T.i.comp m.pS) m.comm_i]

/-- `(v_U)^* j^* = j'^* v^*`. -/
theorem restrict_restrict_j (x : RS X) : RS.restrict m.pU (RS.restrict T.j x) = RS.restrict T'.j (RS.restrict m.p x) := by
  have : IsImmersion (T.j.comp m.pU).hom := inferInstanceAs (IsImmersion (m.pU.hom ≫ T.j.hom))
  rw [RS.restrict_restrict T.j m.pU (T.j.comp m.pU) rfl, RS.restrict_restrict m.p T'.j (T.j.comp m.pU) m.comm_j]

/-- Base change `v^* j_! = j'_! (v_U)^*`. -/
theorem restrict_push_j (x : RS U) : RS.restrict m.p (RS.push T.j x) = RS.push T'.j (RS.restrict m.pU x) := by
  rw [← T'.scissors (RS.restrict m.p (RS.push T.j x)), ← restrict_restrict_j, ← restrict_restrict_i, T.restrict_push_j,
    T.restrict_i_push_j, map_zero, map_zero, add_zero]

end Immersion

/-- The restriction to the open parts of an open immersion of pairs is an open immersion. -/
instance isOpenImmersion_pU [IsOpenImmersion m.p.hom] : IsOpenImmersion m.pU.hom := by
  have : IsOpenImmersion (m.pU.hom ≫ T.j.hom) := by rw [← m.comm_j]; infer_instance
  exact IsOpenImmersion.of_comp _ T.j.hom

/-- The restriction to the closed parts of an open immersion of pairs is an open immersion. -/
instance isOpenImmersion_pS [IsOpenImmersion m.p.hom] : IsOpenImmersion m.pS.hom := by
  refine reduced_immersion_open_of_range _ ?_
  have h : Set.range m.pS.hom = T.i.hom ⁻¹' Set.range m.p.hom := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨T'.i.hom x, m.comm_i_apply x⟩
    · rintro ⟨x, hx⟩
      obtain ⟨z, rfl⟩ := m.range_i'.symm.subset (show m.p.hom x ∈ Set.range T.i.hom from ⟨y, hx.symm⟩)
      exact ⟨z, T.i.hom.isClosedEmbedding.injective ((m.comm_i_apply z).symm.trans hx)⟩
  rw [h]
  exact m.p.hom.isOpenEmbedding.isOpen_range.preimage T.i.hom.continuous

end Map

/-! ### Inverse images -/

section Preimage

variable (T : OpenClosedPair X U S) (p : Morphism X' X)

/-- The pair `(p⁻¹(U), p⁻¹(S)_red)` on `X'` for a morphism `p : X' → X`. -/
def preimage (hX' : TrivialAction X') :
    OpenClosedPair X' (commonImmersionObject p T.j) (commonImmersionObject p T.i) where
  j := commonImmersionLeft p T.j
  i := commonImmersionLeft p T.i
  trivial := hX'
  isOpenImmersion := by
    have : IsImmersion (commonImmersionLeft p T.j).hom := reducedPullbackFst_immersion p T.j
    refine reduced_immersion_open_of_range _ ?_
    rw [show Set.range (commonImmersionLeft p T.j).hom = p.hom ⁻¹' Set.range T.j.hom from reducedPullbackFst_range p.hom T.j.hom]
    exact T.j.hom.isOpenEmbedding.isOpen_range.preimage p.hom.continuous
  isClosedImmersion := by
    have : IsImmersion (commonImmersionLeft p T.i).hom := reducedPullbackFst_immersion p T.i
    refine reduced_immersion_closed_of_range _ ?_
    rw [show Set.range (commonImmersionLeft p T.i).hom = p.hom ⁻¹' Set.range T.i.hom from reducedPullbackFst_range p.hom T.i.hom]
    exact T.i.hom.isClosedEmbedding.isClosed_range.preimage p.hom.continuous
  range_j := by
    rw [show Set.range (commonImmersionLeft p T.j).hom = p.hom ⁻¹' Set.range T.j.hom from reducedPullbackFst_range p.hom T.j.hom,
      show Set.range (commonImmersionLeft p T.i).hom = p.hom ⁻¹' Set.range T.i.hom from reducedPullbackFst_range p.hom T.i.hom,
      T.range_j, Set.preimage_compl]

/-- The map from the inverse image of a pair to the pair. -/
def preimageMap (hX' : TrivialAction X') : Map (T.preimage p hX') T where
  p := p
  pU := commonImmersionRight p T.j
  pS := commonImmersionRight p T.i
  comm_j := reducedPullback_condition p.hom T.j.hom
  comm_i := reducedPullback_condition p.hom T.i.hom

end Preimage

/-- Two pairs on `X` with the same open part have isomorphic closed parts over `X`. -/
theorem complement_unique (T : OpenClosedPair X U S) (T' : OpenClosedPair X U' S') (h : Set.range T.j.hom = Set.range T'.j.hom) :
    ∃ e : Iso S S', e.iso.hom ≫ T'.i.hom = T.i.hom :=
  have hr : Set.range T.i.hom = Set.range T'.i.hom := by rw [T.range_i, T'.range_i, h]
  ⟨immersedPresentationIso T.i T'.i hr, reducedImmersionIso_fac T.i.hom T'.i.hom hr⟩

end OpenClosedPair

end MotivicDuality.Section5
