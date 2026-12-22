import FubiniTheorems.Corollaries.VarietyCommonRefinements
import FubiniTheorems.Corollaries.VarietyProductMaps
import FubiniTheorems.Corollaries.VarietySubsetScissors
import FubiniTheorems.Comparison.GeometricLinearIdeals

/-!
# Relative equivariant Grothendieck groups (Section 2)

An object over a base `B` is a complex variety with a good action of the group of compatible roots of unity, factoring
through a finite level, together with an equivariant morphism to `B`. When `B` carries the trivial
action this is an invariant morphism, as in the paper.

`K0 B` is the free abelian group on these objects modulo isomorphisms, closed-open scissors, and
the relations which replace a linear action on an affine space factor by the trivial one.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

/-- The action on a base is trivial. -/
def TrivialAction (B : Object) : Prop := ∀ h, B.action h = 1

/-- A variety over `B` with its action and structure map. -/
structure Rel (B : Object) where
  /-- The source. -/
  source : Object
  /-- The structure map. -/
  map : Morphism source B

namespace Rel

variable {B C D : Object}

/-- Composition of the structure map with `g`. -/
def push (g : Morphism B C) (X : Rel B) : Rel C := ⟨X.source, g.comp X.map⟩

/-- Restriction of the structure map to a locally closed subvariety. -/
def restrict (i : Morphism C B) [IsImmersion i.hom] (X : Rel B) : Rel C :=
  ⟨commonImmersionObject X.map i, commonImmersionRight X.map i⟩

/-- Isomorphisms over the base. -/
structure IsoOver (X Y : Rel B) where
  /-- The equivariant isomorphism. -/
  iso : Iso X.source Y.source
  /-- It commutes with the structure maps. -/
  comm : iso.iso.hom ≫ Y.map.hom = X.map.hom

end Rel

/-- The linear affine space attached to a finite-level representation. -/
abbrev LinearRep (N : ℕ+) (r : ℕ) : Type :=
  rootsOfUnity (N : ℕ) ℂ →* ((Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ))

/-- The defining relations of `K0 B`. -/
inductive RelRelation (B : Object) : FreeAbelianGroup (Rel B) → Prop where
  | iso (X Y : Rel B) (e : Rel.IsoOver X Y) :
      RelRelation B (FreeAbelianGroup.of X - FreeAbelianGroup.of Y)
  | scissor (X : Rel B) (Y Z : Object) (i : Morphism Y X.source) (j : Morphism Z X.source)
      (hi : IsClosedImmersion i.hom) (hj : IsOpenImmersion j.hom)
      (hc : Set.range j.hom = (Set.range i.hom)ᶜ) :
      RelRelation B (FreeAbelianGroup.of X - FreeAbelianGroup.of ⟨Y, X.map.comp i⟩ -
        FreeAbelianGroup.of ⟨Z, X.map.comp j⟩)
  | linear (Y : Rel B) (N : ℕ+) (r : ℕ) (ρ : LinearRep N r) (P P' : Object)
      (c : ProductPresentation P (finiteLinearAffineObject N ρ) Y.source)
      (c' : ProductPresentation P' (finiteLinearAffineObject N (1 : LinearRep N r)) Y.source) :
      RelRelation B (FreeAbelianGroup.of ⟨P, Y.map.comp c.snd⟩ -
        FreeAbelianGroup.of ⟨P', Y.map.comp c'.snd⟩)

/-- The relative equivariant Grothendieck group, before inverting the Lefschetz class. -/
def K0 (B : Object) : Type _ :=
  FreeAbelianGroup (Rel B) ⧸ AddSubgroup.closure {x | RelRelation B x}

instance (B : Object) : AddCommGroup (K0 B) := inferInstanceAs (AddCommGroup (_ ⧸ _))

namespace K0

variable {B C D : Object}

/-- The class of an object over `B`. -/
def cls (X : Rel B) : K0 B := QuotientAddGroup.mk (FreeAbelianGroup.of X)

private theorem morphism_ext {X Y : Object} {f g : Morphism X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

private theorem morphism_comp_assoc {X Y Z W : Object} (k : Morphism Z W) (g : Morphism Y Z)
    (f : Morphism X Y) : (k.comp g).comp f = k.comp (g.comp f) :=
  morphism_ext (Category.assoc f.hom g.hom k.hom).symm

private theorem morphism_id_comp {X Y : Object} (f : Morphism X Y) :
    (Morphism.id Y).comp f = f :=
  morphism_ext (Category.comp_id f.hom)

private theorem morphism_comp_id {X Y : Object} (f : Morphism X Y) :
    f.comp (Morphism.id X) = f :=
  morphism_ext (Category.id_comp f.hom)

private theorem mk_relation_zero {x : FreeAbelianGroup (Rel B)} (hx : RelRelation B x) :
    (QuotientAddGroup.mk x : K0 B) = 0 :=
  (QuotientAddGroup.eq_zero_iff x).mpr (AddSubgroup.subset_closure hx)

theorem cls_iso {X Y : Rel B} (e : Rel.IsoOver X Y) : cls X = cls Y := by
  have h := mk_relation_zero (RelRelation.iso X Y e)
  change (QuotientAddGroup.mk' _ (FreeAbelianGroup.of X - FreeAbelianGroup.of Y) : K0 B) = 0 at h
  rw [map_sub] at h
  exact sub_eq_zero.mp h

theorem cls_scissor (X : Rel B) (Y Z : Object) (i : Morphism Y X.source) (j : Morphism Z X.source)
    (hi : IsClosedImmersion i.hom) (hj : IsOpenImmersion j.hom)
    (hc : Set.range j.hom = (Set.range i.hom)ᶜ) :
    cls X = cls ⟨Y, X.map.comp i⟩ + cls ⟨Z, X.map.comp j⟩ := by
  have h := mk_relation_zero (RelRelation.scissor X Y Z i j hi hj hc)
  change (QuotientAddGroup.mk' _
    (FreeAbelianGroup.of X - FreeAbelianGroup.of ⟨Y, X.map.comp i⟩ -
      FreeAbelianGroup.of ⟨Z, X.map.comp j⟩) : K0 B) = 0 at h
  rw [map_sub, map_sub, sub_sub] at h
  exact sub_eq_zero.mp h

theorem cls_linear (Y : Rel B) (N : ℕ+) (r : ℕ) (ρ : LinearRep N r) (P P' : Object)
    (c : ProductPresentation P (finiteLinearAffineObject N ρ) Y.source)
    (c' : ProductPresentation P' (finiteLinearAffineObject N (1 : LinearRep N r)) Y.source) :
    cls (B := B) ⟨P, Y.map.comp c.snd⟩ = cls ⟨P', Y.map.comp c'.snd⟩ := by
  have h := mk_relation_zero (RelRelation.linear Y N r ρ P P' c c')
  change (QuotientAddGroup.mk' _
    (FreeAbelianGroup.of ⟨P, Y.map.comp c.snd⟩ -
      FreeAbelianGroup.of ⟨P', Y.map.comp c'.snd⟩) : K0 B) = 0 at h
  rw [map_sub] at h
  exact sub_eq_zero.mp h

theorem cls_empty (X : Rel B) (h : IsEmpty X.source.scheme) : cls X = 0 := by
  have hsc := cls_scissor X X.source X.source (Morphism.id X.source) (Morphism.id X.source)
    (inferInstanceAs (IsClosedImmersion (𝟙 X.source.scheme)))
    (inferInstanceAs (IsOpenImmersion (𝟙 X.source.scheme)))
    (by ext x; exact h.elim x)
  rw [morphism_comp_id] at hsc
  have h0 : cls X + 0 = cls X + cls X := by simpa using hsc
  exact (add_left_cancel h0).symm

/-- Every class is an integer combination of classes of objects. -/
theorem induction_on {p : K0 B → Prop} (x : K0 B) (hc : ∀ X, p (cls X)) (hz : p 0)
    (ha : ∀ x y, p x → p y → p (x + y)) (hn : ∀ x, p x → p (-x)) : p x := by
  refine QuotientAddGroup.induction_on x ?_
  intro a
  refine FreeAbelianGroup.induction_on a ?_ ?_ ?_ ?_
  · exact hz
  · intro X
    exact hc X
  · intro X _
    exact hn (cls X) (hc X)
  · intro y z hy hz'
    exact ha _ _ hy hz'

/-- The universal property. -/
def lift {A : Type*} [AddCommGroup A] (f : Rel B → A)
    (hf : ∀ x, RelRelation B x → FreeAbelianGroup.lift f x = 0) : K0 B →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (by
    intro x hx
    have h : AddSubgroup.closure {x | RelRelation B x} ≤ (FreeAbelianGroup.lift f).ker :=
      (AddSubgroup.closure_le _).mpr hf
    exact h hx)

theorem lift_cls {A : Type*} [AddCommGroup A] (f : Rel B → A)
    (hf : ∀ x, RelRelation B x → FreeAbelianGroup.lift f x = 0) (X : Rel B) :
    lift f hf (cls X) = f X := by
  change FreeAbelianGroup.lift f (FreeAbelianGroup.of X) = f X
  simp

theorem hom_ext {A : Type*} [AddCommGroup A] {f g : K0 B →+ A} (h : ∀ X, f (cls X) = g (cls X)) :
    f = g := by
  ext x
  refine induction_on (p := fun y => f y = g y) x h ?_ ?_ ?_
  · simp
  · intro a b ha hb
    simp [ha, hb]
  · intro a ha
    simp [ha]

/-- `g_!`: composition of the structure maps with `g`. -/
def push (g : Morphism B C) : K0 B →+ K0 C := lift (fun X => cls (X.push g)) (by
  intro x hx
  cases hx with
  | iso X Y e =>
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    exact cls_iso ⟨e.iso, by
      change e.iso.iso.hom ≫ (Y.map.hom ≫ g.hom) = X.map.hom ≫ g.hom
      rw [← Category.assoc, e.comm]⟩
  | scissor X Y Z i j hi hj hc =>
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
    have hsc := cls_scissor (X.push g) Y Z i j hi hj hc
    simpa [Rel.push, morphism_comp_assoc] using hsc
  | linear Y N r ρ P P' c c' =>
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    have hlin := cls_linear (Y.push g) N r ρ P P' c c'
    simpa [Rel.push, morphism_comp_assoc] using hlin)

theorem push_cls (g : Morphism B C) (X : Rel B) : push g (cls X) = cls (X.push g) :=
  lift_cls _ _ X

theorem push_id (x : K0 B) : push (Morphism.id B) x = x := by
  have h : push (Morphism.id B) = AddMonoidHom.id (K0 B) := by
    apply hom_ext
    intro X
    rw [push_cls, AddMonoidHom.id_apply]
    simp [Rel.push, morphism_id_comp]
  exact congrFun (congrArg DFunLike.coe h) x

theorem push_comp (g : Morphism B C) (k : Morphism C D) (x : K0 B) :
    push (k.comp g) x = push k (push g x) := by
  have h : push (k.comp g) = (push k).comp (push g) := by
    apply hom_ext
    intro X
    simp [push_cls, Rel.push, morphism_comp_assoc]
  exact congrFun (congrArg DFunLike.coe h) x

private theorem commonImmersion_comp {X Y Z : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion g.hom] :
    f.comp (commonImmersionLeft f g) = g.comp (commonImmersionRight f g) :=
  morphism_ext (reducedPullback_condition f.hom g.hom)

private def commonImmersionLift {X Y Z W : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion g.hom] (a : Morphism W Y) (b : Morphism W Z) (h : a.hom ≫ f.hom = b.hom ≫ g.hom) :
    Morphism W (commonImmersionObject f g) := by
  letI := W.reduced
  letI : IsImmersion (commonImmersionLeft f g).hom := reducedPullbackFst_immersion f g
  exact {
    hom := reducedPullbackLift f.hom g.hom a.hom b.hom h
    overC := by
      change reducedPullbackLift f.hom g.hom a.hom b.hom h ≫
        (reducedPullbackFst f.hom g.hom ≫ Y.toC) = W.toC
      rw [← Category.assoc, reducedPullbackLift_fst, a.overC]
    equivariant := fun q => by
      apply (cancel_mono (commonImmersionLeft f g).hom).mp
      change ((W.action q).asIso.hom ≫ reducedPullbackLift f.hom g.hom a.hom b.hom h) ≫
          reducedPullbackFst f.hom g.hom =
        (reducedPullbackLift f.hom g.hom a.hom b.hom h ≫
          ((commonImmersionObject f g).action q).asIso.hom) ≫
          (commonImmersionLeft f g).hom
      rw [Category.assoc, reducedPullbackLift_fst, a.equivariant q, Category.assoc,
        (commonImmersionLeft f g).equivariant q, ← Category.assoc]
      change a.hom ≫ (Y.action q).asIso.hom =
        (reducedPullbackLift f.hom g.hom a.hom b.hom h ≫ reducedPullbackFst f.hom g.hom) ≫
          (Y.action q).asIso.hom
      rw [reducedPullbackLift_fst] }

private theorem commonImmersionLift_left {X Y Z W : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion g.hom] (a : Morphism W Y) (b : Morphism W Z) (h : a.hom ≫ f.hom = b.hom ≫ g.hom) :
    (commonImmersionLift f g a b h).hom ≫ (commonImmersionLeft f g).hom = a.hom := by
  have := W.reduced
  exact reducedPullbackLift_fst f.hom g.hom a.hom b.hom h

private theorem commonImmersionLift_right {X Y Z W : Object} (f : Morphism Y X) (g : Morphism Z X)
    [IsImmersion g.hom] (a : Morphism W Y) (b : Morphism W Z) (h : a.hom ≫ f.hom = b.hom ≫ g.hom) :
    (commonImmersionLift f g a b h).hom ≫ (commonImmersionRight f g).hom = b.hom := by
  have := W.reduced
  exact reducedPullbackLift_snd f.hom g.hom a.hom b.hom h

private def restrictIsoOver {X Y : Rel B} (e : Rel.IsoOver X Y) (i : Morphism C B)
    [IsImmersion i.hom] : Rel.IsoOver (X.restrict i) (Y.restrict i) := by
  letI : IsImmersion (commonImmersionLeft X.map i).hom := reducedPullbackFst_immersion X.map i
  letI : IsImmersion (commonImmersionLeft Y.map i).hom := reducedPullbackFst_immersion Y.map i
  have hinv : e.iso.iso.inv ≫ X.map.hom = Y.map.hom := by
    rw [← e.comm, ← Category.assoc, e.iso.iso.inv_hom_id, Category.id_comp]
  let φ := commonImmersionLift Y.map i
    (e.iso.toMorphism.comp (commonImmersionLeft X.map i))
    (commonImmersionRight X.map i) (by
      change ((commonImmersionLeft X.map i).hom ≫ e.iso.iso.hom) ≫ Y.map.hom = _
      rw [Category.assoc, e.comm]
      exact reducedPullback_condition X.map.hom i.hom)
  let ψ := commonImmersionLift X.map i
    (e.iso.symm.toMorphism.comp (commonImmersionLeft Y.map i))
    (commonImmersionRight Y.map i) (by
      change ((commonImmersionLeft Y.map i).hom ≫ e.iso.iso.inv) ≫ X.map.hom = _
      rw [Category.assoc, hinv]
      exact reducedPullback_condition Y.map.hom i.hom)
  have hφψ : φ.hom ≫ ψ.hom = 𝟙 _ := by
    apply (cancel_mono (commonImmersionLeft X.map i).hom).mp
    rw [Category.assoc, commonImmersionLift_left, Category.id_comp]
    change φ.hom ≫ ((commonImmersionLeft Y.map i).hom ≫ e.iso.iso.inv) = _
    rw [← Category.assoc, commonImmersionLift_left]
    change ((commonImmersionLeft X.map i).hom ≫ e.iso.iso.hom) ≫ e.iso.iso.inv = _
    rw [Category.assoc, e.iso.iso.hom_inv_id, Category.comp_id]
  have hψφ : ψ.hom ≫ φ.hom = 𝟙 _ := by
    apply (cancel_mono (commonImmersionLeft Y.map i).hom).mp
    rw [Category.assoc, commonImmersionLift_left, Category.id_comp]
    change ψ.hom ≫ ((commonImmersionLeft X.map i).hom ≫ e.iso.iso.hom) = _
    rw [← Category.assoc, commonImmersionLift_left]
    change ((commonImmersionLeft Y.map i).hom ≫ e.iso.iso.inv) ≫ e.iso.iso.hom = _
    rw [Category.assoc, e.iso.iso.inv_hom_id, Category.comp_id]
  exact {
    iso := {
      iso := ⟨φ.hom, ψ.hom, hφψ, hψφ⟩
      overC := φ.overC
      equivariant := φ.equivariant }
    comm := commonImmersionLift_right .. }

private def restrictMap {W : Object} (X : Rel B) (u : Morphism W X.source)
    (i : Morphism C B) [IsImmersion i.hom] :
    Morphism (commonImmersionObject (X.map.comp u) i) (commonImmersionObject X.map i) :=
  commonImmersionLift X.map i (u.comp (commonImmersionLeft (X.map.comp u) i))
    (commonImmersionRight (X.map.comp u) i) (by
      change (reducedPullbackFst (X.map.comp u).hom i.hom ≫ u.hom) ≫ X.map.hom = _
      rw [Category.assoc]
      exact reducedPullback_condition (X.map.comp u).hom i.hom)

private theorem restrictMap_comp_right {W : Object} (X : Rel B) (u : Morphism W X.source)
    (i : Morphism C B) [IsImmersion i.hom] :
    (commonImmersionRight X.map i).comp (restrictMap X u i) =
      commonImmersionRight (X.map.comp u) i :=
  morphism_ext (commonImmersionLift_right ..)

private theorem restrictMap_eq_reducedPullbackMap {W : Object} (X : Rel B) (u : Morphism W X.source)
    (i : Morphism C B) [IsImmersion i.hom] :
    (restrictMap X u i).hom =
      reducedPullbackMap (X.map.comp u).hom i.hom X.map.hom i.hom u.hom (𝟙 C.scheme)
        rfl (Category.id_comp _).symm := by
  apply reducedPullback_hom_ext X.map.hom i.hom
  · rw [reducedPullbackMap_fst]
    exact commonImmersionLift_left ..
  · rw [reducedPullbackMap_snd, Category.comp_id]
    exact commonImmersionLift_right ..

private theorem restrictMap_immersion {W : Object} (X : Rel B) (u : Morphism W X.source)
    [IsImmersion u.hom] (i : Morphism C B) [IsImmersion i.hom] :
    IsImmersion (restrictMap X u i).hom := by
  rw [restrictMap_eq_reducedPullbackMap]
  exact reducedPullbackMap_immersion ..

private theorem restrictMap_range {W : Object} (X : Rel B) (u : Morphism W X.source)
    (i : Morphism C B) [IsImmersion i.hom] :
    Set.range (restrictMap X u i).hom = (commonImmersionLeft X.map i).hom ⁻¹' Set.range u.hom := by
  rw [restrictMap_eq_reducedPullbackMap]
  refine (reducedPullbackMap_range (X.map.comp u).hom i.hom X.map.hom i.hom u.hom (𝟙 C.scheme)
    rfl (Category.id_comp _).symm).trans ?_
  have h1 : Set.range (𝟙 C.scheme) = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨x, by simp⟩
  rw [h1, Set.preimage_univ, Set.inter_univ]
  rfl

private theorem restrictMap_closedImmersion {W : Object} (X : Rel B) (u : Morphism W X.source)
    [IsClosedImmersion u.hom] (i : Morphism C B) [IsImmersion i.hom] :
    IsClosedImmersion (restrictMap X u i).hom := by
  have := (commonImmersionObject (X.map.comp u) i).reduced
  have : IsImmersion (restrictMap X u i).hom := restrictMap_immersion X u i
  exact reduced_immersion_closed_of_range _ (by
    rw [restrictMap_range]
    exact u.hom.isClosedEmbedding.isClosed_range.preimage (commonImmersionLeft X.map i).hom.continuous)

private theorem restrictMap_openImmersion {W : Object} (X : Rel B) (u : Morphism W X.source)
    [IsOpenImmersion u.hom] (i : Morphism C B) [IsImmersion i.hom] :
    IsOpenImmersion (restrictMap X u i).hom := by
  have := (commonImmersionObject (X.map.comp u) i).reduced
  have := (commonImmersionObject X.map i).reduced
  have : IsImmersion (restrictMap X u i).hom := restrictMap_immersion X u i
  exact reduced_immersion_open_of_range _ (by
    rw [restrictMap_range]
    exact u.hom.isOpenEmbedding.isOpen_range.preimage (commonImmersionLeft X.map i).hom.continuous)

/-- The restriction of a product to a locally closed subvariety of the base is a product. -/
def restrictProductPresentation {A P : Object} (Y : Rel B)
    (c : ProductPresentation P A Y.source) (i : Morphism C B) [IsImmersion i.hom] :
    ProductPresentation (commonImmersionObject (Y.map.comp c.snd) i) A
      (commonImmersionObject Y.map i) := by
  let PC := commonImmersionObject (Y.map.comp c.snd) i
  let YC := commonImmersionObject Y.map i
  let pL := commonImmersionLeft (Y.map.comp c.snd) i
  let pR := commonImmersionRight (Y.map.comp c.snd) i
  let yL := commonImmersionLeft Y.map i
  let yR := commonImmersionRight Y.map i
  let Q := reducedPullback A.toC YC.toC
  let q1 := reducedPullbackFst A.toC YC.toC
  let q2 := reducedPullbackSnd A.toC YC.toC
  letI : AlgebraicGeometry.IsReduced PC.scheme := PC.reduced
  letI : AlgebraicGeometry.IsReduced Q := reducedPullback_isReduced A.toC YC.toC
  letI : IsImmersion yL.hom := reducedPullbackFst_immersion Y.map i
  let a2 : PC.scheme ⟶ YC.scheme :=
    reducedPullbackLift Y.map.hom i.hom (pL.hom ≫ c.snd.hom) pR.hom (by
      rw [Category.assoc]
      exact reducedPullback_condition (Y.map.comp c.snd).hom i.hom)
  have a2_fst : a2 ≫ yL.hom = pL.hom ≫ c.snd.hom := reducedPullbackLift_fst ..
  have a2_snd : a2 ≫ yR.hom = pR.hom := reducedPullbackLift_snd ..
  have ha12 : (pL.hom ≫ c.fst.hom) ≫ A.toC = a2 ≫ YC.toC := by
    change (pL.hom ≫ c.fst.hom) ≫ A.toC = a2 ≫ (yL.hom ≫ Y.source.toC)
    rw [Category.assoc, c.fst.overC, ← Category.assoc, a2_fst, Category.assoc, c.snd.overC]
  let toQ : PC.scheme ⟶ Q := reducedPullbackLift A.toC YC.toC (pL.hom ≫ c.fst.hom) a2 ha12
  have toQ_fst : toQ ≫ q1 = pL.hom ≫ c.fst.hom := reducedPullbackLift_fst ..
  have toQ_snd : toQ ≫ q2 = a2 := reducedPullbackLift_snd ..
  let toP : Q ⟶ P.scheme :=
    reducedPullbackLift A.toC Y.source.toC q1 (q2 ≫ yL.hom) (by
      rw [Category.assoc]
      exact reducedPullback_condition A.toC YC.toC) ≫ c.iso.inv
  have toP_fst : toP ≫ c.fst.hom = q1 := by
    dsimp only [toP, ProductPresentation.fst]
    simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_fst]
  have toP_snd : toP ≫ c.snd.hom = q2 ≫ yL.hom := by
    dsimp only [toP, ProductPresentation.snd]
    simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_snd]
  have hy_cond : yL.hom ≫ Y.map.hom = yR.hom ≫ i.hom :=
    reducedPullback_condition Y.map.hom i.hom
  have hfrom : toP ≫ (Y.map.comp c.snd).hom = (q2 ≫ yR.hom) ≫ i.hom := by
    change toP ≫ (c.snd.hom ≫ Y.map.hom) = (q2 ≫ yR.hom) ≫ i.hom
    rw [← Category.assoc, toP_snd, Category.assoc, Category.assoc, hy_cond]
  let fromQ : Q ⟶ PC.scheme :=
    reducedPullbackLift (Y.map.comp c.snd).hom i.hom toP (q2 ≫ yR.hom) hfrom
  have fromQ_fst : fromQ ≫ pL.hom = toP := reducedPullbackLift_fst ..
  have fromQ_snd : fromQ ≫ pR.hom = q2 ≫ yR.hom := reducedPullbackLift_snd ..
  have hto_from : toQ ≫ fromQ = 𝟙 PC.scheme := by
    apply reducedPullback_hom_ext (Y.map.comp c.snd).hom i.hom
    · change (toQ ≫ fromQ) ≫ pL.hom = 𝟙 PC.scheme ≫ pL.hom
      rw [Category.id_comp, Category.assoc, fromQ_fst]
      apply c.hom_ext
      · rw [Category.assoc, toP_fst, toQ_fst]
      · rw [Category.assoc, toP_snd, ← Category.assoc, toQ_snd, a2_fst]
    · change (toQ ≫ fromQ) ≫ pR.hom = 𝟙 PC.scheme ≫ pR.hom
      rw [Category.id_comp, Category.assoc, fromQ_snd, ← Category.assoc, toQ_snd, a2_snd]
  have hfrom_to : fromQ ≫ toQ = 𝟙 Q := by
    apply reducedPullback_hom_ext A.toC YC.toC
    · change (fromQ ≫ toQ) ≫ q1 = 𝟙 Q ≫ q1
      rw [Category.id_comp, Category.assoc, toQ_fst, ← Category.assoc, fromQ_fst, toP_fst]
    · change (fromQ ≫ toQ) ≫ q2 = 𝟙 Q ≫ q2
      rw [Category.id_comp, Category.assoc, toQ_snd]
      apply reducedPullback_hom_ext Y.map.hom i.hom
      · change (fromQ ≫ a2) ≫ yL.hom = q2 ≫ yL.hom
        rw [Category.assoc, a2_fst, ← Category.assoc, fromQ_fst, toP_snd]
      · change (fromQ ≫ a2) ≫ yR.hom = q2 ≫ yR.hom
        rw [Category.assoc, a2_snd, fromQ_snd]
  exact {
    iso := ⟨toQ, fromQ, hto_from, hfrom_to⟩
    overC := by
      change toQ ≫ q1 ≫ A.toC = PC.toC
      rw [← Category.assoc, toQ_fst, Category.assoc, c.fst.overC]
      rfl
    fst_equivariant := fun h => by
      change (PC.action h).asIso.hom ≫ (toQ ≫ q1) = (toQ ≫ q1) ≫ (A.action h).asIso.hom
      rw [toQ_fst, ← Category.assoc, pL.equivariant h, Category.assoc,
        c.fst.equivariant h, Category.assoc]
    snd_equivariant := fun h => by
      change (PC.action h).asIso.hom ≫ (toQ ≫ q2) = (toQ ≫ q2) ≫ (YC.action h).asIso.hom
      rw [toQ_snd]
      apply (cancel_mono yL.hom).mp
      have h1 : ((PC.action h).asIso.hom ≫ a2) ≫ yL.hom =
          pL.hom ≫ (P.action h).asIso.hom ≫ c.snd.hom := by
        rw [Category.assoc, a2_fst, ← Category.assoc, pL.equivariant h, Category.assoc]
      have h2 : (a2 ≫ (YC.action h).asIso.hom) ≫ yL.hom =
          pL.hom ≫ c.snd.hom ≫ (Y.source.action h).asIso.hom := by
        rw [Category.assoc, yL.equivariant h, ← Category.assoc, a2_fst, Category.assoc]
      exact h1.trans ((congrArg (pL.hom ≫ ·) (c.snd.equivariant h)).trans h2.symm) }

theorem restrictProductPresentation_snd_comp {A P : Object} (Y : Rel B)
    (c : ProductPresentation P A Y.source) (i : Morphism C B) [IsImmersion i.hom] :
    (commonImmersionRight Y.map i).comp (restrictProductPresentation Y c i).snd =
      commonImmersionRight (Y.map.comp c.snd) i := by
  apply morphism_ext
  have := (commonImmersionObject (Y.map.comp c.snd) i).reduced
  change ((restrictProductPresentation Y c i).iso.hom ≫
      reducedPullbackSnd A.toC (commonImmersionObject Y.map i).toC) ≫
      reducedPullbackSnd Y.map.hom i.hom =
    reducedPullbackSnd (Y.map.comp c.snd).hom i.hom
  unfold restrictProductPresentation
  simp only [reducedPullbackLift_snd]
  rfl

/-- `i^*` for a locally closed immersion `i`. -/
def restrict (i : Morphism C B) [IsImmersion i.hom] : K0 B →+ K0 C :=
  lift (fun X => cls (X.restrict i)) (by
    intro x hx
    cases hx with
    | iso X Y e =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact cls_iso (restrictIsoOver e i)
    | scissor X Y Z f j hf hj hc =>
      have := hf
      have := hj
      simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
      have hsc := cls_scissor (X.restrict i)
        (commonImmersionObject (X.map.comp f) i)
        (commonImmersionObject (X.map.comp j) i)
        (restrictMap X f i) (restrictMap X j i)
        (restrictMap_closedImmersion X f i)
        (restrictMap_openImmersion X j i)
        ((restrictMap_range X j i).trans
          ((congrArg ((commonImmersionLeft X.map i).hom ⁻¹' ·) hc).trans
            (congrArg compl (restrictMap_range X f i)).symm))
      exact hsc.trans (congrArg₂ (· + ·)
        (congrArg (fun m => cls ⟨_, m⟩) (restrictMap_comp_right X f i))
        (congrArg (fun m => cls ⟨_, m⟩) (restrictMap_comp_right X j i)))
    | linear Y N r ρ P P' c c' =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      have hlin := cls_linear (Y.restrict i) N r ρ _ _
        (restrictProductPresentation Y c i) (restrictProductPresentation Y c' i)
      exact ((congrArg (fun m => cls ⟨_, m⟩)
          (restrictProductPresentation_snd_comp Y c i)).symm.trans hlin).trans
        (congrArg (fun m => cls ⟨_, m⟩) (restrictProductPresentation_snd_comp Y c' i)))

theorem restrict_cls (i : Morphism C B) [IsImmersion i.hom] (X : Rel B) :
    restrict i (cls X) = cls (X.restrict i) :=
  lift_cls _ _ X

/-- `i^* i_! = id`. -/
theorem restrict_push_self (i : Morphism C B) [IsImmersion i.hom] (x : K0 C) :
    restrict i (push i x) = x := by
  have h : (restrict i).comp (push i) = AddMonoidHom.id (K0 C) := by
    apply hom_ext
    intro X
    rw [AddMonoidHom.comp_apply, push_cls, restrict_cls, AddMonoidHom.id_apply]
    let pL := commonImmersionLeft (i.comp X.map) i
    have := X.source.reduced
    have : IsImmersion pL.hom := reducedPullbackFst_immersion (i.comp X.map) i
    let inv := reducedPullbackLift (i.comp X.map).hom i.hom (𝟙 X.source.scheme) X.map.hom
      (Category.id_comp _)
    have hinv_pL : inv ≫ pL.hom = 𝟙 X.source.scheme := reducedPullbackLift_fst ..
    have hpL_inv : pL.hom ≫ inv = 𝟙 _ := by
      apply (cancel_mono pL.hom).mp
      rw [Category.assoc, hinv_pL, Category.comp_id, Category.id_comp]
    have hcomm : pL.hom ≫ X.map.hom = (commonImmersionRight (i.comp X.map) i).hom := by
      apply (cancel_mono i.hom).mp
      rw [Category.assoc]
      exact reducedPullback_condition (i.comp X.map).hom i.hom
    exact cls_iso ⟨⟨⟨pL.hom, inv, hpL_inv, hinv_pL⟩, pL.overC, pL.equivariant⟩, hcomm⟩
  exact congrFun (congrArg DFunLike.coe h) x

/-- `i^* j_! = 0` when the images are disjoint. -/
theorem restrict_push_disjoint (i : Morphism C B) [IsImmersion i.hom] (j : Morphism D B)
    (h : Disjoint (Set.range i.hom) (Set.range j.hom)) (x : K0 D) :
    restrict i (push j x) = 0 := by
  have h0 : (restrict i).comp (push j) = 0 := by
    apply hom_ext
    intro X
    rw [AddMonoidHom.comp_apply, push_cls, restrict_cls, AddMonoidHom.zero_apply]
    apply cls_empty
    refine ⟨fun z => ?_⟩
    have he := congrArg (fun m => m z) (reducedPullback_condition (j.comp X.map).hom i.hom)
    change j.hom (X.map.hom ((commonImmersionLeft (j.comp X.map) i).hom z)) =
      i.hom ((commonImmersionRight (j.comp X.map) i).hom z) at he
    exact Set.disjoint_left.mp h
      ⟨(commonImmersionRight (j.comp X.map) i).hom z, rfl⟩
      ⟨X.map.hom ((commonImmersionLeft (j.comp X.map) i).hom z), he⟩
  exact congrFun (congrArg DFunLike.coe h0) x

/-- Scissors over the base: `j_! j^* + i_! i^* = id` for an open-closed pair. -/
theorem push_restrict_add (i : Morphism C B) (j : Morphism D B) [IsClosedImmersion i.hom]
    [IsOpenImmersion j.hom] (h : Set.range j.hom = (Set.range i.hom)ᶜ) (x : K0 B) :
    push j (restrict j x) + push i (restrict i x) = x := by
  have hsum : (push j).comp (restrict j) + (push i).comp (restrict i) = AddMonoidHom.id (K0 B) := by
    apply hom_ext
    intro X
    rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      restrict_cls, restrict_cls, push_cls, push_cls, AddMonoidHom.id_apply]
    let pI := commonImmersionLeft X.map i
    let pJ := commonImmersionLeft X.map j
    have := (commonImmersionObject X.map i).reduced
    have := (commonImmersionObject X.map j).reduced
    have := X.source.reduced
    have : IsImmersion pI.hom := reducedPullbackFst_immersion X.map i
    have : IsImmersion pJ.hom := reducedPullbackFst_immersion X.map j
    have hrI : Set.range pI.hom = X.map.hom ⁻¹' Set.range i.hom :=
      reducedPullbackFst_range X.map.hom i.hom
    have hrJ : Set.range pJ.hom = X.map.hom ⁻¹' Set.range j.hom :=
      reducedPullbackFst_range X.map.hom j.hom
    have hcI : IsClosedImmersion pI.hom :=
      reduced_immersion_closed_of_range pI.hom (by
        rw [hrI]
        exact i.hom.isClosedEmbedding.isClosed_range.preimage X.map.hom.continuous)
    have hoJ : IsOpenImmersion pJ.hom :=
      reduced_immersion_open_of_range pJ.hom (by
        rw [hrJ]
        exact j.hom.isOpenEmbedding.isOpen_range.preimage X.map.hom.continuous)
    have hsc := cls_scissor X (commonImmersionObject X.map i) (commonImmersionObject X.map j)
      pI pJ hcI hoJ (by rw [hrI, hrJ, h]; rfl)
    rw [commonImmersion_comp X.map i, commonImmersion_comp X.map j] at hsc
    rw [add_comm]
    exact hsc.symm
  exact congrFun (congrArg DFunLike.coe hsum) x

end K0

end MotivicDuality.Section2
