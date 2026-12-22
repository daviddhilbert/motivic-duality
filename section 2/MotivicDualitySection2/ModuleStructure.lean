import MotivicDualitySection2.ProductObjects
import MotivicDualitySection2.RelativeClasses
import FubiniTheorems.Comparison.GeometricTheta

/-!
# The module structure on the relative Grothendieck groups (Section 2)

The modified Grothendieck ring of varieties with a good action of the roots of unity acts on `K0 B` by external
products. Push-forward and restriction are linear.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

private theorem morphism_ext {X Y : Object} {f g : Morphism X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

private theorem hom_eq {X Y : Object} {f g : Morphism X Y} (h : f = g) : f.hom = g.hom := by rw [h]

/-- Isomorphisms of the factors induce an isomorphism of products. -/
theorem exists_map_iso {P Q X X' Y Y' : Object} (c : ProductPresentation P X Y)
    (d : ProductPresentation Q X' Y') (e : Iso X X') (f : Iso Y Y') :
    ∃ g : Iso P Q, g.iso.hom ≫ d.fst.hom = c.fst.hom ≫ e.iso.hom ∧
      g.iso.hom ≫ d.snd.hom = c.snd.hom ≫ f.iso.hom := by
  let u := d.map c e.toMorphism f.toMorphism
  let v := c.map d e.symm.toMorphism f.symm.toMorphism
  have u1 : u.hom ≫ d.fst.hom = c.fst.hom ≫ e.iso.hom := d.mapHom_fst c e.toMorphism f.toMorphism
  have u2 : u.hom ≫ d.snd.hom = c.snd.hom ≫ f.iso.hom := d.mapHom_snd c e.toMorphism f.toMorphism
  have v1 : v.hom ≫ c.fst.hom = d.fst.hom ≫ e.iso.inv :=
    c.mapHom_fst d e.symm.toMorphism f.symm.toMorphism
  have v2 : v.hom ≫ c.snd.hom = d.snd.hom ≫ f.iso.inv :=
    c.mapHom_snd d e.symm.toMorphism f.symm.toMorphism
  refine ⟨⟨⟨u.hom, v.hom, ?_, ?_⟩, u.overC, u.equivariant⟩, u1, u2⟩
  · apply c.hom_ext
    · rw [Category.assoc, v1, ← Category.assoc, u1, Category.assoc, e.iso.hom_inv_id,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, v2, ← Category.assoc, u2, Category.assoc, f.iso.hom_inv_id,
        Category.comp_id, Category.id_comp]
  · apply d.hom_ext
    · rw [Category.assoc, u1, ← Category.assoc, v1, Category.assoc, e.iso.inv_hom_id,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, u2, ← Category.assoc, v2, Category.assoc, f.iso.inv_hom_id,
        Category.comp_id, Category.id_comp]

/-- `X × (Y × Z) ≅ Y × (X × Z)`, compatibly with the projection to `Z`. -/
theorem exists_swap_iso {X Y Z YZ XZ P Q : Object} (a : ProductPresentation YZ Y Z)
    (b : ProductPresentation P X YZ) (c : ProductPresentation XZ X Z)
    (d : ProductPresentation Q Y XZ) :
    ∃ e : Iso P Q, e.iso.hom ≫ d.snd.hom ≫ c.snd.hom = b.snd.hom ≫ a.snd.hom := by
  obtain ⟨p, hp1, hp2⟩ := exists_pair c b.fst (a.snd.comp b.snd)
  obtain ⟨f, hf1, hf2⟩ := exists_pair d (a.fst.comp b.snd) p
  obtain ⟨q, hq1, hq2⟩ := exists_pair a d.fst (c.snd.comp d.snd)
  obtain ⟨g, hg1, hg2⟩ := exists_pair b (c.fst.comp d.snd) q
  have p1 : p.hom ≫ c.fst.hom = b.fst.hom := hom_eq hp1
  have p2 : p.hom ≫ c.snd.hom = b.snd.hom ≫ a.snd.hom := hom_eq hp2
  have f1 : f.hom ≫ d.fst.hom = b.snd.hom ≫ a.fst.hom := hom_eq hf1
  have f2 : f.hom ≫ d.snd.hom = p.hom := hom_eq hf2
  have q1 : q.hom ≫ a.fst.hom = d.fst.hom := hom_eq hq1
  have q2 : q.hom ≫ a.snd.hom = d.snd.hom ≫ c.snd.hom := hom_eq hq2
  have g1 : g.hom ≫ b.fst.hom = d.snd.hom ≫ c.fst.hom := hom_eq hg1
  have g2 : g.hom ≫ b.snd.hom = q.hom := hom_eq hg2
  refine ⟨⟨⟨f.hom, g.hom, ?_, ?_⟩, f.overC, f.equivariant⟩, ?_⟩
  · apply b.hom_ext
    · rw [Category.assoc, g1, ← Category.assoc, f2, p1, Category.id_comp]
    · apply a.hom_ext
      · rw [Category.assoc, Category.assoc, ← Category.assoc g.hom, g2, q1, f1, Category.id_comp]
      · rw [Category.assoc, Category.assoc, ← Category.assoc g.hom, g2, q2, ← Category.assoc, f2,
          p2, Category.id_comp]
  · apply d.hom_ext
    · rw [Category.assoc, f1, ← Category.assoc, g2, q1, Category.id_comp]
    · apply c.hom_ext
      · rw [Category.assoc, Category.assoc, ← Category.assoc f.hom, f2, p1, g1, Category.id_comp]
      · rw [Category.assoc, Category.assoc, ← Category.assoc f.hom, f2, p2, ← Category.assoc, g2,
          q2, Category.id_comp]
  · change f.hom ≫ d.snd.hom ≫ c.snd.hom = _
    rw [← Category.assoc, f2, p2]

namespace Rel

variable {B C : Object}

/-- The external product of a variety with an object over `B`. -/
def ext (W : Object) (X : Rel B) : Rel B :=
  ⟨prodObj W X.source, X.map.comp (prodPres W X.source).snd⟩

end Rel

namespace K0

variable {B C D : Object}

/-- The class of an external product may be computed from any presentation of the product. -/
theorem cls_ext {W P : Object} (X : Rel B) (c : ProductPresentation P W X.source) :
    cls ⟨P, X.map.comp c.snd⟩ = cls (X.ext W) := by
  obtain ⟨e, _, h2⟩ := exists_product_iso c (prodPres W X.source)
  refine cls_iso ⟨e, ?_⟩
  change e.iso.hom ≫ (prodPres W X.source).snd.hom ≫ X.map.hom = c.snd.hom ≫ X.map.hom
  rw [← Category.assoc, h2]

/-- External product with a fixed variety. -/
def extHom (W : Object) : K0 B →+ K0 B := lift (fun X => cls (X.ext W)) (by
  intro x hx
  cases hx with
  | iso X Y e =>
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    obtain ⟨g, _, h2⟩ := exists_map_iso (prodPres W X.source) (prodPres W Y.source)
      ⟨CategoryTheory.Iso.refl _, Category.id_comp _, fun h => by simp⟩ e.iso
    refine cls_iso ⟨g, ?_⟩
    change g.iso.hom ≫ (prodPres W Y.source).snd.hom ≫ Y.map.hom =
      (prodPres W X.source).snd.hom ≫ X.map.hom
    rw [← Category.assoc, h2, Category.assoc, e.comm]
  | scissor X Y Z i j hi hj hc =>
    simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
    let c := prodPres W X.source
    let cY := prodPres W Y
    let cZ := prodPres W Z
    have hr : Set.range (c.map cZ (Morphism.id W) j).hom =
        (Set.range (c.map cY (Morphism.id W) i).hom)ᶜ := by
      rw [c.map_range, c.map_range, hc]
      have h1 : Set.range (Morphism.id W).hom = Set.univ :=
        Set.eq_univ_of_forall fun x => ⟨x, by simp [Morphism.id]⟩
      rw [h1, Set.preimage_univ, Set.univ_inter, Set.univ_inter]
      rfl
    have hsc := cls_scissor (X.ext W) (prodObj W Y) (prodObj W Z)
      (c.map cY (Morphism.id W) i) (c.map cZ (Morphism.id W) j)
      (map_closedImmersion_right c cY i hi) (map_openImmersion_right c cZ j hj) hr
    refine hsc.trans (congrArg₂ (· + ·) (congrArg (fun m => cls ⟨_, m⟩) ?_)
      (congrArg (fun m => cls ⟨_, m⟩) ?_))
    · apply morphism_ext
      change c.mapHom cY (Morphism.id W) i ≫ c.snd.hom ≫ X.map.hom =
        cY.snd.hom ≫ i.hom ≫ X.map.hom
      rw [← Category.assoc, c.mapHom_snd, Category.assoc]
    · apply morphism_ext
      change c.mapHom cZ (Morphism.id W) j ≫ c.snd.hom ≫ X.map.hom =
        cZ.snd.hom ≫ j.hom ≫ X.map.hom
      rw [← Category.assoc, c.mapHom_snd, Category.assoc]
  | linear Y N r ρ P P' c c' =>
    simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    have key : ∀ (A Q : Object) (d : ProductPresentation Q A Y.source),
        cls ((⟨Q, Y.map.comp d.snd⟩ : Rel B).ext W) = cls ((Y.ext W).ext A) := by
      intro A Q d
      obtain ⟨e, he⟩ := exists_swap_iso d (prodPres W Q) (prodPres W Y.source)
        (prodPres A (prodObj W Y.source))
      refine cls_iso ⟨e, ?_⟩
      change e.iso.hom ≫ (prodPres A (prodObj W Y.source)).snd.hom ≫
        (prodPres W Y.source).snd.hom ≫ Y.map.hom = (prodPres W Q).snd.hom ≫ d.snd.hom ≫ Y.map.hom
      have := congrArg (· ≫ Y.map.hom) he
      simpa only [Category.assoc] using this
    rw [key _ P c, key _ P' c']
    exact cls_linear (Y.ext W) N r ρ _ _ (prodPres _ _) (prodPres _ _))

theorem extHom_cls (W : Object) (X : Rel B) : extHom W (cls X) = cls (X.ext W) := lift_cls _ _ X

theorem extHom_comm (W W' : Object) (x : K0 B) :
    extHom W (extHom W' x) = extHom W' (extHom W x) := by
  have h : (extHom W).comp (extHom W') = (extHom (B := B) W').comp (extHom W) := by
    apply hom_ext
    intro X
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, extHom_cls, extHom_cls, extHom_cls,
      extHom_cls]
    obtain ⟨e, he⟩ := exists_swap_iso (prodPres W' X.source) (prodPres W (prodObj W' X.source))
      (prodPres W X.source) (prodPres W' (prodObj W X.source))
    refine cls_iso ⟨e, ?_⟩
    have := congrArg (· ≫ X.map.hom) he
    simp only [Category.assoc] at this
    exact this
  exact congrFun (congrArg DFunLike.coe h) x

theorem extHom_product {P W W' : Object} (c : ProductPresentation P W W') :
    extHom (B := B) P = (extHom W).comp (extHom W') := by
  apply hom_ext
  intro X
  rw [AddMonoidHom.comp_apply, extHom_cls, extHom_cls, extHom_cls]
  obtain ⟨e, he, _⟩ := exists_assoc_iso c (prodPres P X.source) (prodPres W' X.source)
    (prodPres W (prodObj W' X.source))
  refine cls_iso ⟨e, ?_⟩
  have := congrArg (· ≫ X.map.hom) he
  simp only [Category.assoc] at this
  exact this

theorem extHom_unit {W : Object} (h : IsIso W.toC) : extHom (B := B) W = AddMonoidHom.id _ := by
  apply hom_ext
  intro X
  rw [extHom_cls, AddMonoidHom.id_apply]
  have := snd_isIso_of_unit (prodPres W X.source) h
  let s := (prodPres W X.source).snd
  exact cls_iso ⟨⟨asIso s.hom, s.overC, s.equivariant⟩, rfl⟩

theorem extHom_iso {W W' : Object} (e : Iso W W') : extHom (B := B) W = extHom W' := by
  apply hom_ext
  intro X
  rw [extHom_cls, extHom_cls]
  obtain ⟨g, _, h2⟩ := exists_map_iso (prodPres W X.source) (prodPres W' X.source) e
    ⟨CategoryTheory.Iso.refl _, Category.id_comp _, fun h => by simp⟩
  refine cls_iso ⟨g, ?_⟩
  change g.iso.hom ≫ (prodPres W' X.source).snd.hom ≫ X.map.hom =
    (prodPres W X.source).snd.hom ≫ X.map.hom
  rw [← Category.assoc, h2]
  simp

theorem extHom_empty {W : Object} (h : IsEmpty W.scheme) : extHom (B := B) W = 0 := by
  apply hom_ext
  intro X
  rw [extHom_cls, AddMonoidHom.zero_apply]
  exact cls_empty _ (isEmpty_of_left (prodPres W X.source) h)

theorem extHom_scissor (W Y Z : Object) (i : Morphism Y W) (j : Morphism Z W)
    (hi : IsClosedImmersion i.hom) (hj : IsOpenImmersion j.hom)
    (hc : Set.range j.hom = (Set.range i.hom)ᶜ) :
    extHom (B := B) W = extHom Y + extHom Z := by
  apply hom_ext
  intro X
  rw [AddMonoidHom.add_apply, extHom_cls, extHom_cls, extHom_cls]
  let c := prodPres W X.source
  let cY := prodPres Y X.source
  let cZ := prodPres Z X.source
  have hr : Set.range (c.map cZ j (Morphism.id X.source)).hom =
      (Set.range (c.map cY i (Morphism.id X.source)).hom)ᶜ := by
    rw [c.map_range, c.map_range, hc]
    have h1 : Set.range (Morphism.id X.source).hom = Set.univ :=
      Set.eq_univ_of_forall fun x => ⟨x, by simp [Morphism.id]⟩
    rw [h1, Set.preimage_univ, Set.inter_univ, Set.inter_univ]
    rfl
  have hsc := cls_scissor (X.ext W) (prodObj Y X.source) (prodObj Z X.source)
    (c.map cY i (Morphism.id _)) (c.map cZ j (Morphism.id _))
    (map_closedImmersion c cY i hi) (map_openImmersion c cZ j hj) hr
  refine hsc.trans (congrArg₂ (· + ·) (congrArg (fun m => cls ⟨_, m⟩) ?_)
    (congrArg (fun m => cls ⟨_, m⟩) ?_))
  · apply morphism_ext
    change c.mapHom cY i (Morphism.id _) ≫ c.snd.hom ≫ X.map.hom = cY.snd.hom ≫ X.map.hom
    rw [← Category.assoc, c.mapHom_snd]
    exact congrArg (· ≫ X.map.hom) (Category.comp_id _)
  · apply morphism_ext
    change c.mapHom cZ j (Morphism.id _) ≫ c.snd.hom ≫ X.map.hom = cZ.snd.hom ≫ X.map.hom
    rw [← Category.assoc, c.mapHom_snd]
    exact congrArg (· ≫ X.map.hom) (Category.comp_id _)

theorem extHom_linear (N : ℕ+) (r : ℕ) (ρ : LinearRep N r) :
    extHom (B := B) (finiteLinearAffineObject N ρ) =
      extHom (finiteLinearAffineObject N (1 : LinearRep N r)) := by
  apply hom_ext
  intro X
  rw [extHom_cls, extHom_cls]
  exact cls_linear X N r ρ _ _ (prodPres _ _) (prodPres _ _)

/-! ### The action of the ring -/

/-- The commutative ring generated by the external products. -/
def extSubring (B : Object) : Subring (AddMonoid.End (K0 B)) :=
  Subring.closure (Set.range (extHom (B := B)))

private theorem ext_commute (B : Object) :
    (Set.range (extHom (B := B)) : Set (AddMonoid.End (K0 B))).Pairwise Commute := by
  rintro _ ⟨W, rfl⟩ _ ⟨W', rfl⟩ _
  exact DFunLike.ext _ _ (fun x => extHom_comm W W' x)

instance (B : Object) : CommRing (extSubring B) where
  __ := (inferInstance : _root_.Ring (extSubring B))
  mul_comm := (Subring.isMulCommutative_closure (ext_commute B)).is_comm.comm

private def ex (B W : Object) : extSubring B := ⟨extHom W, Subring.subset_closure ⟨W, rfl⟩⟩

/-- The external products define an invariant of varieties. -/
def extInvariant (B : Object) : Invariant (extSubring B) where
  value := ex B
  unit _ h := Subtype.ext (extHom_unit h)
  product _ _ _ c := Subtype.ext (extHom_product c)
  iso _ _ e := Subtype.ext (extHom_iso e)
  empty _ h := Subtype.ext (extHom_empty h)
  scissor W Y Z i j hi hj hc := Subtype.ext (extHom_scissor W Y Z i j hi hj hc)

/-- The modified Grothendieck ring acts on `K0 B`. -/
def toEnd (B : Object) : ModifiedRing →+* AddMonoid.End (K0 B) :=
  (extSubring B).subtype.comp (Ideal.Quotient.lift linearActionIdeal
    (EquivariantVariety.lift (extInvariant B)) (by
      intro a ha
      have h : linearActionIdeal ≤ RingHom.ker (EquivariantVariety.lift (extInvariant B)) := by
        apply Ideal.span_le.mpr
        rintro _ ⟨r, N, ρ, rfl⟩
        change EquivariantVariety.lift (extInvariant B) _ = 0
        rw [map_sub, lift_objectClass, lift_objectClass, sub_eq_zero]
        exact Subtype.ext (extHom_linear N r ρ)
      exact h ha))

/-- The class of a variety in the modified Grothendieck ring. -/
def ringClass (W : Object) : ModifiedRing := Ideal.Quotient.mk linearActionIdeal (objectClass W)

theorem toEnd_ringClass (W : Object) : toEnd B (ringClass W) = extHom W := by
  change ((EquivariantVariety.lift (extInvariant B) (objectClass W) : extSubring B) :
    AddMonoid.End (K0 B)) = _
  rw [lift_objectClass]
  rfl

instance (B : Object) : Module ModifiedRing (K0 B) := Module.compHom (K0 B) (toEnd B)

theorem ringClass_smul (W : Object) (x : K0 B) : ringClass W • x = extHom W x :=
  congrFun (congrArg DFunLike.coe (toEnd_ringClass W)) x

theorem ringClass_smul_cls (W : Object) (X : Rel B) : ringClass W • cls X = cls (X.ext W) :=
  (ringClass_smul W _).trans (extHom_cls W X)

/-- The modified Grothendieck ring is generated by the classes of varieties. -/
theorem ring_induction {p : ModifiedRing → Prop} (hc : ∀ W, p (ringClass W)) (h1 : p 1)
    (ha : ∀ x y, p x → p y → p (x + y)) (hn : ∀ x, p x → p (-x))
    (hm : ∀ x y, p x → p y → p (x * y)) (r : ModifiedRing) : p r := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction r using FreeCommRing.induction_on with
  | neg_one => rw [map_neg, map_neg, map_one, map_one]; exact hn 1 h1
  | of W => exact hc W
  | add x y hx hy => rw [map_add, map_add]; exact ha _ _ hx hy
  | mul x y hx hy => rw [map_mul, map_mul]; exact hm _ _ hx hy

/-- An additive map which commutes with external products is linear. -/
def linearOfExt (φ : K0 B →+ K0 C) (h : ∀ W x, φ (extHom W x) = extHom W (φ x)) :
    K0 B →ₗ[ModifiedRing] K0 C where
  toFun := φ
  map_add' := map_add φ
  map_smul' r := by
    induction r using ring_induction with
    | hc W => intro x; rw [ringClass_smul, h, RingHom.id_apply, ringClass_smul]
    | h1 => intro x; rw [one_smul, RingHom.id_apply, one_smul]
    | ha r s hr hs =>
      intro x
      rw [add_smul, map_add, hr, hs, RingHom.id_apply, RingHom.id_apply, RingHom.id_apply, add_smul]
    | hn r hr => intro x; rw [neg_smul, map_neg, hr, RingHom.id_apply, RingHom.id_apply, neg_smul]
    | hm r s hr hs =>
      intro x
      rw [mul_smul, hr, hs, RingHom.id_apply, RingHom.id_apply, RingHom.id_apply, mul_smul]

/-- Push-forward as a linear map. -/
def pushL (g : Morphism B C) : K0 B →ₗ[ModifiedRing] K0 C := linearOfExt (push g) (by
  intro W x
  have h : (push g).comp (extHom W) = (extHom W).comp (push g) := by
    apply hom_ext
    intro X
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, extHom_cls, push_cls, push_cls, extHom_cls]
    refine congrArg (fun m => cls ⟨_, m⟩) (morphism_ext ?_)
    exact Category.assoc _ _ _
  exact congrFun (congrArg DFunLike.coe h) x)

/-- Restriction to a locally closed subvariety as a linear map. -/
def restrictL (i : Morphism C B) [IsImmersion i.hom] : K0 B →ₗ[ModifiedRing] K0 C :=
  linearOfExt (restrict i) (by
    intro W x
    have h : (restrict i).comp (extHom W) = (extHom W).comp (restrict i) := by
      apply hom_ext
      intro X
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, extHom_cls, restrict_cls, restrict_cls,
        extHom_cls]
      have := cls_ext (X.restrict i) (restrictProductPresentation X (prodPres W X.source) i)
      exact (congrArg (fun m => cls ⟨_, m⟩)
        (restrictProductPresentation_snd_comp X (prodPres W X.source) i)).symm.trans this
    exact congrFun (congrArg DFunLike.coe h) x)

@[simp] theorem pushL_apply (g : Morphism B C) (x : K0 B) : pushL g x = push g x := rfl

@[simp] theorem restrictL_apply (i : Morphism C B) [IsImmersion i.hom] (x : K0 B) :
    restrictL i x = restrict i x := rfl

end K0

end MotivicDuality.Section2
