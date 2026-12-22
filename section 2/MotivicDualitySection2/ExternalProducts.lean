import MotivicDualitySection2.ModuleStructure

/-!
# External products of relative classes

Products of varieties over two bases give a bilinear pairing over the product base.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

variable {S S' T T' : Object}

/-- The product of two equivariant morphisms. -/
def prodMap {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    Morphism (prodObj X Y) (prodObj X' Y') :=
  (prodPres X' Y').map (prodPres X Y) f g

@[reassoc]
private theorem prodMap_hom_fst {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    (prodMap f g).hom ≫ (prodPres X' Y').fst.hom = (prodPres X Y).fst.hom ≫ f.hom :=
  (prodPres X' Y').mapHom_fst (prodPres X Y) f g

@[reassoc]
private theorem prodMap_hom_snd {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    (prodMap f g).hom ≫ (prodPres X' Y').snd.hom = (prodPres X Y).snd.hom ≫ g.hom :=
  (prodPres X' Y').mapHom_snd (prodPres X Y) f g

private theorem morphism_ext {X Y : Object} {f g : Morphism X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

private theorem morphism_comp_id {X Y : Object} (f : Morphism X Y) :
    f.comp (Morphism.id X) = f :=
  morphism_ext (Category.id_comp f.hom)

private theorem prodMap_comp {X X' X'' Y Y' Y'' : Object} (f : Morphism X X') (g : Morphism Y Y')
    (f' : Morphism X' X'') (g' : Morphism Y' Y'') :
    (prodMap f' g').comp (prodMap f g) = prodMap (f'.comp f) (g'.comp g) := by
  apply morphism_ext
  apply (prodPres X'' Y'').hom_ext
  · change ((prodMap f g).hom ≫ (prodMap f' g').hom) ≫ _ = _
    simp only [Category.assoc, prodMap_hom_fst, prodMap_hom_fst_assoc, Morphism.comp]
  · change ((prodMap f g).hom ≫ (prodMap f' g').hom) ≫ _ = _
    simp only [Category.assoc, prodMap_hom_snd, prodMap_hom_snd_assoc, Morphism.comp]

/-- The product of two relative objects over the product of their bases. -/
def Rel.extProd (X : Rel S) (Y : Rel T) : Rel (prodObj S T) :=
  ⟨prodObj X.source Y.source, prodMap X.map Y.map⟩

-- The swap used over a product base must preserve the projections to both X and Z.
private theorem exists_swap_iso_projections {X Y Z YZ XZ P Q : Object}
    (a : ProductPresentation YZ Y Z) (b : ProductPresentation P X YZ)
    (c : ProductPresentation XZ X Z) (d : ProductPresentation Q Y XZ) :
    ∃ e : Iso P Q, e.iso.hom ≫ d.snd.hom ≫ c.fst.hom = b.fst.hom ∧
      e.iso.hom ≫ d.snd.hom ≫ c.snd.hom = b.snd.hom ≫ a.snd.hom := by
  obtain ⟨p, hp1, hp2⟩ := exists_pair c b.fst (a.snd.comp b.snd)
  obtain ⟨f, hf1, hf2⟩ := exists_pair d (a.fst.comp b.snd) p
  obtain ⟨q, hq1, hq2⟩ := exists_pair a d.fst (c.snd.comp d.snd)
  obtain ⟨g, hg1, hg2⟩ := exists_pair b (c.fst.comp d.snd) q
  have p1 : p.hom ≫ c.fst.hom = b.fst.hom := congrArg Morphism.hom hp1
  have p2 : p.hom ≫ c.snd.hom = b.snd.hom ≫ a.snd.hom := congrArg Morphism.hom hp2
  have f1 : f.hom ≫ d.fst.hom = b.snd.hom ≫ a.fst.hom := congrArg Morphism.hom hf1
  have f2 : f.hom ≫ d.snd.hom = p.hom := congrArg Morphism.hom hf2
  have q1 : q.hom ≫ a.fst.hom = d.fst.hom := congrArg Morphism.hom hq1
  have q2 : q.hom ≫ a.snd.hom = d.snd.hom ≫ c.snd.hom := congrArg Morphism.hom hq2
  have g1 : g.hom ≫ b.fst.hom = d.snd.hom ≫ c.fst.hom := congrArg Morphism.hom hg1
  have g2 : g.hom ≫ b.snd.hom = q.hom := congrArg Morphism.hom hg2
  refine ⟨⟨⟨f.hom, g.hom, ?_, ?_⟩, f.overC, f.equivariant⟩, ?_, ?_⟩
  · apply b.hom_ext
    · simp only [Category.assoc, g1, reassoc_of% f2, p1, Category.id_comp]
    · apply a.hom_ext
      · simp only [Category.assoc, reassoc_of% g2, q1, f1, Category.id_comp]
      · simp only [Category.assoc, reassoc_of% g2, q2, reassoc_of% f2, p2, Category.id_comp]
  · apply d.hom_ext
    · simp only [Category.assoc, f1, reassoc_of% g2, q1, Category.id_comp]
    · apply c.hom_ext
      · simp only [Category.assoc, reassoc_of% f2, p1, g1, Category.id_comp]
      · simp only [Category.assoc, reassoc_of% f2, p2, reassoc_of% g2, q2, Category.id_comp]
  · simp only [reassoc_of% f2, p1]
  · simp only [reassoc_of% f2, p2]

namespace K0

private theorem cls_extProd_iso {X X' : Rel S} {Y Y' : Rel T}
    (e : X.IsoOver X') (f : Y.IsoOver Y') : cls (X.extProd Y) = cls (X'.extProd Y') := by
  obtain ⟨g, hfst, hsnd⟩ := exists_map_iso (prodPres X.source Y.source)
    (prodPres X'.source Y'.source) e.iso f.iso
  refine cls_iso ⟨g, ?_⟩
  change g.iso.hom ≫ (prodMap X'.map Y'.map).hom = (prodMap X.map Y.map).hom
  apply (prodPres S T).hom_ext
  · rw [Category.assoc, prodMap_hom_fst, prodMap_hom_fst, ← Category.assoc, hfst,
      Category.assoc, e.comm]
  · rw [Category.assoc, prodMap_hom_snd, prodMap_hom_snd, ← Category.assoc, hsnd,
      Category.assoc, f.comm]

private def isoOverRefl {B : Object} (X : Rel B) : X.IsoOver X :=
  ⟨EquivariantVariety.Iso.refl _, Category.id_comp _⟩

private theorem cls_extProd_scissor_left {V W : Object} (X : Rel S) (Y : Rel T)
    (i : Morphism V X.source) (j : Morphism W X.source)
    (hi : IsClosedImmersion i.hom) (hj : IsOpenImmersion j.hom)
    (hc : Set.range j.hom = (Set.range i.hom)ᶜ) :
    cls (X.extProd Y) =
      cls ((⟨V, X.map.comp i⟩ : Rel S).extProd Y) +
      cls ((⟨W, X.map.comp j⟩ : Rel S).extProd Y) := by
  let c := prodPres X.source Y.source
  let d := prodPres V Y.source
  let e := prodPres W Y.source
  let idY := Morphism.id Y.source
  have hRange : Set.range (prodMap j idY).hom = (Set.range (prodMap i idY).hom)ᶜ := by
    change Set.range (c.map e j idY).hom = (Set.range (c.map d i idY).hom)ᶜ
    have hId : Set.range idY.hom = Set.univ := Set.range_id
    rw [c.map_range, c.map_range, hc, hId, Set.preimage_univ, Set.inter_univ, Set.inter_univ]
    rfl
  have hsc := cls_scissor (X.extProd Y) (prodObj V Y.source) (prodObj W Y.source)
    (prodMap i idY) (prodMap j idY) (map_closedImmersion c d i hi)
    (map_openImmersion c e j hj) hRange
  simpa only [Rel.extProd, prodMap_comp, idY, morphism_comp_id] using hsc

private theorem cls_extProd_scissor_right {V W : Object} (X : Rel S) (Y : Rel T)
    (i : Morphism V Y.source) (j : Morphism W Y.source)
    (hi : IsClosedImmersion i.hom) (hj : IsOpenImmersion j.hom)
    (hc : Set.range j.hom = (Set.range i.hom)ᶜ) :
    cls (X.extProd Y) =
      cls (X.extProd (⟨V, Y.map.comp i⟩ : Rel T)) +
      cls (X.extProd (⟨W, Y.map.comp j⟩ : Rel T)) := by
  let c := prodPres X.source Y.source
  let d := prodPres X.source V
  let e := prodPres X.source W
  let idX := Morphism.id X.source
  have hRange : Set.range (prodMap idX j).hom = (Set.range (prodMap idX i).hom)ᶜ := by
    change Set.range (c.map e idX j).hom = (Set.range (c.map d idX i).hom)ᶜ
    have hId : Set.range idX.hom = Set.univ := Set.range_id
    rw [c.map_range, c.map_range, hc, hId, Set.preimage_univ, Set.univ_inter, Set.univ_inter]
    rfl
  have hsc := cls_scissor (X.extProd Y) (prodObj X.source V) (prodObj X.source W)
    (prodMap idX i) (prodMap idX j) (map_closedImmersion_right c d i hi)
    (map_openImmersion_right c e j hj) hRange
  simpa only [Rel.extProd, prodMap_comp, idX, morphism_comp_id] using hsc

private theorem cls_extProd_ext_left (X : Rel S) (Y : Rel T) {A P : Object}
    (c : ProductPresentation P A X.source) :
    cls ((⟨P, X.map.comp c.snd⟩ : Rel S).extProd Y) = cls ((X.extProd Y).ext A) := by
  obtain ⟨e, hY, hX, _⟩ := exists_assoc_iso c (prodPres P Y.source)
    (prodPres X.source Y.source) (prodPres A (prodObj X.source Y.source))
  refine cls_iso ⟨e, ?_⟩
  apply (prodPres S T).hom_ext
  · simp only [Rel.ext, Rel.extProd, Morphism.comp, Category.assoc, prodMap_hom_fst,
      reassoc_of% hX]
  · simp only [Rel.ext, Rel.extProd, Morphism.comp, Category.assoc, prodMap_hom_snd,
      reassoc_of% hY]

private theorem cls_extProd_ext_right (X : Rel S) (Y : Rel T) {A P : Object}
    (c : ProductPresentation P A Y.source) :
    cls (X.extProd (⟨P, Y.map.comp c.snd⟩ : Rel T)) = cls ((X.extProd Y).ext A) := by
  obtain ⟨e, hX, hY⟩ := exists_swap_iso_projections c (prodPres X.source P)
    (prodPres X.source Y.source) (prodPres A (prodObj X.source Y.source))
  refine cls_iso ⟨e, ?_⟩
  apply (prodPres S T).hom_ext
  · simp only [Rel.ext, Rel.extProd, Morphism.comp, Category.assoc, prodMap_hom_fst,
      reassoc_of% hX]
  · simp only [Rel.ext, Rel.extProd, Morphism.comp, Category.assoc, prodMap_hom_snd,
      reassoc_of% hY]

private theorem cls_extProd_linear_left (X : Rel S) (Y : Rel T) (N : ℕ+) (r : ℕ)
    (ρ : LinearRep N r) {P P' : Object}
    (c : ProductPresentation P (finiteLinearAffineObject N ρ) X.source)
    (c' : ProductPresentation P' (finiteLinearAffineObject N (1 : LinearRep N r)) X.source) :
    cls ((⟨P, X.map.comp c.snd⟩ : Rel S).extProd Y) =
      cls ((⟨P', X.map.comp c'.snd⟩ : Rel S).extProd Y) := by
  rw [cls_extProd_ext_left X Y c, cls_extProd_ext_left X Y c']
  exact cls_linear (X.extProd Y) N r ρ _ _ (prodPres _ _) (prodPres _ _)

private theorem cls_extProd_linear_right (X : Rel S) (Y : Rel T) (N : ℕ+) (r : ℕ)
    (ρ : LinearRep N r) {P P' : Object}
    (c : ProductPresentation P (finiteLinearAffineObject N ρ) Y.source)
    (c' : ProductPresentation P' (finiteLinearAffineObject N (1 : LinearRep N r)) Y.source) :
    cls (X.extProd (⟨P, Y.map.comp c.snd⟩ : Rel T)) =
      cls (X.extProd (⟨P', Y.map.comp c'.snd⟩ : Rel T)) := by
  rw [cls_extProd_ext_right X Y c, cls_extProd_ext_right X Y c']
  exact cls_linear (X.extProd Y) N r ρ _ _ (prodPres _ _) (prodPres _ _)

private def extProdRight (X : Rel S) (T : Object) : K0 T →+ K0 (prodObj S T) :=
  lift (fun Y => cls (X.extProd Y)) (by
    intro a ha
    cases ha with
    | iso Y Y' e =>
      simpa only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero] using
        cls_extProd_iso (isoOverRefl X) e
    | scissor Y V W i j hi hj hc =>
      simpa only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero] using
        cls_extProd_scissor_right X Y i j hi hj hc
    | linear Y N r ρ P P' c c' =>
      simpa only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero] using
        cls_extProd_linear_right X Y N r ρ c c')

private theorem extProdRight_cls (X : Rel S) (Y : Rel T) :
    extProdRight X T (cls Y) = cls (X.extProd Y) := lift_cls _ _ Y

/-- The bilinear external product on relative Grothendieck groups. -/
def extProd (S T : Object) : K0 S →+ K0 T →+ K0 (prodObj S T) :=
  lift (fun X => extProdRight X T) (by
    intro a ha
    apply hom_ext
    intro Y
    cases ha with
    | iso X X' e =>
      simpa only [map_sub, FreeAbelianGroup.lift_apply_of, AddMonoidHom.sub_apply,
        AddMonoidHom.zero_apply, extProdRight_cls, sub_eq_zero] using
        cls_extProd_iso e (isoOverRefl Y)
    | scissor X V W i j hi hj hc =>
      simpa only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, AddMonoidHom.sub_apply,
        AddMonoidHom.add_apply, AddMonoidHom.zero_apply, extProdRight_cls, sub_sub, sub_eq_zero] using
        cls_extProd_scissor_left X Y i j hi hj hc
    | linear X N r ρ P P' c c' =>
      simpa only [map_sub, FreeAbelianGroup.lift_apply_of, AddMonoidHom.sub_apply,
        AddMonoidHom.zero_apply, extProdRight_cls, sub_eq_zero] using
        cls_extProd_linear_left X Y N r ρ c c')

/-- The external product of two object classes is the class of their relative product. -/
theorem extProd_cls (X : Rel S) (Y : Rel T) :
    extProd S T (cls X) (cls Y) = cls (X.extProd Y) := by
  unfold extProd
  rw [lift_cls, extProdRight_cls]

private theorem bilinear_ext {U : Object} {f g : K0 S →+ K0 T →+ K0 U}
    (h : ∀ (X : Rel S) (Y : Rel T), f (cls X) (cls Y) = g (cls X) (cls Y)) : f = g :=
  hom_ext fun X => hom_ext (h X)

/-- Pushing forward an external product pushes forward the two factors. -/
theorem push_extProd (g : Morphism S S') (h : Morphism T T') (x : K0 S) (y : K0 T) :
    push (prodMap g h) (extProd S T x y) = extProd S' T' (push g x) (push h y) := by
  have he : (extProd S T).compr₂ (push (prodMap g h)) =
      ((extProd S' T').compl₂ (push h)).comp (push g) := by
    apply bilinear_ext
    intro X Y
    simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.comp_apply, AddMonoidHom.compl₂_apply,
      extProd_cls, push_cls]
    simp only [Rel.push, Rel.extProd, prodMap_comp]
  exact AddMonoidHom.ext_iff₂.mp he x y

/-- External products commute with scalar multiplication in the first factor. -/
theorem extProd_smul_left (r : ModifiedRing) (x : K0 S) (y : K0 T) :
    extProd S T (r • x) y = r • extProd S T x y := by
  have he (W : Object) : (extProd S T).comp (extHom W) = (extProd S T).compr₂ (extHom W) := by
    apply bilinear_ext
    intro X Y
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compr₂_apply, extHom_cls, extProd_cls]
    exact cls_extProd_ext_left X Y (prodPres W X.source)
  exact (linearOfExt ((extProd S T).flip y)
    (fun W z => AddMonoidHom.ext_iff₂.mp (he W) z y)).map_smul r x

/-- External products commute with scalar multiplication in the second factor. -/
theorem extProd_smul_right (r : ModifiedRing) (x : K0 S) (y : K0 T) :
    extProd S T x (r • y) = r • extProd S T x y := by
  have he (W : Object) : (extProd S T).compl₂ (extHom W) = (extProd S T).compr₂ (extHom W) := by
    apply bilinear_ext
    intro X Y
    simp only [AddMonoidHom.compl₂_apply, AddMonoidHom.compr₂_apply, extHom_cls, extProd_cls]
    exact cls_extProd_ext_right X Y (prodPres W Y.source)
  exact (linearOfExt (extProd S T x)
    (fun W z => AddMonoidHom.ext_iff₂.mp (he W) x z)).map_smul r y

end K0

end MotivicDuality.Section2
