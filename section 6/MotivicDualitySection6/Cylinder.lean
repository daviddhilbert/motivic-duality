import MotivicDualitySection5.BasicPuncture
import MotivicDualitySection6.Arrangements

/-!
# Cylinders: what the geometric criterion does and does not say (Section 6.5)

For a variety `S` with trivial action consider the pair `S × 𝔾ₘ ⊂ S × 𝔸¹`, with the zero section as closed part. For every class `α` on `S` the normalized boundary of
`α ⊠ [id_𝔾ₘ]` is `α`, (6.9). So `G_n(S)` is exactly the image of `G_{n+1}(S × 𝔾ₘ)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section6

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

variable {X U S T : Object}

/-! ### Products of smooth proper sources -/

theorem prodMap_fst {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    (prodMap f g).hom ≫ (prodPres X' Y').fst.hom = (prodPres X Y).fst.hom ≫ f.hom := (prodPres X' Y').mapHom_fst (prodPres X Y) f g

theorem prodMap_snd {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') :
    (prodMap f g).hom ≫ (prodPres X' Y').snd.hom = (prodPres X Y).snd.hom ≫ g.hom := (prodPres X' Y').mapHom_snd (prodPres X Y) f g

/-- A product of proper morphisms is proper. -/
theorem prodMap_proper {X X' Y Y' : Object} (f : Morphism X X') (g : Morphism Y Y') (hf : IsProper f.hom) (hg : IsProper g.hom) : IsProper (prodMap f g).hom := by
  obtain ⟨e, h1, h2⟩ := exists_iso_pullback (prodPres X Y)
  obtain ⟨e', h1', h2'⟩ := exists_iso_pullback (prodPres X' Y')
  have hm : IsProper (Limits.pullback.map X.toC Y.toC X'.toC Y'.toC f.hom g.hom (𝟙 _) ((Category.comp_id _).trans f.overC.symm)
      ((Category.comp_id _).trans g.overC.symm)) :=
    MorphismProperty.pullbackMap (P := @IsProper) hf hg f.overC.symm g.overC.symm
  have h : (prodMap f g).hom = e.hom ≫ Limits.pullback.map X.toC Y.toC X'.toC Y'.toC f.hom g.hom (𝟙 _) ((Category.comp_id _).trans f.overC.symm)
      ((Category.comp_id _).trans g.overC.symm) ≫ e'.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, h1', prodMap_fst, Category.assoc, Limits.pullback.lift_fst, ← Category.assoc, h1]
    · rw [Category.assoc, h2', prodMap_snd, Category.assoc, Limits.pullback.lift_snd, ← Category.assoc, h2]
  rw [h]
  infer_instance

/-- The external product of smooth proper sources of pure dimensions `n` and `m` is a smooth proper source of pure dimension `n + m`. -/
theorem extProd_isSmoothProper {n m : ℕ} {Y : Rel S} {Z : Rel T} (hY : Y.IsSmoothProper n) (hZ : Z.IsSmoothProper m) : (Y.extProd Z).IsSmoothProper (n + m) where
  smooth := product_smooth (prodPres Y.source Z.source) hY.smooth hZ.smooth
  proper := prodMap_proper Y.map Z.map hY.proper hZ.proper

theorem extProd_cls (Y : Rel S) (Z : Rel T) : RS.extProd S T (RS.cls Y) (RS.cls Z) = RS.cls (Y.extProd Z) := by
  rw [RS.cls, RS.cls, RS.extProd_ofK0, K0.extProd_cls, RS.cls]

/-- External products map `G_n(S) × G_m(T)` to `G_{n+m}(S × T)`. -/
theorem extProd_mem_geom {n m : ℤ} {x : RS S} {y : RS T} (hx : x ∈ geom S n) (hy : y ∈ geom T m) : RS.extProd S T x y ∈ geom (prodObj S T) (n + m) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, rfl, Y, hY, rfl⟩ := hx
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨m, rfl, Z, hZ, rfl⟩ := hy
      rw [extProd_cls]
      exact cls_mem_geom_of_eq (by push_cast; rfl) (extProd_isSmoothProper hY hZ)
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | neg y _ hy => rw [map_neg]; exact neg_mem hy
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add x z _ _ hx hz => rw [map_add, LinearMap.add_apply]; exact add_mem hx hz
  | neg x _ hx => rw [map_neg, LinearMap.neg_apply]; exact neg_mem hx

/-! ### The cylinder -/

/-- The structure morphism to the point. -/
noncomputable def toPoint (S : Object) : Morphism S pt := (Rel.toPt S).map

/-- The zero section `S → S × 𝔸¹`. -/
noncomputable def zeroSection (S : Object) : Morphism S (prodObj S affineLine) :=
  (exists_pair (prodPres S affineLine) (Morphism.id S) (origin.comp (toPoint S))).choose

theorem zeroSection_fst (S : Object) : (zeroSection S).hom ≫ (prodPres S affineLine).fst.hom = 𝟙 _ :=
  congrArg Morphism.hom (exists_pair (prodPres S affineLine) (Morphism.id S) (origin.comp (toPoint S))).choose_spec.1

theorem zeroSection_snd (S : Object) : (zeroSection S).hom ≫ (prodPres S affineLine).snd.hom = (toPoint S).hom ≫ origin.hom :=
  congrArg Morphism.hom (exists_pair (prodPres S affineLine) (Morphism.id S) (origin.comp (toPoint S))).choose_spec.2

/-- The image of the zero section is the inverse image of the origin. -/
theorem range_zeroSection (S : Object) : Set.range (zeroSection S).hom = (prodPres S affineLine).snd.hom ⁻¹' Set.range origin.hom := by
  apply subset_antisymm
  · rintro _ ⟨s, rfl⟩
    exact ⟨(toPoint S).hom s, (congrArg (fun f : S.scheme ⟶ affineLine.scheme => f s) (zeroSection_snd S)).symm⟩
  · -- the zero section is the product of the identity with the origin, after the identification of `S × pt` with `S`
    have h1 := (prodPres S affineLine).map_range (prodPres S pt) (Morphism.id S) origin
    have h2 : Set.range (Morphism.id S).hom = Set.univ := Set.range_id
    rw [h2, Set.preimage_univ, Set.univ_inter] at h1
    rw [← h1]
    rintro _ ⟨w, rfl⟩
    refine ⟨(prodPres S pt).fst.hom w, ?_⟩
    have h3 : (prodPres S pt).fst.hom ≫ (zeroSection S).hom = (prodMap (Morphism.id S) origin).hom := by
      apply (prodPres S affineLine).hom_ext
      · rw [Category.assoc, zeroSection_fst, prodMap_fst]
        rfl
      · rw [Category.assoc, zeroSection_snd, prodMap_snd, ← Category.assoc]
        congr 1
        exact (cancel_mono pt.toC).mp (by rw [Category.assoc, (toPoint S).overC, (prodPres S pt).fst.overC, (prodPres S pt).snd.overC])
    exact congrArg (fun f : (prodObj S pt).scheme ⟶ (prodObj S affineLine).scheme => f w) h3

instance zeroSection_closed (S : Object) : IsClosedImmersion (zeroSection S).hom := by
  have h : IsClosedImmersion ((zeroSection S).hom ≫ (prodPres S affineLine).fst.hom) := by rw [zeroSection_fst]; infer_instance
  have hsep : IsSeparated (prodPres S affineLine).fst.hom := by
    have h1 : IsSeparated ((prodPres S affineLine).fst.hom ≫ S.toC) := by rw [(prodPres S affineLine).fst.overC]; exact (prodObj S affineLine).separated
    exact IsSeparated.of_comp _ S.toC
  exact IsClosedImmersion.of_comp _ (prodPres S affineLine).fst.hom

/-- The pair `S × 𝔾ₘ ⊂ S × 𝔸¹` with closed part `S`, embedded as `S × {0}`. -/
noncomputable def cylinder (hS : TrivialAction S) : OpenClosedPair (prodObj S affineLine) (prodObj S puncturedLine) S where
  j := prodMap (Morphism.id S) puncturedInclusion
  i := zeroSection S
  trivial := trivialAction_prodObj hS affineLine_trivial
  isOpenImmersion := map_openImmersion_right (prodPres S affineLine) (prodPres S puncturedLine) puncturedInclusion puncturedInclusion_open
  isClosedImmersion := zeroSection_closed S
  range_j := by
    have h1 := (prodPres S affineLine).map_range (prodPres S puncturedLine) (Morphism.id S) puncturedInclusion
    have h2 : Set.range (Morphism.id S).hom = Set.univ := Set.range_id
    rw [h2, Set.preimage_univ, Set.univ_inter, range_puncturedInclusion] at h1
    rw [range_zeroSection, ← Set.preimage_compl]
    exact h1

/-- The class `α ⊠ [id_𝔾ₘ]` on `S × 𝔾ₘ`. -/
noncomputable def cylinderClass (S : Object) : RS S →ₗ[Rloc] RS (prodObj S puncturedLine) := (RS.extProd S puncturedLine).flip (RS.cls (idRel puncturedLine))

theorem cylinderClass_apply (x : RS S) : cylinderClass S x = RS.extProd S puncturedLine x (RS.cls (idRel puncturedLine)) := rfl

/-- `[Z × 𝔸¹ → S × 𝔸¹]` restricts to `[Z × 𝔾ₘ → S × 𝔾ₘ]` on the open part. -/
theorem cylinder_restrict_j (hS : TrivialAction S) (Z : Rel S) :
    RS.restrict (cylinder hS).j (RS.cls (Z.extProd (idRel affineLine))) = RS.cls (Z.extProd (idRel puncturedLine)) := by
  rw [RS.cls, RS.restrict_ofK0]
  have hid : IsImmersion (Morphism.id Z.source).hom := inferInstanceAs (IsImmersion (𝟙 Z.source.scheme))
  have hk : IsImmersion (prodMap (Morphism.id Z.source) puncturedInclusion).hom :=
    (prodPres Z.source affineLine).map_immersion (prodPres Z.source puncturedLine) (Morphism.id Z.source) puncturedInclusion
  refine congrArg _ (restrict_cls_eq (cylinder hS).j (prodMap Z.map (Morphism.id puncturedLine)) (prodMap Z.map (Morphism.id affineLine))
    (prodMap (Morphism.id Z.source) puncturedInclusion) ?_ ?_)
  · change _ = _ ≫ (prodMap (Morphism.id S) puncturedInclusion).hom
    apply (prodPres S affineLine).hom_ext
    · simp only [Category.assoc, prodMap_fst]
      rw [← Category.assoc, prodMap_fst, ← Category.assoc, prodMap_fst, Category.assoc, Category.assoc]
      congr 1
    · simp only [Category.assoc, prodMap_snd]
      rw [← Category.assoc, prodMap_snd, ← Category.assoc, prodMap_snd, Category.assoc, Category.assoc]
      congr 1
  · have h1 := (prodPres Z.source affineLine).map_range (prodPres Z.source puncturedLine) (Morphism.id Z.source) puncturedInclusion
    have h2 := (prodPres S affineLine).map_range (prodPres S puncturedLine) (Morphism.id S) puncturedInclusion
    have h3 : Set.range (Morphism.id S).hom = Set.univ := Set.range_id
    have h4 : Set.range (Morphism.id Z.source).hom = Set.univ := Set.range_id
    rw [h4, Set.preimage_univ, Set.univ_inter] at h1
    rw [h3, Set.preimage_univ, Set.univ_inter] at h2
    refine h1.trans ?_
    change _ = _ ⁻¹' Set.range (prodMap (Morphism.id S) puncturedInclusion).hom
    refine Eq.trans ?_ (congrArg _ h2).symm
    rw [← Set.preimage_comp]
    refine congrArg (fun f : (prodObj Z.source affineLine).scheme ⟶ affineLine.scheme => f ⁻¹' Set.range puncturedInclusion.hom)
      (?_ : (prodPres Z.source affineLine).snd.hom = (prodMap Z.map (Morphism.id affineLine)).hom ≫ (prodPres S affineLine).snd.hom)
    rw [prodMap_snd]
    exact (Category.comp_id _).symm

/-- `[Z × 𝔸¹ → S × 𝔸¹]` restricts to `[Z → S]` on the zero section. The action of `Z` is retained. -/
theorem cylinder_restrict_i (hS : TrivialAction S) (Z : Rel S) : RS.restrict (cylinder hS).i (RS.cls (Z.extProd (idRel affineLine))) = RS.cls Z := by
  rw [RS.cls, RS.restrict_ofK0]
  refine congrArg _ (restrict_cls_eq (cylinder hS).i Z.map (prodMap Z.map (Morphism.id affineLine)) (zeroSection Z.source) ?_ ?_)
  · change _ = _ ≫ (zeroSection S).hom
    apply (prodPres S affineLine).hom_ext
    · rw [Category.assoc, prodMap_fst, ← Category.assoc, zeroSection_fst, Category.assoc, zeroSection_fst, Category.id_comp, Category.comp_id]
    · have h1 : Z.map.hom ≫ (toPoint S).hom = (toPoint Z.source).hom :=
        (cancel_mono pt.toC).mp (by rw [Category.assoc, (toPoint S).overC, (toPoint Z.source).overC, Z.map.overC])
      rw [Category.assoc, prodMap_snd, ← Category.assoc, zeroSection_snd, Category.assoc Z.map.hom, zeroSection_snd, ← Category.assoc, h1]
      exact Category.comp_id _
  · change _ = _ ⁻¹' Set.range (zeroSection S).hom
    rw [range_zeroSection, range_zeroSection, ← Set.preimage_comp]
    refine congrArg (fun f : (prodObj Z.source affineLine).scheme ⟶ affineLine.scheme => f ⁻¹' Set.range origin.hom)
      (?_ : (prodPres Z.source affineLine).snd.hom = (prodMap Z.map (Morphism.id affineLine)).hom ≫ (prodPres S affineLine).snd.hom)
    rw [prodMap_snd]
    exact (Category.comp_id _).symm

/-- (6.9) for a smooth proper source: `∂ [Z × 𝔾ₘ → S × 𝔾ₘ] = [Z → S]`. No hypothesis from the literature is used. -/
theorem cylinder_boundary_smoothProper (hS : TrivialAction S) {r : ℕ} {Z : Rel S} (hZ : Z.IsSmoothProper r) :
    (cylinder hS).boundary (cylinderClass S (RS.cls Z)) = RS.cls Z := by
  have hW : (Z.extProd (idRel affineLine)).IsSmoothProper (r + 1) := extProd_isSmoothProper hZ (idRel_isSmoothProper affineLine_smooth)
  have h := boundary_of_model (cylinder hS) hW {()} (fun _ => 1) (fun _ => r) (fun _ => Z) (fun _ _ => hZ) (fun _ _ => Nat.lt_succ_self r)
    (by rw [Finset.sum_singleton, one_smul, cylinder_restrict_i])
  rw [cylinder_restrict_j, Finset.sum_singleton, one_smul, ← projClass_smul_cls, Nat.add_sub_cancel_left, Nat.sub_self, projClass, zero_add, Finset.sum_range_one,
    pow_zero, one_smul] at h
  rw [cylinderClass_apply, extProd_cls, h]

/-- (6.9) for the classes of `G_n(S)`, without a hypothesis from the literature. -/
theorem cylinder_boundary_of_mem_geom (hS : TrivialAction S) {n : ℤ} {x : RS S} (hx : x ∈ geom S n) :
    (cylinder hS).boundary (cylinderClass S x) = x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨r, -, Z, hZ, rfl⟩ := hx
    exact cylinder_boundary_smoothProper hS hZ
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | neg x _ hx => rw [map_neg, map_neg, hx]

/-- (6.9): `∂ (α ⊠ [id_𝔾ₘ]) = α` for every class `α` on `S`. -/
theorem cylinder_boundary (hC : EquivariantCompactification) (hS : TrivialAction S) (x : RS S) : (cylinder hS).boundary (cylinderClass S x) = x := by
  have h : ((cylinder hS).boundaryLinear hC).comp (cylinderClass S) = LinearMap.id := by
    have h1 : AddSubgroup.closure {y : RS S | ∃ r : ℕ, ∃ q : ℤ, ∃ x ∈ {x | ∃ Y : Rel S, Y.IsSmoothProper r ∧ x = RS.cls Y},
        y = (↑(Lunit ^ q) : Rloc) • x} ≤ (((cylinder hS).boundaryLinear hC).comp (cylinderClass S)).toAddMonoidHom.eqLocus (AddMonoidHom.id (RS S)) := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨r, q, _, ⟨Y, hY, rfl⟩, rfl⟩
      change (((cylinder hS).boundaryLinear hC).comp (cylinderClass S)) _ = _
      rw [map_smul]
      exact congrArg _ (cylinder_boundary_smoothProper hS hY)
    rw [closure_zpow_smul_cls hC hS] at h1
    exact LinearMap.ext fun x => h1 (AddSubgroup.mem_top x)
  exact DFunLike.congr_fun h x

/-- `α ⊠ [id_𝔾ₘ]` lies in `G_{n+1}(S × 𝔾ₘ)` for `α` in `G_n(S)`. -/
theorem cylinderClass_mem_geom {n : ℤ} {x : RS S} (hx : x ∈ geom S n) : cylinderClass S x ∈ geom (prodObj S puncturedLine) (n + 1) :=
  extProd_mem_geom hx (cls_mem_geom (idRel_isSmoothProper puncturedLine_smooth))

/-- `G_n(S) = ∂ G_{n+1}(S × 𝔾ₘ)`: the smooth proper classes of a fixed dimension and the boundaries of the smooth proper sources of the next dimension generate the same group. The
statement holds for every integer `n`; for negative `n` both sides are zero. -/
theorem geom_eq_map_boundary (hC : EquivariantCompactification) (hS : TrivialAction S) (n : ℤ) :
    geom S n = (geom (prodObj S puncturedLine) (n + 1)).map (cylinder hS).boundary := by
  apply le_antisymm
  · intro x hx
    exact ⟨_, cylinderClass_mem_geom hx, cylinder_boundary_of_mem_geom hS hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    have h := boundary_mem_geom hC (cylinder hS) hx
    rwa [add_sub_cancel_right] at h

end MotivicDuality.Section6
