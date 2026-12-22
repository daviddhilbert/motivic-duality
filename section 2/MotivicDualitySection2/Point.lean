import MotivicDualitySection2.Localized

/-!
# The coefficient ring as the group over a point

The relative group over a point is the modified Grothendieck ring of the library, and `RS pt` is `R`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

/-- The point. -/
def pt : Object := affineObject ℂ 1 1

theorem pt_toC : pt.toC = 𝟙 _ := Spec.map_id _

instance : IsIso pt.toC := by rw [pt_toC]; infer_instance

theorem pt_trivial : TrivialAction pt := by
  intro η
  change (algebraSpecAction (1 : rootsOfUnity ((1 : ℕ+) : ℕ) ℂ →* (ℂ ≃ₐ[ℂ] ℂ))) (finiteRootProjection 1 η) = 1
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  exact Spec.map_id _

/-- A variety as an object over the point. -/
def Rel.toPt (W : Object) : Rel pt where
  source := W
  map :=
    { hom := W.toC
      overC := by rw [pt_toC]; exact Category.comp_id _
      equivariant := fun η => by
        rw [W.overC, pt_trivial]
        exact (Category.comp_id _).symm }

theorem Rel.eq_toPt (X : Rel pt) : X = Rel.toPt X.source := by
  obtain ⟨W, f, hf, hf'⟩ := X
  have h : f = W.toC := by rw [← hf, pt_toC]; exact (Category.comp_id _).symm
  subst h
  rfl

/-- The product with a point is the first factor. -/
theorem fst_isIso_of_unit {P X Y : Object} (c : ProductPresentation P X Y) (h : IsIso Y.toC) :
    IsIso c.fst.hom := by
  have := h
  have := X.reduced
  let a : X.scheme ⟶ Y.scheme := X.toC ≫ inv Y.toC
  have ha : 𝟙 X.scheme ≫ X.toC = a ≫ Y.toC := by
    dsimp only [a]
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  let u : X.scheme ⟶ P.scheme := reducedPullbackLift X.toC Y.toC (𝟙 X.scheme) a ha ≫ c.iso.inv
  have hu_snd : u ≫ c.snd.hom = a := by
    dsimp only [u, ProductPresentation.snd]
    simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_snd]
  have hu_fst : u ≫ c.fst.hom = 𝟙 X.scheme := by
    dsimp only [u, ProductPresentation.fst]
    simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_fst]
  refine ⟨u, ?_, hu_fst⟩
  apply c.hom_ext
  · rw [Category.assoc, hu_fst, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, hu_snd, Category.id_comp]
    dsimp only [a]
    rw [← Category.assoc, c.fst.overC, ← c.snd.overC, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]

namespace K0

theorem ringClass_iso {X Y : Object} (e : Iso X Y) : ringClass X = ringClass Y :=
  congrArg (Ideal.Quotient.mk linearActionIdeal) (objectClass_iso e)

theorem ringClass_product {P X Y : Object} (c : ProductPresentation P X Y) :
    ringClass P = ringClass X * ringClass Y :=
  (congrArg _ (objectClass_product P X Y c)).trans (map_mul _ _ _)

theorem ringClass_linear (N : ℕ+) (r : ℕ) (ρ : LinearRep N r) :
    ringClass (finiteLinearAffineObject N ρ) = ringClass (finiteLinearAffineObject N (1 : LinearRep N r)) :=
  Ideal.Quotient.eq.mpr (finite_linear_difference_mem N ρ)

/-- The class of the source, on the group over a point. -/
def ptRing : K0 pt →+ ModifiedRing := lift (fun X => ringClass X.source) (by
  intro x hx
  cases hx with
  | iso X Y e =>
    rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    exact ringClass_iso e.iso
  | scissor X Y Z i j hi hj hc =>
    rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
      FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
    exact (congrArg _ (objectClass_scissor X.source Y Z i j hi hj hc)).trans (map_add _ _ _)
  | linear Y N r ρ P P' c c' =>
    rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
    exact (ringClass_product c).trans ((congrArg (· * _) (ringClass_linear N r ρ)).trans
      (ringClass_product c').symm))

theorem ptRing_cls (X : Rel pt) : ptRing (cls X) = ringClass X.source := lift_cls _ _ X

/-- The class of a variety is its class in the ring times the class of the point. -/
theorem cls_toPt (W : Object) : cls (Rel.toPt W) = ringClass W • cls (Rel.toPt pt) := by
  rw [ringClass_smul_cls]
  have := fst_isIso_of_unit (prodPres W pt) inferInstance
  symm
  refine cls_iso ⟨⟨asIso (prodPres W pt).fst.hom, (prodPres W pt).fst.overC,
    (prodPres W pt).fst.equivariant⟩, ?_⟩
  change (prodPres W pt).fst.hom ≫ W.toC = (prodPres W pt).snd.hom ≫ pt.toC
  rw [(prodPres W pt).fst.overC, (prodPres W pt).snd.overC]

theorem ptRing_smul (r : ModifiedRing) (x : K0 pt) : ptRing (r • x) = r * ptRing x := by
  induction r using ring_induction generalizing x with
  | hc W =>
    induction x using induction_on with
    | hc X =>
      rw [ringClass_smul_cls, ptRing_cls, ptRing_cls]
      exact ringClass_product (prodPres W X.source)
    | hz => simp
    | ha x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
    | hn x hx => rw [smul_neg, map_neg, hx, map_neg, mul_neg]
  | h1 => rw [one_smul, one_mul]
  | ha r s hr hs => rw [add_smul, map_add, hr, hs, add_mul]
  | hn r hr => rw [neg_smul, map_neg, hr, neg_mul]
  | hm r s hr hs => rw [mul_smul, hr, hs, mul_assoc]

theorem ptRing_pt : ptRing (cls (Rel.toPt pt)) = 1 := by
  rw [ptRing_cls]
  exact (congrArg _ (objectClass_unit pt inferInstance)).trans (map_one _)

theorem ptRing_smul_pt (x : K0 pt) : ptRing x • cls (Rel.toPt pt) = x := by
  induction x using induction_on with
  | hc X => rw [ptRing_cls, ← cls_toPt, ← Rel.eq_toPt]
  | hz => rw [map_zero, zero_smul]
  | ha x y hx hy => rw [map_add, add_smul, hx, hy]
  | hn x hx => rw [map_neg, neg_smul, hx]

/-- The group over a point is the modified Grothendieck ring. -/
def ptEquiv : K0 pt ≃ₗ[ModifiedRing] ModifiedRing where
  toFun := ptRing
  map_add' := map_add _
  map_smul' r x := ptRing_smul r x
  invFun r := r • cls (Rel.toPt pt)
  left_inv := ptRing_smul_pt
  right_inv r := by rw [ptRing_smul, ptRing_pt, mul_one]

end K0

end MotivicDuality.Section2
