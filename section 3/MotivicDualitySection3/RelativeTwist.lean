import MotivicDualitySection3.ProductTwists
import MotivicDualitySection3.BaseSets

/-!
# The relative twisted class `T_S` (Section 3.1)

Every definable set of labelled points of the base gives, by pulling it back along structure maps, an additive map on the
Grothendieck group of varieties over the base. The points of the base with an integral extension, labelled by the residue of the
extension, give `T_S`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4

open scoped BigOperators

variable {S S' W X Y : Object} {e : ℕ} {Λ : Labels e}

/-- A closed subvariety and its open complement partition the field-valued points. -/
theorem existsUnique_scissor {Y Z : Object} (i : Morphism Y X) (j : Morphism Z X) (hi : IsClosedImmersion i.hom)
    (hj : IsOpenImmersion j.hom) (hc : Set.range j.hom = (Set.range i.hom)ᶜ) (x : X.Points VFU) :
    ∃! p : Σ b : Bool, (cond b Y Z : Object).Points VFU,
      p.2.map (match p.1 with | true => i | false => j : Morphism (cond p.1 Y Z) X) = x := by
  by_cases h : x.closedImage ∈ Set.range i.hom
  · obtain ⟨y, hy, hu⟩ := existsUnique_lift_immersion i x h
    refine ⟨⟨true, y⟩, hy, ?_⟩
    rintro ⟨b, z⟩ hz
    cases b with
    | true => rw [hu z hz]
    | false =>
      have hz' : x.closedImage ∈ Set.range j.hom := ⟨z.closedImage, congrArg (fun p : X.Points VFU => p.closedImage) hz⟩
      rw [hc] at hz'
      exact absurd h hz'
  · obtain ⟨y, hy, hu⟩ := existsUnique_lift_immersion j x (hc ▸ h)
    refine ⟨⟨false, y⟩, hy, ?_⟩
    rintro ⟨b, z⟩ hz
    cases b with
    | false => rw [hu z hz]
    | true => exact absurd ⟨z.closedImage, congrArg (fun p : X.Points VFU => p.closedImage) hz⟩ h

theorem existsUnique_lift_iso (ε : EquivariantVariety.Iso X Y) (y : Y.Points VFU) :
    ∃! x : X.Points VFU, x.map ε.toMorphism = y := by
  have : IsIso ε.toMorphism.hom := inferInstanceAs (IsIso ε.iso.hom)
  exact existsUnique_lift_immersion ε.toMorphism y ⟨ε.iso.inv y.closedImage, by
    change (ε.iso.inv ≫ ε.iso.hom) y.closedImage = _
    rw [Iso.inv_hom_id]
    rfl⟩

namespace TwistedSet

theorem pullback_pullback {Z : Object} (T : TwistedSet Z Λ) (g : Morphism Y Z) (f : Morphism X Y) :
    (T.pullback g).pullback f = T.pullback (g.comp f) := TwistedSet.ext (pull_pull _ _ _)

/-- A twisted set of the base gives an additive map on classes of varieties over the base. -/
def classHom (T : TwistedSet S Λ) : K0 S →+ KLabelledVF Λ :=
  K0.lift (fun Y => (T.pullback Y.map).cls) (by
    intro x hx
    cases hx with
    | iso X Y ε =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      have h : X.map = Y.map.comp ε.iso.toMorphism := Section3.morphism_ext ε.comm.symm
      rw [h, ← pullback_pullback]
      exact cls_pullback_of_bijective _ _ fun y _ _ => existsUnique_lift_iso ε.iso y
    | scissor X Y Z i j hi hj hc =>
      simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
      rw [(T.pullback X.map).cls_eq_sum_pullback (ι := Bool) (X := fun b => cond b Y Z)
        (fun b => match b with | true => i | false => j) (fun x _ _ => existsUnique_scissor i j hi hj hc x),
        Fintype.sum_bool]
      simp only [pullback_pullback]
    | linear Y N r ρ P P' c c' =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      rw [← pullback_pullback, ← pullback_pullback]
      exact cls_pullback_linear _ N r ρ c c')

@[simp] theorem classHom_cls (T : TwistedSet S Λ) (Y : Rel S) : T.classHom (K0.cls Y) = (T.pullback Y.map).cls :=
  K0.lift_cls _ _ Y

end TwistedSet

/-- The class `T_S(Y)` of the points of the twist of `Y` over integral points of the base, with their residue labels in `S`. -/
def relTwist (hS : TrivialAction S) (c : ResidueChart S) : K0 S →+ KVF S c where
  toFun x j := (baseSet hS c j).classHom x
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem relTwist_apply (hS : TrivialAction S) (c : ResidueChart S) (x : K0 S) (j : c.pres.index) :
    relTwist hS c x j = (baseSet hS c j).classHom x := rfl

theorem relTwist_cls (hS : TrivialAction S) (c : ResidueChart S) (Y : Rel S) (j : c.pres.index) :
    relTwist hS c (K0.cls Y) j = ((baseSet hS c j).pullback Y.map).cls :=
  TwistedSet.classHom_cls _ Y

/-- The points of `T_S(Y)`: the image in the base has an integral extension, and the label is the residue of the extension.
The condition is on the base; the points of the source need not be integral. -/
theorem mem_relTwist_iff (hS : TrivialAction S) (c : ResidueChart S) (Y : Rel S) (j : c.pres.index)
    (y : Y.source.Points VFU) (ρ : Fin (c.dim j) → RV0U) :
    (y, ρ) ∈ ((baseSet hS c j).pullback Y.map).graph ↔
      ∃ w : S.Points 𝒪U, w.baseChange ambientIntegralInclusion = y.map Y.map ∧ IsLabel c j w ρ := Iff.rfl

end MotivicDuality.Section3
