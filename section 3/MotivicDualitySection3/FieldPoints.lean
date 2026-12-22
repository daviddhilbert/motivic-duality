import MotivicDualitySection2.TwistedPoints
import MotivicDualitySection2.Pullback
import MotivicDualitySection2.ProductObjects
import FubiniTheorems.Decomposition.ReducedImmersionLifts
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Points of immersed subvarieties, fibre products and proper maps (Section 3.1)

Points over a field and over a valuation ring, for the operations that are used on twisted points.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

attribute [local instance] Object.reduced

variable {X Y Z B C P U V W : Object}

section Rings

variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem morphism_ext {f g : Morphism X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

theorem points_map_injective (i : Morphism X Y) [Mono i.hom] :
    Function.Injective (fun x : X.Points R => x.map i) := by
  intro x y h
  apply Object.Points.ext
  exact (cancel_mono i.hom).mp (congrArg Object.Points.hom h)

theorem closedImage_map [IsLocalRing R] (x : X.Points R) (g : Morphism X Y) :
    (x.map g).closedImage = g.hom x.closedImage := rfl

/-- A point of the target of an open immersion lifts when its closed image does. -/
theorem exists_lift_openImmersion [IsLocalRing R] (i : Morphism X Y) [IsOpenImmersion i.hom]
    (y : Y.Points R) (h : y.closedImage ∈ Set.range i.hom) : ∃ x : X.Points R, x.map i = y := by
  have hr : Set.range y.hom ⊆ Set.range i.hom := by
    have hU : y.hom ⁻¹ᵁ i.hom.opensRange = ⊤ :=
      IsLocalRing.closed_point_mem_iff.mp h
    rintro _ ⟨a, rfl⟩
    have : a ∈ y.hom ⁻¹ᵁ i.hom.opensRange := hU ▸ trivial
    simpa using this
  refine ⟨⟨IsOpenImmersion.lift i.hom y.hom hr, ?_⟩, ?_⟩
  · rw [← i.overC, IsOpenImmersion.lift_fac_assoc, y.overC]
  · exact Object.Points.ext (IsOpenImmersion.lift_fac _ _ _)

/-- Points of a fibre product with values in a reduced ring. -/
theorem existsUnique_pullbackPoint [IsReduced R] (f : Morphism Y B) (g : Morphism C B)
    (y : Y.Points R) (c : C.Points R) (h : y.map f = c.map g) :
    ∃! w : (pullbackObject f g).Points R, w.map (pullbackFst f g) = y ∧ w.map (pullbackSnd f g) = c := by
  have : IsReduced (CommRingCat.of R) := inferInstanceAs (IsReduced R)
  have hs : AlgebraicGeometry.IsReduced (Spec (.of R)) := inferInstance
  have hc : y.hom ≫ f.hom = c.hom ≫ g.hom := congrArg Object.Points.hom h
  let w : Spec (.of R) ⟶ (pullbackObject f g).scheme := reducedPullbackLift f.hom g.hom y.hom c.hom hc
  have hw1 : w ≫ (pullbackFst f g).hom = y.hom := reducedPullbackLift_fst _ _ _ _ _
  have hw2 : w ≫ (pullbackSnd f g).hom = c.hom := reducedPullbackLift_snd _ _ _ _ _
  refine ⟨⟨w, ?_⟩, ⟨Object.Points.ext hw1, Object.Points.ext hw2⟩, ?_⟩
  · rw [← (pullbackFst f g).overC, ← Category.assoc, hw1, y.overC]
  · rintro v ⟨hv1, hv2⟩
    apply Object.Points.ext
    apply pullback_hom_ext f g
    · exact (congrArg Object.Points.hom hv1).trans hw1.symm
    · exact (congrArg Object.Points.hom hv2).trans hw2.symm

/-- Points of a product with values in a reduced ring. -/
theorem existsUnique_productPoint [IsReduced R] (c : ProductPresentation P X Y)
    (x : X.Points R) (y : Y.Points R) :
    ∃! w : P.Points R, w.map c.fst = x ∧ w.map c.snd = y := by
  have : IsReduced (CommRingCat.of R) := inferInstanceAs (IsReduced R)
  have hs : AlgebraicGeometry.IsReduced (Spec (.of R)) := inferInstance
  have hc : x.hom ≫ X.toC = y.hom ≫ Y.toC := x.overC.trans y.overC.symm
  let v := reducedPullbackLift X.toC Y.toC x.hom y.hom hc
  let w : Spec (.of R) ⟶ P.scheme := v ≫ c.iso.inv
  have hw1 : w ≫ c.fst.hom = x.hom := by
    change (v ≫ c.iso.inv) ≫ c.iso.hom ≫ reducedPullbackFst X.toC Y.toC = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact reducedPullbackLift_fst _ _ _ _ _
  have hw2 : w ≫ c.snd.hom = y.hom := by
    change (v ≫ c.iso.inv) ≫ c.iso.hom ≫ reducedPullbackSnd X.toC Y.toC = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact reducedPullbackLift_snd _ _ _ _ _
  refine ⟨⟨w, ?_⟩, ⟨Object.Points.ext hw1, Object.Points.ext hw2⟩, ?_⟩
  · rw [← c.fst.overC, ← Category.assoc, hw1, x.overC]
  · rintro u ⟨hu1, hu2⟩
    apply Object.Points.ext
    apply c.hom_ext
    · exact (congrArg Object.Points.hom hu1).trans hw1.symm
    · exact (congrArg Object.Points.hom hu2).trans hw2.symm

end Rings

/-- A field-valued point lies in an immersed subvariety when its image does. -/
theorem existsUnique_lift_immersion {K : Type} [Field K] [Algebra ℂ K] (i : Morphism X Y)
    [IsImmersion i.hom] (y : Y.Points K) (h : y.closedImage ∈ Set.range i.hom) :
    ∃! x : X.Points K, x.map i = y := by
  have hs : AlgebraicGeometry.IsReduced (Spec (.of K)) := inferInstance
  have hr : Set.range y.hom ⊆ Set.range i.hom := by
    rintro _ ⟨a, rfl⟩
    have ha : a = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    exact ha ▸ h
  have hf := reducedImmersionLift_fac i.hom y.hom hr
  refine ⟨⟨reducedImmersionLift i.hom y.hom hr, ?_⟩, Object.Points.ext hf, ?_⟩
  · rw [← i.overC, ← Category.assoc, hf, y.overC]
  · intro x hx
    exact points_map_injective i (hx.trans (Object.Points.ext hf).symm)

theorem affineHom_of_isAffine (f : Morphism U Y) [IsAffine U.scheme] : IsAffineHom f.hom := by
  have : IsSeparated Y.toC := Y.separated
  have : IsAffineHom (f.hom ≫ Y.toC) := by rw [f.overC]; infer_instance
  exact MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated) f.hom Y.toC Y.separated this

/-- The fibre product of two affine varieties over a variety is affine. -/
theorem isAffine_pullbackObject (f : Morphism U Y) (g : Morphism V Y) [IsAffine U.scheme]
    [IsAffine V.scheme] : IsAffine (pullbackObject f g).scheme := by
  have := affineHom_of_isAffine f
  have := schemeReductionMap_isClosedImmersion (Limits.pullback f.hom g.hom)
  exact isAffine_of_isAffineHom (schemeReductionMap (Limits.pullback f.hom g.hom))

/-- The valuative criterion: an integral point of the base of a proper map lifts along a given field-valued point. -/
theorem existsUnique_integralLift_proper (p : Morphism Y B) [IsProper p.hom] (y : Y.Points VFU)
    (w : B.Points 𝒪U) (h : w.baseChange ambientIntegralInclusion = y.map p) :
    ∃! x : Y.Points 𝒪U, x.baseChange ambientIntegralInclusion = y ∧ x.map p = w := by
  let q : ValuativeCommSq p.hom :=
    { R := 𝒪U
      K := VFU
      i₁ := y.hom
      i₂ := w.hom
      commSq := ⟨(congrArg Object.Points.hom h).symm⟩ }
  have hv : ValuativeCriterion p.hom := by
    have h : IsProper p.hom := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  obtain ⟨hq⟩ := hv q
  let l : q.commSq.LiftStruct := hq.default
  have hl1 : Spec.map (CommRingCat.ofHom (algebraMap 𝒪U VFU)) ≫ l.l = y.hom := l.fac_left
  have hl2 : l.l ≫ p.hom = w.hom := l.fac_right
  refine ⟨⟨l.l, ?_⟩, ⟨Object.Points.ext hl1, Object.Points.ext hl2⟩, ?_⟩
  · rw [← p.overC, ← Category.assoc, hl2, w.overC]
  · rintro x ⟨hx1, hx2⟩
    let m : q.commSq.LiftStruct :=
      ⟨x.hom, congrArg Object.Points.hom hx1, congrArg Object.Points.hom hx2⟩
    exact Object.Points.ext (congrArg CommSq.LiftStruct.l (hq.uniq m))

end MotivicDuality.Section3
