import MotivicDualitySection3.FieldPoints
import MotivicDualitySection2.BaseClasses
import MotivicDualitySection2.SmoothTubeDecomposition

/-!
# Residue labels of integral points (Section 3.1)

The label of an integral point of the base is determined by its residue point. This describes how labels transform under
morphisms of the base, under restriction to a subvariety, and for products.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section6 (rv_eq_iff_value_close)
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4

attribute [local instance] chartAlgebra Object.reduced

/-- The residue field of the ambient valuation ring. -/
abbrev KU : Type := IsLocalRing.ResidueField 𝒪U

variable {S T C : Object} {e e' : ℕ}

/-- A lift of a residue class, equal to zero for the zero class. -/
def residueRep (a : KU) : 𝒪U := if a = 0 then 0 else (IsLocalRing.residue_surjective a).choose

theorem residue_residueRep (a : KU) : IsLocalRing.residue 𝒪U (residueRep a) = a := by
  unfold residueRep
  split_ifs with h
  · rw [map_zero, h]
  · exact (IsLocalRing.residue_surjective a).choose_spec

/-- The leading terms of a tuple of residue classes. -/
def resRV (b : Fin e → KU) : Fin e → RV0U := fun l => rv 𝕌 ((residueRep (b l) : 𝒪U) : VFU)

theorem rv_eq_of_residue_eq {a b : 𝒪U} (ha : IsUnit a) (h : IsLocalRing.residue 𝒪U a = IsLocalRing.residue 𝒪U b) :
    rv 𝕌 (a : VFU) = rv 𝕌 (b : VFU) := by
  have hu : Values.vfValueHom (a : VFU) = 1 := (isUnit_𝒪U_iff _).mp ha
  have hn : (a : VFU) ≠ 0 := fun h0 => ha.ne_zero (Subtype.ext h0)
  refine ((rv_eq_iff_value_close hn).mpr ?_).symm
  change Values.vfValueHom (a : VFU) < Values.vfValueHom ((b : VFU) - (a : VFU))
  rw [hu]
  refine (mem_maximalIdeal_𝒪U_iff (b - a)).mp ((IsLocalRing.residue_eq_zero_iff _).mp ?_)
  rw [map_sub, h, sub_self]

theorem residue_eq_of_rv_eq {a b : 𝒪U} (ha : IsUnit a) (h : rv 𝕌 (a : VFU) = rv 𝕌 (b : VFU)) :
    IsLocalRing.residue 𝒪U a = IsLocalRing.residue 𝒪U b := by
  have hu : Values.vfValueHom (a : VFU) = 1 := (isUnit_𝒪U_iff _).mp ha
  have hn : (a : VFU) ≠ 0 := fun h0 => ha.ne_zero (Subtype.ext h0)
  have hv := (rv_eq_iff_value_close hn).mp h.symm
  change Values.vfValueHom (a : VFU) < Values.vfValueHom ((b : VFU) - (a : VFU)) at hv
  rw [hu] at hv
  have hz := (IsLocalRing.residue_eq_zero_iff _).mpr ((mem_maximalIdeal_𝒪U_iff (b - a)).mpr hv)
  rw [map_sub, sub_eq_zero] at hz
  exact hz.symm

theorem isUnit_of_residue_ne_zero {a : 𝒪U} (h : IsLocalRing.residue 𝒪U a ≠ 0) : IsUnit a := by
  by_contra hn
  exact h ((IsLocalRing.residue_eq_zero_iff _).mpr hn)

theorem resRV_residue (a : Fin e → 𝒪U) (ha : ∀ l, IsUnit (a l)) :
    resRV (fun l => IsLocalRing.residue 𝒪U (a l)) = fun l => rv 𝕌 ((a l : 𝒪U) : VFU) :=
  funext fun l => (rv_eq_of_residue_eq (ha l) (residue_residueRep _).symm).symm

theorem resRV_injective {a b : Fin e → KU} (ha : ∀ l, a l ≠ 0) (h : resRV a = resRV b) : a = b := by
  funext l
  have hu : IsUnit (residueRep (a l)) := isUnit_of_residue_ne_zero (by rw [residue_residueRep]; exact ha l)
  have := residue_eq_of_rv_eq hu (congrFun h l)
  rwa [residue_residueRep, residue_residueRep] at this

theorem resRV_append (a : Fin e → KU) (b : Fin e' → KU) :
    resRV (Fin.append a b) = Fin.append (resRV a) (resRV b) := by
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp only [resRV, Fin.append_left]
  · simp only [resRV, Fin.append_right]

/-- The coordinates of a residue point of the torus locus do not vanish. -/
theorem coords_ne_zero (z : (labelSpace e).Points KU) (hz : z.closedImage ∈ torusLocus e) (l : Fin e) :
    labelSpaceCoords z l ≠ 0 := by
  have h := (labelSpace_closedImage_mem_basicOpen_iff z (MvPolynomial.X l)).mp (Set.mem_iInter.mp hz l)
  simpa only [MvPolynomial.aeval_X] using h.ne_zero

/-- A residue point lies over a constructible set exactly when its leading terms are ambient points of the set. -/
theorem resRV_mem_resPoints_iff (C : Set (labelSpace e).scheme) (hC : Topology.IsConstructible C) (hT : C ⊆ torusLocus e)
    (z : (labelSpace e).Points KU) (hz : ∀ l, labelSpaceCoords z l ≠ 0) :
    resRV (labelSpaceCoords z) ∈ (resPoints C hC hT).carrier ↔ z.closedImage ∈ C := by
  let x : (labelSpace e).Points 𝒪U := labelSpacePoint fun l => residueRep (labelSpaceCoords z l)
  have hx : reduceLocalPoint x = z := by
    rw [← labelSpacePoint_coords (reduceLocalPoint x), ← labelSpacePoint_coords z]
    refine congrArg labelSpacePoint ?_
    change labelSpaceCoords (x.baseChange _) = _
    rw [labelSpaceCoords_baseChange]
    funext l
    change IsLocalRing.residue 𝒪U (labelSpaceCoords x l) = _
    rw [labelSpaceCoords_point, residue_residueRep]
  have hu (l : Fin e) : IsUnit (labelSpaceCoords x l) := by
    rw [labelSpaceCoords_point]
    exact isUnit_of_residue_ne_zero (by rw [residue_residueRep]; exact hz l)
  have h := mem_resPoints_iff_closedImage C hC hT x hu
  rw [labelSpaceCoords_point] at h
  refine h.trans ?_
  rw [← reduceLocalPoint_closedImage x, hx]

theorem labelSpacePoint_append_left {R : Type} [CommRing R] [Algebra ℂ R] (u : Fin e → R) (v : Fin e' → R) :
    (labelSpacePoint (Fin.append u v)).hom ≫ (rationalAffineLeft (fun _ : Fin e => 0) (fun _ : Fin e' => 0)).hom =
      (labelSpacePoint u).hom := by
  rw [labelSpacePoint_hom]
  change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (Fin.append u v)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Fin.castAdd e')).toRingHom) = _
  rw [← specMapAlgHom_comp, labelSpacePoint_hom]
  apply congrArg (fun h : MvPolynomial _ ℂ →ₐ[ℂ] R => Spec.map (CommRingCat.ofHom h.toRingHom))
  ext l
  simp

theorem labelSpacePoint_append_right {R : Type} [CommRing R] [Algebra ℂ R] (u : Fin e → R) (v : Fin e' → R) :
    (labelSpacePoint (Fin.append u v)).hom ≫ (rationalAffineRight (fun _ : Fin e => 0) (fun _ : Fin e' => 0)).hom =
      (labelSpacePoint v).hom := by
  rw [labelSpacePoint_hom]
  change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (Fin.append u v)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Fin.natAdd e)).toRingHom) = _
  rw [← specMapAlgHom_comp, labelSpacePoint_hom]
  apply congrArg (fun h : MvPolynomial _ ℂ →ₐ[ℂ] R => Spec.map (CommRingCat.ofHom h.toRingHom))
  ext l
  simp

/-- The point with concatenated coordinates is the pair of the two points. -/
theorem labelSpacePoint_append_pair {W : Object} {R : Type} [CommRing R] [Algebra ℂ R] (a : Morphism W (labelSpace e))
    (b : Morphism W (labelSpace e')) (v : W.Points R) :
    (labelSpacePoint (Fin.append (labelSpaceCoords (v.map a)) (labelSpaceCoords (v.map b)))).hom =
      v.hom ≫ rationalAffinePairMap (fun _ => 0) (fun _ => 0) a b := by
  have h1 : (v.hom ≫ rationalAffinePairMap (fun _ => 0) (fun _ => 0) a b) ≫
      (rationalAffineLeft (fun _ : Fin e => 0) (fun _ : Fin e' => 0)).hom = (v.map a).hom :=
    (Category.assoc _ _ _).trans (congrArg (v.hom ≫ ·) (rationalAffinePairMap_fst (fun _ => 0) (fun _ => 0) a b))
  have h2 : (v.hom ≫ rationalAffinePairMap (fun _ => 0) (fun _ => 0) a b) ≫
      (rationalAffineRight (fun _ : Fin e => 0) (fun _ : Fin e' => 0)).hom = (v.map b).hom :=
    (Category.assoc _ _ _).trans (congrArg (v.hom ≫ ·) (rationalAffinePairMap_snd (fun _ => 0) (fun _ => 0) a b))
  apply rationalAffine_product_hom_ext (fun _ : Fin e => (0 : ℚ)) (fun _ : Fin e' => (0 : ℚ))
  · exact (labelSpacePoint_append_left _ _).trans
      ((congrArg Object.Points.hom (labelSpacePoint_coords (v.map a))).trans h1.symm)
  · exact (labelSpacePoint_append_right _ _).trans
      ((congrArg Object.Points.hom (labelSpacePoint_coords (v.map b))).trans h2.symm)

open private residueGraphPiece from MotivicDualitySection2.ResiduePoints

/-- The definable label map of a piecewise morphism on residue points. -/
theorem resMap_resRV {D : Set (labelSpace e).scheme} {D' : Set (labelSpace e').scheme}
    (hD : Topology.IsConstructible D) (hDT : D ⊆ torusLocus e) (hD' : Topology.IsConstructible D') (hDT' : D' ⊆ torusLocus e')
    (g : PiecewiseMorphism (labelSpace e) (labelSpace e') D) (hg : ∀ x : D, g.pointMap x ∈ D') (p : g.index)
    (v : (g.piece p).Points KU) (h : resRV (labelSpaceCoords (v.map (g.inclusion p))) ∈ (resPoints D hD hDT).carrier) :
    (resMap hD hDT hD' hDT' g hg ⟨_, h⟩).val = resRV (labelSpaceCoords (v.map (g.map p))) := by
  rw [resMap_graph_iff]
  change Fin.append (resRV _) (resRV _) ∈ _
  rw [← resRV_append]
  have hL : (v.map (g.inclusion p)).closedImage ∈ D := g.contained p ⟨v.closedImage, rfl⟩
  have hR : (v.map (g.map p)).closedImage ∈ D' := by
    have h0 := hg ⟨_, hL⟩
    rwa [show g.pointMap ⟨_, hL⟩ = (g.map p).hom v.closedImage from g.pointMap_inclusion p v.closedImage] at h0
  have hc := labelSpaceCoords_point (Fin.append (labelSpaceCoords (v.map (g.inclusion p)))
    (labelSpaceCoords (v.map (g.map p))))
  rw [← hc]
  refine (resRV_mem_resPoints_iff _ _ _ _ ?_).mpr ?_
  · intro l
    rw [hc]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [Fin.append_left]
      exact coords_ne_zero _ (hDT hL) l
    · rw [Fin.append_right]
      exact coords_ne_zero _ (hDT' hR) l
  · have h0 := labelSpacePoint_append_pair (g.inclusion p) (g.map p) v
    exact Set.mem_iUnion.mpr ⟨p, v.closedImage,
      (congrArg (fun f : Spec (CommRingCat.of KU) ⟶ (labelSpace (e + e')).scheme =>
        f (IsLocalRing.closedPoint KU)) h0).symm⟩

end MotivicDuality.Section3
