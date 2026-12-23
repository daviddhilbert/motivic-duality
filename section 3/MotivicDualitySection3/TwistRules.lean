import MotivicDualitySection3.Duality
import MotivicDualitySection2.AffineBundles

/-!
# Rules for the twist of a variety (the canonical twist and Lemma 3.1)

The class of the twist is additive for invariant closed subsets and their complements, multiplicative for products, and multiplied by
a power of the class of the valued field for equivariant affine bundles. The twist of a cyclic cover is computed in coordinates.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.Closed (ambient)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4

variable {X Y Z E : Object}

/-- The class of the twist is the value of the ring homomorphism on the class over the point. -/
theorem twist_eq_twistHom_ptEquiv (W : Object) : twist W = twistHom (K0.ptEquiv (K0.cls (Rel.toPt W))) := by
  have h : K0.ptEquiv (K0.cls (Rel.toPt W)) = K0.ringClass W := K0.ptRing_cls _
  rw [h, twistHom_ringClass]

/-- Isomorphic varieties with action have twists of the same class. -/
theorem twist_iso (e : EquivariantVariety.Iso X Y) : twist X = twist Y := by
  rw [← twistHom_ringClass, ← twistHom_ringClass]
  exact congrArg twistHom (congrArg (Ideal.Quotient.mk linearActionIdeal) (objectClass_iso e))

theorem toPt_unique {W : Object} (f g : Morphism W pt) : f = g := by
  apply morphism_ext
  apply (cancel_mono pt.toC).mp
  rw [f.overC, g.overC]

/-- An invariant closed subset and its complement contribute the sum of their twists. -/
theorem twist_scissor (i : Morphism Y X) (j : Morphism Z X) (hi : IsClosedImmersion i.hom) (hj : IsOpenImmersion j.hom)
    (hc : Set.range j.hom = (Set.range i.hom)ᶜ) : twist X = twist Y + twist Z := by
  have h := K0.cls_scissor (Rel.toPt X) Y Z i j hi hj hc
  have h1 : (⟨Y, (Rel.toPt X).map.comp i⟩ : Rel pt) = Rel.toPt Y :=
    congrArg (fun f => (⟨Y, f⟩ : Rel pt)) (toPt_unique ((Rel.toPt X).map.comp i) (Rel.toPt Y).map)
  have h2 : (⟨Z, (Rel.toPt X).map.comp j⟩ : Rel pt) = Rel.toPt Z :=
    congrArg (fun f => (⟨Z, f⟩ : Rel pt)) (toPt_unique ((Rel.toPt X).map.comp j) (Rel.toPt Z).map)
  rw [h1, h2] at h
  rw [twist_eq_twistHom_ptEquiv X, h, map_add, map_add, ← twist_eq_twistHom_ptEquiv, ← twist_eq_twistHom_ptEquiv]

/-- The twist of a product is the product of the twists. -/
theorem twist_product (P : ProductPresentation Z X Y) : twist Z = twist X * twist Y := by
  rw [← twistHom_ringClass, K0.ringClass_product P, map_mul, twistHom_ringClass, twistHom_ringClass]

/-- The valued field as an object of dimension one. -/
def vfLine : VFStarObject S_base where
  vfArity := 1
  rvArity := 0
  domain := GammaGroundDefSet.univ ambient.hc S_base (rawMixedSpace (M := 𝕌) 1 0)
  finite _ := Set.Subsingleton.finite fun _ _ _ _ => funext fun i => i.elim0

/-- The twist of the affine line is the valued field. -/
theorem twistHom_affineLine : twistHom modifiedAffineLineClass = vfClass vfLine := by
  have : IsClosedImmersion (Morphism.id (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ)))).hom :=
    inferInstanceAs (IsClosedImmersion (𝟙 _))
  have h := twist_eq_twistedSet (Morphism.id (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ)))) 1 0 (fun _ => by simp)
  refine (twistHom_ringClass _).trans (h.trans (vfClass_eq_of_carrier ?_))
  refine Set.eq_univ_of_forall fun z => ?_
  change z.1 ∈ twistedSet _ 1 0
  rw [twistedSet_zero]
  exact ⟨(affinePointsEquiv _ VFU).symm z.1, (affinePointsEquiv _ VFU).apply_symm_apply z.1⟩

/-- (3.7): the geometric volume of the valued field is the inverse of the Lefschetz class. The class of the valued field is the twist of the
affine line by `twistHom_affineLine`. -/
theorem vol_g_vfLine : vol_g (vfClass vfLine) = ↑(Lunit⁻¹) := by
  rw [← twistHom_affineLine, ← dualityHom_apply, dualityHom_affineLine]

/-- The bounded volume of the valued field is the Lefschetz class. -/
theorem vol_b_vfLine : vol_b (vfClass vfLine) = modifiedAffineLineClass := by
  have hb (W : Object) (n : ℕ) [SmoothOfRelativeDimension n W.toC] [IsProper W.toC] :
      vol_b (twistHom (K0.ringClass W)) = K0.ringClass W := by
    let π : Morphism W pt := (Rel.toPt W).map
    have hp : IsProper π.hom := by
      have h : π.hom = W.toC ≫ inv pt.toC := by rw [← π.overC, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [h]
      infer_instance
    have hr : K0.ptEquiv (K0.cls (Rel.toPt W)) = K0.ringClass W := K0.ptRing_cls _
    have h := congrArg K0.ptEquiv (volB_relTwist_proper π ResidueChart.point pt_trivial n)
    rw [volB_point] at h
    rw [← hr, twistHom_apply, LinearEquiv.symm_apply_apply]
    exact h
  obtain ⟨W, _, h1, h2, hW⟩ := exists_projectiveSpace 1
  have h := hb W 1
  rw [hW, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, map_add, map_one, map_add, map_one] at h
  rw [← twistHom_affineLine]
  exact add_left_cancel h

/-- An equivariant affine bundle of rank `r` with affine-linear action multiplies the class of the twist by the `r`-th power of the
class of the valued field. -/
theorem twist_affineBundle {r : ℕ} {π : Morphism E Y} (B : EquivariantAffineBundle π r) :
    twist E = vfClass vfLine ^ r * twist Y := by
  have h := K0.cls_affineBundle B (Rel.toPt Y).map
  have h1 : (⟨E, (Rel.toPt Y).map.comp π⟩ : Rel pt) = Rel.toPt E :=
    congrArg (fun f => (⟨E, f⟩ : Rel pt)) (toPt_unique ((Rel.toPt Y).map.comp π) (Rel.toPt E).map)
  rw [h1] at h
  rw [twist_eq_twistHom_ptEquiv E, h]
  change twistHom (K0.ptEquiv (modifiedAffineLineClass ^ r • K0.cls (Rel.toPt Y))) = _
  rw [map_smul, smul_eq_mul, map_mul, map_pow, twistHom_affineLine, ← twist_eq_twistHom_ptEquiv]

/-- An equivariant affine bundle of rank `r` over a variety over `S` multiplies the relative class, with its labels, by the `r`-th power of
the class of the valued field. -/
theorem relTwist_affineBundle {S : Object} (hS : TrivialAction S) (c : ResidueChart S) {r : ℕ} {π : Morphism E Y}
    (B : EquivariantAffineBundle π r) (p : Morphism Y S) :
    relTwist hS c (K0.cls ⟨E, p.comp π⟩) = KVF.smul c (vfClass vfLine ^ r) (relTwist hS c (K0.cls ⟨Y, p⟩)) := by
  have h : relTwist hS c (K0.cls ⟨E, p.comp π⟩) = relTwist hS c (modifiedAffineLineClass ^ r • K0.cls ⟨Y, p⟩) :=
    congrArg (relTwist hS c) (K0.cls_affineBundle B p)
  rw [h, relTwist_smul, map_pow, twistHom_affineLine]

/-- The external scalar of an equivariant affine bundle of rank `r` under the relative duality map is `Vol_g(VF) ^ r`. -/
theorem relDuality_affineBundle {S : Object} (hS : TrivialAction S) {r : ℕ} {π : Morphism E Y}
    (B : EquivariantAffineBundle π r) (p : Morphism Y S) :
    relDuality hS (RS.cls ⟨E, p.comp π⟩) = vol_g (vfClass vfLine) ^ r • relDuality hS (RS.cls ⟨Y, p⟩) := by
  have h1 := relDuality_ofK0 hS (someChart hS) (K0.cls ⟨E, p.comp π⟩)
  have h2 := relDuality_ofK0 hS (someChart hS) (K0.cls ⟨Y, p⟩)
  rw [relTwist_affineBundle hS _ B p, volG_smul, map_pow, ← h2] at h1
  exact h1

/-- The points of the twist in the example of a cyclic cover: `Y` is given by `z ^ m = h u` over a set `A` of points `u`, with `ζ` acting
by `z ↦ ζ z`, and its twist is given by `w ^ m = t h u` over the same set. -/
theorem twistedSet_cyclicCover {k : ℕ} (m : ℕ+) (h : MvPolynomial (Fin k) ℂ) (A : Set (Fin k → VFU))
    (f : Morphism Y (rationalAffineObject (Fin.cons (1 / ((m : ℕ) : ℚ)) 0 : Fin (k + 1) → ℚ)))
    (hY : embeddedPoints f VFU = {y | y ∘ Fin.succ ∈ A ∧ y 0 ^ (m : ℕ) = MvPolynomial.aeval (y ∘ Fin.succ) h}) :
    twistedSet f m (Fin.cons 1 0) =
      {w | w ∘ Fin.succ ∈ A ∧ w 0 ^ (m : ℕ) = twistUniformizer * MvPolynomial.aeval (w ∘ Fin.succ) h} := by
  ext w
  constructor
  · rintro ⟨s, y, hs, hy, hw⟩
    rw [hY] at hy
    have h0 : w 0 = s * y 0 := by simpa using hw 0
    have h1 : (w ∘ Fin.succ) = (y ∘ Fin.succ) := funext fun i => by simpa using hw i.succ
    change w ∘ Fin.succ ∈ A ∧ w 0 ^ (m : ℕ) = _
    rw [h0, h1, mul_pow, hs, show y 0 ^ (m : ℕ) = _ from hy.2]
    exact ⟨hy.1, rfl⟩
  · intro hw
    have hs := tRoot_pow m
    have hs0 : tRoot m ≠ 0 := tPow_ne_zero _
    refine ⟨tRoot m, Fin.cons (w 0 / tRoot m) (w ∘ Fin.succ), hs, ?_, fun i => ?_⟩
    · rw [hY]
      refine ⟨hw.1, ?_⟩
      change (w 0 / tRoot m) ^ (m : ℕ) = MvPolynomial.aeval (w ∘ Fin.succ) h
      rw [div_pow, show w 0 ^ (m : ℕ) = _ from hw.2, hs, mul_div_cancel_left₀ _ twistUniformizer_ne_zero]
    · refine Fin.cases ?_ (fun i => ?_) i
      · change w 0 = tRoot m ^ (1 : ℤ) * (w 0 / tRoot m)
        rw [zpow_one, mul_div_cancel₀ _ hs0]
      · change w i.succ = tRoot m ^ (0 : ℤ) * w i.succ
        rw [zpow_zero, one_mul]

/-- The example of a cyclic cover: for a closed embedding with these equations, the class of the twist is the class of the set
`w ^ m = t h u`. -/
theorem twist_cyclicCover {k : ℕ} (m : ℕ+) (h : MvPolynomial (Fin k) ℂ) (A : Set (Fin k → VFU))
    (f : Morphism Y (rationalAffineObject (Fin.cons (1 / ((m : ℕ) : ℚ)) 0 : Fin (k + 1) → ℚ))) [IsClosedImmersion f.hom]
    (hY : embeddedPoints f VFU = {y | y ∘ Fin.succ ∈ A ∧ y 0 ^ (m : ℕ) = MvPolynomial.aeval (y ∘ Fin.succ) h}) :
    ∃ D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (k + 1) 0),
      D.carrier = {z | z.1 ∘ Fin.succ ∈ A ∧ z.1 0 ^ (m : ℕ) = twistUniformizer * MvPolynomial.aeval (z.1 ∘ Fin.succ) h} ∧
      twist Y = vfClass (⟨k + 1, 0, D, fun _ => Set.Subsingleton.finite fun _ _ _ _ => funext fun i => i.elim0⟩ :
        VFStarObject S_base) := by
  have hb (i : Fin (k + 1)) : (Fin.cons (1 / ((m : ℕ) : ℚ)) 0 : Fin (k + 1) → ℚ) i =
      ((Fin.cons 1 0 : Fin (k + 1) → ℤ) i : ℚ) / (m : ℕ) := by
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  refine ⟨twistedDefSet f m (Fin.cons 1 0), ?_, twist_eq_twistedSet f m _ hb⟩
  ext z
  exact Set.ext_iff.mp (twistedSet_cyclicCover m h A f hY) z.1

end MotivicDuality.Section3
