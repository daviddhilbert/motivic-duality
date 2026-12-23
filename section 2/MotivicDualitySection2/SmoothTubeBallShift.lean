import MotivicDualitySection2.SmoothTubeEvaluation
import MotivicDualitySection2.BaseClasses

/-! # Integral shifts of the radii of a product of open balls

Multiplying each coordinate by an integral power of the uniformizer is a ground-definable bijection
between products of open balls whose rational radii differ by integers. So the class of a product of
open balls at rational radii only depends on the fractional parts of the radii. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Labelled (𝕌 VFU GammaU S_base VFStarObject vfClass LabelledVFObject Labels)
open DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.PuiseuxValues (uniformizerValue)
open DiamondIntegral.Section8.GammaCells (qpow ι ι_injective ι_mul ι_qpow)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4

open private twistProjection_definable from MotivicDualitySection2.TwistedPoints

/-! ### The coordinatewise twist by powers of the uniformizer -/

private abbrev ShiftSpace (r : ℕ) := rawMixedSpace (M := 𝕌) r 0

/-- Multiply each VF coordinate by the given integral power of the uniformizer. -/
private def shiftPoint {r : ℕ} (k : Fin r → ℤ) (z : (ShiftSpace r).Carrier) :
    (ShiftSpace r).Carrier :=
  (fun i => twistUniformizer ^ k i * z.1 i, z.2)

private theorem shiftPoint_neg {r : ℕ} (k : Fin r → ℤ) (z : (ShiftSpace r).Carrier) :
    shiftPoint k (shiftPoint (fun i => -k i) z) = z := by
  refine Prod.ext (funext fun i => ?_) rfl
  change twistUniformizer ^ k i * (twistUniformizer ^ (-k i) * z.1 i) = z.1 i
  rw [← mul_assoc, ← zpow_add₀ twistUniformizer_ne_zero, add_neg_cancel, zpow_zero, one_mul]

private theorem shiftPoint_injective {r : ℕ} (k : Fin r → ℤ) :
    Function.Injective (shiftPoint k) := by
  intro z w h
  refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
  have hi := congrFun (congrArg Prod.fst h) i
  exact mul_left_cancel₀ (zpow_ne_zero (k i) twistUniformizer_ne_zero) hi

/-- The pairs of coordinate tuples related by the twist, packed into one tuple. -/
private def shiftDiagonal (r : ℕ) : GammaGroundDefSet ambient.hc S_base (ShiftSpace (r + r)) where
  carrier := {y | ∀ i : Fin r, y.1 (Fin.natAdd r i) = y.1 (Fin.castAdd r i)}
  definable := by
    have h := GammaGroundDefinable.iInter (hc := ambient.hc) (B := S_base)
      (fun i : Fin r => GammaGroundDefinable.of_real (ambientPolynomial_zero_definable
        (MvPolynomial.X (Fin.natAdd r i) - MvPolynomial.X (Fin.castAdd r i) :
          MvPolynomial (Fin (r + r)) ℂ)))
    apply h.congr
    intro y
    rw [Set.mem_iInter]
    refine forall_congr' fun i => ?_
    change MvPolynomial.aeval y.1 (MvPolynomial.X (Fin.natAdd r i) -
      MvPolynomial.X (Fin.castAdd r i) : MvPolynomial (Fin (r + r)) ℂ) = 0 ↔ _
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, sub_eq_zero]

private theorem shiftGraph_definable {r : ℕ} (k : Fin r → ℤ) :
    GammaGroundDefinable ambient.hc S_base (ShiftSpace (r + r))
      {u | ∀ i : Fin r, u.1 (Fin.natAdd r i) = twistUniformizer ^ k i * u.1 (Fin.castAdd r i)} := by
  apply (twistProjection_definable (shiftDiagonal r) 1 (Fin.append (fun _ => 0) k)).congr
  intro u
  constructor
  · rintro ⟨s, y, hs, hy, hu⟩ i
    have hs' : s = twistUniformizer := by simpa using hs
    subst hs'
    rw [hu (Fin.natAdd r i), hu (Fin.castAdd r i), Fin.append_right, Fin.append_left, zpow_zero,
      one_mul, hy i]
  · intro hu
    refine ⟨twistUniformizer, (Fin.append (u.1 ∘ Fin.castAdd r) (u.1 ∘ Fin.castAdd r), u.2),
      by simp, ?_, ?_⟩
    · intro i
      change Fin.append (u.1 ∘ Fin.castAdd r) (u.1 ∘ Fin.castAdd r) (Fin.natAdd r i) =
        Fin.append (u.1 ∘ Fin.castAdd r) (u.1 ∘ Fin.castAdd r) (Fin.castAdd r i)
      rw [Fin.append_right, Fin.append_left]
    · intro j
      change u.1 j = twistUniformizer ^ (Fin.append (fun _ => 0) k j) *
        Fin.append (u.1 ∘ Fin.castAdd r) (u.1 ∘ Fin.castAdd r) j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [Fin.append_left, Fin.append_left, zpow_zero, one_mul]
        rfl
      · rw [Fin.append_right, Fin.append_right]
        exact hu i

/-- The twist as a ground-definable map between definable sets it maps into each other. -/
private def shiftMap {r : ℕ} (k : Fin r → ℤ)
    (A B : GammaGroundDefSet ambient.hc S_base (ShiftSpace r))
    (h : ∀ z ∈ A.carrier, shiftPoint k z ∈ B.carrier) : GammaGroundMap A B where
  toFun a := ⟨shiftPoint k a.val, h a.val a.property⟩
  graph_definable := by
    have hA := A.definable.preimage (universalProductFst (ShiftSpace r) (ShiftSpace r) S_base.real)
    have hG := (shiftGraph_definable k).preimage (mixedAppendMap S_base.real r 0 r 0)
    apply (hA.inter hG).congr
    intro z
    change (z.1 ∈ A.carrier ∧ ∀ i : Fin r,
      Fin.append z.1.1 z.2.1 (Fin.natAdd r i) =
        twistUniformizer ^ k i * Fin.append z.1.1 z.2.1 (Fin.castAdd r i)) ↔ _
    simp only [Fin.append_left, Fin.append_right]
    constructor
    · rintro ⟨hz, he⟩
      refine ⟨⟨z.1, hz⟩, rfl, ?_⟩
      change shiftPoint k z.1 = z.2
      exact Prod.ext (funext fun i => (he i).symm) (Subsingleton.elim _ _)
    · rintro ⟨a, ha, hfa⟩
      change shiftPoint k a.val = z.2 at hfa
      rw [← ha, ← hfa]
      exact ⟨a.property, fun i => rfl⟩

/-- The twist as a ground-definable bijection, when it identifies the two sets. -/
private def shiftBijection {r : ℕ} (k : Fin r → ℤ)
    (A B : GammaGroundDefSet ambient.hc S_base (ShiftSpace r))
    (h : ∀ z, z ∈ A.carrier ↔ shiftPoint k z ∈ B.carrier) : GammaGroundBijection A B where
  map := shiftMap k A B (fun z hz => (h z).mp hz)
  bijective := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact shiftPoint_injective k (congrArg Subtype.val hab)
    · intro b
      have hz : shiftPoint (fun i => -k i) b.val ∈ A.carrier := by
        rw [h, shiftPoint_neg]
        exact b.property
      refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
      exact shiftPoint_neg k b.val

/-! ### Products of open balls -/

private theorem gammaTop_mul_lt_mul_iff {a b c : Values.GammaTop (M := 𝕌)} (hc : c ≠ 0) :
    a * c < b * c ↔ a < b := by
  constructor
  · intro h
    by_contra hab
    exact (not_lt.mpr (mul_le_mul_left (not_lt.mp hab) c)) h
  · intro h
    refine lt_of_le_of_ne (mul_le_mul_left h.le c) ?_
    intro he
    exact h.ne (mul_right_cancel₀ hc he)

private theorem openBallProduct_class_twist {r : ℕ} (γ γ' : Fin r → GammaU)
    (hγ : ∀ i, GammaDefinableClosureAtBase S_base (γ i))
    (hγ' : ∀ i, GammaDefinableClosureAtBase S_base (γ' i)) (k : Fin r → ℤ)
    (h : ∀ i, (γ' i).val = (γ i).val * Values.vfValueHom (twistUniformizer ^ k i)) :
    vfClass (smoothTubeOpenBallProduct γ' hγ') = vfClass (smoothTubeOpenBallProduct γ hγ) := by
  have hmem (z : (ShiftSpace r).Carrier) :
      z ∈ (smoothTubeOpenBallProduct γ hγ).domain.carrier ↔
        shiftPoint k z ∈ (smoothTubeOpenBallProduct γ' hγ').domain.carrier := by
    change (∀ i, (γ i).val < Values.vfValueHom (z.1 i)) ↔
      ∀ i, (γ' i).val < Values.vfValueHom (twistUniformizer ^ k i * z.1 i)
    refine forall_congr' fun i => ?_
    have hc : Values.vfValueHom (twistUniformizer ^ k i) ≠ 0 :=
      (map_ne_zero _).mpr (zpow_ne_zero _ twistUniformizer_ne_zero)
    rw [h i, map_mul, mul_comm (Values.vfValueHom (twistUniformizer ^ k i)),
      gammaTop_mul_lt_mul_iff hc]
  change nativeVFClass (smoothTubeOpenBallProduct γ' hγ') =
    nativeVFClass (smoothTubeOpenBallProduct γ hγ)
  exact nativeVFClass_bijection _ _ (shiftBijection k _ _ hmem).symm

private theorem qpow_add_int_val (a : ℚ) (k : ℤ) :
    (qpow (uniformizerValue ambient) (a + k)).val =
      (qpow (uniformizerValue ambient) a).val * Values.vfValueHom (twistUniformizer ^ k) := by
  have hadd : qpow (uniformizerValue ambient) (a + k) =
      qpow (uniformizerValue ambient) a * qpow (uniformizerValue ambient) (k : ℚ) :=
    ι_injective (by rw [ι_mul, ι_qpow, ι_qpow, ι_qpow, add_smul])
  rw [hadd, Values.gamma_val_mul]
  congr 1
  have h := smoothTube_twist_value 1 k (s := twistUniformizer) (by simp)
  simpa using h

/-- Multiplying the coordinates by integral powers of the uniformizer identifies the products of
open balls whose rational radii differ by integers. -/
theorem smoothTubeOpenBallProduct_class_shift {r : ℕ} (q : Fin r → ℚ) (k : Fin r → ℤ) :
    vfClass (smoothTubeOpenBallProduct (fun i => qpow (uniformizerValue ambient) (q i + k i))
        (fun i => smoothTube_qpow_definable (q i + k i))) =
      vfClass (smoothTubeOpenBallProduct (fun i => qpow (uniformizerValue ambient) (q i))
        (fun i => smoothTube_qpow_definable (q i))) :=
  openBallProduct_class_twist _ _ _ _ k fun i => qpow_add_int_val (q i) (k i)

private theorem openBallProduct_class_congr {r : ℕ} {q q' : Fin r → ℚ} (h : q = q') :
    vfClass (smoothTubeOpenBallProduct (fun i => qpow (uniformizerValue ambient) (q i))
        (fun i => smoothTube_qpow_definable (q i))) =
      vfClass (smoothTubeOpenBallProduct (fun i => qpow (uniformizerValue ambient) (q' i))
        (fun i => smoothTube_qpow_definable (q' i))) := by
  subst h
  rfl

/-- A product of open balls at rational radii has the class of the product at their fractional parts. -/
theorem smoothTubeOpenBallProduct_class_fract {r : ℕ} (q : Fin r → ℚ) :
    vfClass (smoothTubeOpenBallProduct (fun i => qpow (uniformizerValue ambient) (Int.fract (q i)))
        (fun i => smoothTube_qpow_definable (Int.fract (q i)))) =
      vfClass (smoothTubeOpenBallProduct (fun i => qpow (uniformizerValue ambient) (q i))
        (fun i => smoothTube_qpow_definable (q i))) := by
  have h := smoothTubeOpenBallProduct_class_shift (fun i => Int.fract (q i)) (fun i => ⌊q i⌋)
  rw [← h]
  exact openBallProduct_class_congr (funext fun i => Int.fract_add_floor (q i))

/-! ### Labelled consequences -/

/-- Products with absolute VF objects of equal class have equal labelled classes. -/
theorem KLabelledVF_cls_scale_congr {e : ℕ} {L : Labels e} (X : LabelledVFObject L)
    {W W' : VFStarObject S_base} (h : vfClass W = vfClass W') :
    KLabelledVF.cls (X.scale W) = KLabelledVF.cls (X.scale W') := by
  rw [← KLabelledVF.smul_cls, ← KLabelledVF.smul_cls, h]

/-- A labelled object times a product of open balls at rational radii has the class of its product
with the balls at the fractional parts of the radii. -/
theorem KLabelledVF_cls_scale_ballProduct_fract {e : ℕ} {L : Labels e} (X : LabelledVFObject L)
    {r : ℕ} (q : Fin r → ℚ) :
    KLabelledVF.cls (X.scale
        (smoothTubeOpenBallProduct (fun i => qpow (uniformizerValue ambient) (Int.fract (q i)))
          (fun i => smoothTube_qpow_definable (Int.fract (q i))))) =
      KLabelledVF.cls (X.scale
        (smoothTubeOpenBallProduct (fun i => qpow (uniformizerValue ambient) (q i))
          (fun i => smoothTube_qpow_definable (q i)))) :=
  KLabelledVF_cls_scale_congr X (smoothTubeOpenBallProduct_class_fract q)

end MotivicDuality.Section2
