import MotivicDualitySection4.CoefficientAlgebra
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Descriptions of the coefficient algebra (Section 4.1)

* The disc presentation (4.5): `𝓡 = R[a] / ((a - 1) (𝕃 a - 1))`, with `P = 1 - a⁻¹` and `a⁻¹ = 𝕃 + 1 - 𝕃 a`.
* After inverting `c = 𝕃 - 1`, the two evaluations identify `𝓡[c⁻¹]` with `R[c⁻¹] × R[c⁻¹]`, and `1 + P / c` is the idempotent `(1, 0)`.
* Along `c = 0` the coefficient algebra specializes to `(R / c R)[P] / (P ^ 2)`.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicDuality.Section4.CoeffAlg

variable {R : Type*} [CommRing R] (L : Rˣ)

/-! ### The disc presentation -/

open Polynomial in
/-- The quotient `R[a] / ((a - 1) (𝕃 a - 1))` of (4.5). -/
abbrev DiscQuotient (L : Rˣ) : Type _ := AdjoinRoot ((X - 1) * (C (L : R) * X - 1) : R[X])

open Polynomial in
/-- The relation of the disc presentation, for the generator of the quotient. -/
theorem disc_root_relation : (AdjoinRoot.root ((X - 1) * (C (L : R) * X - 1) : R[X]) - 1) *
    (algebraMap R (DiscQuotient L) (L : R) * AdjoinRoot.root ((X - 1) * (C (L : R) * X - 1) : R[X]) - 1) = 0 := by
  have h := AdjoinRoot.eval₂_root ((X - 1) * (C (L : R) * X - 1) : R[X])
  simp only [eval₂_mul, eval₂_sub, eval₂_X, eval₂_one, eval₂_C] at h
  exact h

/-- `a⁻¹ = 𝕃 + 1 - 𝕃 a`. -/
theorem aInv_eq : (((aUnit L)⁻¹ : (CoeffAlg L)ˣ) : CoeffAlg L) = ofR L (L : R) + 1 - ofR L (L : R) * a L := by
  rw [coe_aUnit_inv, P_eq]
  ring

open Polynomial in
private theorem disc_eval : eval₂ (Algebra.ofId R (CoeffAlg L) : R →+* CoeffAlg L) (a L) ((X - 1) * (C (L : R) * X - 1) : R[X]) = 0 := by
  simp only [eval₂_mul, eval₂_sub, eval₂_X, eval₂_one, eval₂_C]
  exact disc_relation

open Polynomial in
/-- (4.5): the coefficient algebra is `R[a] / ((a - 1) (𝕃 a - 1))`. -/
def discEquiv : DiscQuotient L ≃ₐ[R] CoeffAlg L := by
  let r : DiscQuotient L := AdjoinRoot.root _
  let ℓ : DiscQuotient L := algebraMap R _ (L : R)
  have hr : (r - 1) * (ℓ * r - 1) = 0 := disc_root_relation L
  have hroot : (ℓ * (r - 1)) * (ℓ * (r - 1)) = (0 : R) • 1 + (1 - (L : R)) • (ℓ * (r - 1)) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_zero, map_sub, map_one]
    linear_combination ℓ * hr
  refine AlgEquiv.ofAlgHom (AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (a L) (disc_eval L))
    (QuadraticAlgebra.lift ⟨ℓ * (r - 1), hroot⟩) ?_ ?_
  · ext
    · simp [ℓ, r, QuadraticAlgebra.omega]
    · simp [ℓ, r, QuadraticAlgebra.omega]
  · apply AdjoinRoot.algHom_ext
    have hu : algebraMap R (DiscQuotient L) ((L⁻¹ : Rˣ) : R) * ℓ = 1 := by rw [← map_mul, L.inv_mul, map_one]
    have hl : QuadraticAlgebra.lift ⟨ℓ * (r - 1), hroot⟩ (a L) =
        (1 : R) • (1 : DiscQuotient L) + ((L⁻¹ : Rˣ) : R) • (ℓ * (r - 1)) := rfl
    rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, AlgHom.id_apply]
    refine hl.trans ?_
    rw [one_smul, Algebra.smul_def]
    linear_combination (r - 1) * hu

open Polynomial in
/-- The generator of the disc presentation is the value `a` of an infinitesimal disc. -/
theorem discEquiv_root : discEquiv L (AdjoinRoot.root _) = a L := AdjoinRoot.liftAlgHom_root _ _ _ (disc_eval L)

/-! ### Inverting `c` -/

section Localization

variable (R' : Type*) [CommRing R'] [Algebra R R']

/-- The two evaluations, followed by the map to `R[c⁻¹]`. -/
def evalPair : CoeffAlg L →+* R' × R' :=
  RingHom.prod ((algebraMap R R').comp (eb L)) ((algebraMap R R').comp (eg L))

theorem evalPair_apply (z : CoeffAlg L) : evalPair L R' z = (algebraMap R R' (eb L z), algebraMap R R' (eg L z)) := rfl

/-- After inverting `c = 𝕃 - 1`, the two evaluations identify `𝓡[c⁻¹]` with `R[c⁻¹] × R[c⁻¹]`. -/
theorem isLocalization_evalPair [IsLocalization.Away ((L : R) - 1) R'] :
    @IsLocalization.Away (CoeffAlg L) _ (ofR L ((L : R) - 1)) (R' × R') _ (evalPair L R').toAlgebra := by
  let s4EvalPairAlgebra : Algebra (CoeffAlg L) (R' × R') := (evalPair L R').toAlgebra
  have hmap (z : CoeffAlg L) : algebraMap (CoeffAlg L) (R' × R') z = (algebraMap R R' (eb L z), algebraMap R R' (eg L z)) := rfl
  have hpow (n : ℕ) : IsUnit (algebraMap R R' (((L : R) - 1) ^ n)) :=
    IsLocalization.map_units R' (⟨_, n, rfl⟩ : Submonoid.powers ((L : R) - 1))
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [hmap, Prod.isUnit_iff]
    simp only [map_pow, eb_apply, ofR_re, eg_ofR]
    exact ⟨by simpa only [map_pow] using hpow n, by simpa only [map_pow] using hpow n⟩
  · rintro ⟨x, y⟩
    obtain ⟨⟨r, _, m, rfl⟩, hr⟩ := IsLocalization.surj (Submonoid.powers ((L : R) - 1)) x
    obtain ⟨⟨s, _, n, rfl⟩, hs⟩ := IsLocalization.surj (Submonoid.powers ((L : R) - 1)) y
    let c : R := (L : R) - 1
    change x * algebraMap R R' (c ^ m) = algebraMap R R' r at hr
    change y * algebraMap R R' (c ^ n) = algebraMap R R' s at hs
    refine ⟨⟨⟨c * (c ^ n * r), c ^ n * r - c ^ m * s⟩, ⟨_, m + n + 1, rfl⟩⟩, ?_⟩
    have he : eg L ⟨c * (c ^ n * r), c ^ n * r - c ^ m * s⟩ = c * (c ^ m * s) := by
      rw [eg_apply]
      change c * (c ^ n * r) + (1 - (L : R)) * (c ^ n * r - c ^ m * s) = _
      ring
    rw [hmap, hmap, he]
    change (x, y) * (algebraMap R R' (eb L (ofR L c ^ (m + n + 1))), algebraMap R R' (eg L (ofR L c ^ (m + n + 1)))) =
      (algebraMap R R' (c * (c ^ n * r)), algebraMap R R' (c * (c ^ m * s)))
    rw [← map_pow, eg_ofR, eb_apply, ofR_re, Prod.mk_mul_mk]
    refine Prod.ext ?_ ?_
    · change x * algebraMap R R' (c ^ (m + n + 1)) = algebraMap R R' (c * (c ^ n * r))
      rw [map_mul, map_mul, ← hr, pow_succ, pow_add, map_mul, map_mul]
      ring
    · change y * algebraMap R R' (c ^ (m + n + 1)) = algebraMap R R' (c * (c ^ m * s))
      rw [map_mul, map_mul, ← hs, pow_succ, pow_add, map_mul, map_mul]
      ring
  · intro z w h
    rw [hmap, hmap] at h
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers ((L : R) - 1)) (congrArg Prod.fst h)
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers ((L : R) - 1)) (congrArg Prod.snd h)
    let c : R := (L : R) - 1
    change c ^ m * z.re = c ^ m * w.re at hm
    change c ^ n * (z.re + (1 - (L : R)) * z.im) = c ^ n * (w.re + (1 - (L : R)) * w.im) at hn
    refine ⟨⟨_, m + n + 1, rfl⟩, ?_⟩
    change ofR L c ^ (m + n + 1) * z = ofR L c ^ (m + n + 1) * w
    rw [← map_pow]
    ext
    · simp only [QuadraticAlgebra.re_mul, ofR_re, ofR_im, zero_mul, add_zero]
      rw [pow_succ, pow_add]
      linear_combination c ^ n * c * hm
    · simp only [QuadraticAlgebra.im_mul, ofR_re, ofR_im, zero_mul, mul_zero, add_zero]
      rw [pow_succ, pow_add]
      linear_combination c ^ n * hm - c ^ m * hn

/-- After inverting `c`, the element `1 + P / c` is the idempotent `(1, 0)`: its multiple `c + P` is `c (1, 0)`. -/
theorem evalPair_idempotent :
    evalPair L R' (ofR L ((L : R) - 1) + P L) = evalPair L R' (ofR L ((L : R) - 1)) * (1, 0) := by
  rw [evalPair_apply, evalPair_apply, Prod.mk_mul_mk]
  refine Prod.ext ?_ ?_
  · simp
  · change algebraMap R R' (eg L (ofR L ((L : R) - 1) + P L)) = _ * 0
    rw [map_add, eg_ofR, eg_P, mul_zero, sub_add_sub_cancel, sub_self, map_zero]

end Localization

/-! ### Reduction along `c = 0` -/

/-- The reduction of the coefficient algebra along `c = 0`, with `P ↦ ε`. -/
def modC : CoeffAlg L →+* DualNumber (R ⧸ Ideal.span {(L : R) - 1}) where
  toFun z := TrivSqZeroExt.inl (Ideal.Quotient.mk _ z.re) + TrivSqZeroExt.inr (Ideal.Quotient.mk _ z.im)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by
    have h : Ideal.Quotient.mk (Ideal.span {(L : R) - 1}) (L : R) = 1 := by
      rw [← map_one (Ideal.Quotient.mk (Ideal.span {(L : R) - 1})), Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton_self _
    ext
    · simp
    · simp [h, mul_comm]

theorem modC_fst (z : CoeffAlg L) : (modC L z).fst = Ideal.Quotient.mk _ z.re := by simp [modC]

theorem modC_snd (z : CoeffAlg L) : (modC L z).snd = Ideal.Quotient.mk _ z.im := by simp [modC]

/-- Modulo `c`, the evaluation `e_b` is the constant coordinate. -/
theorem modC_fst_eb (z : CoeffAlg L) : (modC L z).fst = Ideal.Quotient.mk _ (eb L z) := modC_fst L z

/-- Modulo `c`, the evaluation `e_g` is the constant coordinate as well. -/
theorem modC_fst_eg (z : CoeffAlg L) : (modC L z).fst = Ideal.Quotient.mk _ (eg L z) := by
  rw [modC_fst, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨z.im, ?_⟩
  change z.re - (z.re + (1 - (L : R)) * z.im) = _
  ring

theorem modC_P : modC L (P L) = DualNumber.eps := by
  ext <;> simp [modC]

theorem modC_surjective : Function.Surjective (modC L) := by
  intro x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x.fst
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective x.snd
  exact ⟨⟨r, s⟩, TrivSqZeroExt.ext ((modC_fst L _).trans hr) ((modC_snd L _).trans hs)⟩

theorem ker_modC : RingHom.ker (modC L) = Ideal.span {ofR L ((L : R) - 1)} := by
  ext z
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro h
    have h1 : Ideal.Quotient.mk (Ideal.span {(L : R) - 1}) z.re = 0 := (modC_fst L z).symm.trans (congrArg TrivSqZeroExt.fst h)
    have h2 : Ideal.Quotient.mk (Ideal.span {(L : R) - 1}) z.im = 0 := (modC_snd L z).symm.trans (congrArg TrivSqZeroExt.snd h)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1 h2
    obtain ⟨r, hr⟩ := h1
    obtain ⟨s, hs⟩ := h2
    exact ⟨⟨r, s⟩, by ext <;> simp [hr, hs]⟩
  · rintro ⟨w, rfl⟩
    have h : Ideal.Quotient.mk (Ideal.span {(L : R) - 1}) ((L : R) - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have h0 : modC L (ofR L ((L : R) - 1)) = 0 := by
      exact TrivSqZeroExt.ext ((modC_fst L _).trans h) ((modC_snd L _).trans (map_zero _))
    rw [map_mul, h0, zero_mul]

/-- Along `c = 0` the coefficient algebra specializes to `(R / c R)[P] / (P ^ 2)`. -/
def quotientEquiv : (CoeffAlg L ⧸ Ideal.span {ofR L ((L : R) - 1)}) ≃+* DualNumber (R ⧸ Ideal.span {(L : R) - 1}) :=
  (Ideal.quotEquivOfEq (ker_modC L).symm).trans (RingHom.quotientKerEquivOfSurjective (modC_surjective L))

theorem quotientEquiv_mk (z : CoeffAlg L) : quotientEquiv L (Ideal.Quotient.mk _ z) = modC L z := rfl

end MotivicDuality.Section4.CoeffAlg
