import MotivicDualitySection7.UniformDecomposition

/-!
# The monomial map and the action of the roots of unity

In the joint presentation, a coordinate `y` over the parameter `rv(t) r^m` and its normalized
coordinate `y₀` over `rv(t)` are related by the monomial identification
`y = y₀ r^(m q)`, where `q = e / N` is the slope of `y₀` and `m = N l`, so that `m q = l e`
(`NormalizedTuple`). On the fibres of a coefficient set definable over the complex constants this
is a bijection that preserves labels (`monomial_map`).

For a root of unity `ζ` with `ζ^m = 1`, the parameters at `r` and at `ζ⁻¹ r` agree. The
normalized tuple of the same `y` at `ζ⁻¹ r` is `(ζ^(m q_j) y₀_j)_j`; it lies in the same
coefficient set and carries the same label as `y₀` (`monomial_action`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section7

open Classical
open FirstOrder FirstOrder.Language
open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Milnor (piV tN)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3

open scoped PNat

open private normRel normRel_label_iff normRel_domain_iff normRel_total normRel_surj normalizationSlope_unique
  normalizationParam_positive normalizationGamma normalizationParam
  from MotivicDualitySection7.UniformDecomposition

/-- One coordinate of the monomial identification, with slope `e` (so `q = e / N`, and
`m q = l e` when `m = N l`):

* over `rv(t)`, the normalized coordinate `y₀` is zero or has value `v(t)^(e/N)`;
* over `rv(t) r^m`, the coordinate `y` is zero or has value `v(t r^m)^(e/N)`;
* `y = y₀ r^(l e)`. -/
def MonomialCoordinate (N : ℕ) (m : ℕ+) (l : ℕ) (r : RV0U) (e : ℤ) (y y₀ : RV0U) : Prop :=
  (y₀ = 0 ∨ Values.vrv y₀ ^ N = Values.vrv (rv 𝕌 (tN ambient)) ^ e) ∧
  (y = 0 ∨ Values.vrv y ^ N = Values.vrv (rv 𝕌 (tN ambient) * r ^ (m : ℕ)) ^ e) ∧
  y = y₀ * r ^ ((l : ℤ) * e)

/-- `y₀` is the normalized tuple of `y` at `r`: every coordinate is related by the monomial
identification, with a slope from the finite set `E i`. -/
def NormalizedTuple {n : ℕ} (N : ℕ) (E : Fin n → Finset ℤ) (m : ℕ+) (l : ℕ) (r : RV0U)
    (y y₀ : Fin n → RV0U) : Prop :=
  ∀ i, ∃ e ∈ E i, MonomialCoordinate N m l r e (y i) (y₀ i)

private theorem normRel_iff_normalizedTuple {n : ℕ} (N : ℕ) (E : Fin n → Finset ℤ) (m : ℕ+)
    (l : ℕ) (r : RV0U) (y y₀ : Fin n → RV0U) :
    normRel N E m l r y y₀ ↔ NormalizedTuple N E m l r y y₀ :=
  Iff.rfl

private theorem rootOfUnity_ne_zero {m : ℕ+} {ζ : RV0U} (hζ : ζ ^ (m : ℕ) = 1) : ζ ≠ 0 := by
  rintro rfl
  rw [zero_pow m.ne_zero] at hζ
  exact zero_ne_one hζ

private theorem vrv_rootOfUnity {m : ℕ+} {ζ : RV0U} (hζ : ζ ^ (m : ℕ) = 1) :
    Values.vrv ζ = 1 := by
  have hζ0 := rootOfUnity_ne_zero hζ
  let γ := normalizationGamma ζ hζ0
  have hinj : Function.Injective (Values.gammaValHom (M := 𝕌)) := Subtype.val_injective
  have h1 : Values.gammaValHom (γ ^ (m : ℕ)) = Values.gammaValHom (1 : GammaU) := by
    rw [map_pow, map_one]
    change RVOperations.vrvHom ζ ^ (m : ℕ) = 1
    rw [← map_pow, hζ, map_one]
  have hγ : γ = 1 :=
    (pow_left_strictMono (M := GammaU) m.ne_zero).injective ((hinj h1).trans (one_pow _).symm)
  change Values.gammaValHom γ = 1
  rw [hγ, map_one]

private theorem rootOfUnity_mul_pow {m : ℕ+} {ζ : RV0U} (hζ : ζ ^ (m : ℕ) = 1) (r : RV0U) :
    (ζ⁻¹ * r) ^ (m : ℕ) = r ^ (m : ℕ) := by
  rw [mul_pow, inv_pow, hζ, inv_one, one_mul]

/-- The parameter `ζ⁻¹ r` lies in the same range as `r`. -/
theorem rootOfUnity_mem_Rm {m : ℕ+} {r ζ : RV0U} (hr : r ∈ Rm m) (hζ : ζ ^ (m : ℕ) = 1) :
    ζ⁻¹ * r ∈ Rm m := by
  refine ⟨mul_ne_zero (inv_ne_zero (rootOfUnity_ne_zero hζ)) hr.1, ?_⟩
  have h := hr.2
  change 1 < (piV ambient).val * RVOperations.vrvHom r ^ (m : ℕ) at h
  change 1 < (piV ambient).val * RVOperations.vrvHom (ζ⁻¹ * r) ^ (m : ℕ)
  rwa [← map_pow, rootOfUnity_mul_pow hζ, map_pow]

/-- One coordinate under `r ↦ ζ⁻¹ r` with `ζ^m = 1`: the coordinate `y` over the (unchanged)
parameter keeps its slope, and its normalized coordinate is multiplied by `ζ^(l e)`, that is,
by `ζ^(m q)` when `m = N l` and `q = e / N`. -/
theorem monomialCoordinate_rootOfUnity {N l : ℕ} {m : ℕ+} {r ζ : RV0U}
    (hζ : ζ ^ (m : ℕ) = 1) {e : ℤ} {y y₀ : RV0U} (h : MonomialCoordinate N m l r e y y₀) :
    MonomialCoordinate N m l (ζ⁻¹ * r) e y (ζ ^ ((l : ℤ) * e) * y₀) := by
  have hζ0 := rootOfUnity_ne_zero hζ
  obtain ⟨h₀, h₁, h₂⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rcases h₀ with h₀ | h₀
    · exact Or.inl (by rw [h₀, mul_zero])
    · right
      have hv : Values.vrv (ζ ^ ((l : ℤ) * e) * y₀) = Values.vrv y₀ := by
        change RVOperations.vrvHom (ζ ^ ((l : ℤ) * e) * y₀) = RVOperations.vrvHom y₀
        rw [map_mul, map_zpow₀]
        change Values.vrv ζ ^ ((l : ℤ) * e) * Values.vrv y₀ = Values.vrv y₀
        rw [vrv_rootOfUnity hζ, one_zpow, one_mul]
      rw [hv, h₀]
  · rwa [rootOfUnity_mul_pow hζ]
  · rw [h₂, mul_zpow, inv_zpow', zpow_neg]
    have hk := mul_inv_cancel₀ (zpow_ne_zero ((l : ℤ) * e) hζ0)
    calc y₀ * r ^ ((l : ℤ) * e)
        = (ζ ^ ((l : ℤ) * e) * (ζ ^ ((l : ℤ) * e))⁻¹) * (y₀ * r ^ ((l : ℤ) * e)) := by
          rw [hk, one_mul]
      _ = ζ ^ ((l : ℤ) * e) * y₀ * ((ζ ^ ((l : ℤ) * e))⁻¹ * r ^ ((l : ℤ) * e)) := by ac_rfl

/-- The normalized tuple under `r ↦ ζ⁻¹ r` with `ζ^m = 1`. If `y₀` is the normalized tuple of
`y` at `r`, with slopes `e i` (the valuation vector `q = e / N` of `y₀`), then the normalized
tuple of the same `y` at `ζ⁻¹ r` is `(ζ^(l e_i) y₀_i)_i`, that is `(ζ^(m q_i) y₀_i)_i` when
`m = N l`. -/
theorem normalizedTuple_rootOfUnity {n N l : ℕ} {E : Fin n → Finset ℤ} {m : ℕ+}
    {r ζ : RV0U} (hζ : ζ ^ (m : ℕ) = 1) {y y₀ : Fin n → RV0U}
    (h : NormalizedTuple N E m l r y y₀) :
    ∃ e : Fin n → ℤ, (∀ i, e i ∈ E i) ∧
      (∀ i, y₀ i = 0 ∨ Values.vrv (y₀ i) ^ N = Values.vrv (rv 𝕌 (tN ambient)) ^ e i) ∧
      NormalizedTuple N E m l (ζ⁻¹ * r) y (fun i => ζ ^ ((l : ℤ) * e i) * y₀ i) := by
  choose e he hc using h
  exact ⟨e, he, fun i => (hc i).1, fun i =>
    ⟨e i, he i, monomialCoordinate_rootOfUnity hζ (hc i)⟩⟩

/-- The normalized tuple of `y` at `r` is unique. -/
theorem normalizedTuple_unique {n N l : ℕ} {E : Fin n → Finset ℤ} {m : ℕ+} {r : RV0U}
    (hr : r ∈ Rm m) {y y₀ y₁ : Fin n → RV0U} (h₀ : NormalizedTuple N E m l r y y₀)
    (h₁ : NormalizedTuple N E m l r y y₁) : y₀ = y₁ := by
  funext i
  obtain ⟨a, _, _, ha, hya⟩ := h₀ i
  obtain ⟨b, _, _, hb, hyb⟩ := h₁ i
  have hinv (x : RV0U) (p : ℤ) (h : y i = x * r ^ p) : x = y i * (r ^ p)⁻¹ := by
    rw [h, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hr.1), mul_one]
  refine (hinv _ _ hya).trans (Eq.trans ?_ (hinv _ _ hyb).symm)
  by_cases hy : y i = 0
  · simp [hy]
  have ht : rv 𝕌 (tN ambient) ≠ 0 := fun h =>
    DiamondIntegral.Section8.Remark815.rvt_ne_zero ambient
      ((congrArg Subtype.val h).trans RVOperations.zero_val)
  have hab := normalizationSlope_unique (normalizationParam_positive m hr)
    (mul_ne_zero ht (pow_ne_zero _ hr.1)) hy ha hb
  rw [hab]

/-- The coefficient set is preserved: for `ζ^m = 1`, the normalized tuples of `y` at `r` and
at `ζ⁻¹ r` lie in the same fibres of a set definable over the complex constants. -/
theorem normalizedTuple_domain_rootOfUnity {n N l : ℕ} {E : Fin n → Finset ℤ} {m : ℕ+}
    (hN : 0 < N) (hm : (m : ℕ) = N * l) {r ζ : RV0U} (hr : r ∈ Rm m)
    (hζ : ζ ^ (m : ℕ) = 1) {y y₀ y₁ : Fin n → RV0U}
    (h₀ : NormalizedTuple N E m l r y y₀) (h₁ : NormalizedTuple N E m l (ζ⁻¹ * r) y y₁)
    {R : Set (Unit ⊕ Fin n → 𝕌)} (hR : CCs.Definable LRV R) :
    Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (fun i => (y₁ i).val) ∈ R ↔
      Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (fun i => (y₀ i).val) ∈ R := by
  have e₀ := normRel_domain_iff hN hm hr ((normRel_iff_normalizedTuple ..).mpr h₀) hR
  have e₁ := normRel_domain_iff hN hm (rootOfUnity_mem_Rm hr hζ)
    ((normRel_iff_normalizedTuple ..).mpr h₁) hR
  have hp : normalizationParam m (ζ⁻¹ * r) = normalizationParam m r := by
    rw [normalizationParam, normalizationParam, rootOfUnity_mul_pow hζ]
  rw [hp] at e₁
  exact e₁.symm.trans e₀

/-- The label is unchanged: for `ζ^m = 1`, the normalized tuples of `y` at `r` and at `ζ⁻¹ r`,
together with label coordinates `v` of value `1`, lie in the same fibres of a label set
definable over the complex constants. -/
theorem normalizedTuple_label_rootOfUnity {n a N l : ℕ} {E : Fin n → Finset ℤ} {m : ℕ+}
    (hN : 0 < N) (hm : (m : ℕ) = N * l) {r ζ : RV0U} (hr : r ∈ Rm m)
    (hζ : ζ ^ (m : ℕ) = 1) {y y₀ y₁ : Fin n → RV0U}
    (h₀ : NormalizedTuple N E m l r y y₀) (h₁ : NormalizedTuple N E m l (ζ⁻¹ * r) y y₁)
    {L : Set (Unit ⊕ (Fin n ⊕ Fin a) → 𝕌)} (hL : CCs.Definable LRV L)
    (v : Fin a → RV0U) (hv : ∀ i, Values.vrv (v i) = 1) :
    Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (fun i => (Sum.elim y₁ v i).val) ∈ L ↔
      Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (fun i => (Sum.elim y₀ v i).val) ∈ L := by
  have e₀ := normRel_label_iff hN hm hr ((normRel_iff_normalizedTuple ..).mpr h₀) hL v hv
  have e₁ := normRel_label_iff hN hm (rootOfUnity_mem_Rm hr hζ)
    ((normRel_iff_normalizedTuple ..).mpr h₁) hL v hv
  have hp : normalizationParam m (ζ⁻¹ * r) = normalizationParam m r := by
    rw [normalizationParam, normalizationParam, rootOfUnity_mul_pow hζ]
  rw [hp] at e₁
  exact e₁.symm.trans e₀

/-- The action (2.4) of `ε ∈ μ_N` on normalized coordinates with slopes `e_j = N q_j`:
`ρ(ε)(y_j) = ε^(e_j) y_j`. -/
def monodromyAction {n : ℕ} (e : Fin n → ℤ) (ε : RV0U) (y : Fin n → RV0U) : Fin n → RV0U :=
  fun j => ε ^ e j * y j

/-- Inflation: for `m = N l` and `ζ^m = 1`, `ζ^l` is an `N`-th root of unity, and multiplying the
coordinates by `ζ^(l e_j) = ζ^(m q_j)` is the action (2.4) of `ζ^l = ζ^(m/N)`. -/
theorem monodromyAction_inflation {n N l : ℕ} {m : ℕ+} (hm : (m : ℕ) = N * l) {ζ : RV0U}
    (hζ : ζ ^ (m : ℕ) = 1) (e : Fin n → ℤ) (y₀ : Fin n → RV0U) :
    (ζ ^ l) ^ N = 1 ∧
      (fun i => ζ ^ ((l : ℤ) * e i) * y₀ i) = monodromyAction e (ζ ^ l) y₀ := by
  refine ⟨by rw [← pow_mul, mul_comm, ← hm, hζ], funext fun i => ?_⟩
  simp only [monodromyAction, zpow_mul, zpow_natCast]

/-- The monomial map (7.5) on one coefficient set. Let `m = N l` and `r` in the parameter range, and let `R` be definable over the
complex constants such that every coordinate of every point of its fibre over `rv(t)` has a slope in `E i`. Then the relation
`NormalizedTuple` at `r` is the graph of a bijection from the fibre of `R` over `rv(t) r^m` to its fibre over `rv(t)`,
`(y_j)_j ↦ (y_j r^(-l e_j))_j = (y_j r^(-m q_j))_j`, which preserves labels:

* every point of the fibre over `rv(t) r^m` has exactly one normalized tuple;
* every point of the fibre over `rv(t)` is the normalized tuple of exactly one tuple;
* a tuple lies in the fibre over `rv(t) r^m` exactly when its normalized tuple lies in the fibre over `rv(t)`;
* the same holds, with label coordinates of value `1` added, for every label set definable over the complex constants. -/
theorem monomial_map {n a N l : ℕ} {E : Fin n → Finset ℤ} {m : ℕ+}
    (hN : 0 < N) (hm : (m : ℕ) = N * l) {r : RV0U} (hr : r ∈ Rm m)
    {R : Set (Unit ⊕ Fin n → 𝕌)} (hR : CCs.Definable LRV R)
    (hE : ∀ y₀ : Fin n → RV0U,
      Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (fun i => (y₀ i).val) ∈ R →
        ∀ i, ∃ e ∈ E i, y₀ i = 0 ∨ Values.vrv (y₀ i) ^ N = Values.vrv (rv 𝕌 (tN ambient)) ^ e) :
    (∀ y : Fin n → RV0U,
      Sum.elim (fun _ => (rv 𝕌 (tN ambient) * r ^ (m : ℕ)).val) (fun i => (y i).val) ∈ R →
        ∃! y₀, NormalizedTuple N E m l r y y₀) ∧
    (∀ y₀ : Fin n → RV0U,
      Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (fun i => (y₀ i).val) ∈ R →
        ∃! y, NormalizedTuple N E m l r y y₀) ∧
    (∀ y y₀ : Fin n → RV0U, NormalizedTuple N E m l r y y₀ →
      (Sum.elim (fun _ => (rv 𝕌 (tN ambient) * r ^ (m : ℕ)).val) (fun i => (y i).val) ∈ R ↔
        Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (fun i => (y₀ i).val) ∈ R)) ∧
    (∀ y y₀ : Fin n → RV0U, NormalizedTuple N E m l r y y₀ →
      ∀ (L : Set (Unit ⊕ (Fin n ⊕ Fin a) → 𝕌)), CCs.Definable LRV L →
        ∀ v : Fin a → RV0U, (∀ i, Values.vrv (v i) = 1) →
          (Sum.elim (fun _ => (rv 𝕌 (tN ambient) * r ^ (m : ℕ)).val)
              (fun i => (Sum.elim y v i).val) ∈ L ↔
            Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (fun i => (Sum.elim y₀ v i).val) ∈ L)) :=
  ⟨fun _ hy => normRel_total hN hm hr hR hE hy,
    fun y₀ hy₀ => normRel_surj hN hm hr (hE y₀ hy₀),
    fun _ _ h => normRel_domain_iff hN hm hr ((normRel_iff_normalizedTuple ..).mpr h) hR,
    fun _ _ h _ hL v hv => normRel_label_iff hN hm hr ((normRel_iff_normalizedTuple ..).mpr h) hL v hv⟩

/-- The action after the monomial identification: for `m = N l`, `r` in the parameter range
and `ζ^m = 1`, if `y₀` is the normalized tuple of `y` at `r`, with valuation vector
`q = e / N`, then

* the normalized tuple of `y` at `ζ⁻¹ r` is `(ζ^(l e_i) y₀_i)_i = (ζ^(m q_i) y₀_i)_i`, and it
  is the only one;
* this tuple lies in the same fibres as `y₀` of every set definable over the complex constants,
  and carries the same label, for every label set definable over the complex constants. Since
  `(ζ^l)^N = 1`, the new tuple is `ρ(ζ^l)(y₀)` for the action `ρ` of (2.4)
  (`monodromyAction`). -/
theorem monomial_action {n a N l : ℕ} {E : Fin n → Finset ℤ} {m : ℕ+}
    (hN : 0 < N) (hm : (m : ℕ) = N * l) {r ζ : RV0U} (hr : r ∈ Rm m)
    (hζ : ζ ^ (m : ℕ) = 1) {y y₀ : Fin n → RV0U} (h : NormalizedTuple N E m l r y y₀) :
    ∃ e : Fin n → ℤ, (∀ i, e i ∈ E i) ∧
      (∀ i, y₀ i = 0 ∨ Values.vrv (y₀ i) ^ N = Values.vrv (rv 𝕌 (tN ambient)) ^ e i) ∧
      NormalizedTuple N E m l (ζ⁻¹ * r) y (fun i => ζ ^ ((l : ℤ) * e i) * y₀ i) ∧
      (∀ y₁, NormalizedTuple N E m l (ζ⁻¹ * r) y y₁ →
        y₁ = fun i => ζ ^ ((l : ℤ) * e i) * y₀ i) ∧
      (∀ (R : Set (Unit ⊕ Fin n → 𝕌)), CCs.Definable LRV R →
        (Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val)
            (fun i => (ζ ^ ((l : ℤ) * e i) * y₀ i).val) ∈ R ↔
          Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val) (fun i => (y₀ i).val) ∈ R)) ∧
      (∀ (L : Set (Unit ⊕ (Fin n ⊕ Fin a) → 𝕌)), CCs.Definable LRV L →
        ∀ v : Fin a → RV0U, (∀ i, Values.vrv (v i) = 1) →
          (Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val)
              (fun i => (Sum.elim (fun i => ζ ^ ((l : ℤ) * e i) * y₀ i) v i).val) ∈ L ↔
            Sum.elim (fun _ => (rv 𝕌 (tN ambient)).val)
              (fun i => (Sum.elim y₀ v i).val) ∈ L)) ∧
      (ζ ^ l) ^ N = 1 ∧
      (fun i => ζ ^ ((l : ℤ) * e i) * y₀ i) = monodromyAction e (ζ ^ l) y₀ := by
  obtain ⟨e, he, hs, h₁⟩ := normalizedTuple_rootOfUnity hζ h
  exact ⟨e, he, hs, h₁,
    fun y₁ hy₁ => normalizedTuple_unique (rootOfUnity_mem_Rm hr hζ) hy₁ h₁,
    fun R hR => normalizedTuple_domain_rootOfUnity hN hm hr hζ h h₁ hR,
    fun L hL v hv => normalizedTuple_label_rootOfUnity hN hm hr hζ h h₁ hL v hv,
    monodromyAction_inflation hm hζ e y₀⟩

end MotivicDuality.Section7
