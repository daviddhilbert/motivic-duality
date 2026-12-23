import «section 8».SameType
import Section3.MixedPolynomialSupport
import Section3.QuantifierFree
import Section3.RVOperations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section7

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section8.SameType
open CanonicalRV RVOperations MixedPolynomialSyntax

variable {M : Type} [modelStructure : LRV.Structure M] [model : M ⊨ Axioms.ACVF]

/-- Corresponding leading terms use the same residue coefficient and exponent.
Inversion in the RV language requires integer exponents. -/
private def MonomialRelated (r s u v : RVSort M) : Prop :=
  ∃ (c : RVSort M) (n : ℤ), ValuedModelMap.inK c ∧ u = c * r ^ n ∧ v = c * s ^ n

private theorem monomial_const {r s c : RVSort M} (hc : ValuedModelMap.inK c) :
    MonomialRelated r s c c :=
  ⟨c, 0, hc, by simp, by simp⟩

private theorem monomial_mul {r s u v u' v' : RVSort M} (hr : r ≠ 0) (hs : s ≠ 0)
    (h : MonomialRelated r s u v) (h' : MonomialRelated r s u' v') :
    MonomialRelated r s (u * u') (v * v') := by
  obtain ⟨c, j, hc, rfl, rfl⟩ := h
  obtain ⟨d, k, hd, rfl, rfl⟩ := h'
  refine ⟨c * d, j + k, (inK_iff _).mpr ?_, ?_, ?_⟩
  · rcases (inK_iff c).mp hc with h | h <;> rcases (inK_iff d).mp hd with h' | h'
    · exact Or.inl (by simp [h])
    · exact Or.inl (by simp [h])
    · exact Or.inl (by simp [h'])
    · exact Or.inr (by rw [map_mul, h, h', one_mul])
  · rw [zpow_add₀ hr]
    ac_rfl
  · rw [zpow_add₀ hs]
    ac_rfl

private theorem monomial_inv {r s u v : RVSort M} (h : MonomialRelated r s u v) :
    MonomialRelated r s u⁻¹ v⁻¹ := by
  obtain ⟨c, j, hc, rfl, rfl⟩ := h
  refine ⟨c⁻¹, -j, (inK_iff _).mpr ?_, ?_, ?_⟩
  · rcases (inK_iff c).mp hc with h | h
    · exact Or.inl (by rw [h, inv_zero])
    · exact Or.inr (by rw [map_inv₀, h, inv_one])
  · rw [mul_inv_rev, zpow_neg, mul_comm]
  · rw [mul_inv_rev, zpow_neg, mul_comm]

private theorem absolute_pos {r : RVSort M} (hr : r ≠ 0) : 0 < absoluteHom r :=
  pos_iff_ne_zero.mpr ((absolute_eq_zero r).not.mpr hr)

/-- The valuation preorder compares the exponents of nonzero monomials. -/
private theorem monomial_order {r c d : RVSort M} (hr : r ≠ 0)
    (hsmall : absoluteHom r < 1) (hc : ValuedModelMap.inK c)
    (hd : ValuedModelMap.inK d) (j k : ℤ) :
    iLe (c * r ^ j).val (d * r ^ k).val ↔ d = 0 ∨ c ≠ 0 ∧ j ≤ k := by
  rw [Values.valueEquiv_rv_le Values.presentationValuation Values.presentation_compatible]
  change absoluteHom (d * r ^ k) ≤ absoluteHom (c * r ^ j) ↔ _
  by_cases hd0 : d = 0
  · rw [hd0, zero_mul, map_zero]
    simp
  by_cases hc0 : c = 0
  · have hn := absolute_pos (mul_ne_zero hd0 (zpow_ne_zero k hr))
    rw [hc0, zero_mul, map_zero]
    simpa only [hd0, ne_eq, not_true_eq_false, false_and, or_false] using
      (iff_false_intro (not_le.mpr hn))
  have hc1 := ((inK_iff c).mp hc).resolve_left hc0
  have hd1 := ((inK_iff d).mp hd).resolve_left hd0
  rw [map_mul, map_mul, hc1, hd1, one_mul, one_mul, map_zpow₀, map_zpow₀]
  simp only [hd0, ne_eq, hc0, not_false_eq_true, true_and, false_or]
  exact zpow_le_zpow_iff_right_of_lt_one₀ (absolute_pos hr) hsmall

private theorem monomial_units {r c : RVSort M} (hr : r ≠ 0)
    (hsmall : absoluteHom r < 1) (hc : ValuedModelMap.inK c) (n : ℤ) :
    iUnits (c * r ^ n).val ↔ c ≠ 0 ∧ n = 0 := by
  by_cases hcz : c = 0
  · subst c
    simp only [zero_mul, ne_eq, not_true_eq_false, false_and]
    exact iff_false_intro (fun h => ValuedModelMap.units_ne_zero h zero_val)
  have hmz := mul_ne_zero hcz (zpow_ne_zero n hr)
  have hc1 := ((inK_iff c).mp hc).resolve_left hcz
  have hinj := (zpow_right_strictAnti₀ (absolute_pos hr) hsmall).injective
  rw [units_iff_absolute_one _ hmz, map_mul, hc1, one_mul, map_zpow₀]
  simp only [ne_eq, hcz, not_false_eq_true, true_and]
  rw [show (1 : _) = absoluteHom r ^ (0 : ℤ) from (zpow_zero _).symm]
  exact hinj.eq_iff

private theorem monomial_inK {r c : RVSort M} (hr : r ≠ 0)
    (hsmall : absoluteHom r < 1) (hc : ValuedModelMap.inK c) (n : ℤ) :
    ValuedModelMap.inK (c * r ^ n) ↔ c = 0 ∨ n = 0 := by
  rw [ValuedModelMap.inK, zeroRV_eq, monomial_units hr hsmall hc n]
  simp only [mul_eq_zero, zpow_ne_zero n hr, or_false]
  tauto

private theorem monomial_of_residue {r c : RVSort M} {n : ℤ} (h : c = 0 ∨ n = 0) :
    c * r ^ n = c := by
  rcases h with h | h <;> simp [h]

private theorem monomial_eq {r c d : RVSort M} (hr : r ≠ 0)
    (hsmall : absoluteHom r < 1) (hc : ValuedModelMap.inK c)
    (hd : ValuedModelMap.inK d) (j k : ℤ) :
    c * r ^ j = d * r ^ k ↔ (c = 0 ∧ d = 0) ∨ (j = k ∧ c = d) := by
  constructor
  · intro h
    by_cases hc0 : c = 0
    · have hd0 : d = 0 := by
        have hz : d * r ^ k = 0 := by simpa [hc0] using h.symm
        exact (mul_eq_zero.mp hz).resolve_right (zpow_ne_zero k hr)
      exact Or.inl ⟨hc0, hd0⟩
    have hd0 : d ≠ 0 := by
      intro hd0
      exact mul_ne_zero hc0 (zpow_ne_zero j hr) (by simpa [hd0] using h)
    have he := congrArg absoluteHom h
    rw [map_mul, map_mul, ((inK_iff c).mp hc).resolve_left hc0,
      ((inK_iff d).mp hd).resolve_left hd0, one_mul, one_mul, map_zpow₀, map_zpow₀] at he
    have hjk := (zpow_right_strictAnti₀ (absolute_pos hr) hsmall).injective he
    subst k
    exact Or.inr ⟨rfl, mul_right_cancel₀ (zpow_ne_zero j hr) h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

section ResidueOperations

variable {r s : RVSort M} (hr : r ≠ 0) (hs : s ≠ 0)
  (hrlt : absoluteHom r < 1) (hslt : absoluteHom s < 1)

include hr hs hrlt hslt

private theorem related_residue {u v : RVSort M} (h : MonomialRelated r s u v) :
    (ValuedModelMap.inK u ↔ ValuedModelMap.inK v) ∧ (ValuedModelMap.inK u → u = v) := by
  obtain ⟨c, n, hc, rfl, rfl⟩ := h
  rw [monomial_inK hr hrlt hc n, monomial_inK hs hslt hc n]
  exact ⟨Iff.rfl, fun h => (monomial_of_residue h).trans (monomial_of_residue h).symm⟩

private theorem monomial_addK {u v u' v' : RVSort M} (h : MonomialRelated r s u v)
    (h' : MonomialRelated r s u' v') :
    MonomialRelated r s (ValuedModelMap.addK u u') (ValuedModelMap.addK v v') := by
  obtain ⟨huv, he⟩ := related_residue hr hs hrlt hslt h
  obtain ⟨huv', he'⟩ := related_residue hr hs hrlt hslt h'
  by_cases hin : ValuedModelMap.inK u ∧ ValuedModelMap.inK u'
  · rw [← he hin.1, ← he' hin.2]
    exact monomial_const (addK_inK _ _)
  · have hout := not_and_or.mp hin
    have hout' : ¬ ValuedModelMap.inK v ∨ ¬ ValuedModelMap.inK v' := by
      rwa [← huv, ← huv']
    rw [ValuedModelMap.addK_junk _ _ hout, ValuedModelMap.addK_junk _ _ hout', zeroRV_eq]
    exact monomial_const ((inK_iff _).mpr (Or.inl rfl))

private theorem monomial_negK {u v : RVSort M} (h : MonomialRelated r s u v) :
    MonomialRelated r s (ValuedModelMap.negK u) (ValuedModelMap.negK v) := by
  obtain ⟨huv, he⟩ := related_residue hr hs hrlt hslt h
  by_cases hin : ValuedModelMap.inK u
  · rw [← he hin]
    exact monomial_const (negK_inK _)
  · rw [ValuedModelMap.negK_junk _ hin, ValuedModelMap.negK_junk _ (hin ∘ huv.mpr), zeroRV_eq]
    exact monomial_const ((inK_iff _).mpr (Or.inl rfl))

private theorem related_eq {u v u' v' : RVSort M} (h : MonomialRelated r s u v)
    (h' : MonomialRelated r s u' v') : u.val = u'.val ↔ v.val = v'.val := by
  obtain ⟨c, j, hc, rfl, rfl⟩ := h
  obtain ⟨d, k, hd, rfl, rfl⟩ := h'
  simp only [Subtype.val_inj, monomial_eq hr hrlt hc hd j k, monomial_eq hs hslt hc hd j k]

private theorem related_order {u v u' v' : RVSort M} (h : MonomialRelated r s u v)
    (h' : MonomialRelated r s u' v') : iLe u.val u'.val ↔ iLe v.val v'.val := by
  obtain ⟨c, j, hc, rfl, rfl⟩ := h
  obtain ⟨d, k, hd, rfl, rfl⟩ := h'
  rw [monomial_order hr hrlt hc hd j k, monomial_order hs hslt hc hd j k]

private theorem related_units {u v : RVSort M} (h : MonomialRelated r s u v) :
    iUnits u.val ↔ iUnits v.val := by
  obtain ⟨c, n, hc, rfl, rfl⟩ := h
  rw [monomial_units hr hrlt hc n, monomial_units hs hslt hc n]

end ResidueOperations
private theorem absolute_lt_one {x : VFType (M := M)} (hx : 1 < Values.vfValueHom x) :
    absoluteHom (encodedRv x) < 1 := by
  change Values.paperValueEquiv (1 : Values.GammaTop (M := M)) <
    Values.paperValueEquiv (Values.vfValueHom x) at hx
  rw [Values.paperValue_one] at hx
  exact hx

private theorem residue_of_value_one {c : RVSort M} (hc : Values.vrv c = 1) :
    ValuedModelMap.inK c := by
  apply (inK_iff c).mpr
  right
  change Values.paperValueEquiv (Values.vrv c) = 1
  rw [hc, Values.paperValue_one]

/-- At positive valuation, the first nonzero coefficient of a polynomial over a trivially
valued subfield determines its leading term together with the corresponding power. -/
private theorem polynomial_rv_monomial (E : Subfield (VFType (M := M)))
    (hE : ∀ e ∈ E, e ≠ 0 → Values.vfValueHom e = 1) (q : Polynomial E) :
    ∃ (c : RVSort M) (n : ℤ), ValuedModelMap.inK c ∧
      ∀ x : VFType (M := M), 1 < Values.vfValueHom x →
        rvHom (q.eval₂ E.subtype x) = c * rvHom x ^ n := by
  by_cases hq : q = 0
  · subst q
    exact ⟨0, 0, (inK_iff _).mpr (Or.inl rfl), fun x _ => by simp⟩
  obtain ⟨j, q₀, rfl, hq0⟩ := factor_X_nonzero_constant q hq
  let c : E := q₀.coeff 0
  have hc0 : (c : VFType (M := M)) ≠ 0 := by
    intro h0
    apply hq0
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact Subtype.ext h0
  obtain ⟨r, hr⟩ : Polynomial.X ∣ q₀ - Polynomial.C c := by
    rw [Polynomial.X_dvd_iff]
    simp [c]
  have he : q₀ = Polynomial.C c + Polynomial.X * r := by
    rw [← hr]
    ring
  refine ⟨rvHom (c : VFType (M := M)), (j : ℤ),
    residue_of_value_one (hE _ c.property hc0), ?_⟩
  intro x hx
  have hconst : rvHom (q₀.eval₂ E.subtype x) = rvHom (c : VFType (M := M)) := by
    have hqx : q₀.eval₂ E.subtype x = (c : VFType (M := M)) + x * r.eval₂ E.subtype x := by
      rw [he, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X]
      rfl
    rw [hqx]
    exact rv_const_add E hE c.property hc0 r hx
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, map_mul, map_pow, hconst, zpow_natCast,
    mul_comm]

omit model in
private theorem tuple_sorted {m : ℕ} (z : VFType (M := M)) (ys : Fin m → M)
    (hys : ∀ j, iRV (ys j)) : ∀ i,
    sortEval (contextSort (m := m) i) ((Fin.cons z.val ys : Fin (m + 1) → M) i) :=
  Fin.cases z.property hys

private theorem tuple0 {α : Type} (f : Fin 0 → α) : f = Fin.elim0 :=
  funext fun i => i.elim0

private theorem tuple1 {α : Type} (f : Fin 1 → α) : f = ![f 0] := by
  funext i
  fin_cases i
  rfl

private theorem tuple2 {α : Type} (f : Fin 2 → α) : f = ![f 0, f 1] := by
  funext i
  fin_cases i <;> rfl

private def rvTermValue {C : Set M} {m : ℕ} (p : Parameters C)
    (s : LRV.Term (Fin p.length ⊕ Fin (m + 1)))
    (hs : TmSort p.sorts (contextSort (m := m)) s = some .rv)
    (z : VFType (M := M)) (ys : Fin m → M) (hys : ∀ j, iRV (ys j)) : RVSort M :=
  ⟨s.realize (Sum.elim p.values (Fin.cons z.val ys)),
    CanonicalStructure.term_sort model p.sorts contextSort p.values (Fin.cons z.val ys)
      p.sorted (tuple_sorted z ys hys) s hs⟩

section Formulas

variable {C : Set M} {m : ℕ} (p : Parameters C) (E : Subfield (VFType (M := M)))
  (hp : ∀ i (h : iVF (p.values i)), (⟨p.values i, h⟩ : VFType (M := M)) ∈ E)
  (x y : VFType (M := M)) (ys : Fin m → M) (hys : ∀ j, iRV (ys j))
  (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : 1 < Values.vfValueHom x) (hy : 1 < Values.vfValueHom y)

local notation "Related" => MonomialRelated (encodedRv x) (encodedRv y)

include hp hx0 hy0 hx hy in
private theorem rvTerm_related (hpVF : ∀ i, iVF (p.values i))
    (hres : ∀ i, ValuedModelMap.inK (⟨ys i, hys i⟩ : RVSort M))
    (hpoly : ∀ q : Polynomial E, Related (encodedRv (q.eval₂ E.subtype x))
      (encodedRv (q.eval₂ E.subtype y)))
    (s : LRV.Term (Fin p.length ⊕ Fin (m + 1)))
    (hs : TmSort p.sorts (contextSort (m := m)) s = some .rv) :
    Related (rvTermValue p s hs x ys hys) (rvTermValue p s hs y ys hys) := by
  have hr := (rv_ne_zero x).mpr hx0
  have hs' := (rv_ne_zero y).mpr hy0
  have hrlt := absolute_lt_one hx
  have hslt := absolute_lt_one hy
  induction s with
  | var i =>
    cases i with
    | inl i =>
      have hi : p.sorts i = .rv := Option.some.inj hs
      have hiRV := p.sorted i
      rw [hi] at hiRV
      exact False.elim (TypedModelMap.not_rv_of_vf (hpVF i) hiRV)
    | inr i =>
      cases i using Fin.cases with
      | zero => cases hs
      | succ j => exact monomial_const (hres j)
  | func f ts ih =>
    obtain ⟨ha, hf⟩ := (tmSort_func_iff p.sorts (contextSort (m := m)) f ts).mp hs
    cases f with
    | vfZero => cases hf
    | vfOne => cases hf
    | vfAdd => cases hf
    | vfMul => cases hf
    | vfNeg => cases hf
    | rvZero =>
      have he (z : VFType (M := M)) : rvTermValue p (.func Fn.rvZero ts) hs z ys hys = 0 := by
        apply Subtype.ext
        let v := Sum.elim p.values (Fin.cons z.val ys)
        change Structure.funMap (L := LRV) Fn.rvZero (fun i => (ts i).realize v) = _
        rw [tuple0 (fun i => (ts i).realize v), zero_val]
        rfl
      rw [he x, he y]
      exact monomial_const ((inK_iff _).mpr (Or.inl rfl))
    | rvOne =>
      have he (z : VFType (M := M)) : rvTermValue p (.func Fn.rvOne ts) hs z ys hys = 1 := by
        apply Subtype.ext
        let v := Sum.elim p.values (Fin.cons z.val ys)
        change Structure.funMap (L := LRV) Fn.rvOne (fun i => (ts i).realize v) = _
        rw [tuple0 (fun i => (ts i).realize v), one_val]
        rfl
      rw [he x, he y]
      exact monomial_const ((inK_iff _).mpr (Or.inr (map_one absoluteHom)))
    | rvMul =>
      have he (z : VFType (M := M)) : rvTermValue p (.func Fn.rvMul ts) hs z ys hys =
          rvTermValue p (ts 0) (ha 0) z ys hys * rvTermValue p (ts 1) (ha 1) z ys hys := by
        apply Subtype.ext
        let v := Sum.elim p.values (Fin.cons z.val ys)
        change Structure.funMap (L := LRV) Fn.rvMul (fun i => (ts i).realize v) = _
        rw [tuple2 (fun i => (ts i).realize v), mul_val]
        rfl
      rw [he x, he y]
      exact monomial_mul hr hs' (ih 0 (ha 0)) (ih 1 (ha 1))
    | rvInv =>
      have he (z : VFType (M := M)) : rvTermValue p (.func Fn.rvInv ts) hs z ys hys =
          (rvTermValue p (ts 0) (ha 0) z ys hys)⁻¹ := by
        apply Subtype.ext
        let v := Sum.elim p.values (Fin.cons z.val ys)
        change Structure.funMap (L := LRV) Fn.rvInv (fun i => (ts i).realize v) = _
        rw [tuple1 (fun i => (ts i).realize v), inv_val]
        rfl
      rw [he x, he y]
      exact monomial_inv (ih 0 (ha 0))
    | kAdd =>
      have he (z : VFType (M := M)) : rvTermValue p (.func Fn.kAdd ts) hs z ys hys =
          ValuedModelMap.addK (rvTermValue p (ts 0) (ha 0) z ys hys)
            (rvTermValue p (ts 1) (ha 1) z ys hys) := by
        apply Subtype.ext
        let v := Sum.elim p.values (Fin.cons z.val ys)
        change Structure.funMap (L := LRV) Fn.kAdd (fun i => (ts i).realize v) = _
        rw [tuple2 (fun i => (ts i).realize v)]
        rfl
      rw [he x, he y]
      exact monomial_addK hr hs' hrlt hslt (ih 0 (ha 0)) (ih 1 (ha 1))
    | kNeg =>
      have he (z : VFType (M := M)) : rvTermValue p (.func Fn.kNeg ts) hs z ys hys =
          ValuedModelMap.negK (rvTermValue p (ts 0) (ha 0) z ys hys) := by
        apply Subtype.ext
        let v := Sum.elim p.values (Fin.cons z.val ys)
        change Structure.funMap (L := LRV) Fn.kNeg (fun i => (ts i).realize v) = _
        rw [tuple1 (fun i => (ts i).realize v)]
        rfl
      rw [he x, he y]
      exact monomial_negK hr hs' hrlt hslt (ih 0 (ha 0))
    | rvMap =>
      let q := toPolynomial p E hp (ts 0)
      have he (z : VFType (M := M)) : rvTermValue p (.func Fn.rvMap ts) hs z ys hys =
          encodedRv (q.eval₂ E.subtype z) := by
        apply Subtype.ext
        let v := Sum.elim p.values (Fin.cons z.val ys)
        change Structure.funMap (L := LRV) Fn.rvMap (fun i => (ts i).realize v) = _
        rw [tuple1 (fun i => (ts i).realize v)]
        change iRv ((ts 0).realize (Sum.elim p.values (Fin.cons z.val ys))) = _
        rw [MixedPolynomialSyntax.realizes p E hp (ts 0) (ha 0) z ys]
        rfl
      rw [he x, he y]
      exact hpoly q

include hp hx0 hy0 hx hy in
private theorem qf_related
    (hterm : ∀ (s : LRV.Term (Fin p.length ⊕ Fin (m + 1)))
      (hs : TmSort p.sorts (contextSort (m := m)) s = some .rv),
      Related (rvTermValue p s hs x ys hys) (rvTermValue p s hs y ys hys))
    (hqzero : ∀ q : Polynomial E, q.eval₂ E.subtype x = 0 ↔ q.eval₂ E.subtype y = 0)
    (φ : LRV.BoundedFormula (Fin p.length) (m + 1)) (hqf : φ.IsQF)
    (hws : WellSorted p.sorts (contextSort (m := m)) φ) :
    φ.Realize p.values (Fin.cons x.val ys) ↔ φ.Realize p.values (Fin.cons y.val ys) := by
  have hr := (rv_ne_zero x).mpr hx0
  have hs' := (rv_ne_zero y).mpr hy0
  have hrlt := absolute_lt_one hx
  have hslt := absolute_lt_one hy
  induction hqf with
  | falsum => exact Iff.rfl
  | of_isAtomic hatom =>
    cases hatom with
    | equal s t =>
      cases hws with
      | @equal _ _ _ _ σ hs ht =>
        cases σ with
        | rv => exact related_eq hr hs' hrlt hslt (hterm s hs) (hterm t ht)
        | vf =>
          let q := toPolynomial p E hp s - toPolynomial p E hp t
          have he (z : VFType (M := M)) : (s.bdEqual t).Realize p.values (Fin.cons z.val ys) ↔
              q.eval₂ E.subtype z = 0 := by
            change s.realize _ = t.realize _ ↔ _
            rw [MixedPolynomialSyntax.realizes p E hp s hs z ys,
              MixedPolynomialSyntax.realizes p E hp t ht z ys]
            exact Subtype.val_inj.trans (by simp only [q, Polynomial.eval₂_sub, sub_eq_zero])
          exact (he x).trans ((hqzero q).trans (he y).symm)
    | rel f ts =>
      cases hws with
      | rel _ _ _ hts =>
        cases f with
        | memUnits =>
          have he (z : VFType (M := M)) :
              (BoundedFormula.rel Rel.memUnits ts).Realize p.values (Fin.cons z.val ys) ↔
                iUnits (rvTermValue p (ts 0) (hts 0) z ys hys).val := by
            let v := Sum.elim p.values (Fin.cons z.val ys)
            change Structure.RelMap (L := LRV) Rel.memUnits (fun i => (ts i).realize v) ↔ _
            rw [tuple1 (fun i => (ts i).realize v)]
            rfl
          exact (he x).trans ((related_units hr hs' hrlt hslt (hterm (ts 0) (hts 0))).trans (he y).symm)
        | rvLe =>
          have he (z : VFType (M := M)) :
              (BoundedFormula.rel Rel.rvLe ts).Realize p.values (Fin.cons z.val ys) ↔
                iLe (rvTermValue p (ts 0) (hts 0) z ys hys).val
                  (rvTermValue p (ts 1) (hts 1) z ys hys).val := by
            let v := Sum.elim p.values (Fin.cons z.val ys)
            change Structure.RelMap (L := LRV) Rel.rvLe (fun i => (ts i).realize v) ↔ _
            rw [tuple2 (fun i => (ts i).realize v)]
            rfl
          exact (he x).trans ((related_order hr hs' hrlt hslt
            (hterm (ts 0) (hts 0)) (hterm (ts 1) (hts 1))).trans (he y).symm)
        | memVF =>
          have ht (z : VFType (M := M)) :
              (BoundedFormula.rel Rel.memVF ts).Realize p.values (Fin.cons z.val ys) := by
            let v := Sum.elim p.values (Fin.cons z.val ys)
            change Structure.RelMap (L := LRV) Rel.memVF (fun i => (ts i).realize v)
            rw [tuple1 (fun i => (ts i).realize v)]
            exact CanonicalStructure.term_sort model p.sorts contextSort p.values (Fin.cons z.val ys)
              p.sorted (tuple_sorted z ys hys) (ts 0) (hts 0)
          exact iff_of_true (ht x) (ht y)
        | memRV =>
          have ht (z : VFType (M := M)) :
              (BoundedFormula.rel Rel.memRV ts).Realize p.values (Fin.cons z.val ys) := by
            let v := Sum.elim p.values (Fin.cons z.val ys)
            change Structure.RelMap (L := LRV) Rel.memRV (fun i => (ts i).realize v)
            rw [tuple1 (fun i => (ts i).realize v)]
            exact (rvTermValue p (ts 0) (hts 0) z ys hys).property
          exact iff_of_true (ht x) (ht y)
  | @imp φ ψ hφ hψ ihφ ihψ =>
    cases hws with
    | imp _ hwφ hwψ => exact imp_congr (ihφ hwφ) (ihψ hwψ)

end Formulas

section DefinableSets

variable (E : Subfield (VFType (M := M)))
  (hE : ∀ e ∈ E, e ≠ 0 → Values.vfValueHom e = 1)
  (hc : CanonicalStructure.IsCanonical (M := M))

include hE hc

/-- Lemma 7.1. Nonzero elements of positive valuation have the same type over a trivially
valued subfield, with any tuple of residue-field elements as extra arguments. -/
theorem positive_type {C : Set M}
    (hC : ∀ c ∈ C, ∃ h : iVF c, (⟨c, h⟩ : VFType (M := M)) ∈ E)
    {m : ℕ} (U : Set (Fin (m + 1) → M)) (hU : C.Definable LRV U)
    {t t' : VFType (M := M)} (ht0 : t ≠ 0) (ht0' : t' ≠ 0)
    (ht : 1 < Values.vfValueHom t) (ht' : 1 < Values.vfValueHom t')
    (ys : Fin m → M) (hys : ∀ j, iRV (ys j))
    (hres : ∀ j, ys j = iRVZero ∨ Values.vrv (⟨ys j, hys j⟩ : RVSort M) = 1) :
    (Fin.cons t.val ys : Fin (m + 1) → M) ∈ U ↔ (Fin.cons t'.val ys : Fin (m + 1) → M) ∈ U := by
  let U' := U ∩ {z | ∀ i, sortEval (contextSort i) (z i)}
  have hU' : DefinableOver C contextSort U' :=
    raw_definableOver_sorted hc C _ U' (hU.inter (sorted_definable C _)) (fun _ hz => hz.2)
  obtain ⟨p, ψ, hqf, hws, heq⟩ := DefinableOver.quantifier_free model hU'
  have hmem (z : VFType (M := M)) :
      (Fin.cons z.val ys : Fin (m + 1) → M) ∈ U ↔ ψ.Realize p.values (Fin.cons z.val ys) := by
    have hsort := tuple_sorted z ys hys
    have hu : (Fin.cons z.val ys : Fin (m + 1) → M) ∈ U ↔ Fin.cons z.val ys ∈ U' :=
      ⟨fun hz => ⟨hz, hsort⟩, fun hz => hz.1⟩
    rw [hu, heq]
    exact ⟨fun hz => hz.2, fun hz => ⟨hsort, hz⟩⟩
  have hpVF (i : Fin p.length) : iVF (p.values i) := (hC _ (p.mem_base i)).choose
  have hp (i : Fin p.length) (hi : iVF (p.values i)) : (⟨p.values i, hi⟩ : VFType (M := M)) ∈ E :=
    (hC _ (p.mem_base i)).choose_spec
  have hresidue (i : Fin m) : ValuedModelMap.inK (⟨ys i, hys i⟩ : RVSort M) := by
    rcases hres i with hz | hv
    · exact (inK_iff _).mpr (Or.inl (Subtype.ext (hz.trans zero_val.symm)))
    · exact residue_of_value_one hv
  have hpoly (q : Polynomial E) : MonomialRelated (encodedRv t) (encodedRv t')
      (encodedRv (q.eval₂ E.subtype t)) (encodedRv (q.eval₂ E.subtype t')) := by
    obtain ⟨c, n, hcoef, he⟩ := polynomial_rv_monomial E hE q
    exact ⟨c, n, hcoef, he t ht, he t' ht'⟩
  have hqzero (q : Polynomial E) : q.eval₂ E.subtype t = 0 ↔ q.eval₂ E.subtype t' = 0 := by
    have hz : MonomialRelated (encodedRv t) (encodedRv t') 0 0 :=
      monomial_const ((inK_iff _).mpr (Or.inl rfl))
    have he := related_eq ((rv_ne_zero t).mpr ht0) ((rv_ne_zero t').mpr ht0')
      (absolute_lt_one ht) (absolute_lt_one ht') (hpoly q) hz
    change iRv (q.eval₂ E.subtype t).val = (0 : RVSort M).val ↔
      iRv (q.eval₂ E.subtype t').val = (0 : RVSort M).val at he
    simpa only [zero_val, encodedRv_zero_iff] using he
  rw [hmem, hmem]
  exact qf_related p E hp t t' ys hys ht0 ht0' ht ht'
    (rvTerm_related p E hp t t' ys hys ht0 ht0' ht ht' hpVF hresidue hpoly) hqzero ψ hqf hws

/-- The positive infinitesimal type with residue coordinates indexed by a finite type. -/
theorem positive_type_sum {C : Set M}
    (hC : ∀ c ∈ C, ∃ h : iVF c, (⟨c, h⟩ : VFType (M := M)) ∈ E)
    {β : Type} [finiteIndex : Finite β] (U : Set (Unit ⊕ β → M)) (hU : C.Definable LRV U)
    {t t' : VFType (M := M)} (ht0 : t ≠ 0) (ht0' : t' ≠ 0)
    (ht : 1 < Values.vfValueHom t) (ht' : 1 < Values.vfValueHom t')
    (ys : β → M) (hys : ∀ j, iRV (ys j))
    (hres : ∀ j, ys j = iRVZero ∨ Values.vrv (⟨ys j, hys j⟩ : RVSort M) = 1) :
    Sum.elim (fun _ => t.val) ys ∈ U ↔ Sum.elim (fun _ => t'.val) ys ∈ U := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  let g : Unit ⊕ β → Fin (m + 1) := Sum.elim (fun _ => 0) (fun j => (e j).succ)
  have hU' : C.Definable LRV ((fun z : Fin (m + 1) → M => z ∘ g) ⁻¹' U) := hU.preimage_comp g
  have hcomp (z : VFType (M := M)) :
      (Fin.cons z.val (ys ∘ e.symm) : Fin (m + 1) → M) ∘ g = Sum.elim (fun _ => z.val) ys := by
    funext j
    cases j with
    | inl j => rfl
    | inr j => simp [g]
  have h := positive_type E hE hc hC _ hU' ht0 ht0' ht ht' (ys ∘ e.symm)
    (fun j => hys (e.symm j)) (fun j => hres (e.symm j))
  simpa only [Set.mem_preimage, hcomp] using h

/-- Every unary definable set over the trivially valued subfield has constant membership
on nonzero elements of positive valuation. -/
theorem positive_type_set {C : Set M}
    (hC : ∀ c ∈ C, ∃ h : iVF c, (⟨c, h⟩ : VFType (M := M)) ∈ E)
    (D : Set M) (hD : C.Definable₁ LRV D) (t t' : VFType (M := M))
    (ht0 : t ≠ 0) (ht0' : t' ≠ 0)
    (ht : 1 < Values.vfValueHom t) (ht' : 1 < Values.vfValueHom t') : t.val ∈ D ↔ t'.val ∈ D :=
  positive_type E hE hc hC (m := 0) {z : Fin 1 → M | z 0 ∈ D} hD ht0 ht0' ht ht'
    Fin.elim0 (fun j => j.elim0) (fun j => j.elim0)

end DefinableSets

end MotivicDuality.Section7
