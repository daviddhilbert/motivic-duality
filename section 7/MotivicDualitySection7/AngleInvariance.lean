import MotivicDualitySection7.PositiveType
import Mathlib.Algebra.Category.Grp.Injective

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section7

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section8.SameType
open CanonicalRV RVOperations

variable {M : Type} [modelStructure : LRV.Structure M] [model : M ⊨ Axioms.ACVF]

private abbrev AngleValueUnits (M : Type) [valueStructure : LRV.Structure M]
    [valueModel : M ⊨ Axioms.ACVF] :=
  (MonoidWithZeroHom.ValueGroup₀ (.ofClass (Values.presentationValuation (M := M))))ˣ

private theorem angle_absolute_eq_iff (r s : RVSort M) :
    absoluteHom r = absoluteHom s ↔ Values.vrv r = Values.vrv s :=
  (Values.paperValueEquiv (M := M)).injective.eq_iff

private theorem angle_absolute_one_iff (r : RVSort M) :
    absoluteHom r = 1 ↔ Values.vrv r = 1 := by
  rw [← map_one absoluteHom, angle_absolute_eq_iff, RVOperations.vrv_one]

private theorem angle_inK_iff (r : RVSort M) :
    ValuedModelMap.inK r ↔ r = 0 ∨ Values.vrv r = 1 := by
  rw [inK_iff, angle_absolute_one_iff]

private def angleValueUnit (r : RVSort M) (hr : r ≠ 0) : AngleValueUnits M :=
  Units.mk0 (absoluteHom r) (fun h => hr ((absolute_eq_zero r).mp h))

/-- The units of value one are divisible, so a character on the cyclic group generated
by a nonidentity value extends to the entire value group. -/
private theorem exists_angle_character (g : AngleValueUnits M) (hg : g ≠ 1)
    (c : (RVSort M)ˣ) (hc : absoluteHom (c : RVSort M) = 1) :
    ∃ χ : AngleValueUnits M →* (RVSort M)ˣ,
      (∀ v, absoluteHom (χ v : RVSort M) = 1) ∧ χ g = c := by
  let val : (RVSort M)ˣ →* AngleValueUnits M := Units.map absoluteHom.toMonoidHom
  let K := val.ker
  have hmem (r : (RVSort M)ˣ) : r ∈ K ↔ absoluteHom (r : RVSort M) = 1 :=
    ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
  let algClosedVF : IsAlgClosed (VFType (M := M)) := VFAlgClosed.isAlgClosed_vfType
  let divisibleNat : DivisibleBy (Additive K) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn r
    let s : (RVSort M)ˣ := r.toMul
    obtain ⟨b, hb⟩ := encodedRv_surjective (s : RVSort M)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq b (Nat.pos_of_ne_zero hn)
    have hpow : rvHom a ^ n = (s : RVSort M) := by
      rw [← map_pow, ha]
      exact hb
    have ha0 : rvHom a ≠ 0 := by
      intro hz
      exact s.ne_zero (by rw [← hpow, hz, zero_pow hn])
    let t := Units.mk0 (rvHom a) ha0
    have htK : t ∈ K := by
      apply (hmem t).mpr
      apply (pow_eq_one_iff_of_nonneg (zero_le (a := absoluteHom (rvHom a))) hn).mp
      change absoluteHom (rvHom a) ^ n = 1
      rw [← map_pow, hpow]
      exact (hmem s).mp r.toMul.property
    refine ⟨Additive.ofMul (⟨t, htK⟩ : K), ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact hpow)
  let divisibleInt : DivisibleBy (Additive K) ℤ :=
    AddGroup.divisibleByIntOfDivisibleByNat (Additive K)
  let i : ℤ →+ Additive (AngleValueUnits M) := zmultiplesHom _ (Additive.ofMul g)
  have hi : Function.Injective i := by
    have hg0 : 0 < g.val := pos_iff_ne_zero.mpr g.ne_zero
    have hg1 : g.val ≠ 1 := fun h => hg (Units.ext h)
    intro m n h
    apply zpow_right_injective₀ hg0 hg1
    have he := congrArg (fun x : Additive (AngleValueUnits M) => x.toMul.val) h
    change (g ^ m).val = (g ^ n).val at he
    simpa only [Units.val_zpow_eq_zpow_val] using he
  let d : K := ⟨c, (hmem c).mpr hc⟩
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible (Additive K)).extension_property_addMonoidHom
    i hi (zmultiplesHom _ (Additive.ofMul d))
  let χ := K.subtype.comp f.toMultiplicativeRight
  refine ⟨χ, fun v => (hmem _).mp (f (Additive.ofMul v)).toMul.property, ?_⟩
  have h := DFunLike.congr_fun hf (1 : ℤ)
  change f ((1 : ℤ) • Additive.ofMul g) = (1 : ℤ) • Additive.ofMul d at h
  rw [one_zsmul, one_zsmul] at h
  exact congrArg (fun x : Additive K => (x.toMul : (RVSort M)ˣ)) h

/-- Multiplying each nonzero leading term by the character of its value extends over zero. -/
private def angleMap (χ : AngleValueUnits M →* (RVSort M)ˣ) : RVSort M →*₀ RVSort M := by
  letI rvDecidableEq : DecidableEq (RVSort M) := Classical.decEq _
  let valueOnUnits := Units.map (absoluteHom (M := M)).toMonoidHom
  let twist := MonoidHom.id ((RVSort M)ˣ) * χ.comp valueOnUnits
  exact (WithZero.lift' ((Units.coeHom (RVSort M)).comp twist)).comp
    WithZero.withZeroUnitsEquiv.symm.toMonoidWithZeroHom

private theorem angleMap_apply_ne_zero (χ : AngleValueUnits M →* (RVSort M)ˣ)
    {r : RVSort M} (hr : r ≠ 0) :
    angleMap χ r = r * (χ (angleValueUnit r hr) : RVSort M) := by
  change angleMap χ (↑(Units.mk0 r hr)) = _
  unfold angleMap
  simp only [MonoidWithZeroHom.comp_apply, MulEquiv.coe_toMonoidWithZeroHom,
    WithZero.withZeroUnitsEquiv_symm_apply_coe, WithZero.lift'_coe, MonoidHom.comp_apply,
    Units.coeHom_apply, MonoidHom.mul_apply, MonoidHom.id_apply, Units.val_mul]
  have hvalue : Units.map (absoluteHom (M := M)).toMonoidHom (Units.mk0 r hr) =
      angleValueUnit r hr := Units.ext rfl
  rw [hvalue, Units.val_mk0]

/-- A character with residue-unit values preserves the valuation on every leading term. -/
private theorem angleMap_absolute (χ : AngleValueUnits M →* (RVSort M)ˣ)
    (hχ : ∀ g, absoluteHom (χ g : RVSort M) = 1) (r : RVSort M) :
    absoluteHom (angleMap χ r) = absoluteHom r := by
  obtain rfl | hr := eq_or_ne r 0
  · rw [map_zero]
  · rw [angleMap_apply_ne_zero χ hr, map_mul, hχ, mul_one]

private theorem angleMap_injective (χ : AngleValueUnits M →* (RVSort M)ˣ)
    (hχ : ∀ g, absoluteHom (χ g : RVSort M) = 1) :
    Function.Injective (angleMap χ) := by
  intro r s hrs
  have hval : absoluteHom r = absoluteHom s := by
    rw [← angleMap_absolute χ hχ r, ← angleMap_absolute χ hχ s, hrs]
  obtain rfl | hr := eq_or_ne r 0
  · exact ((absolute_eq_zero s).mp (hval.symm.trans (map_zero absoluteHom))).symm
  have hs : s ≠ 0 := fun h => hr ((absolute_eq_zero r).mp (hval.trans
    ((absolute_eq_zero s).mpr h)))
  have he : angleValueUnit r hr = angleValueUnit s hs := Units.ext hval
  rw [angleMap_apply_ne_zero χ hr, angleMap_apply_ne_zero χ hs, he] at hrs
  exact mul_right_cancel₀ (χ (angleValueUnit s hs)).ne_zero hrs

private theorem angleMap_residue (χ : AngleValueUnits M →* (RVSort M)ˣ)
    (r : RVSort M) (hr : ValuedModelMap.inK r) : angleMap χ r = r := by
  rcases (inK_iff r).mp hr with rfl | hr1
  · exact map_zero _
  have hr0 : r ≠ 0 := fun h => zero_ne_one (((absolute_eq_zero r).mpr h).symm.trans hr1)
  rw [angleMap_apply_ne_zero χ hr0, show angleValueUnit r hr0 = 1 from Units.ext hr1,
    map_one, Units.val_one, mul_one]

private theorem exists_angle_map (u u' : RVSort M) (hu0 : u ≠ 0) (hu : Values.vrv u ≠ 1)
    (huu' : Values.vrv u = Values.vrv u') :
    ∃ σ : RVSort M →*₀ RVSort M, Function.Injective σ ∧
      (∀ r, absoluteHom (σ r) = absoluteHom r) ∧
      (∀ r, ValuedModelMap.inK r → σ r = r) ∧ σ u = u' := by
  have huabs : absoluteHom u ≠ 1 := fun h => hu ((angle_absolute_one_iff u).mp h)
  have hval := (angle_absolute_eq_iff u u').mpr huu'
  have hu'0 : u' ≠ 0 := fun h => hu0 ((absolute_eq_zero u).mp
    (hval.trans ((absolute_eq_zero u').mpr h)))
  let g := angleValueUnit u hu0
  have hg : g ≠ 1 := fun h => huabs (congrArg Units.val h)
  let c := Units.mk0 (u' / u) (div_ne_zero hu'0 hu0)
  have hc : absoluteHom (c : RVSort M) = 1 := by
    change absoluteHom (u' / u) = 1
    rw [map_div₀, ← hval, div_self ((absolute_eq_zero u).not.mpr hu0)]
  obtain ⟨χ, hχ, hχg⟩ := exists_angle_character g hg c hc
  refine ⟨angleMap χ, angleMap_injective χ hχ, angleMap_absolute χ hχ,
    angleMap_residue χ, ?_⟩
  rw [angleMap_apply_ne_zero χ hu0, hχg]
  change u * (u' / u) = u'
  rw [mul_comm, div_mul_cancel₀ _ hu0]

private theorem angle_tuple0 {A : Type} (f : Fin 0 → A) : f = Fin.elim0 :=
  funext fun i => i.elim0

private theorem angle_tuple1 {A : Type} (f : Fin 1 → A) : f = ![f 0] := by
  funext i
  fin_cases i
  rfl

private theorem angle_tuple2 {A : Type} (f : Fin 2 → A) : f = ![f 0, f 1] := by
  funext i
  fin_cases i <;> rfl

omit model in
private theorem angle_eval0 {A : Type} (f : Fn 0) (ts : Fin 0 → LRV.Term A) (v : A → M) :
    (Term.func f ts).realize v = Structure.funMap (L := LRV) f Fin.elim0 := by
  change Structure.funMap (L := LRV) f (fun i => (ts i).realize v) = _
  exact congrArg (Structure.funMap (L := LRV) f) (angle_tuple0 (fun i => (ts i).realize v))

omit model in
private theorem angle_eval1 {A : Type} (f : Fn 1) (ts : Fin 1 → LRV.Term A) (v : A → M) :
    (Term.func f ts).realize v = Structure.funMap (L := LRV) f ![(ts 0).realize v] := by
  change Structure.funMap (L := LRV) f (fun i => (ts i).realize v) = _
  exact congrArg (Structure.funMap (L := LRV) f) (angle_tuple1 (fun i => (ts i).realize v))

omit model in
private theorem angle_eval2 {A : Type} (f : Fn 2) (ts : Fin 2 → LRV.Term A) (v : A → M) :
    (Term.func f ts).realize v =
      Structure.funMap (L := LRV) f ![(ts 0).realize v, (ts 1).realize v] := by
  change Structure.funMap (L := LRV) f (fun i => (ts i).realize v) = _
  exact congrArg (Structure.funMap (L := LRV) f) (angle_tuple2 (fun i => (ts i).realize v))

section ResidueOperations

variable (σ : RVSort M → RVSort M)
  (hσabs : ∀ r, absoluteHom (σ r) = absoluteHom r)
  (hσres : ∀ r, ValuedModelMap.inK r → σ r = r)

include hσabs in
private theorem angle_inK (r : RVSort M) :
    ValuedModelMap.inK (σ r) ↔ ValuedModelMap.inK r := by
  rw [inK_iff (σ r), inK_iff r, ← absolute_eq_zero (σ r), ← absolute_eq_zero r, hσabs]

include hσabs hσres in
private theorem angle_addK (r s : RVSort M) :
    ValuedModelMap.addK (σ r) (σ s) = σ (ValuedModelMap.addK r s) := by
  rw [hσres _ (addK_inK r s)]
  by_cases h : ValuedModelMap.inK r ∧ ValuedModelMap.inK s
  · rw [hσres r h.1, hσres s h.2]
  · have hout := not_and_or.mp h
    have hout' : ¬ ValuedModelMap.inK (σ r) ∨ ¬ ValuedModelMap.inK (σ s) := by
      rwa [angle_inK σ hσabs r, angle_inK σ hσabs s]
    rw [ValuedModelMap.addK_junk _ _ hout, ValuedModelMap.addK_junk _ _ hout']

include hσabs hσres in
private theorem angle_negK (r : RVSort M) :
    ValuedModelMap.negK (σ r) = σ (ValuedModelMap.negK r) := by
  rw [hσres _ (negK_inK r)]
  by_cases h : ValuedModelMap.inK r
  · rw [hσres r h]
  · rw [ValuedModelMap.negK_junk _ h,
      ValuedModelMap.negK_junk _ (h ∘ (angle_inK σ hσabs r).mp)]

end ResidueOperations

/-- Field terms are constant in the two assignments. RV terms are transported by the map. -/
private def AngleTermCompatible (E : Subfield (VFType (M := M))) (σ : RVSort M → RVSort M)
    (s : SortTag) (x y : M) : Prop :=
  match s with
  | .vf => ∃ r : E, x = r.val.val ∧ y = r.val.val
  | .rv => ∃ r : RVSort M, x = r.val ∧ y = (σ r).val

section Syntax

variable {C : Set M} {n : ℕ} (p : Parameters C) (E : Subfield (VFType (M := M)))
  (hE : ∀ e ∈ E, e ≠ 0 → Values.vfValueHom e = 1)
  (hpVF : ∀ i, iVF (p.values i))
  (hp : ∀ i (hi : iVF (p.values i)), (⟨p.values i, hi⟩ : VFType (M := M)) ∈ E)
  (σ : RVSort M → RVSort M)
  (hσinj : Function.Injective σ)
  (hσabs : ∀ r, absoluteHom (σ r) = absoluteHom r)
  (hσres : ∀ r, ValuedModelMap.inK r → σ r = r)
  (hσmul : ∀ r s, σ (r * s) = σ r * σ s)
  (hσinv : ∀ r, σ r⁻¹ = (σ r)⁻¹)
  (a : Fin n → RVSort M)

local notation "v" => Sum.elim p.values (fun i => Subtype.val (a i))
local notation "v'" => Sum.elim p.values (fun i => Subtype.val (σ (a i)))

include hE hpVF hp hσabs hσres hσmul hσinv in
private theorem angle_term (t : LRV.Term (Fin p.length ⊕ Fin n)) (s : SortTag)
    (ht : TmSort p.sorts (fun _ => .rv) t = some s) :
    AngleTermCompatible E σ s (t.realize v) (t.realize v') := by
  induction t generalizing s with
  | var i =>
    cases i with
    | inl i =>
      have hi : p.sorts i = s := Option.some.inj ht
      subst s
      cases hsort : p.sorts i with
      | vf => exact ⟨⟨⟨p.values i, hpVF i⟩, hp i (hpVF i)⟩, rfl, rfl⟩
      | rv =>
        have hi := p.sorted i
        rw [hsort] at hi
        exact False.elim (TypedModelMap.not_rv_of_vf (hpVF i) hi)
    | inr i =>
      have hi : SortTag.rv = s := Option.some.inj ht
      subst s
      exact ⟨a i, rfl, rfl⟩
  | func f ts ih =>
    obtain ⟨ha, rfl⟩ := (tmSort_func_iff p.sorts (fun _ => .rv) f ts).mp ht
    cases f with
    | vfZero =>
      refine ⟨0, ?_, ?_⟩ <;> rw [angle_eval0] <;> rfl
    | vfOne =>
      refine ⟨1, ?_, ?_⟩ <;> rw [angle_eval0] <;> rfl
    | vfAdd =>
      obtain ⟨r, h₁, h₁'⟩ := ih 0 .vf (ha 0)
      obtain ⟨s, h₂, h₂'⟩ := ih 1 .vf (ha 1)
      refine ⟨r + s, ?_, ?_⟩
      · rw [angle_eval2, h₁, h₂]
        rfl
      · rw [angle_eval2, h₁', h₂']
        rfl
    | vfMul =>
      obtain ⟨r, h₁, h₁'⟩ := ih 0 .vf (ha 0)
      obtain ⟨s, h₂, h₂'⟩ := ih 1 .vf (ha 1)
      refine ⟨r * s, ?_, ?_⟩
      · rw [angle_eval2, h₁, h₂]
        rfl
      · rw [angle_eval2, h₁', h₂']
        rfl
    | vfNeg =>
      obtain ⟨r, h, h'⟩ := ih 0 .vf (ha 0)
      refine ⟨-r, ?_, ?_⟩
      · rw [angle_eval1, h]
        rfl
      · rw [angle_eval1, h']
        rfl
    | rvZero =>
      have h : σ 0 = 0 := hσres _ ((inK_iff _).mpr (Or.inl rfl))
      refine ⟨0, ?_, ?_⟩
      · rw [angle_eval0, zero_val]
        rfl
      · rw [angle_eval0, h, zero_val]
        rfl
    | rvOne =>
      have h : σ 1 = 1 := hσres _ ((inK_iff _).mpr (Or.inr (map_one absoluteHom)))
      refine ⟨1, ?_, ?_⟩
      · rw [angle_eval0, one_val]
        rfl
      · rw [angle_eval0, h, one_val]
        rfl
    | rvMul =>
      obtain ⟨r, h₁, h₁'⟩ := ih 0 .rv (ha 0)
      obtain ⟨s, h₂, h₂'⟩ := ih 1 .rv (ha 1)
      refine ⟨r * s, ?_, ?_⟩
      · rw [angle_eval2, h₁, h₂, mul_val]
        rfl
      · rw [angle_eval2, h₁', h₂', hσmul, mul_val]
        rfl
    | rvInv =>
      obtain ⟨r, h, h'⟩ := ih 0 .rv (ha 0)
      refine ⟨r⁻¹, ?_, ?_⟩
      · rw [angle_eval1, h, inv_val]
        rfl
      · rw [angle_eval1, h', hσinv, inv_val]
        rfl
    | kAdd =>
      obtain ⟨r, h₁, h₁'⟩ := ih 0 .rv (ha 0)
      obtain ⟨s, h₂, h₂'⟩ := ih 1 .rv (ha 1)
      refine ⟨ValuedModelMap.addK r s, ?_, ?_⟩
      · rw [angle_eval2, h₁, h₂]
        rfl
      · rw [angle_eval2, h₁', h₂', ← angle_addK σ hσabs hσres]
        rfl
    | kNeg =>
      obtain ⟨r, h, h'⟩ := ih 0 .rv (ha 0)
      refine ⟨ValuedModelMap.negK r, ?_, ?_⟩
      · rw [angle_eval1, h]
        rfl
      · rw [angle_eval1, h', ← angle_negK σ hσabs hσres]
        rfl
    | rvMap =>
      obtain ⟨r, h, h'⟩ := ih 0 .vf (ha 0)
      have hr : ValuedModelMap.inK (rvHom r.val) := by
        apply (inK_iff _).mpr
        by_cases hr : r.val = 0
        · exact Or.inl (by rw [hr, map_zero])
        · right
          change Values.paperValueEquiv (Values.vfValueHom r.val) = 1
          rw [hE r.val r.property hr, Values.paperValue_one]
      refine ⟨rvHom r.val, ?_, ?_⟩
      · rw [angle_eval1, h]
        rfl
      · rw [angle_eval1, h', hσres _ hr]
        rfl

include hE hpVF hp hσinj hσabs hσres hσmul hσinv in
private theorem angle_qf (φ : LRV.BoundedFormula (Fin p.length) n) (hqf : φ.IsQF)
    (hws : WellSorted p.sorts (fun _ => .rv) φ) :
    φ.Realize p.values (fun i => (a i).val) ↔
      φ.Realize p.values (fun i => (σ (a i)).val) := by
  have hterm (t : LRV.Term (Fin p.length ⊕ Fin n)) (s : SortTag)
      (ht : TmSort p.sorts (fun _ => .rv) t = some s) :=
    angle_term p E hE hpVF hp σ hσabs hσres hσmul hσinv a t s ht
  induction hqf with
  | falsum => exact Iff.rfl
  | of_isAtomic hatom =>
    cases hatom with
    | equal t u =>
      cases hws with
      | @equal _ _ _ _ s ht hu =>
        cases s with
        | vf =>
          obtain ⟨r, h₁, h₁'⟩ := hterm t .vf ht
          obtain ⟨s, h₂, h₂'⟩ := hterm u .vf hu
          change t.realize v = u.realize v ↔ t.realize v' = u.realize v'
          rw [h₁, h₂, h₁', h₂']
        | rv =>
          obtain ⟨r, h₁, h₁'⟩ := hterm t .rv ht
          obtain ⟨s, h₂, h₂'⟩ := hterm u .rv hu
          change t.realize v = u.realize v ↔ t.realize v' = u.realize v'
          rw [h₁, h₂, h₁', h₂', Subtype.val_inj, Subtype.val_inj, hσinj.eq_iff]
    | rel f ts =>
      cases hws with
      | rel _ _ _ hts =>
        change Structure.RelMap (L := LRV) f (fun i => (ts i).realize v) ↔
          Structure.RelMap (L := LRV) f (fun i => (ts i).realize v')
        cases f with
        | memVF =>
          obtain ⟨r, h, h'⟩ := hterm (ts 0) .vf (hts 0)
          rw [angle_tuple1 (fun i => (ts i).realize v),
            angle_tuple1 (fun i => (ts i).realize v'), h, h']
        | memRV =>
          obtain ⟨r, h, h'⟩ := hterm (ts 0) .rv (hts 0)
          rw [angle_tuple1 (fun i => (ts i).realize v),
            angle_tuple1 (fun i => (ts i).realize v'), h, h']
          exact iff_of_true r.property (σ r).property
        | memUnits =>
          obtain ⟨r, h, h'⟩ := hterm (ts 0) .rv (hts 0)
          rw [angle_tuple1 (fun i => (ts i).realize v),
            angle_tuple1 (fun i => (ts i).realize v'), h, h']
          change iUnits r.val ↔ iUnits (σ r).val
          by_cases hr : r = 0
          · subst r
            rw [hσres _ ((inK_iff _).mpr (Or.inl rfl))]
          · have hσr : σ r ≠ 0 := fun hz =>
              hr ((absolute_eq_zero r).mp ((hσabs r).symm.trans
                ((absolute_eq_zero (σ r)).mpr hz)))
            rw [units_iff_absolute_one r hr, units_iff_absolute_one (σ r) hσr, hσabs]
        | rvLe =>
          obtain ⟨r, h₁, h₁'⟩ := hterm (ts 0) .rv (hts 0)
          obtain ⟨s, h₂, h₂'⟩ := hterm (ts 1) .rv (hts 1)
          rw [angle_tuple2 (fun i => (ts i).realize v),
            angle_tuple2 (fun i => (ts i).realize v'), h₁, h₂, h₁', h₂']
          change iLe r.val s.val ↔ iLe (σ r).val (σ s).val
          rw [Values.valueEquiv_rv_le Values.presentationValuation Values.presentation_compatible,
            Values.valueEquiv_rv_le Values.presentationValuation Values.presentation_compatible]
          change absoluteHom s ≤ absoluteHom r ↔ absoluteHom (σ s) ≤ absoluteHom (σ r)
          rw [hσabs, hσabs]
  | @imp φ ψ hφ hψ ihφ ihψ =>
    cases hws with
    | imp _ hwφ hwψ => exact imp_congr (ihφ hwφ) (ihψ hwψ)

end Syntax

private theorem definable_angle_map (hc : CanonicalStructure.IsCanonical (M := M))
    {C : Set M} {ι : Type} [finiteIndex : Finite ι]
    (U : Set (ι → M)) (hU : C.Definable LRV U)
    (σ : RVSort M → RVSort M) (a : ι → RVSort M)
    (htransfer : ∀ {n : ℕ} (p : Parameters C) (b : Fin n → RVSort M)
      (ψ : LRV.BoundedFormula (Fin p.length) n), ψ.IsQF →
      WellSorted p.sorts (fun _ => .rv) ψ →
      (ψ.Realize p.values (fun i => (b i).val) ↔
        ψ.Realize p.values (fun i => (σ (b i)).val))) :
    (fun i => (a i).val) ∈ U ↔ (fun i => (σ (a i)).val) ∈ U := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let s : Fin n → SortTag := fun _ => .rv
  let U' : Set (Fin n → M) := {x | x ∘ e ∈ U} ∩ {x | ∀ i, sortEval (s i) (x i)}
  have hU' : DefinableOver C s U' :=
    raw_definableOver_sorted hc C s U' ((hU.preimage_comp e).inter (sorted_definable C s))
      (fun _ hx => hx.2)
  obtain ⟨p, ψ, hqf, hws, heq⟩ := DefinableOver.quantifier_free model hU'
  have hmem (b : ι → RVSort M) :
      (fun i => (b i).val) ∈ U ↔ ψ.Realize p.values (fun i => (b (e.symm i)).val) := by
    have hsort (i : Fin n) : sortEval (s i) (b (e.symm i)).val := (b (e.symm i)).property
    have hcomp : (fun i => (b (e.symm i)).val) ∘ e = fun i => (b i).val := by
      funext i
      simp
    have hm : (fun i => (b i).val) ∈ U ↔ (fun i => (b (e.symm i)).val) ∈ U' := by
      change _ ↔ ((fun i => (b (e.symm i)).val) ∘ e ∈ U) ∧
        (∀ i, sortEval (s i) (b (e.symm i)).val)
      rw [hcomp]
      exact ⟨fun h => ⟨h, hsort⟩, And.left⟩
    rw [hm, heq]
    exact ⟨fun h => h.2, fun h => ⟨hsort, h⟩⟩
  rw [hmem, hmem]
  exact htransfer p (a ∘ e.symm) ψ hqf hws

/-- Angle invariance over a trivially valued subfield. If membership depends on a block
 of RV coordinates only through their values, it also depends only on the value of an
 additional nonzero RV coordinate whose value differs from one. Residue coordinates
 may be held fixed. -/
theorem angle_invariance (E : Subfield (VFType (M := M)))
    (hE : ∀ e ∈ E, e ≠ 0 → Values.vfValueHom e = 1)
    (hc : CanonicalStructure.IsCanonical (M := M))
    {C : Set M} (hC : ∀ c ∈ C, ∃ h : iVF c, (⟨c, h⟩ : VFType (M := M)) ∈ E)
    {α β : Type} [finiteAlpha : Finite α] [finiteBeta : Finite β]
    (U : Set (Unit ⊕ (α ⊕ β) → M)) (hU : C.Definable LRV U)
    (hval : ∀ (x : M) (ys : α → M) (zs zs' : β → M) (hzs : ∀ j, iRV (zs j))
      (hzs' : ∀ j, iRV (zs' j)),
      (∀ j, Values.vrv (⟨zs j, hzs j⟩ : RVSort M) = Values.vrv (⟨zs' j, hzs' j⟩ : RVSort M)) →
      (Sum.elim (fun _ => x) (Sum.elim ys zs) ∈ U ↔ Sum.elim (fun _ => x) (Sum.elim ys zs') ∈ U))
    (u u' : RVSort M) (hu0 : u ≠ 0) (hu : Values.vrv u ≠ 1)
    (huu' : Values.vrv u = Values.vrv u')
    (ys : α → M) (hys : ∀ j, iRV (ys j))
    (hres : ∀ j, ys j = iRVZero ∨ Values.vrv (⟨ys j, hys j⟩ : RVSort M) = 1)
    (zs : β → M) (hzs : ∀ j, iRV (zs j)) :
    Sum.elim (fun _ => u.val) (Sum.elim ys zs) ∈ U ↔
      Sum.elim (fun _ => u'.val) (Sum.elim ys zs) ∈ U := by
  obtain ⟨σ, hσinj, hσabs, hσres, hσu⟩ := exists_angle_map u u' hu0 hu huu'
  let yr (j : α) : RVSort M := ⟨ys j, hys j⟩
  let zr (j : β) : RVSort M := ⟨zs j, hzs j⟩
  let a : Unit ⊕ (α ⊕ β) → RVSort M := Sum.elim (fun _ => u) (Sum.elim yr zr)
  let z' (j : β) : M := (σ (zr j)).val
  have hy (j : α) : σ (yr j) = yr j := by
    apply hσres
    apply (angle_inK_iff _).mpr
    exact (hres j).imp (fun hz => Subtype.ext (hz.trans zero_val.symm)) id
  have ha : (fun i => (a i).val) = Sum.elim (fun _ => u.val) (Sum.elim ys zs) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  have ha' : (fun i => (σ (a i)).val) = Sum.elim (fun _ => u'.val) (Sum.elim ys z') := by
    funext i
    rcases i with i | (i | i)
    · exact congrArg Subtype.val hσu
    · exact congrArg Subtype.val (hy i)
    · rfl
  have hmem := definable_angle_map hc U hU σ a (fun p b ψ hqf hws => by
    have hpVF (i : Fin p.length) : iVF (p.values i) := (hC _ (p.mem_base i)).choose
    have hp (i : Fin p.length) (hi : iVF (p.values i)) :
        (⟨p.values i, hi⟩ : VFType (M := M)) ∈ E := (hC _ (p.mem_base i)).choose_spec
    exact angle_qf p E hE hpVF hp σ hσinj hσabs hσres (map_mul σ) (map_inv₀ σ) b ψ hqf hws)
  rw [ha, ha'] at hmem
  have hvalue (j : β) : Values.vrv (zr j) = Values.vrv (σ (zr j)) :=
    (angle_absolute_eq_iff _ _).mp (hσabs (zr j)).symm
  exact hmem.trans (hval u'.val ys zs z' hzs (fun j => (σ (zr j)).property) hvalue).symm

end MotivicDuality.Section7
