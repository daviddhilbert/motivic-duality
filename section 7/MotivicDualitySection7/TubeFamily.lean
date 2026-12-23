import MotivicDualitySection2.NearbyTubeStrata
import «section 8».Remark815

/-!
# The strata of the tubes `A_τ` as one family over the complex numbers

For a nonzero `τ` of positive valuation put `A_τ = {x ∈ X(𝒪) : rv f(x) = rv τ}`, with its residue label in `S = f⁻¹(0)`. The tube `A_f` is
`A_t`. On each residue piece of `S` and each coordinate stratum of the centres, `A_τ` is carried by its `d` étale coordinates together with the
leading terms of the remaining chart coordinates and of the label polynomials. All conditions are given by complex polynomials and the one leading
term `rv τ`. So the strata of all the `A_τ` form a single family of sets of codes, definable over the complex numbers, with `τ` as its first
coordinate; its fibre at `t` is the stratum of `A_f` used for the bounded presentation of the tube.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

noncomputable section

namespace MotivicDuality.Section7

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open FirstOrder FirstOrder.Language
open DiamondIntegral.Section2 (rv vfValue)
open DiamondIntegral.Section3 DiamondIntegral.Section5 EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Milnor (piV fN tN)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section4

/-! ### The parameter sets -/

/-- The complex numbers, as parameters in the ambient field. -/
abbrev CCs : Set 𝕌 := DiamondIntegral.Section8.Remark815.CC ambient

/-- The complex numbers and the uniformizer `t`. -/
abbrev S0s : Set 𝕌 := DiamondIntegral.Section8.Remark815.S0 ambient

theorem CCs_sub_S0s : CCs ⊆ S0s := DiamondIntegral.Section8.Remark815.CC_sub_S0 ambient

theorem tN_mem_S0s : (tN ambient).val ∈ S0s := DiamondIntegral.Section8.Remark815.tN_mem_S0 ambient

/-! ### Polynomial conditions on codes, over the complex numbers -/

section Codes

variable {ι : Type} [Finite ι] {n : ℕ}

/-- The value of a complex polynomial at the coordinates `g` of a code. -/
def polyCode (g : Fin n → ι) (H : MvPolynomial (Fin n) ℂ) (w : ι → 𝕌) : 𝕌 :=
  SpecialTransformations.Section5.mvPolynomialCode (m := 0) (fN ambient H)
    (Sum.elim (fun i => w (g i)) Fin.elim0)

theorem polyCode_definableFun (g : Fin n → ι) (H : MvPolynomial (Fin n) ℂ) :
    CCs.DefinableFun LRV (polyCode g H) := by
  have hp := SpecialTransformations.Section5.mvPolynomialCode_definable (m := 0) (S := CCs)
    (fN ambient H) (DiamondIntegral.Section8.Remark815.CC_coeff ambient H)
  change @Set.DefinableFun 𝕌 LRV (CanonicalStructure.normalize (M := 𝕌)) (Fin n ⊕ Fin 0)
    CCs (SpecialTransformations.Section5.mvPolynomialCode (m := 0) (fN ambient H)) at hp
  rw [SpecialTransformations.Section4.canonical_normalize_eq ambient.hc] at hp
  change CCs.DefinableFun LRV (fun w : ι → 𝕌 => SpecialTransformations.Section5.mvPolynomialCode (m := 0) (fN ambient H)
    ((fun w : ι → 𝕌 => (Sum.elim (fun i => w (g i)) Fin.elim0 : Fin n ⊕ Fin 0 → 𝕌)) w))
  refine Set.DefinableFun.comp (fun k => ?_) hp
  rcases k with i | i
  · exact Set.DefinableFun.proj LRV
  · exact i.elim0

theorem polyCode_eq (g : Fin n → ι) (H : MvPolynomial (Fin n) ℂ) (w : ι → 𝕌) (x : Fin n → VFU)
    (hx : ∀ i, w (g i) = (x i).val) : polyCode g H w = (MvPolynomial.aeval x H : VFU).val := by
  unfold polyCode
  rw [SpecialTransformations.Section5.mvPolynomialCode_eq _ _ x (fun i => hx i), MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq_eval_map]
  rfl

/-- The leading term of a coordinate of a code. -/
theorem rvCoord_definableFun (S : Set 𝕌) (k : ι) : S.DefinableFun LRV (fun w : ι → 𝕌 => iRv (w k)) :=
  (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMap)).comp
    (show S.DefinableMap LRV (fun w : ι → 𝕌 => ![w k]) from by
      intro m
      fin_cases m
      exact Set.DefinableFun.proj LRV)

theorem rvFun_definableFun {S : Set 𝕌} {F : (ι → 𝕌) → 𝕌} (hF : S.DefinableFun LRV F) :
    S.DefinableFun LRV (fun w => iRv (F w)) :=
  (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMap)).comp
    (show S.DefinableMap LRV (fun w : ι → 𝕌 => ![F w]) from by
      intro m
      fin_cases m
      exact hF)

/-- Comparison of the valuations of two definable functions. -/
theorem valueLe_definable {S : Set 𝕌} {F G : (ι → 𝕌) → 𝕌} (hF : S.DefinableFun LRV F) (hG : S.DefinableFun LRV G) :
    S.Definable LRV {w | iLe (iRv (F w)) (iRv (G w))} := by
  let f (w : ι → 𝕌) : Fin 2 → 𝕌 := ![iRv (F w), iRv (G w)]
  have hmap : S.DefinableMap LRV f := by
    intro m
    fin_cases m
    · exact rvFun_definableFun hF
    · exact rvFun_definableFun hG
  have hrel : (∅ : Set 𝕌).Definable LRV
      {z : Fin 2 → 𝕌 | FirstOrder.Language.Structure.RelMap (L := LRV) Rel.rvLe z} :=
    Set.empty_definable_iff.mpr ⟨.rel Rel.rvLe (fun i => .var (.inl i)), rfl⟩
  exact (hrel.mono (Set.empty_subset S)).preimage_map hmap

end Codes

/-! ### Chart points over the complex numbers -/

section ChartCodes

variable {n : ℕ}

/-- The code of a chart tuple. -/
abbrev ChartCode (n : ℕ) : Type := Fin n ⊕ Fin 0 → 𝕌

/-- A unit condition on chart coordinates, read on codes through valuations. -/
def unitCode : UnitCondition (Fin n) → ChartCode n → Prop
  | .truth => fun _ => True
  | .falsity => fun _ => False
  | .unit p => fun z => iLe (iRv (polyCode Sum.inl p z)) (iRv (polyCode Sum.inl 1 z)) ∧
      iLe (iRv (polyCode Sum.inl 1 z)) (iRv (polyCode Sum.inl p z))
  | .and p q => fun z => unitCode p z ∧ unitCode q z
  | .or p q => fun z => unitCode p z ∨ unitCode q z
  | .not p => fun z => ¬ unitCode p z

theorem unitCode_definable (F : UnitCondition (Fin n)) : CCs.Definable LRV {z : ChartCode n | unitCode F z} := by
  induction F with
  | truth =>
    convert (Set.definable_univ (L := LRV) (A := CCs) (M := 𝕌) (α := Fin n ⊕ Fin 0)) using 1
    ext z
    simp [unitCode]
  | falsity =>
    convert (Set.definable_empty (L := LRV) (A := CCs) (M := 𝕌) (α := Fin n ⊕ Fin 0)) using 1
    ext z
    simp [unitCode]
  | unit p =>
    exact (valueLe_definable (polyCode_definableFun Sum.inl p) (polyCode_definableFun Sum.inl 1)).inter
      (valueLe_definable (polyCode_definableFun Sum.inl 1) (polyCode_definableFun Sum.inl p))
  | and p q hp hq => exact hp.inter hq
  | or p q hp hq => exact hp.union hq
  | not p hp => exact hp.compl

/-- A valuation comparison on codes of field elements. -/
theorem iLe_iff_value (x y : VFU) : iLe (iRv x.val) (iRv y.val) ↔ Values.vfValueHom x ≤ Values.vfValueHom y :=
  Values.vf_pred_iff_gamma_le y x

theorem aeval_coe_𝒪U (b : Fin n → 𝒪U) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval (fun j => (b j : VFU)) p = ((MvPolynomial.aeval b p : 𝒪U) : VFU) := by
  have h : MvPolynomial.aeval (fun j => (b j : VFU)) = ambientIntegralInclusion.comp (MvPolynomial.aeval b) := by
    ext j
    simp
  exact AlgHom.congr_fun h p

theorem unitCode_iff (F : UnitCondition (Fin n)) (a : (rawMixedSpace (M := 𝕌) n 0).Carrier) (b : Fin n → 𝒪U)
    (hab : a.1 = fun j => (b j : VFU)) : unitCode F (mixedValues a) ↔ F.eval b := by
  have hcode (H : MvPolynomial (Fin n) ℂ) : polyCode Sum.inl H (mixedValues a) = (MvPolynomial.aeval a.1 H : VFU).val :=
    polyCode_eq Sum.inl H (mixedValues a) a.1 (fun _ => rfl)
  induction F with
  | truth => exact iff_of_true trivial trivial
  | falsity => exact Iff.rfl
  | unit p =>
    change iLe (iRv (polyCode Sum.inl p (mixedValues a))) (iRv (polyCode Sum.inl 1 (mixedValues a))) ∧
      iLe (iRv (polyCode Sum.inl 1 (mixedValues a))) (iRv (polyCode Sum.inl p (mixedValues a))) ↔ IsUnit (MvPolynomial.aeval b p)
    rw [hcode, hcode, iLe_iff_value, iLe_iff_value, map_one, map_one, ← le_antisymm_iff, isUnit_𝒪U_iff, hab,
      aeval_coe_𝒪U]
  | and p q hp hq => exact and_congr hp hq
  | or p q hp hq => exact or_congr hp hq
  | not p hp => exact not_congr hp

variable {X : Object} (a : AffineCoordinates X) (i : Fin a.m)

/-- The codes of the integral chart points whose closed point lies in a given constructible set, as a set definable over the complex
numbers. -/
theorem integralReductionCodes_definable (C : Set X.scheme) (hC : IsConstructible C) :
    CCs.Definable LRV ((rawMixedSpace (M := 𝕌) (a.n i) 0).preimage (a.integralReductionPoints i C hC).carrier) := by
  obtain ⟨F, hF⟩ := a.exists_unitCondition_closedImage i hC
  have hdom := (rawMixedSpace (M := 𝕌) (a.n i) 0).definable_domain CCs
  have hzero : CCs.Definable LRV {z : ChartCode (a.n i) | ∀ p : {p // p ∈ a.relationGenerators i},
      polyCode Sum.inl p.val z = (0 : VFU).val} :=
    by
      convert Set.definable_iInter_of_finite (fun p : {p // p ∈ a.relationGenerators i} =>
        ((polyCode_definableFun Sum.inl p.val).ofPred_eq
          (LRV.definableFun_const (Fin (a.n i) ⊕ Fin 0) (DiamondIntegral.Section8.Remark815.CC_zero ambient)))) using 1
      ext z
      simp
  have hint : CCs.Definable LRV {z : ChartCode (a.n i) | ∀ j : Fin (a.n i),
      iLe (iRv (polyCode Sum.inl 1 z)) (iRv (polyCode Sum.inl (MvPolynomial.X j) z))} := by
    have h := Set.definable_iInter_of_finite (fun j : Fin (a.n i) =>
      valueLe_definable (ι := Fin (a.n i) ⊕ Fin 0) (polyCode_definableFun Sum.inl 1)
        (polyCode_definableFun Sum.inl (MvPolynomial.X j)))
    convert h using 1
    ext z
    simp
  convert hdom.inter (hzero.inter (hint.inter (unitCode_definable F))) using 1
  ext z
  constructor
  · rintro ⟨hz, ha, hC'⟩
    let a' := (rawMixedSpace (M := 𝕌) (a.n i) 0).decode ⟨z, hz⟩
    have hza : mixedValues a' = z := mixedValues_decode ⟨z, hz⟩
    have hcode (H : MvPolynomial (Fin (a.n i)) ℂ) : polyCode Sum.inl H z = (MvPolynomial.aeval a'.1 H : VFU).val := by
      rw [← hza]
      exact polyCode_eq Sum.inl H (mixedValues a') a'.1 (fun _ => rfl)
    refine ⟨hz, fun p => ?_, fun j => ?_, ?_⟩
    · rw [hcode]
      exact congrArg Subtype.val ((a.mem_zeroSet_iff i a'.1).mp ha.1 p.val p.property)
    · rw [hcode, hcode, iLe_iff_value, map_one, MvPolynomial.aeval_X, map_one]
      exact ha.2 j
    · let x := (a.integralPointsEquiv i).symm ⟨a', ha⟩
      have hcoords : a'.1 = fun j => ((a.coords i x.val x.property j : 𝒪U) : VFU) := by
        rw [← a.integralPointsEquiv_coords i x, Equiv.apply_symm_apply]
      change unitCode F z
      rw [← hza]
      exact (unitCode_iff F a' _ hcoords).mpr ((hF 𝒪U x.val x.property).mp hC')
  · rintro ⟨hz, hz0, hzi, hzF⟩
    let a' := (rawMixedSpace (M := 𝕌) (a.n i) 0).decode ⟨z, hz⟩
    have hza : mixedValues a' = z := mixedValues_decode ⟨z, hz⟩
    have hcode (H : MvPolynomial (Fin (a.n i)) ℂ) : polyCode Sum.inl H z = (MvPolynomial.aeval a'.1 H : VFU).val := by
      rw [← hza]
      exact polyCode_eq Sum.inl H (mixedValues a') a'.1 (fun _ => rfl)
    have hvf : a' ∈ (a.vfPoints i).carrier := by
      change a'.1 ∈ a.zeroSet i VFU
      rw [a.mem_zeroSet_iff]
      intro p hp
      have h := hz0 ⟨p, hp⟩
      rw [hcode] at h
      exact Subtype.ext h
    have hintegral : ∀ j, 1 ≤ Values.vfValueHom (a'.1 j) := by
      intro j
      have h := hzi j
      rw [hcode, hcode, iLe_iff_value, map_one, MvPolynomial.aeval_X, map_one] at h
      exact h
    have ha : a' ∈ (a.integralPoints i).carrier := ⟨hvf, hintegral⟩
    refine ⟨hz, ha, ?_⟩
    let x := (a.integralPointsEquiv i).symm ⟨a', ha⟩
    have hcoords : a'.1 = fun j => ((a.coords i x.val x.property j : 𝒪U) : VFU) := by
      rw [← a.integralPointsEquiv_coords i x, Equiv.apply_symm_apply]
    have hzF' : unitCode F (mixedValues a') := by rw [hza]; exact hzF
    exact (hF 𝒪U x.val x.property).mpr ((unitCode_iff F a' _ hcoords).mp hzF')

end ChartCodes


/-! ### The family of strata -/

section Family

attribute [local instance] chartAlgebra

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a) {d : ℕ}
variable (j : c.pres.index) (T : NearbyTubeStratification hX f a c hc d j)

/-- A complex polynomial representing `f` on an affine chart. -/
def chartFunction (i : Fin a.m) : MvPolynomial (Fin (a.n i)) ℂ :=
  (a.polynomialMap_surjective i (X.scheme.presheaf.map (homOfLE (le_top : a.U i ≤ ⊤)).op f)).choose

theorem chartFunction_spec (i : Fin a.m) :
    a.polynomialMap i (chartFunction f a i) = X.scheme.presheaf.map (homOfLE (le_top : a.U i ≤ ⊤)).op f :=
  (a.polynomialMap_surjective i _).choose_spec

/-- The value of `f` at an integral chart point is the chart polynomial evaluated at its coordinates. -/
theorem nearbyFunctionValue_eq_chartFunction (i : Fin a.m) (x : X.Points 𝒪U) (hx : a.InChart i x) :
    nearbyFunctionValue f a i x hx = MvPolynomial.aeval (a.coords i x hx) (chartFunction f a i) := by
  rw [a.aeval_coords, AlgHom.comp_apply, chartFunction_spec]
  rfl

/-- The number of leading-term coordinates of a stratum: the centre coordinates and the residue label. -/
abbrev stratumLabels (k : NearbyTubeStratumIndex hX f a c hc d j) : ℕ := (T.graph k).A.rvArity + c.dim j

/-- The codes `(τ, y, ρ)` of the stratum `k` of the tubes `A_τ`: `y` is the étale part of an integral chart point `z` whose centre lies in the
stratum, with `rv f(z) = rv τ`, and `ρ` consists of the leading terms of its centre coordinates and of its label polynomials. -/
def stratumCodes (k : NearbyTubeStratumIndex hX f a c hc d j) : Set (Unit ⊕ (Fin d ⊕ Fin (stratumLabels hX f a c hc j T k)) → 𝕌) :=
  {w | ∃ z : ChartCode (a.n (nearbyTubeChart hX f a c hc j)),
    z ∈ (rawMixedSpace (M := 𝕌) _ 0).preimage
      (a.integralReductionPoints (nearbyTubeChart hX f a c hc j) (T.centres k) (T.constructible k)).carrier ∧
    iRv (polyCode Sum.inl (chartFunction f a (nearbyTubeChart hX f a c hc j)) z) = iRv (w (.inl ())) ∧
    (∀ e : Fin d, w (.inr (.inl e)) = z (.inl (k.1 e))) ∧
    (∀ l : Fin (T.graph k).A.rvArity, w (.inr (.inr (Fin.castAdd _ l))) = iRv (z (.inl (T.centreIndices k l).val))) ∧
    (∀ l : Fin (c.dim j), w (.inr (.inr (Fin.natAdd _ l))) =
      iRv (polyCode Sum.inl (nearbyTubePolynomials hX f a c hc j l) z))}

/-- The family of strata is definable over the complex numbers. -/
theorem stratumCodes_definable (k : NearbyTubeStratumIndex hX f a c hc d j) :
    CCs.Definable LRV (stratumCodes hX f a c hc j T k) := by
  let i := nearbyTubeChart hX f a c hc j
  let α := Unit ⊕ (Fin d ⊕ Fin (stratumLabels hX f a c hc j T k))
  let β := Fin (a.n i) ⊕ Fin 0
  let g : Fin (a.n i) → α ⊕ β := fun m => .inr (.inl m)
  have h1 : CCs.Definable LRV {v : α ⊕ β → 𝕌 | v ∘ Sum.inr ∈ (rawMixedSpace (M := 𝕌) _ 0).preimage
      (a.integralReductionPoints i (T.centres k) (T.constructible k)).carrier} :=
    (integralReductionCodes_definable a i _ _).preimage_comp Sum.inr
  have h2 : CCs.Definable LRV {v : α ⊕ β → 𝕌 | iRv (polyCode g (chartFunction f a i) v) = iRv (v (.inl (.inl ())))} :=
    (rvFun_definableFun (polyCode_definableFun g _)).ofPred_eq (rvCoord_definableFun CCs _)
  have h3 : CCs.Definable LRV {v : α ⊕ β → 𝕌 | ∀ e : Fin d, v (.inl (.inr (.inl e))) = v (.inr (.inl (k.1 e)))} := by
    have h := Set.definable_iInter_of_finite (fun e : Fin d =>
      DiamondIntegral.Section8.SameType.definable_coord_eq (L := LRV) CCs
        (.inl (.inr (.inl e)) : α ⊕ β) (.inr (.inl (k.1 e))))
    convert h using 1
    ext v
    simp
  have h4 : CCs.Definable LRV {v : α ⊕ β → 𝕌 | ∀ l : Fin (T.graph k).A.rvArity,
      v (.inl (.inr (.inr (Fin.castAdd _ l)))) = iRv (v (.inr (.inl (T.centreIndices k l).val)))} := by
    have h := Set.definable_iInter_of_finite (fun l : Fin (T.graph k).A.rvArity =>
      (Set.DefinableFun.proj LRV (A := CCs) (i := (.inl (.inr (.inr (Fin.castAdd _ l))) : α ⊕ β))).ofPred_eq
        (rvCoord_definableFun CCs (.inr (.inl (T.centreIndices k l).val) : α ⊕ β)))
    convert h using 1
    ext v
    simp
  have h5 : CCs.Definable LRV {v : α ⊕ β → 𝕌 | ∀ l : Fin (c.dim j),
      v (.inl (.inr (.inr (Fin.natAdd _ l)))) = iRv (polyCode g (nearbyTubePolynomials hX f a c hc j l) v)} := by
    have h := Set.definable_iInter_of_finite (fun l : Fin (c.dim j) =>
      (Set.DefinableFun.proj LRV (A := CCs) (i := (.inl (.inr (.inr (Fin.natAdd _ l))) : α ⊕ β))).ofPred_eq
        (rvFun_definableFun (polyCode_definableFun g (nearbyTubePolynomials hX f a c hc j l))))
    convert h using 1
    ext v
    simp
  have h := (h1.inter (h2.inter (h3.inter (h4.inter h5)))).exists_of_finite
  convert h using 1
  ext w
  rfl

theorem rv_val (x : VFU) : (rv 𝕌 x).val = iRv x.val := rfl

/-- The fibre of the family at `t` is the stratum of the tube `A_f`, with its centre coordinates and residue label. -/
theorem mem_stratumCodes_t (k : NearbyTubeStratumIndex hX f a c hc d j)
    (p : (rawMixedSpace (M := 𝕌) d (stratumLabels hX f a c hc j T k)).Carrier) :
    Sum.elim (fun _ => (tN ambient).val) (mixedValues p) ∈ stratumCodes hX f a c hc j T k ↔
      p ∈ (T.diamond k).carrier.carrier := by
  let i := nearbyTubeChart hX f a c hc j
  rw [T.diamond_carrier k]
  constructor
  · rintro ⟨z, hz, hf, hy, hρc, hρl⟩
    obtain ⟨q, hq, rfl⟩ := (DiamondIntegral.Section8.Remark815.mem_preimage_iff ambient _ z).mp hz
    obtain ⟨hqi, hqC⟩ := hq
    let x := (a.integralPointsEquiv i).symm ⟨q, hqi⟩
    have hxq : (a.integralPointsEquiv i x).val = q := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    have hcoords : q.1 = fun m => ((a.coords i x.val x.property m : 𝒪U) : VFU) := by
      rw [← hxq, a.integralPointsEquiv_coords]
    have hcentre : x.val.closedImage ∈ nearbyTubeCentres hX f c j := (T.subset k hqC).1.1
    have hfv : rv 𝕌 (nearbyFunctionValue f a i x.val x.property : VFU) = rv 𝕌 twistUniformizer := by
      apply Subtype.ext
      rw [rv_val, rv_val, nearbyFunctionValue_eq_chartFunction, ← aeval_coe_𝒪U, ← hcoords,
        ← polyCode_eq Sum.inl _ (mixedValues q) q.1 (fun _ => rfl)]
      exact hf
    have hA : q ∈ ((nearbyTube hX f a c hc).piece j).A.domain.carrier :=
      (nearbyTube_mem_iff hX f a c hc j q).mpr ⟨x.val, x.property, hcentre, hfv, hxq⟩
    refine ⟨⟨q, hA, hqi, hqC⟩, ?_⟩
    apply Prod.ext
    · funext e
      apply Subtype.ext
      exact (hy e).symm
    · funext l
      apply Subtype.ext
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · dsimp only
        rw [Fin.append_left]
        exact (hρc l).symm
      · dsimp only
        rw [Fin.append_right]
        have hlab := nearbyTube_label hX f a c hc j ⟨q, hA⟩
        refine (congrArg Subtype.val (congrFun hlab l)).trans ?_
        change iRv ((MvPolynomial.aeval q.1 (nearbyTubePolynomials hX f a c hc j l) : VFU)).val = _
        rw [← polyCode_eq Sum.inl _ (mixedValues q) q.1 (fun _ => rfl)]
        exact (hρl l).symm
  · rintro ⟨⟨q, hA, hqi, hqC⟩, rfl⟩
    refine ⟨mixedValues q, (DiamondIntegral.Section8.Remark815.mem_preimage_iff ambient _ _).mpr ⟨q, ⟨hqi, hqC⟩, rfl⟩,
      ?_, fun e => rfl, fun l => ?_, fun l => ?_⟩
    · obtain ⟨x, hx, -, hfv, hxq⟩ := (nearbyTube_mem_iff hX f a c hc j q).mp hA
      have hcoords : q.1 = fun m => ((a.coords _ x hx m : 𝒪U) : VFU) := by
        rw [← hxq, a.integralPointsEquiv_coords]
      have h1 : polyCode Sum.inl (chartFunction f a (nearbyTubeChart hX f a c hc j)) (mixedValues q) =
          (nearbyFunctionValue f a _ x hx : VFU).val := by
        rw [polyCode_eq Sum.inl _ (mixedValues q) q.1 (fun _ => rfl), nearbyFunctionValue_eq_chartFunction, hcoords]
        exact congrArg Subtype.val (aeval_coe_𝒪U _ _)
      change iRv (polyCode Sum.inl (chartFunction f a (nearbyTubeChart hX f a c hc j)) (mixedValues q)) =
        iRv (tN ambient).val
      rw [h1]
      exact congrArg Subtype.val hfv
    · change (Fin.append _ _ (Fin.castAdd _ l) : RV0U).val = _
      rw [Fin.append_left]
      rfl
    · change (Fin.append _ _ (Fin.natAdd _ l) : RV0U).val = _
      rw [Fin.append_right]
      have hlab := nearbyTube_label hX f a c hc j ⟨q, hA⟩
      refine (congrArg Subtype.val (congrFun hlab l)).trans ?_
      change iRv ((MvPolynomial.aeval q.1 (nearbyTubePolynomials hX f a c hc j l) : VFU)).val = _
      rw [← polyCode_eq Sum.inl _ (mixedValues q) q.1 (fun _ => rfl)]

end Family

end MotivicDuality.Section7
