import MotivicDualitySection8.ResidueCurve
import MotivicDualitySection6.Transcendence

/-!
# Point counts for the residue curve

The affine level curve has a free scaling action of the cube roots of unity.
Over a finite field containing a primitive cube root, its point count is
divisible by three. The three points at infinity preserve that divisibility,
whereas the projective line has two points modulo three.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open Classical AlgebraicGeometry CategoryTheory
open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section6
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm
open DiamondIntegral.Section4 FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- The defining equation of the affine level curve in the language of rings. -/
private def levelCurveFormula : Language.ring.Formula (Fin 2) :=
  let x : Language.ring.Term (Fin 2) := Term.var 0
  let y : Language.ring.Term (Fin 2) := Term.var 1
  (x * y * (x + y)).equal 1

private theorem realize_levelCurveFormula {F : Type} [Field F] (x : Fin 2 → F) :
    levelCurveFormula.Realize x ↔ x 0 * x 1 * (x 0 + x 1) = 1 := by
  simp [levelCurveFormula, Formula.realize_equal]

private def levelCurveChart : FieldDefinableRing.Chart ℂ := by
  refine ⟨2, {p | p 0 * p 1 * (p 0 + p 1) = 1}, Set.definable_iff_exists_formula_sum.mpr ?_⟩
  refine ⟨levelCurveFormula.relabel Sum.inr, ?_⟩
  ext p
  simpa only [Set.mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_inr] using
    (realize_levelCurveFormula p).symm

/-- After forgetting the action, the class of the level curve is the class of the definable set given by its affine equation. -/
theorem forgetAction_levelCurve :
    forgetAction (K0.ringClass levelCurve) =
      FieldDefinableRing.objectClass ℂ ⟨2, {p | p 0 * p 1 * (p 0 + p 1) = 1}, levelCurveChart.definable⟩ := by
  let X := DiagonalConstructible.immersedObject scalingWeight levelInclusion
  have h : K0.ringClass levelCurve = DiagonalConstructible.geometricLinearActionComparison
      (Ideal.Quotient.mk DiagonalConstructible.linearActionIdeal (DiagonalConstructible.objectClass X)) := by
    rw [DiagonalConstructible.geometricLinearActionComparison_mk, DiagonalConstructible.toVarietyRing_objectClass,
      immersedObject_geometricValue]
    rfl
  rw [h, forgetAction_comparison]
  change forgetDiagonal (DiagonalConstructible.objectClass X) = FieldDefinableRing.objectClass ℂ _
  rw [forgetDiagonal_objectClass]
  congr 1
  change (⟨2, {p | complexTupleSpectrumPoint p ∈ Set.range levelInclusion.hom}, _⟩ : FieldDefinableRing.Chart ℂ) =
    ⟨2, {p | p 0 * p 1 * (p 0 + p 1) = 1}, _⟩
  congr 1
  ext p
  change complexTupleSpectrumPoint p ∈ Set.range levelInclusion.hom ↔ p 0 * p 1 * (p 0 + p 1) = 1
  rw [levelInclusion_range, levelSet, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  change triplePoly - 1 ∈ RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id ℂ) p) ↔ _
  rw [RingHom.mem_ker]
  simp [triplePoly, sub_eq_zero]

/-- This formula asks for a cube root of unity distinct from one. -/
private def cubeRootFormula (P : Type) : Language.ring.Formula P :=
  let z : Language.ring.Term (P ⊕ Fin 1) := Term.var (.inr 0)
  (((z * z * z).equal 1) ⊓ (z.equal 1).not).iExs (Fin 1)

private theorem realize_cubeRootFormula {P F : Type} [Field F] (v : P → F) :
    (cubeRootFormula P).Realize v ↔ ∃ ζ : F, ζ ^ 3 = 1 ∧ ζ ≠ 1 := by
  simp only [cubeRootFormula, Formula.realize_iExs, Formula.realize_inf, Formula.realize_not,
    Formula.realize_equal, FirstOrder.Ring.realize_mul, FirstOrder.Ring.realize_one, Term.realize_var,
    Sum.elim_inr, pow_succ, pow_zero, one_mul]
  exact ⟨fun ⟨z, hz⟩ => ⟨z 0, hz⟩, fun ⟨ζ, hζ⟩ => ⟨fun _ => ζ, hζ⟩⟩

private theorem count_levelCurve_points {E F : Type} [Field E] [Field F] [Algebra E F] :
    GaloisPointCounts.count (E := E) {p : Fin 2 → F | p 0 * p 1 * (p 0 + p 1) = 1} =
      Nat.card {p : Fin 2 → E // p 0 * p 1 * (p 0 + p 1) = 1} := by
  change Nat.card (DefinableGaloisPoints.rationalPoints (E := E)
    {p : Fin 2 → F | p 0 * p 1 * (p 0 + p 1) = 1}) = _
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun p => ⟨algebraMap E F ∘ p.val, ?_, fun i => ⟨p.val i, rfl⟩⟩) ⟨?_, ?_⟩
  · change algebraMap E F (p.val 0) * algebraMap E F (p.val 1) *
      (algebraMap E F (p.val 0) + algebraMap E F (p.val 1)) = 1
    rw [← map_add, ← map_mul, ← map_mul, p.property, map_one]
  · intro p q hpq
    apply Subtype.ext
    funext i
    exact (algebraMap E F).injective (congrFun (congrArg Subtype.val hpq) i)
  · intro q
    choose p hp using q.property.2
    have hq : q.val 0 * q.val 1 * (q.val 0 + q.val 1) = 1 := q.property.1
    have hpEq : p 0 * p 1 * (p 0 + p 1) = 1 := by
      apply (algebraMap E F).injective
      simpa only [map_mul, map_add, hp, map_one] using hq
    exact ⟨⟨p, hpEq⟩, Subtype.ext (funext hp)⟩

/-- A finite family of definable bijections specializes to a finite field containing a primitive cube root.
The character counts rational points of the affine line and the level curve. -/
private theorem exists_pointCounts
    (s : Finset (FreeCommRing (FieldDefinableRing.Chart ℂ)))
    (hs : (s : Set (FreeCommRing (FieldDefinableRing.Chart ℂ))) ⊆ {r | FieldDefinableRing.Relation ℂ r}) :
    ∃ (E : Type) (hField : Field E) (_ : Finite E),
      letI : Field E := hField
      ∃ ζ : E, ζ ^ 3 = 1 ∧ ζ ≠ 1 ∧ ∃ f : FreeCommRing (FieldDefinableRing.Chart ℂ) →+* ℤ,
        f (FreeCommRing.of (FieldDefinableRing.affine ℂ)) = Nat.card E ∧
        f (FreeCommRing.of levelCurveChart) = Nat.card {p : Fin 2 → E // p 0 * p 1 * (p 0 + p 1) = 1} ∧
        ∀ r ∈ s, f r = 0 := by
  classical
  let G := FieldDefinableRing.Chart ℂ
  let a := FieldDefinableRing.affine ℂ
  let c := levelCurveChart
  have hca : c ≠ a := by
    intro h
    have h' := congrArg FieldDefinableRing.Chart.arity h
    change (2 : ℕ) = 1 at h'
    omega
  have hrep (j : s) : ∃ l r : FieldDefinableRing.Expression ℂ,
      ∃ R : Set ((l.variables FieldDefinableRing.Chart.arity ⊕ r.variables FieldDefinableRing.Chart.arity) → ℂ),
        (Set.univ : Set ℂ).Definable Language.ring R ∧
        DefinableBiUniqueRelation.BiUnique (FieldDefinableRing.domain ℂ l) (FieldDefinableRing.domain ℂ r) R ∧
        l.eval FreeCommRing.of - r.eval FreeCommRing.of = j.val := by
    have hr := hs j.property
    generalize j.val = t at hr ⊢
    cases hr with
    | bijective l r R hR h => exact ⟨l, r, R, hR, h, rfl⟩
  choose left right graphs hgraphs hbij he using hrep
  let atoms : Finset G := Finset.univ.biUnion (fun j : s => (left j).vars ∪ (right j).vars)
  let I := atoms ⊕ s
  let vars : I → Type
    | .inl g => Fin g.val.arity
    | .inr j => (left j).variables FieldDefinableRing.Chart.arity ⊕ (right j).variables FieldDefinableRing.Chart.arity
  let sets : ∀ i : I, Set (vars i → ℂ)
    | .inl g => g.val.domain
    | .inr j => graphs j
  have hsets (i : I) : (Set.univ : Set ℂ).Definable Language.ring (sets i) := by
    cases i with
    | inl g => exact g.val.definable
    | inr j => exact hgraphs j
  obtain ⟨params, φ, hφ⟩ := FiniteFieldFormulaParameters.common_formulas vars sets hsets
  let v : params → ℂ := fun p => p.val
  let code (g : G) : Language.ring.Formula (params ⊕ Fin g.arity) :=
    if hg : g = a then by subst g; exact ⊤
    else if hg : g = c then by subst g; exact levelCurveFormula.relabel Sum.inr
    else if hg : g ∈ atoms then φ (.inl ⟨g, hg⟩)
    else ⊥
  let graphCode (j : s) : Language.ring.Formula
      (params ⊕ ((left j).variables FieldDefinableRing.Chart.arity ⊕
        (right j).variables FieldDefinableRing.Chart.arity)) := φ (.inr j)
  have hcodeA : code a = ⊤ := by simp [code]
  have hcodeC : code c = levelCurveFormula.relabel Sum.inr := by simp [code, hca]
  have hcode (g : G) (hg : g ∈ atoms) (x : Fin g.arity → ℂ) :
      (code g).Realize (Sum.elim v x) ↔ x ∈ g.domain := by
    by_cases ha : g = a
    · subst g
      rw [hcodeA]
      simp [a, FieldDefinableRing.affine]
    by_cases hc : g = c
    · subst g
      rw [hcodeC, Formula.realize_relabel, Sum.elim_comp_inr, realize_levelCurveFormula]
      rfl
    have hcodeG : code g = φ (.inl ⟨g, hg⟩) := by simp [code, ha, hc, hg]
    rw [hcodeG]
    exact hφ (.inl ⟨g, hg⟩) x
  have hdomain (e : FieldDefinableRing.Expression ℂ) (he : e.vars ⊆ atoms) :
      {x | (e.formula FieldDefinableRing.Chart.arity code).Realize (Sum.elim v x)} = FieldDefinableRing.domain ℂ e :=
    (Set.ext (fun x => FieldPositiveExpressions.formula_realize FieldDefinableRing.Chart.arity code v e x)).trans
      (FieldPositiveExpressions.Expr.domain_congr FieldDefinableRing.Chart.arity _ FieldDefinableRing.Chart.domain e
      (fun g hg => Set.ext (hcode g (he hg))))
  let conditions (j : s) : Language.ring.Formula params :=
    BiUniqueFormula.formula ((left j).formula FieldDefinableRing.Chart.arity code)
      ((right j).formula FieldDefinableRing.Chart.arity code) (graphCode j)
  have hconditions (j : s) : (conditions j).Realize v := by
    have hb := hbij j
    have hl : (left j).vars ⊆ atoms := fun g hg =>
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_left _ hg⟩
    have hr : (right j).vars ⊆ atoms := fun g hg =>
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_right _ hg⟩
    have hgraph : {x | (graphCode j).Realize (Sum.elim v x)} = graphs j :=
      Set.ext (hφ (.inr j))
    rw [← hdomain _ hl, ← hdomain _ hr, ← hgraph] at hb
    exact (BiUniqueFormula.formula_realize _ _ _ v).mpr hb
  let sentence : Language.ring.Formula params := cubeRootFormula params ⊓ Formula.iInf conditions
  have hsentence : sentence.Realize v := by
    rw [Formula.realize_inf, realize_cubeRootFormula, Formula.realize_iInf]
    have hprim := Complex.isPrimitiveRoot_exp 3 (by decide)
    exact ⟨⟨_, hprim.pow_eq_one, hprim.ne_one (by decide)⟩, hconditions⟩
  obtain ⟨p, hp, hw⟩ := ACFFormulaSpecialization.formula_specializes sentence v hsentence
  let primeP : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, hw⟩ := hw
  let F := AlgebraicClosure (ZMod p)
  obtain ⟨hroot, hwConditions⟩ := Formula.realize_inf.mp hw
  obtain ⟨ζ, hζ, hζne⟩ := (realize_cubeRootFormula w).mp hroot
  obtain ⟨E, hEfinite, hEgalois, hEparams⟩ := ACFPrimeSpecialization.finite_parameter_field p
    (insert ζ (Set.range w)) ((Set.finite_range w).insert ζ)
  let finiteE : Finite E := hEfinite
  let galoisE : IsGalois E F := hEgalois
  let ζE : E := ⟨ζ, hEparams (Set.mem_insert _ _)⟩
  have hwe (i : params) : w i ∈ Set.range (algebraMap E F) :=
    ⟨⟨w i, hEparams (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩, rfl⟩
  let setsF (g : G) : Set (Fin g.arity → F) := {x | (code g).Realize (Sum.elim w x)}
  let counts (g : G) : ℕ := GaloisPointCounts.count (E := E) (setsF g)
  let f : FreeCommRing G →+* ℤ := FreeCommRing.lift (fun g => (counts g : ℤ))
  refine ⟨E, inferInstance, hEfinite, ζE, ?_, ?_, f, ?_, ?_, ?_⟩
  · apply (algebraMap E F).injective
    rw [map_pow, map_one]
    exact hζ
  · intro heq
    exact hζne (congrArg (algebraMap E F) heq)
  · have h : setsF a = Set.univ := by
      ext x
      simp [setsF, hcodeA]
    change f (FreeCommRing.of a) = _
    rw [show f (FreeCommRing.of a) = counts a by exact FreeCommRing.lift_of _ _]
    change (GaloisPointCounts.count (E := E) (setsF a) : ℤ) = _
    rw [h]
    exact_mod_cast (GaloisPointCounts.affine (E := E) (K := F))
  · have h : setsF c = {x : Fin 2 → F | x 0 * x 1 * (x 0 + x 1) = 1} := by
      ext x
      simp [setsF, hcodeC, Formula.realize_relabel, Sum.elim_comp_inr, realize_levelCurveFormula]
      rfl
    change f (FreeCommRing.of c) = _
    rw [show f (FreeCommRing.of c) = counts c by exact FreeCommRing.lift_of _ _]
    change (GaloisPointCounts.count (E := E) (setsF c) : ℤ) = _
    rw [h]
    exact_mod_cast (count_levelCurve_points (E := E) (F := F))
  · intro r hr
    let j : s := ⟨r, hr⟩
    have hb := (BiUniqueFormula.formula_realize
      ((left j).formula FieldDefinableRing.Chart.arity code)
      ((right j).formula FieldDefinableRing.Chart.arity code) (graphCode j) w).mp
      (Formula.realize_iInf.mp hwConditions j)
    have hL := ACFFormulaSpecialization.definable_of_parameters (Set.range (algebraMap E F))
      ((left j).formula FieldDefinableRing.Chart.arity code) w hwe
    have hR := ACFFormulaSpecialization.definable_of_parameters (Set.range (algebraMap E F))
      ((right j).formula FieldDefinableRing.Chart.arity code) w hwe
    have hG := ACFFormulaSpecialization.definable_of_parameters (Set.range (algebraMap E F)) (graphCode j) w hwe
    have hc := DefinableBiUniqueRelation.rational_count_eq hb hL hR hG
    have hLF : {x | ((left j).formula FieldDefinableRing.Chart.arity code).Realize (Sum.elim w x)} =
        (left j).domain FieldDefinableRing.Chart.arity setsF :=
      Set.ext (fun x => FieldPositiveExpressions.formula_realize FieldDefinableRing.Chart.arity code w (left j) x)
    have hRF : {x | ((right j).formula FieldDefinableRing.Chart.arity code).Realize (Sum.elim w x)} =
        (right j).domain FieldDefinableRing.Chart.arity setsF :=
      Set.ext (fun x => FieldPositiveExpressions.formula_realize FieldDefinableRing.Chart.arity code w (right j) x)
    rw [hLF, hRF] at hc
    change GaloisPointCounts.count (E := E) ((left j).domain FieldDefinableRing.Chart.arity setsF) =
      GaloisPointCounts.count (E := E) ((right j).domain FieldDefinableRing.Chart.arity setsF) at hc
    rw [FieldExpressionCounts.count_domain, FieldExpressionCounts.count_domain] at hc
    change f j.val = 0
    rw [← he j, map_sub]
    change FreeCommRing.lift (fun g => (counts g : ℤ)) ((left j).eval FreeCommRing.of) -
      FreeCommRing.lift (fun g => (counts g : ℤ)) ((right j).eval FreeCommRing.of) = 0
    rw [FieldExpressionCounts.eval_lift, FieldExpressionCounts.eval_lift,
      FieldExpressionCounts.eval_cast, FieldExpressionCounts.eval_cast, hc, sub_self]

/-- Over a finite field containing a nontrivial cube root of unity, the point counts of the
residue curve and the projective line differ even after multiplication by a power of the field size. -/
private theorem curve_count_contradiction (F : Type) [Field F] [Finite F]
    (ζ : F) (hζ : ζ ^ 3 = 1) (hζ' : ζ ≠ 1) (n : ℕ)
    (hcount : (Nat.card F : ℤ) ^ n *
      ((Nat.card {p : Fin 2 → F // p 0 * p 1 * (p 0 + p 1) = 1} : ℤ) + 3 - Nat.card F - 1) = 0) : False := by
  let G := rootsOfUnity 3 F
  let C := {p : Fin 2 → F // p 0 * p 1 * (p 0 + p 1) = 1}
  let scalar (g : G) : F := ((g : Fˣ) : F)
  have scalar_pow (g : G) : scalar g ^ 3 = 1 := (mem_rootsOfUnity' 3 g.val).mp g.property
  have hprimitive : IsPrimitiveRoot ζ 3 := by
    apply isPrimitiveRoot_of_mem_nthRootsFinset Nat.prime_three _ hζ'
    simpa [Polynomial.mem_nthRootsFinset (by decide : 0 < 3)] using hζ
  have hG : Nat.card G = 3 := hprimitive.card_rootsOfUnity
  have hF : 3 ∣ Nat.card F - 1 := by
    rw [← Nat.card_units, ← hG]
    exact Subgroup.card_subgroup_dvd_card (rootsOfUnity 3 F)
  let curveAction : MulAction G C := {
    smul g p := ⟨fun i => scalar g * p.val i, by
      change (scalar g * p.val 0) * (scalar g * p.val 1) *
        (scalar g * p.val 0 + scalar g * p.val 1) = 1
      calc
        _ = scalar g ^ 3 * (p.val 0 * p.val 1 * (p.val 0 + p.val 1)) := by ring
        _ = 1 := by
          rw [scalar_pow, show p.val 0 * p.val 1 * (p.val 0 + p.val 1) = 1 from p.property, mul_one]⟩
    one_smul p := by
      apply Subtype.ext
      funext i
      change (1 : F) * p.val i = p.val i
      exact one_mul _
    mul_smul g h p := by
      apply Subtype.ext
      funext i
      change (scalar g * scalar h) * p.val i = scalar g * (scalar h * p.val i)
      exact mul_assoc _ _ _ }
  have stabilizer_eq (p : C) : MulAction.stabilizer G p = ⊥ := by
    apply le_antisymm _ bot_le
    intro g hg
    have hx : p.val 0 ≠ 0 := by
      intro h
      have hp : p.val 0 * p.val 1 * (p.val 0 + p.val 1) = 1 := p.property
      simp [h] at hp
    have hfix : scalar g * p.val 0 = 1 * p.val 0 := by
      rw [one_mul]
      exact congrArg (fun a : C => a.val 0) (MulAction.mem_stabilizer_iff.mp hg)
    exact Subgroup.mem_bot.mpr (rootsOfUnity.coe_injective (mul_right_cancel₀ hx hfix))
  -- Each orbit has three points since the scaling action has trivial stabilizers.
  have hC : 3 ∣ Nat.card C := by
    rw [Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd stabilizer_eq), Nat.card_prod, hG]
    exact dvd_mul_left _ _
  have qpos : 0 < Nat.card F := Nat.card_pos
  have hq : (Nat.card F : ℤ) ^ n ≠ 0 := pow_ne_zero _ (Int.natCast_ne_zero.mpr qpos.ne')
  have heq : (Nat.card C : ℤ) + 3 - Nat.card F - 1 = 0 := (mul_eq_zero.mp hcount).resolve_left hq
  omega

/-- The localized class of a variety is the image of its Grothendieck class. -/
theorem rClass_eq_map_objectClass (W : Object) :
    rClass W = algebraMap ModifiedRing Rloc (Ideal.Quotient.mk linearActionIdeal (objectClass W)) :=
  rfl

open FieldDefinableRing in
/-- The class of the residue curve is different from the class `𝕃 + 1` of the projective line. -/
theorem rClass_residueCurve_ne : rClass residueCurve ≠ (Lunit : Rloc) + 1 := by
  intro h
  have hzero : algebraMap ModifiedRing Rloc (K0.ringClass residueCurve - modifiedAffineLineClass - 1) = 0 := by
    rw [map_sub, map_sub, map_one, ← rClass, ← Lunit_val, h]
    ring
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers modifiedAffineLineClass) Rloc _).mp hzero
  have hcurve : K0.ringClass residueCurve = K0.ringClass levelCurve + 3 := by
    unfold K0.ringClass
    rw [objectClass_residueCurve, map_add, map_ofNat]
  have hmem : FreeCommRing.of (affine ℂ) ^ n *
      (FreeCommRing.of levelCurveChart + 3 - FreeCommRing.of (affine ℂ) - 1) ∈ relationIdeal ℂ := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [hcurve] at hn
    have hh := congrArg forgetAction hn
    simp only [map_mul, map_pow, map_sub, map_add, map_one, map_zero, map_ofNat,
      forgetAction_affineLine, forgetAction_levelCurve] at hh ⊢
    exact hh
  obtain ⟨s, hs, hsmem⟩ := Submodule.mem_span_finite_of_mem_span hmem
  obtain ⟨E, hE, hEfinite, ζ, hζ, hζne, f, hfaff, hfcurve, hf⟩ := exists_pointCounts s hs
  let finiteField : Field E := hE
  let finiteCarrier : Finite E := hEfinite
  have hkill : Ideal.span (s : Set (FreeCommRing (Chart ℂ))) ≤ RingHom.ker f :=
    Ideal.span_le.mpr fun r hr => hf r hr
  have hcount : f (FreeCommRing.of (affine ℂ) ^ n *
      (FreeCommRing.of levelCurveChart + 3 - FreeCommRing.of (affine ℂ) - 1)) = 0 := hkill hsmem
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, map_one, hfaff, hfcurve] at hcount
  exact curve_count_contradiction E ζ hζ hζne n hcount

end MotivicDuality.Section8
