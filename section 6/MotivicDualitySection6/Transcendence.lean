import MotivicDualitySection3.Duality
import FubiniTheorems.Comparison.GeometricTheta
import HilbertMathlib.Foundation.ModelTheory.FieldAffineTranscendence
import HilbertMathlib.Foundation.ModelTheory.FieldScissorClasses

/-!
# The class of the affine line in the coefficient ring

The coefficient ring `R` is the localization at `𝕃` of the Grothendieck ring of complex varieties with an action of the group of compatible roots of unity, modulo the affine-bundle relation. This
file proves that `𝕃` is transcendental over `ℤ` in `R` (`lunit_transcendental`). So `R ≠ 0`, and `2 (𝕃 - 1)` and `𝕃 ^ 2 - 1` are not zero. It also proves that `1 - 𝕃` is not a
unit in `R` (`not_isUnit_one_sub_lunit`). No hypothesis from the literature is used.

The proof uses the ring `K₀` of the sets definable in the field `ℂ`, up to definable bijections. Forgetting the action defines a ring homomorphism to it (`forgetAction`), since a linear
action does not change the underlying affine space. In that ring the statements follow from point counts over finite fields: a finite number of definable bijections specializes to
finite fields with arbitrarily many elements, where `𝕃` becomes the number `q` of elements. A unit `1 - 𝕃` would give an invertible integer `1 - q` with `q > 2`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section6

open MotivicDuality.Section2 MotivicDuality.Section3
open Classical FirstOrder FirstOrder.Language
open DiamondIntegral.Section4 DiamondIntegral.Section4.FieldDefinableRing DiamondIntegral.Section4.FieldPositiveExpressions
open DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm
open SpecialTransformations.Section4.ResiduePurity

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-! ### Forgetting the action -/

/-- The definable set underlying a constructible set with a diagonal action. -/
def forgetChart (X : DiagonalConstructible.Object) : Chart ℂ := ⟨X.arity, X.domain, X.definable⟩

theorem fieldClass_eq (a b : Expression ℂ) (R : Set ((a.variables Chart.arity ⊕ b.variables Chart.arity) → ℂ))
    (hR : (Set.univ : Set ℂ).Definable Language.ring R) (h : DefinableBiUniqueRelation.BiUnique (domain ℂ a) (domain ℂ b) R) :
    Ideal.Quotient.mk (relationIdeal ℂ) (a.eval FreeCommRing.of) = Ideal.Quotient.mk (relationIdeal ℂ) (b.eval FreeCommRing.of) := relation_zero ℂ a b R hR h

theorem forget_unit : objectClass ℂ (forgetChart DiagonalConstructible.unit) = 1 := by
  refine (fieldClass_eq (.atom (forgetChart DiagonalConstructible.unit)) .one Set.univ Set.definable_univ ⟨fun x _ => ?_, fun y _ => ?_⟩).trans (map_one _)
  · exact ⟨fun i : Fin 0 => i.elim0, ⟨Set.mem_univ _, Set.mem_univ _⟩, fun y _ => funext fun i : Fin 0 => i.elim0⟩
  · exact ⟨fun i : Fin 0 => i.elim0, ⟨Set.mem_univ _, Set.mem_univ _⟩, fun y _ => funext fun i : Fin 0 => i.elim0⟩

theorem forget_empty (X : DiagonalConstructible.Object) (hX : X.domain = ∅) : objectClass ℂ (forgetChart X) = 0 := by
  refine (fieldClass_eq (.atom (forgetChart X)) .zero Set.univ Set.definable_univ ⟨fun x hx => ?_, fun y hy => hy.elim⟩).trans (map_zero _)
  have hx' : x ∈ X.domain := hx
  rw [hX] at hx'
  exact hx'.elim

theorem sumElim_symm_castAdd {n m : ℕ} (x : Fin n → ℂ) (y : Fin m → ℂ) : (fun i => (Sum.elim x y ∘ finSumFinEquiv.symm) (Fin.castAdd m i)) = x :=
  funext fun i => congrArg (Sum.elim x y) (finSumFinEquiv_symm_apply_castAdd i)

theorem sumElim_symm_natAdd {n m : ℕ} (x : Fin n → ℂ) (y : Fin m → ℂ) : (fun j => (Sum.elim x y ∘ finSumFinEquiv.symm) (Fin.natAdd n j)) = y :=
  funext fun j => congrArg (Sum.elim x y) (finSumFinEquiv_symm_apply_natAdd j)

theorem forget_iso (X Y : DiagonalConstructible.Object) (f : DiagonalConstructible.Iso X Y) :
    objectClass ℂ (forgetChart X) = objectClass ℂ (forgetChart Y) := by
  refine fieldClass_eq (.atom (forgetChart X)) (.atom (forgetChart Y))
    ((fun g : (Fin X.arity ⊕ Fin Y.arity) → ℂ => g ∘ finSumFinEquiv.symm) ⁻¹' framedEquivGraph X.domain Y.domain f.equiv)
    (f.graph_definable.preimage_comp finSumFinEquiv.symm) ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have key : ∀ y : Fin Y.arity → ℂ, Sum.elim x y ∘ finSumFinEquiv.symm ∈ framedEquivGraph X.domain Y.domain f.equiv ↔ y = (f.equiv ⟨x, hx⟩).val := by
      intro y
      constructor
      · rintro ⟨x', h1, h2⟩
        have e1 : x = x'.val := (sumElim_symm_castAdd x y).symm.trans h1
        have e2 : y = (f.equiv x').val := (sumElim_symm_natAdd x y).symm.trans h2
        rw [e2]
        congr 2
        exact Subtype.ext e1.symm
      · rintro rfl
        exact ⟨⟨x, hx⟩, sumElim_symm_castAdd x _, sumElim_symm_natAdd x _⟩
    exact ⟨(f.equiv ⟨x, hx⟩).val, ⟨(f.equiv ⟨x, hx⟩).property, (key _).mpr rfl⟩, fun y hy => (key y).mp hy.2⟩
  · have key : ∀ x : Fin X.arity → ℂ, Sum.elim x y ∘ finSumFinEquiv.symm ∈ framedEquivGraph X.domain Y.domain f.equiv ↔ x = (f.equiv.symm ⟨y, hy⟩).val := by
      intro x
      constructor
      · rintro ⟨x', h1, h2⟩
        have e1 : x = x'.val := (sumElim_symm_castAdd x y).symm.trans h1
        have e2 : y = (f.equiv x').val := (sumElim_symm_natAdd x y).symm.trans h2
        have e3 : (⟨y, hy⟩ : Y.domain) = f.equiv x' := Subtype.ext e2
        rw [e3, Equiv.symm_apply_apply, e1]
      · rintro rfl
        exact ⟨f.equiv.symm ⟨y, hy⟩, sumElim_symm_castAdd _ y, (sumElim_symm_natAdd _ y).trans (by rw [Equiv.apply_symm_apply])⟩
    exact ⟨(f.equiv.symm ⟨y, hy⟩).val, ⟨(f.equiv.symm ⟨y, hy⟩).property, (key _).mpr rfl⟩, fun x hx => (key x).mp hx.2⟩

theorem forget_product (X Y : DiagonalConstructible.Object) :
    objectClass ℂ (forgetChart (DiagonalConstructible.product X Y)) = objectClass ℂ (forgetChart X) * objectClass ℂ (forgetChart Y) := by
  let R : Set ((Fin (X.arity + Y.arity) ⊕ (Fin X.arity ⊕ Fin Y.arity)) → ℂ) := {z | ∀ i : Fin X.arity ⊕ Fin Y.arity, z (Sum.inl (finSumFinEquiv i)) = z (Sum.inr i)}
  have hR : (Set.univ : Set ℂ).Definable Language.ring R := by
    have he : R = ⋂ i ∈ (Finset.univ : Finset (Fin X.arity ⊕ Fin Y.arity)), {z | z (Sum.inl (finSumFinEquiv i)) = z (Sum.inr i)} := by
      ext z
      simp [R]
    rw [he]
    exact Set.definable_biInter_finset (fun i => (pure_proj _).eq (pure_proj _)) Finset.univ
  refine (fieldClass_eq (.atom (forgetChart (DiagonalConstructible.product X Y))) (.mul (.atom (forgetChart X)) (.atom (forgetChart Y))) R hR
    ⟨fun x hx => ?_, fun y hy => ?_⟩).trans (map_mul _ _ _)
  · refine ⟨x ∘ finSumFinEquiv, ⟨?_, fun i => rfl⟩, fun y hy => funext fun i => (hy.2 i).symm⟩
    exact ⟨hx.1, hx.2⟩
  · refine ⟨y ∘ finSumFinEquiv.symm, ⟨?_, fun i => by simp⟩, fun x hx => funext fun i => ?_⟩
    · have h1 : (fun i => (y ∘ finSumFinEquiv.symm) (Fin.castAdd Y.arity i)) = y ∘ Sum.inl := funext fun i => congrArg y (finSumFinEquiv_symm_apply_castAdd i)
      have h2 : (fun j => (y ∘ finSumFinEquiv.symm) (Fin.natAdd X.arity j)) = y ∘ Sum.inr := funext fun j => congrArg y (finSumFinEquiv_symm_apply_natAdd j)
      exact ⟨h1 ▸ hy.1, h2 ▸ hy.2⟩
    · have := hx.2 (finSumFinEquiv.symm i)
      simpa using this

theorem forget_scissor (X : DiagonalConstructible.Object) (D : Set (Fin X.arity → ℂ)) (hD : (Set.univ : Set ℂ).Definable Language.ring D) (hiD : RationalInvariant X.weights D) :
    objectClass ℂ (forgetChart X) = objectClass ℂ (forgetChart (DiagonalConstructible.cut X D hD hiD)) + objectClass ℂ (forgetChart (DiagonalConstructible.outside X D hD hiD)) := by
  have h := FieldScissorClasses.objectClass_scissor (K := ℂ) (X.domain ∩ D) (X.domain \ D) X.domain ∅ (X.definable.inter hD) (X.definable.inter hD.compl) X.definable
    Set.definable_empty (Set.inter_union_sdiff _ _).symm (by ext x; simp; tauto)
  have h0 : objectClass ℂ ⟨X.arity, ∅, Set.definable_empty⟩ = 0 :=
    (fieldClass_eq (.atom ⟨X.arity, ∅, Set.definable_empty⟩) .zero Set.univ Set.definable_univ ⟨fun x hx => hx.elim, fun y hy => hy.elim⟩).trans (map_zero _)
  rw [h0, add_zero] at h
  exact h

/-- The class of the underlying definable set satisfies the relations of the ring of constructible sets with diagonal actions. -/
def forgetInvariant : DiagonalConstructible.Invariant (FieldDefinableRing.Ring ℂ) where
  value X := objectClass ℂ (forgetChart X)
  unit := forget_unit
  product := forget_product
  iso := forget_iso
  empty := forget_empty
  scissor := forget_scissor

/-- Forgetting the action, on the ring of constructible sets with diagonal actions. -/
def forgetDiagonal : DiagonalConstructible.Ring →+* FieldDefinableRing.Ring ℂ := DiagonalConstructible.lift forgetInvariant

theorem forgetDiagonal_objectClass (X : DiagonalConstructible.Object) :
    forgetDiagonal (DiagonalConstructible.objectClass X) = objectClass ℂ (forgetChart X) := DiagonalConstructible.lift_objectClass forgetInvariant X

theorem forgetDiagonal_linearActionIdeal (x : DiagonalConstructible.Ring) (hx : x ∈ DiagonalConstructible.linearActionIdeal) : forgetDiagonal x = 0 := by
  have h : DiagonalConstructible.linearActionIdeal ≤ RingHom.ker forgetDiagonal := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨X, n, w, rfl⟩
    change forgetDiagonal _ = 0
    rw [map_sub, forgetDiagonal_objectClass, forgetDiagonal_objectClass, sub_eq_zero]
    rfl
  exact h hx

/-- Forgetting the action, after the linear actions on affine spaces have been identified with the trivial ones. -/
def forgetReduced : reducedLinearActionRing →+* FieldDefinableRing.Ring ℂ :=
  Ideal.Quotient.lift DiagonalConstructible.linearActionIdeal forgetDiagonal forgetDiagonal_linearActionIdeal

/-- Forgetting the action: the ring homomorphism from the Grothendieck ring of varieties with an action of the group of compatible roots of unity, modulo the affine-bundle relation, to the
Grothendieck ring of definable sets of the field `ℂ`. -/
def forgetAction : EquivariantVariety.ModifiedRing →+* FieldDefinableRing.Ring ℂ :=
  forgetReduced.comp (DiagonalConstructible.geometricLinearActionComparison.symm : EquivariantVariety.ModifiedRing →+* reducedLinearActionRing)

theorem forgetAction_comparison (x : reducedLinearActionRing) :
    forgetAction (DiagonalConstructible.geometricLinearActionComparison x) = forgetReduced x :=
  congrArg forgetReduced (DiagonalConstructible.geometricLinearActionComparison.symm_apply_apply x)

theorem forgetAction_affineLine : forgetAction modifiedAffineLineClass = affineClass ℂ := by
  have h : modifiedAffineLineClass = DiagonalConstructible.geometricLinearActionComparison
      (Ideal.Quotient.mk DiagonalConstructible.linearActionIdeal (DiagonalConstructible.objectClass (DiagonalConstructible.affineSpace (fun _ : Fin 1 => (0 : ℚ))))) := by
    rw [DiagonalConstructible.geometricLinearActionComparison_mk]
    exact congrArg _ ((DiagonalConstructible.toVarietyRing_objectClass _).trans (DiagonalConstructible.geometricValue_affineSpace (fun _ : Fin 1 => (0 : ℚ)))).symm
  rw [h, forgetAction_comparison]
  exact forgetDiagonal_objectClass _

/-! ### Transcendence -/

/-- The class `𝕃` is transcendental over `ℤ` in `R`: if `P` is a nonzero integer polynomial, then `P(𝕃) ≠ 0`. -/
theorem lunit_aeval_ne_zero (P : Polynomial ℤ) (hP : P ≠ 0) : Polynomial.aeval (Lunit : Rloc) P ≠ 0 := by
  intro h
  rw [Lunit_val, Polynomial.aeval_algebraMap_apply] at h
  obtain ⟨⟨_, n, rfl⟩, hs⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers modifiedAffineLineClass) Rloc _).mp h
  have h2 := congrArg forgetAction hs
  rw [map_zero, map_mul, map_pow, forgetAction_affineLine] at h2
  have h3 : forgetAction (Polynomial.aeval modifiedAffineLineClass P) = FieldAffineTranscendence.polynomial ℂ P := by
    have : (forgetAction.comp (Polynomial.aeval (R := ℤ) modifiedAffineLineClass).toRingHom) = FieldAffineTranscendence.polynomial ℂ := by
      refine Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_
      rw [FieldAffineTranscendence.polynomial_X]
      simp [forgetAction_affineLine]
    exact congrArg (fun g => g P) this
  rw [h3, ← FieldAffineTranscendence.polynomial_X, ← map_pow, ← map_mul] at h2
  have h4 := FieldAffineTranscendence.polynomial_injective ℂ (h2.trans (map_zero _).symm)
  exact mul_ne_zero (pow_ne_zero n Polynomial.X_ne_zero) hP h4

theorem lunit_transcendental : Transcendental ℤ (Lunit : Rloc) := by
  rintro ⟨P, hP, h⟩
  exact lunit_aeval_ne_zero P hP h

/-- `R ≠ 0`. -/
instance rloc_nontrivial : Nontrivial Rloc := ⟨1, 0, by simpa using lunit_aeval_ne_zero 1 one_ne_zero⟩

/-- `m (𝕃 ^ n - 1) ≠ 0` in `R` for integers `m ≠ 0` and `n > 0`. -/
theorem intCast_mul_lunit_pow_sub_one_ne_zero {m : ℤ} (hm : m ≠ 0) {n : ℕ} (hn : 0 < n) : (m : Rloc) * ((Lunit : Rloc) ^ n - 1) ≠ 0 := by
  have h := lunit_aeval_ne_zero (Polynomial.C m * (Polynomial.X ^ n - 1)) (mul_ne_zero (Polynomial.C_ne_zero.mpr hm) (Polynomial.X_pow_sub_C_ne_zero hn 1))
  simpa using h

theorem units_zpow_ne_one {A : Type*} [CommRing A] (u : Aˣ) (h : ∀ n : ℕ, 0 < n → ((1 : ℤ) : A) * ((u : A) ^ n - 1) ≠ 0) {n : ℤ} (hn : n ≠ 0) : (↑(u ^ n) : A) ≠ 1 := by
  intro h1
  have h2 : u ^ n = 1 := Units.ext h1
  have h3 : u ^ n.natAbs = 1 := by
    rcases Int.natAbs_eq n with h | h
    · rwa [h, zpow_natCast] at h2
    · rwa [h, zpow_neg, inv_eq_one, zpow_natCast] at h2
  refine h n.natAbs (Int.natAbs_pos.mpr hn) ?_
  rw [← Units.val_pow_eq_pow_val, h3, Units.val_one, sub_self, mul_zero]

/-- The powers of `𝕃` with nonzero integral exponents are different from `1`. -/
theorem lunit_zpow_ne_one {n : ℤ} (hn : n ≠ 0) : (↑(Lunit ^ n) : Rloc) ≠ 1 :=
  units_zpow_ne_one Lunit (fun _ h => intCast_mul_lunit_pow_sub_one_ne_zero one_ne_zero h) hn

/-! ### The element `1 - 𝕃` -/

/-- In the ring of definable sets of `ℂ` the ideal generated by `𝕃 - 1` does not contain `1`. -/
theorem one_notMem_span_affine : (1 : FieldDefinableRing.Ring ℂ) ∉ Ideal.span {affineClass ℂ - 1} := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hmem : c * (FreeCommRing.of (affine ℂ) - 1) - 1 ∈ relationIdeal ℂ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_sub, map_one, sub_eq_zero]
    exact hc
  obtain ⟨s, hs, hsmem⟩ := Submodule.mem_span_finite_of_mem_span hmem
  obtain ⟨q, hq, _, f, hfaff, hf⟩ := FieldFiniteCharacters.exists_large ℂ s hs 2
  have hkill : Ideal.span (s : Set (FreeCommRing (Chart ℂ))) ≤ RingHom.ker f := Ideal.span_le.mpr fun r hr => hf r hr
  have hzero : f (c * (FreeCommRing.of (affine ℂ) - 1) - 1) = 0 := hkill hsmem
  rw [map_sub, map_mul, map_sub, map_one, hfaff, sub_eq_zero] at hzero
  have hu : IsUnit ((q : ℤ) - 1) := IsUnit.of_mul_eq_one_right _ hzero
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega

/-- `1 - 𝕃` is not a unit in `R`. -/
theorem not_isUnit_one_sub_lunit : ¬IsUnit (1 - (Lunit : Rloc)) := by
  intro h
  let Q := FieldDefinableRing.Ring ℂ ⧸ Ideal.span {affineClass ℂ - 1}
  let g : EquivariantVariety.ModifiedRing →+* Q := (Ideal.Quotient.mk _).comp forgetAction
  have hg : g modifiedAffineLineClass = 1 := by
    change Ideal.Quotient.mk _ (forgetAction modifiedAffineLineClass) = 1
    rw [forgetAction_affineLine]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).trans (map_one _)
  have hu : IsUnit (g modifiedAffineLineClass) := hg ▸ isUnit_one
  let G : Rloc →+* Q := IsLocalization.Away.lift modifiedAffineLineClass hu
  have hG : G (Lunit : Rloc) = 1 := by
    rw [Lunit_val]
    exact (IsLocalization.Away.lift_eq modifiedAffineLineClass hu _).trans hg
  have h0 := h.map G
  rw [map_sub, map_one, hG, sub_self, isUnit_zero_iff] at h0
  refine one_notMem_span_affine (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
  exact (map_one _).trans h0.symm

end MotivicDuality.Section6
