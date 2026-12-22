import MotivicDualitySection2.ModuleStructure
import «section 8».HmLocalized

/-!
# The localized relative Grothendieck groups (Section 1.2)

`RS B` is `K0 B` with the Lefschetz class inverted, a module over the localized ring `R = Hm.Rloc` of the
library. The operations of `K0 B` extend, with the same identities.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

/-- `R_B = K0(Var_B)[𝕃⁻¹]`. -/
abbrev RS (B : Object) : Type _ := LocalizedModule (Submonoid.powers modifiedAffineLineClass) (K0 B)

/-- The class of a variety in `R`. -/
def rClass (W : Object) : Rloc := algebraMap ModifiedRing Rloc (K0.ringClass W)

/-- The Lefschetz class is the class of the affine line. -/
theorem Lunit_eq : (Lunit : Rloc) = rClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) := rfl

namespace RS

variable {B C D : Object}

/-- The canonical map from the unlocalized group. -/
def ofK0 (B : Object) : K0 B →ₗ[ModifiedRing] RS B := LocalizedModule.mkLinearMap _ _

/-- The class of an object over `B`. -/
def cls (X : Rel B) : RS B := ofK0 B (K0.cls X)

theorem algebraMap_smul (r : ModifiedRing) (x : RS B) : algebraMap ModifiedRing Rloc r • x = r • x :=
  _root_.algebraMap_smul Rloc r x

theorem rClass_smul_cls (W : Object) (X : Rel B) : rClass W • cls X = cls (X.ext W) := by
  rw [rClass, algebraMap_smul, cls, ← map_smul, K0.ringClass_smul_cls]
  rfl

/-- Every element becomes unlocalized after multiplication by a power of the Lefschetz class. -/
theorem exists_pow_smul (x : RS B) : ∃ (n : ℕ) (y : K0 B), (Lunit : Rloc) ^ n • x = ofK0 B y := by
  induction x using LocalizedModule.induction_on with
  | h y s =>
    obtain ⟨s, n, rfl⟩ := s
    refine ⟨n, y, ?_⟩
    rw [Lunit_val, ← map_pow, algebraMap_smul, LocalizedModule.smul'_mk]
    exact LocalizedModule.mk_cancel
      (⟨modifiedAffineLineClass ^ n, n, rfl⟩ : Submonoid.powers modifiedAffineLineClass) y

theorem Lunit_pow_smul_injective (n : ℕ) {x y : RS B}
    (h : (Lunit : Rloc) ^ n • x = (Lunit : Rloc) ^ n • y) : x = y := by
  have h' := congrArg (fun z => ((Lunit⁻¹ ^ n : Rlocˣ) : Rloc) • z) h
  simpa only [smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel,
    Units.val_one, one_smul] using h'

/-- `R_B` is generated over `R` by the classes of objects over `B`. -/
theorem induction_on {p : RS B → Prop} (x : RS B) (hc : ∀ X, p (cls X)) (hz : p 0)
    (ha : ∀ x y, p x → p y → p (x + y)) (hs : ∀ (r : Rloc) x, p x → p (r • x)) : p x := by
  have hK : ∀ y : K0 B, p (ofK0 B y) := by
    intro y
    induction y using K0.induction_on with
    | hc X => exact hc X
    | hz => rw [map_zero]; exact hz
    | ha x y hx hy => rw [map_add]; exact ha _ _ hx hy
    | hn x hx => rw [map_neg, ← neg_one_smul Rloc]; exact hs _ _ hx
  obtain ⟨n, y, h⟩ := exists_pow_smul x
  have h' : x = ((Lunit⁻¹ ^ n : Rlocˣ) : Rloc) • ofK0 B y := by
    rw [← h, smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel,
      Units.val_one, one_smul]
  rw [h']
  exact hs _ _ (hK y)

/-- Two linear maps which agree on classes are equal. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module Rloc M] {f g : RS B →ₗ[Rloc] M}
    (h : ∀ X, f (cls X) = g (cls X)) : f = g := by
  ext x
  induction x using induction_on with
  | hc X => exact h X
  | hz => rw [map_zero, map_zero]
  | ha x y hx hy => rw [map_add, map_add, hx, hy]
  | hs r x hx => rw [map_smul, map_smul, hx]

/-- `g_!` on the localized groups. -/
def push (g : Morphism B C) : RS B →ₗ[Rloc] RS C :=
  LocalizedModule.map (Submonoid.powers modifiedAffineLineClass) (K0.pushL g)

/-- `i^*` on the localized groups, for a locally closed immersion `i`. -/
def restrict (i : Morphism C B) [IsImmersion i.hom] : RS B →ₗ[Rloc] RS C :=
  LocalizedModule.map (Submonoid.powers modifiedAffineLineClass) (K0.restrictL i)

theorem push_ofK0 (g : Morphism B C) (x : K0 B) : push g (ofK0 B x) = ofK0 C (K0.push g x) :=
  LocalizedModule.map_mk _ _ _ _

theorem restrict_ofK0 (i : Morphism C B) [IsImmersion i.hom] (x : K0 B) :
    restrict i (ofK0 B x) = ofK0 C (K0.restrict i x) :=
  LocalizedModule.map_mk _ _ _ _

@[simp] theorem push_cls (g : Morphism B C) (X : Rel B) : push g (cls X) = cls (X.push g) := by
  rw [cls, push_ofK0, K0.push_cls]; rfl

@[simp] theorem restrict_cls (i : Morphism C B) [IsImmersion i.hom] (X : Rel B) :
    restrict i (cls X) = cls (X.restrict i) := by
  rw [cls, restrict_ofK0, K0.restrict_cls]; rfl

theorem push_comp (g : Morphism B C) (k : Morphism C D) (x : RS B) :
    push (k.comp g) x = push k (push g x) := by
  have h : push (k.comp g) = (push k).comp (push g) := by
    apply hom_ext
    intro X
    rw [LinearMap.comp_apply, cls, push_ofK0, push_ofK0, push_ofK0, K0.push_comp]
  rw [h, LinearMap.comp_apply]

theorem push_id (x : RS B) : push (Morphism.id B) x = x := by
  have h : push (Morphism.id B) = LinearMap.id := by
    apply hom_ext
    intro X
    rw [LinearMap.id_apply, cls, push_ofK0, K0.push_id]
  rw [h, LinearMap.id_apply]

/-- `i^* i_! = id`. -/
theorem restrict_push_self (i : Morphism C B) [IsImmersion i.hom] (x : RS C) :
    restrict i (push i x) = x := by
  have h : (restrict i).comp (push i) = LinearMap.id := by
    apply hom_ext
    intro X
    rw [LinearMap.comp_apply, LinearMap.id_apply, cls, push_ofK0, restrict_ofK0,
      K0.restrict_push_self]
  rw [← LinearMap.comp_apply, h, LinearMap.id_apply]

/-- `i^* j_! = 0` when the images are disjoint. -/
theorem restrict_push_disjoint (i : Morphism C B) [IsImmersion i.hom] (j : Morphism D B)
    (h : Disjoint (Set.range i.hom) (Set.range j.hom)) (x : RS D) : restrict i (push j x) = 0 := by
  have h0 : (restrict i).comp (push j) = 0 := by
    apply hom_ext
    intro X
    rw [LinearMap.comp_apply, LinearMap.zero_apply, cls, push_ofK0, restrict_ofK0,
      K0.restrict_push_disjoint i j h, map_zero]
  rw [← LinearMap.comp_apply, h0, LinearMap.zero_apply]

/-- `j_! j^* + i_! i^* = id` for an open-closed pair. -/
theorem push_restrict_add (i : Morphism C B) (j : Morphism D B) [IsClosedImmersion i.hom]
    [IsOpenImmersion j.hom] (h : Set.range j.hom = (Set.range i.hom)ᶜ) (x : RS B) :
    push j (restrict j x) + push i (restrict i x) = x := by
  have h0 : (push j).comp (restrict j) + (push i).comp (restrict i) = LinearMap.id := by
    apply hom_ext
    intro X
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, cls,
      restrict_ofK0, restrict_ofK0, push_ofK0, push_ofK0, ← map_add, K0.push_restrict_add i j h]
  have := congrFun (congrArg DFunLike.coe h0) x
  exact this

end RS

end MotivicDuality.Section2
