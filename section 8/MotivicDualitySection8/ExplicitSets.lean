import MotivicDualitySection7.CyclicTube
import MotivicDualitySection7.TubeFamily
import MotivicDualitySection3.AbsoluteTwist

/-!
# Explicit subsets of affine space over the valued field

Sets of tuples of the valued field given by comparisons of values and of leading terms of polynomials with coefficients in `ℂ[t]`. Such a
set has a class in the Grothendieck ring of the valued field; the class is additive, multiplicative, and invariant under polynomial
bijections.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section7
open Classical FirstOrder FirstOrder.Language
open DiamondIntegral.Section2 (rv vfValue)
open DiamondIntegral.Section3 DiamondIntegral.Section5
open DiamondIntegral.Section6 (mixedValues_preimage_definable)
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Milnor (fN tN tN_mem)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4

/-- Tuples of the valued field, as points of a space without `RV` coordinates. -/
abbrev Tup (n : ℕ) : Type := (rawMixedSpace (M := 𝕌) n 0).Carrier

/-- The tuple with given coordinates. -/
abbrev tup {n : ℕ} (x : Fin n → VFU) : Tup n := (x, Fin.elim0)

theorem tup_fst {n : ℕ} (z : Tup n) : tup z.1 = z := Prod.ext rfl (Subsingleton.elim _ _)

/-- The value at a tuple of a polynomial over `ℂ` in the uniformizer `t` (the variable `0`) and the coordinates. -/
def tval {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℂ) (x : Fin n → VFU) : VFU :=
  MvPolynomial.aeval (Fin.cons twistUniformizer x : Fin (n + 1) → VFU) p

/-- The value of an element of the valued field; larger values are closer to zero. -/
abbrev val (x : VFU) := Values.vfValueHom x

/-- Definable sets of tuples of the valued field, over the ground `ℂ((t))`. -/
def Def {n : ℕ} (A : Set (Fin n → VFU)) : Prop :=
  GammaGroundDefinable ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) {z | z.1 ∈ A}

namespace Def

variable {n : ℕ} {A B : Set (Fin n → VFU)}

theorem inter (hA : Def A) (hB : Def B) : Def (A ∩ B) := GammaGroundDefinable.inter hA hB

theorem and {p q : (Fin n → VFU) → Prop} (hp : Def {x | p x}) (hq : Def {x | q x}) : Def {x | p x ∧ q x} := hp.inter hq

theorem compl (hA : Def A) : Def Aᶜ := GammaGroundDefinable.compl hA

theorem not {p : (Fin n → VFU) → Prop} (hp : Def {x | p x}) : Def {x | ¬ p x} := hp.compl

theorem union (hA : Def A) (hB : Def B) : Def (A ∪ B) := GammaGroundDefinable.union hA hB

theorem diff (hA : Def A) (hB : Def B) : Def (A \ B) := hA.inter hB.compl

theorem univ : Def (Set.univ : Set (Fin n → VFU)) :=
  (GammaGroundDefSet.univ ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)).definable

theorem iInter {ι : Type} [Finite ι] {T : ι → Set (Fin n → VFU)} (h : ∀ i, Def (T i)) : Def {x | ∀ i, x ∈ T i} := by
  have h1 := GammaGroundDefinable.iInter (T := fun i => {z : Tup n | z.1 ∈ T i}) h
  exact h1.congr fun z => Set.mem_iInter

end Def

section Definability

variable {n : ℕ}

private theorem withUniformizer_definable (n : ℕ) :
    S_base.real.DefinableMap LRV (fun u : Fin n ⊕ Fin 0 → 𝕌 =>
      (Sum.elim (Fin.cons twistUniformizer.val (fun i => u (.inl i))) Fin.elim0 : Fin (n + 1) ⊕ Fin 0 → 𝕌)) := by
  intro i
  rcases i with i | i
  · refine Fin.cases ?_ (fun k => ?_) i
    · exact LRV.definableFun_const _ (tN_mem ambient)
    · exact Set.DefinableFun.proj LRV
  · exact i.elim0

/-- The code of the value of a polynomial over `ℂ[t]`. -/
private def tcode (p : MvPolynomial (Fin (n + 1)) ℂ) (u : Fin n ⊕ Fin 0 → 𝕌) : 𝕌 :=
  polyCode (ι := Fin (n + 1) ⊕ Fin 0) Sum.inl p (Sum.elim (Fin.cons twistUniformizer.val (fun i => u (.inl i))) Fin.elim0)

private theorem tcode_definable (p : MvPolynomial (Fin (n + 1)) ℂ) : S_base.real.DefinableFun LRV (tcode p) :=
  Set.DefinableFun.comp (g := fun u : Fin n ⊕ Fin 0 → 𝕌 =>
      (Sum.elim (Fin.cons twistUniformizer.val (fun i => u (.inl i))) Fin.elim0 : Fin (n + 1) ⊕ Fin 0 → 𝕌))
    (withUniformizer_definable n)
    ((polyCode_definableFun Sum.inl p).mono (DiamondIntegral.Section8.Remark815.CC_sub_real ambient))

private theorem tcode_eq (p : MvPolynomial (Fin (n + 1)) ℂ) (z : Tup n) : tcode p (mixedValues z) = (tval p z.1).val := by
  refine polyCode_eq Sum.inl p _ _ fun i => ?_
  refine Fin.cases rfl (fun k => rfl) i

theorem def_eq (p q : MvPolynomial (Fin (n + 1)) ℂ) : Def {x | tval p x = tval q x} := by
  refine (GammaGroundDefinable.of_real (mixedValues_preimage_definable _ ((tcode_definable p).ofPred_eq (tcode_definable q)))).congr
    fun z => ?_
  change tcode p (mixedValues z) = tcode q (mixedValues z) ↔ _
  rw [tcode_eq, tcode_eq]
  exact Subtype.val_inj

theorem def_rv (p q : MvPolynomial (Fin (n + 1)) ℂ) : Def {x | rv 𝕌 (tval p x) = rv 𝕌 (tval q x)} := by
  refine (GammaGroundDefinable.of_real (mixedValues_preimage_definable _
    ((rvFun_definableFun (tcode_definable p)).ofPred_eq (rvFun_definableFun (tcode_definable q))))).congr fun z => ?_
  change iRv (tcode p (mixedValues z)) = iRv (tcode q (mixedValues z)) ↔ _
  rw [tcode_eq, tcode_eq]
  exact Subtype.val_inj (a := rv 𝕌 (tval p z.1)) (b := rv 𝕌 (tval q z.1))

theorem def_le (p q : MvPolynomial (Fin (n + 1)) ℂ) : Def {x | val (tval p x) ≤ val (tval q x)} := by
  refine (GammaGroundDefinable.of_real (mixedValues_preimage_definable _
    (valueLe_definable (tcode_definable p) (tcode_definable q)))).congr fun z => ?_
  change iLe (iRv (tcode p (mixedValues z))) (iRv (tcode q (mixedValues z))) ↔ _
  rw [tcode_eq, tcode_eq]
  exact iLe_iff_value (tval p z.1) (tval q z.1)

theorem def_lt (p q : MvPolynomial (Fin (n + 1)) ℂ) : Def {x | val (tval p x) < val (tval q x)} := by
  have h := (def_le q p).not
  simpa only [not_le] using h

end Definability

/-! ### Classes -/

section Classes

variable {n m : ℕ}

/-- The definable set given by a set of tuples. -/
def dom (A : Set (Fin n → VFU)) (hA : Def A) : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) := ⟨{z | z.1 ∈ A}, hA⟩

/-- A definable set of tuples as an object over the valued field. -/
def obj (A : Set (Fin n → VFU)) (hA : Def A) : VFStarObject S_base := ⟨n, 0, dom A hA, fun _ => Set.toFinite _⟩

/-- The class of a definable set of tuples in the Grothendieck ring of the valued field. -/
def cl (A : Set (Fin n → VFU)) (hA : Def A) : KVFStar S_base := vfClass (obj A hA)

theorem cl_congr {A B : Set (Fin n → VFU)} (hA : Def A) (hB : Def B) (h : A = B) : cl A hA = cl B hB := by
  subst h; rfl

theorem vfClass_bijection {A D : VFStarObject S_base} (e : GammaGroundBijection A.domain D.domain) : vfClass A = vfClass D :=
  congrArg Algebra.GrothendieckAddGroup.of (nativePositiveVFClass_bijection e)

theorem vfClass_eq_cl {A : VFStarObject S_base} (hn : A.rvArity = 0) (B : Set (Fin A.vfArity → VFU)) (hB : Def B)
    (h : ∀ z, z ∈ A.domain.carrier ↔ z.1 ∈ B) : vfClass A = cl B hB := by
  obtain ⟨n, r, D, hD⟩ := A
  obtain rfl : r = 0 := hn
  exact vfClass_bijection (GammaGroundBijection.ofCarrierEq (Set.ext h))

/-- The polynomial map with components `P`. -/
def polyMap (P : Fin m → MvPolynomial (Fin (n + 1)) ℂ) (x : Fin n → VFU) : Fin m → VFU := fun i => tval (P i) x

/-- The graph of a polynomial map on a definable set. -/
theorem polyMap_graph_definable (A : Set (Fin n → VFU)) (hA : Def A) (P : Fin m → MvPolynomial (Fin (n + 1)) ℂ) :
    GammaGroundDefinable ambient.hc S_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawMixedSpace (M := 𝕌) m 0))
      {z | z.1.1 ∈ A ∧ ∀ i, z.2.1 i = tval (P i) z.1.1} := by
  let Q := rawMixedSpace (M := 𝕌) n 0
  let R := rawMixedSpace (M := 𝕌) m 0
  have hG : Def {x : Fin (n + m) → VFU | ∀ i, x (Fin.natAdd n i) = tval (P i) (x ∘ Fin.castAdd m)} := by
    refine Def.iInter fun i => ?_
    refine (def_eq (MvPolynomial.X (Fin.natAdd n i).succ)
      (MvPolynomial.rename (Fin.cons 0 (fun k => (Fin.castAdd m k).succ)) (P i))).congr fun z => ?_
    change tval _ z.1 = tval _ z.1 ↔ z.1 (Fin.natAdd n i) = tval (P i) (z.1 ∘ Fin.castAdd m)
    have h1 : tval (MvPolynomial.X (Fin.natAdd n i).succ) z.1 = z.1 (Fin.natAdd n i) := by simp [tval]
    have h2 : tval (MvPolynomial.rename (Fin.cons 0 (fun k => (Fin.castAdd m k).succ)) (P i)) z.1 = tval (P i) (z.1 ∘ Fin.castAdd m) := by
      rw [tval, tval, MvPolynomial.aeval_rename]
      congr 2
      funext k
      refine Fin.cases rfl (fun k => rfl) k
    rw [h1, h2]
  refine ((hA.preimage (universalProductFst Q R S_base.real)).inter (hG.preimage (mixedAppendMap S_base.real n 0 m 0))).congr fun z => ?_
  change (z.1.1 ∈ A ∧ ∀ i, (Fin.append z.1.1 z.2.1) (Fin.natAdd n i) = tval (P i) (Fin.append z.1.1 z.2.1 ∘ Fin.castAdd m)) ↔ _
  have h3 : Fin.append z.1.1 z.2.1 ∘ Fin.castAdd m = z.1.1 := funext fun i => Fin.append_left _ _ i
  simp only [Fin.append_right, h3]
  rfl

/-- A polynomial map between definable sets. -/
def polyGMap {A : Set (Fin n → VFU)} (hA : Def A) {B : Set (Fin m → VFU)} (hB : Def B) (P : Fin m → MvPolynomial (Fin (n + 1)) ℂ)
    (h : Set.MapsTo (polyMap P) A B) : GammaGroundMap (dom A hA) (dom B hB) where
  toFun z := ⟨tup (polyMap P z.val.1), h z.property⟩
  graph_definable := by
    refine (polyMap_graph_definable A hA P).congr fun z => ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨z.1, h1⟩, rfl, Prod.ext (funext fun i => (h2 i).symm) (Subsingleton.elim _ _)⟩
    · rintro ⟨u, hu, hv⟩
      obtain ⟨z1, z2⟩ := z
      obtain rfl : u.val = z1 := hu
      obtain rfl : tup (polyMap P u.val.1) = z2 := hv
      exact ⟨u.property, fun i => rfl⟩

/-- A polynomial bijection between definable sets. -/
def polyBijection {A : Set (Fin n → VFU)} (hA : Def A) {B : Set (Fin m → VFU)} (hB : Def B) (P : Fin m → MvPolynomial (Fin (n + 1)) ℂ)
    (h : Set.BijOn (polyMap P) A B) : GammaGroundBijection (dom A hA) (dom B hB) := by
  refine ⟨polyGMap hA hB P h.mapsTo, ?_, ?_⟩
  · intro x y hxy
    have h1 : polyMap P x.val.1 = polyMap P y.val.1 := congrArg (fun z => z.val.1) hxy
    exact Subtype.ext (Prod.ext (h.injOn x.property y.property h1) (Subsingleton.elim _ _))
  · intro y
    obtain ⟨x, hx, hxy⟩ := h.surjOn y.property
    exact ⟨⟨tup x, hx⟩, Subtype.ext (Prod.ext hxy (Subsingleton.elim _ _))⟩

/-- Polynomial bijections do not change the class. -/
theorem cl_bijOn {A : Set (Fin n → VFU)} (hA : Def A) {B : Set (Fin m → VFU)} (hB : Def B) (P : Fin m → MvPolynomial (Fin (n + 1)) ℂ)
    (h : Set.BijOn (polyMap P) A B) : cl A hA = cl B hB :=
  vfClass_bijection (A := obj A hA) (D := obj B hB) (polyBijection hA hB P h)

/-- The product of two sets of tuples. -/
def pair (A : Set (Fin n → VFU)) (B : Set (Fin m → VFU)) : Set (Fin (n + m) → VFU) :=
  {x | x ∘ Fin.castAdd m ∈ A ∧ x ∘ Fin.natAdd n ∈ B}

theorem mem_pair {A : Set (Fin n → VFU)} {B : Set (Fin m → VFU)} {x : Fin (n + m) → VFU} :
    x ∈ pair A B ↔ x ∘ Fin.castAdd m ∈ A ∧ x ∘ Fin.natAdd n ∈ B := Iff.rfl

theorem pair_def {A : Set (Fin n → VFU)} (hA : Def A) {B : Set (Fin m → VFU)} (hB : Def B) : Def (pair A B) :=
  (gammaGroundMixedProductDomain (dom A hA) (dom B hB)).definable.congr fun z =>
    mem_gammaGroundMixedProductDomain (dom A hA) (dom B hB) z

/-- The class of a product is the product of the classes. -/
theorem cl_pair {A : Set (Fin n → VFU)} (hA : Def A) {B : Set (Fin m → VFU)} (hB : Def B) :
    cl (pair A B) (pair_def hA hB) = cl A hA * cl B hB := by
  refine Eq.trans ?_ (Section3.vfClass_product (obj A hA) (obj B hB))
  have h : (dom (pair A B) (pair_def hA hB)).carrier = (gammaGroundMixedProductDomain (dom A hA) (dom B hB)).carrier :=
    Set.ext fun z => (mem_gammaGroundMixedProductDomain (dom A hA) (dom B hB) z).symm
  exact vfClass_bijection (A := obj (pair A B) (pair_def hA hB)) (D := (obj A hA).product (obj B hB))
    (GammaGroundBijection.ofCarrierEq h)

/-- Classes are additive. -/
theorem cl_diff {A D : Set (Fin n → VFU)} (hA : Def A) (hD : Def D) (h : D ⊆ A) :
    cl A hA = cl D hD + cl (A \ D) (hA.diff hD) := by
  have h1 := DiamondIntegral.Section3.gammaGroundVFSemiringClass_scissor (hc := ambient.hc) (ground := S_base)
    ⟨obj A hA, dom D hD, fun z hz => h hz, rfl, rfl, rfl, rfl⟩
  rw [gammaGroundVFSemiringClass_empty, add_zero] at h1
  have h2 : cl A hA = vfClass ((obj A hA).restrict (dom D hD) fun z hz => h hz) +
      vfClass ((obj A hA).restrict ((obj A hA).domain.sdiff (dom D hD)) fun _ h => h.1) := by
    rw [cl, vfClass, vfClass, vfClass, ← map_add]
    exact congrArg _ h1.symm
  rw [h2]
  congr 1

theorem cl_union {A B C : Set (Fin n → VFU)} (hA : Def A) (hB : Def B) (hC : Def C) (h : A = B ∪ C) (hd : Disjoint B C) :
    cl A hA = cl B hB + cl C hC := by
  rw [cl_diff hA hB (h ▸ Set.subset_union_left)]
  congr 1
  refine cl_congr _ _ ?_
  rw [h, Set.union_sdiff_cancel_left hd.inter_eq.le]

theorem cl_empty {A : Set (Fin n → VFU)} (hA : Def A) (h : A = ∅) : cl A hA = 0 := by
  have h1 := cl_union hA hA hA (by simp) (by rw [h]; exact Set.disjoint_empty _)
  exact left_eq_add.mp h1

end Classes

end MotivicDuality.Section8
