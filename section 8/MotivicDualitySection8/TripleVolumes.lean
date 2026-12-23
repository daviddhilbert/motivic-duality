import MotivicDualitySection8.BranchVolumes
import MotivicDualitySection8.TubeVolumes
import MotivicDualitySection7.CyclicVolume

/-!
# The refined volumes of the two tubes of `xy(x + y)` over `S`

The nearby tube of `xy(x + y)` over `S` is the disjoint union of its part over the origin and of its parts over the three punctured lines.
The sum of the four volumes is `a² ([L₁ ∖ o] + [L₂ ∖ o] + [L₃ ∖ o] + ([V] - 3 (𝕃 - 1)) [o])`. The same decomposition of the thickened tube
of the cyclic cover of degree three multiplies each of the four volumes by `a P`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open MotivicDuality.Section6 MotivicDuality.Section7
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm (Rloc Lunit)
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4

/-! ### The origin -/

theorem rClass_pt : rClass pt = 1 := by
  rw [rClass, ← map_one (algebraMap ModifiedRing Rloc)]
  exact congrArg _ (K0.ptRing_cls (Rel.toPt pt) ▸ K0.ptRing_pt)

theorem rClass_space_zero : rClass (labelSpace 0) = 1 := by
  have h : IsIso (labelSpace 0).toC := rationalAffineObject_zero_toC_isIso
  rw [rClass, ← map_one (algebraMap ModifiedRing Rloc)]
  exact congrArg _ ((congrArg _ (objectClass_unit (labelSpace 0) h)).trans (map_one _))

/-- The class of the origin over `S`. -/
def originClass : RS tripleLocus := RS.cls (overOrigin pt)

theorem cls_overOrigin' (W : Object) : RS.cls (overOrigin W) = rClass W • originClass := cls_overOrigin W

/-- The origin, as an affine space of dimension zero over `S`. -/
def originLabel : Morphism (labelSpace 0) tripleLocus := (overOrigin (labelSpace 0)).map

theorem cls_originLabel : RS.cls ⟨labelSpace 0, originLabel⟩ = originClass := by
  rw [show (⟨labelSpace 0, originLabel⟩ : Rel tripleLocus) = overOrigin (labelSpace 0) from rfl, cls_overOrigin', rClass_space_zero, one_smul]

/-- The restriction of polynomials to the origin. -/
def zeroHom (n : ℕ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin 0) ℂ := MvPolynomial.aeval fun _ => 0

theorem originLabel_fac : originLabel.hom ≫ (locusInclusion triplePoly).hom = (affineMorphism (zeroHom 2)).hom := by
  change ((labelSpace 0).toC ≫ tripleOrigin.hom) ≫ triplePair.i.hom = _
  rw [Category.assoc, tripleOrigin_fac, labelSpacePoint_hom]
  change Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 0) ℂ))) ≫ _ = Spec.map (CommRingCat.ofHom (zeroHom 2).toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg (fun g : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 0) ℂ => Spec.map (CommRingCat.ofHom g.toRingHom))
    (?_ : (Algebra.ofId ℂ (MvPolynomial (Fin 0) ℂ)).comp (MvPolynomial.aeval (0 : Fin 2 → ℂ)) = zeroHom 2)
  refine MvPolynomial.algHom_ext fun j => ?_
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X, zeroHom, MvPolynomial.aeval_X, Pi.zero_apply, map_zero]

theorem constructibleCls_univ {B : Object} (X : Rel B) (hD : Topology.IsConstructible (Set.univ : Set X.source.scheme))
    (hi : X.source.Invariant Set.univ) : K0.constructibleCls X Set.univ hD hi = K0.cls X := by
  have _ : IsImmersion (Morphism.id X.source).hom := inferInstanceAs (IsImmersion (𝟙 X.source.scheme))
  have hr : Set.range (Morphism.id X.source).hom = Set.univ := Set.range_id
  have h := K0.constructibleCls_of_immersion X (Morphism.id X.source) (hr ▸ hD)
  have h1 : (⟨X.source, X.map.comp (Morphism.id X.source)⟩ : Rel B) = X := by
    obtain ⟨Y, m⟩ := X
    exact congrArg (Rel.mk Y) (morphism_ext (Category.id_comp _))
  rw [h1] at h
  rw [← h]
  congr 1
  exact hr.symm

/-- The origin of a line. -/
def lineZero : Morphism (labelSpace 0) (labelSpace 1) := affineMorphism (zeroHom 1)

theorem zeroHom_surjective (n : ℕ) : Function.Surjective (zeroHom n) := fun f => by
  obtain ⟨r, rfl⟩ := MvPolynomial.C_surjective (Fin 0) f
  exact ⟨MvPolynomial.C r, MvPolynomial.aeval_C _ _⟩

instance lineZero_closed : IsClosedImmersion lineZero.hom := affineMorphism_closed _ (zeroHom_surjective 1)

theorem range_lineZero : Set.range lineZero.hom = puncturedSetᶜ := by
  refine (range_affineMorphism (zeroHom 1) (MvPolynomial.aeval fun j => j.elim0) (zeroHom_surjective 1) Set.univ
    (fun j _ => by rw [zeroHom, MvPolynomial.aeval_X]) fun j hj => (hj (Set.mem_univ j)).elim).trans ?_
  rw [puncturedSet, compl_compl]
  congr 1
  ext f
  constructor
  · rintro ⟨j, -, rfl⟩
    rw [Subsingleton.elim j 0]
    rfl
  · rintro rfl
    exact ⟨0, Set.mem_univ _, rfl⟩

/-- The origin of `L_i` is the origin of `S`. -/
theorem line_comp_zero (i : Fin 3) : (lineSource i).map.comp lineZero = originLabel := by
  refine morphism_ext ((cancel_mono (locusInclusion triplePoly).hom).mp ?_)
  change (lineZero.hom ≫ (lineSource i).map.hom) ≫ _ = _
  rw [Category.assoc, lineSource_fac, originLabel_fac]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg (fun g : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 0) ℂ => Spec.map (CommRingCat.ofHom g.toRingHom))
    (?_ : (zeroHom 1).comp (lineHom i) = zeroHom 2)
  refine MvPolynomial.algHom_ext fun j => ?_
  simp [zeroHom, lineHom]

/-- `[L_i ∖ o → S] = [L_i → S] - [o → S]`. -/
theorem puncturedLineClass_eq (i : Fin 3) : puncturedLineClass i = RS.cls (lineSource i) - originClass := by
  have hc : Topology.IsConstructible (Set.range lineZero.hom) := range_lineZero ▸ puncturedSet_constructible.compl
  have h1 := K0.constructibleCls_of_immersion (lineSource i) lineZero hc
  rw [line_comp_zero] at h1
  have h2 := K0.constructibleCls_union (lineSource i) puncturedSet (Set.range lineZero.hom) puncturedSet_constructible hc
    ((labelSpace_trivial 1).invariant _) lineZero.range_invariant (range_lineZero ▸ disjoint_compl_right)
  have h3 : puncturedSet ∪ Set.range lineZero.hom = Set.univ := by rw [range_lineZero, Set.union_compl_self]
  have h4 : K0.constructibleCls (lineSource i) (puncturedSet ∪ Set.range lineZero.hom) (puncturedSet_constructible.union hc)
      (((labelSpace_trivial 1).invariant _).union lineZero.range_invariant) = K0.cls (lineSource i) := by
    rw [← constructibleCls_univ (lineSource i) Topology.IsConstructible.univ (Object.Invariant.univ _)]
    congr 1
  have h5 := h4.symm.trans (h2.trans (congrArg (K0.constructibleCls (lineSource i) puncturedSet puncturedSet_constructible
    ((labelSpace_trivial 1).invariant _) + ·) h1))
  rw [eq_sub_iff_add_eq, ← cls_originLabel, puncturedLineClass, RS.cls, RS.cls, h5, map_add]

/-! ### The parts over the origin -/

section Volumes

variable (c : ResidueChart tripleLocus)
  (hc : c.cover = nearbyZeroCoordinates (labelSpace_trivial 2) (originCheckFunction triplePoly) (spaceCoordinates 2))

theorem mem_integralOver_univ (x : Fin 0 → VFU) : x ∈ integralOver (Set.univ : Set (labelSpace 0).scheme) :=
  ⟨labelSpacePoint Fin.elim0, Set.mem_univ _, fun i => i.elim0⟩

theorem zero_reduction {x : Fin 2 → VFU} (h : w (x 0) < 1 ∧ w (x 1) < 1) (z : (labelSpace 0).Points 𝒪U) (j : Fin 2) :
    w (x j - ((MvPolynomial.aeval (labelSpaceCoords z) (zeroHom 2 (MvPolynomial.X j)) : 𝒪U) : VFU)) < 1 := by
  rw [zeroHom, MvPolynomial.aeval_X, map_zero]
  change w (x j - 0) < 1
  rw [sub_zero]
  fin_cases j
  · exact h.1
  · exact h.2

theorem originPart {n : ℕ} {D : Set (Fin n → VFU)} (hD : Def D) (π : Fin 2 → Fin n) (h : ∀ p ∈ D, w (p (π 0)) < 1 ∧ w (p (π 1)) < 1) :
    volLog c (KVF.cls (tubeOver triplePoly c hc π D hD)) = vol D hD • RefinedModule.of Lunit originClass := by
  have hQ (p : Fin n → VFU) : polyMap (fun i : Fin (n + 0) => Z i) p = p := funext fun i => tval_Z p i
  refine (volLog_tubeOver (k := 0) triplePoly c hc originLabel Set.univ Topology.IsConstructible.univ π hD hD (fun i => Z i) (zeroHom 2)
    originLabel_fac ⟨fun p hp => ?_, fun p _ q _ hpq => ?_, fun u hu => ?_⟩ ?_).trans ?_
  · rw [hQ]
    exact ⟨hp, mem_integralOver_univ _⟩
  · rwa [hQ, hQ] at hpq
  · exact ⟨u, hu.1, hQ u⟩
  · intro p hp y _ j
    exact zero_reduction (x := fun j => p (π j)) (h p hp) y j
  · rw [pow_zero, mul_one, constructibleCls_univ, ← cls_originLabel]
    rfl

/-- The coefficient `[V] - 3 (𝕃 - 1)` of the origin. -/
def localCoefficient : Rloc := rClass levelCurve - 3 * ((Lunit : Rloc) - 1)

theorem volLog_nearOrigin : volLog c (KVF.cls (tubeOver triplePoly c hc id nearOrigin nearOrigin_def)) =
    CoeffAlg.a Lunit ^ 2 • RefinedModule.of Lunit (localCoefficient • originClass) := by
  rw [originPart c hc nearOrigin_def id fun p hp => hp.1, vol_nearOrigin, mul_smul, RefinedModule.ofR_smul_of]
  rfl

theorem volLog_thickOrigin : volLog c (KVF.cls (tubeOver triplePoly c hc Fin.castSucc thickOrigin thickOrigin_def)) =
    (CoeffAlg.a Lunit * CoeffAlg.P Lunit) • CoeffAlg.a Lunit ^ 2 • RefinedModule.of Lunit (localCoefficient • originClass) := by
  rw [originPart c hc thickOrigin_def Fin.castSucc fun p hp => hp.1, vol_thickOrigin, vol_nearOrigin, mul_smul, mul_smul (CoeffAlg.a Lunit ^ 2),
    RefinedModule.ofR_smul_of]
  rfl

/-! ### The partition -/

theorem nearBranch_disjoint {i j : Fin 3} (hij : i ≠ j) : Disjoint (nearBranch i) (nearBranch j) :=
  Set.disjoint_left.mpr fun _ h h' => nearLine_disjoint hij h.1 h'.1

theorem thickBranch_disjoint {i j : Fin 3} (hij : i ≠ j) : Disjoint (thickBranch i) (thickBranch j) :=
  Set.disjoint_left.mpr fun _ h h' => nearLine_disjoint hij h.1 h'.1

theorem nearOrigin_disjoint (i : Fin 3) : Disjoint nearOrigin (nearBranch i) :=
  Set.disjoint_left.mpr fun _ h h' => nearLine_not_origin h'.1 h.1

theorem thickOrigin_disjoint (i : Fin 3) : Disjoint thickOrigin (thickBranch i) :=
  Set.disjoint_left.mpr fun _ h h' => nearLine_not_origin h'.1 h.1

/-- The sum of the classes of the parts of `S`, with coefficient one along the punctured lines and `[V] - 3 (𝕃 - 1)` at the origin. -/
def tubeClass : RS tripleLocus := localCoefficient • originClass + (puncturedLineClass 0 + (puncturedLineClass 1 + puncturedLineClass 2))

/-- The refined volume of the nearby tube of `xy(x + y)` over `S`. -/
theorem volLog_nearTube :
    volLog c (KVF.cls (nearbyTube (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2) c hc)) =
      CoeffAlg.a Lunit ^ 2 • RefinedModule.of Lunit tubeClass := by
  have h2 := (nearBranch_def 1).union (nearBranch_def 2)
  have h1 := (nearBranch_def 0).union h2
  rw [cls_nearbyTube, cls_tubeOver_congr triplePoly c hc id (nearSet_def triplePoly) (nearOrigin_def.union h1) ?_,
    cls_tubeOver_union triplePoly c hc id _ nearOrigin_def h1 rfl (Set.disjoint_union_right.mpr ⟨nearOrigin_disjoint 0,
      Set.disjoint_union_right.mpr ⟨nearOrigin_disjoint 1, nearOrigin_disjoint 2⟩⟩),
    cls_tubeOver_union triplePoly c hc id _ (nearBranch_def 0) h2 rfl (Set.disjoint_union_right.mpr
      ⟨nearBranch_disjoint (by decide), nearBranch_disjoint (by decide)⟩),
    cls_tubeOver_union triplePoly c hc id _ (nearBranch_def 1) (nearBranch_def 2) rfl (nearBranch_disjoint (by decide)),
    map_add, map_add, map_add, volLog_nearOrigin, volLog_nearBranch, volLog_nearBranch, volLog_nearBranch, tubeClass, map_add, map_add, map_add,
    smul_add, smul_add, smul_add]
  intro z x hx _
  have hf : MvPolynomial.aeval z triplePoly = cubic (z 0) (z 1) := aeval_triplePoly z
  have hn : z ∈ nearSet triplePoly ↔ rv 𝕌 (cubic (z 0) (z 1)) = rv 𝕌 tU := by rw [← hf]; rfl
  rw [hn]
  constructor
  · intro h
    have hw (k) : w (z k) ≤ 1 := by
      rw [show z k = _ from hx k]
      exact (mem_integers _).mp (labelSpaceCoords x k).2
    rcases near_cases (hw 0) (hw 1) (by rw [w_eq_of_rv tU_ne_zero h]; exact w_tU_lt_one) with h1 | ⟨i, h1⟩
    · exact Or.inl ⟨h1, h⟩
    · fin_cases i
      · exact Or.inr (Or.inl ⟨h1, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h⟩))
  · rintro (h | h | h | h) <;> exact h.2

/-- The refined volume of the thickened tube of `xy(x + y)` over `S`, for the cyclic cover of degree three. -/
theorem volLog_thickTube :
    volLog c (KVF.cls (thickTubeSet (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2) c hc 3)) =
      (CoeffAlg.a Lunit * CoeffAlg.P Lunit) • CoeffAlg.a Lunit ^ 2 • RefinedModule.of Lunit tubeClass := by
  have h2 := (thickBranch_def 1).union (thickBranch_def 2)
  have h1 := (thickBranch_def 0).union h2
  rw [cls_thickTube, cls_tubeOver_congr triplePoly c hc Fin.castSucc (thickSet_def triplePoly 3) (thickOrigin_def.union h1) ?_,
    cls_tubeOver_union triplePoly c hc Fin.castSucc _ thickOrigin_def h1 rfl (Set.disjoint_union_right.mpr ⟨thickOrigin_disjoint 0,
      Set.disjoint_union_right.mpr ⟨thickOrigin_disjoint 1, thickOrigin_disjoint 2⟩⟩),
    cls_tubeOver_union triplePoly c hc Fin.castSucc _ (thickBranch_def 0) h2 rfl (Set.disjoint_union_right.mpr
      ⟨thickBranch_disjoint (by decide), thickBranch_disjoint (by decide)⟩),
    cls_tubeOver_union triplePoly c hc Fin.castSucc _ (thickBranch_def 1) (thickBranch_def 2) rfl (thickBranch_disjoint (by decide)),
    map_add, map_add, map_add, volLog_thickOrigin, volLog_thickBranch, volLog_thickBranch, volLog_thickBranch, tubeClass, map_add, map_add, map_add,
    smul_add, smul_add, smul_add, smul_add, smul_add, smul_add]
  intro z x hx hx'
  have hn : z ∈ thickSet triplePoly 3 ↔ z 2 ≠ 0 ∧ rv 𝕌 (cubic (z 0) (z 1)) = rv 𝕌 (tU * z 2 ^ 3) := by
    have hf : MvPolynomial.aeval (z ∘ Fin.castSucc) triplePoly = cubic (z 0) (z 1) := aeval_triplePoly _
    rw [← hf]
    rfl
  have hx0 : z 0 = _ := hx 0
  have hx1 : z 1 = _ := hx 1
  have hc1 : w (cubic (z 0) (z 1)) < 1 := by
    rw [hx0, hx1]
    exact (closedImage_mem_locus_iff x).mp hx'
  rw [hn]
  constructor
  · intro h
    have hw0 : w (z 0) ≤ 1 := by rw [hx0]; exact (mem_integers _).mp (labelSpaceCoords x 0).2
    have hw1 : w (z 1) ≤ 1 := by rw [hx1]; exact (mem_integers _).mp (labelSpaceCoords x 1).2
    rcases near_cases hw0 hw1 hc1 with h1 | ⟨i, h1⟩
    · exact Or.inl ⟨h1, h⟩
    · fin_cases i
      · exact Or.inr (Or.inl ⟨h1, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h⟩))
  · rintro (h | h | h | h) <;> exact h.2

end Volumes

end MotivicDuality.Section8
