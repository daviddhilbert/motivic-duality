import MotivicDualitySection8.Lines
import MotivicDualitySection8.NearbyTubeSets
import MotivicDualitySection8.ThickOrigin

/-!
# The nearby tube of `xy(x + y)` over the three lines

Over the punctured line `L_i ∖ o` one factor of `xy(x + y)` is small and the other two are units. If `s` is the coordinate of the line and
`e` the small factor, up to sign, then `xy(x + y) = s e (s + e)`, and by Hensel's lemma `(x, y) ↦ (xy(x + y), s)` is a bijection from the
points near `L_i ∖ o` to the pairs of an element of the maximal ideal and a unit. So the part of the nearby tube over `L_i ∖ o` is the
product of the ball `rv u = rv t` and the integral points of the punctured line, labelled by their reductions.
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

/-! ### Reductions -/

theorem residue_eq_iff (x y : 𝒪U) : IsLocalRing.residue 𝒪U x = IsLocalRing.residue 𝒪U y ↔ w ((x : VFU) - (y : VFU)) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_𝒪U_iff, one_lt_val]
  rfl

theorem coords_map_affineMorphism {d k : ℕ} (φ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin k) ℂ) {R : Type} [CommRing R] [Algebra ℂ R]
    (y : (labelSpace k).Points R) :
    labelSpaceCoords (y.map (affineMorphism φ)) = fun j => MvPolynomial.aeval (labelSpaceCoords y) (φ (MvPolynomial.X j)) := by
  have h : y.map (affineMorphism φ) = labelSpacePoint (fun j => MvPolynomial.aeval (labelSpaceCoords y) (φ (MvPolynomial.X j))) := by
    apply Object.Points.ext
    have h1 : (MvPolynomial.aeval fun j => MvPolynomial.aeval (labelSpaceCoords y) (φ (MvPolynomial.X j))) =
        (MvPolynomial.aeval (labelSpaceCoords y)).comp φ := by
      refine MvPolynomial.algHom_ext fun j => ?_
      rw [MvPolynomial.aeval_X]
      rfl
    change y.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) = _
    rw [labelSpacePoint_hom, h1, ← congrArg Object.Points.hom (labelSpacePoint_coords y), labelSpacePoint_hom, ← Spec.map_comp]
    rfl
  rw [h, labelSpaceCoords_point]

/-- A tuple that is close to the image of an integral point is integral with the same reduction. -/
theorem exists_reduction {d k : ℕ} (φ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin k) ℂ) (y : (labelSpace k).Points 𝒪U) (u : Fin d → VFU)
    (h : ∀ j, w (u j - ((MvPolynomial.aeval (labelSpaceCoords y) (φ (MvPolynomial.X j)) : 𝒪U) : VFU)) < 1) :
    ∃ x : (labelSpace d).Points 𝒪U, (∀ j, u j = ((labelSpaceCoords x j : 𝒪U) : VFU)) ∧ reduceLocalPoint (y.map (affineMorphism φ)) = reduceLocalPoint x := by
  let b : Fin d → 𝒪U := fun j => MvPolynomial.aeval (labelSpaceCoords y) (φ (MvPolynomial.X j))
  have hu (j) : u j ∈ 𝒪U := by
    have h1 : u j - (b j : VFU) ∈ 𝒪U := (mem_integers _).mpr (h j).le
    have h2 := add_mem h1 (b j).2
    rwa [sub_add_cancel] at h2
  refine ⟨labelSpacePoint fun j => ⟨u j, hu j⟩, fun j => by rw [labelSpaceCoords_point], ?_⟩
  rw [← labelSpacePoint_coords (reduceLocalPoint (y.map (affineMorphism φ))), ← labelSpacePoint_coords (reduceLocalPoint (labelSpacePoint _))]
  refine congrArg labelSpacePoint (funext fun j => ?_)
  rw [reduceLocalPoint, reduceLocalPoint, labelSpaceCoords_baseChange, labelSpaceCoords_baseChange, coords_map_affineMorphism, labelSpaceCoords_point]
  exact ((residue_eq_iff ⟨u j, hu j⟩ (b j)).mpr (h j)).symm

/-- An integral point of the plane reduces to a point of `S` if and only if `xy(x + y)` is in the maximal ideal. -/
theorem closedImage_mem_locus_iff (x : (labelSpace 2).Points 𝒪U) :
    x.closedImage ∈ Set.range (locusInclusion triplePoly).hom ↔ w (cubic ((labelSpaceCoords x 0 : 𝒪U) : VFU) ((labelSpaceCoords x 1 : 𝒪U) : VFU)) < 1 := by
  rw [show Set.range (locusInclusion triplePoly).hom = _ from nearbyZeroInclusion_range (labelSpace_trivial 2) tripleFunction,
    show (labelSpace 2).scheme.basicOpen tripleFunction = PrimeSpectrum.basicOpen triplePoly from
      basicOpen_eq_of_affine (R := CommRingCat.of (MvPolynomial (Fin 2) ℂ)) triplePoly]
  have h1 : cubic ((labelSpaceCoords x 0 : 𝒪U) : VFU) ((labelSpaceCoords x 1 : 𝒪U) : VFU) = ((MvPolynomial.aeval (labelSpaceCoords x) triplePoly : 𝒪U) : VFU) := by
    rw [aeval_triplePoly]
    rfl
  rw [h1, ← one_lt_val, ← mem_maximalIdeal_𝒪U_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_congr (labelSpace_closedImage_mem_basicOpen_iff x triplePoly)

/-! ### Volumes of tubes that are products -/

theorem volLog_tubeOver {d n m k : ℕ} (f : MvPolynomial (Fin d) ℂ) (c : ResidueChart (locus f))
    (hc : c.cover = nearbyZeroCoordinates (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d))
    (p : Morphism (labelSpace k) (locus f)) (C : Set (labelSpace k).scheme) (hC : Topology.IsConstructible C) (π : Fin d → Fin n)
    {A : Set (Fin n → VFU)} (hA : Def A) {D : Set (Fin m → VFU)} (hD : Def D) (Q : Fin (m + k) → MvPolynomial (Fin (n + 1)) ℂ)
    (φ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin k) ℂ) (hφ : p.hom ≫ (locusInclusion f).hom = (affineMorphism φ).hom)
    (hQ : Set.BijOn (polyMap Q) A (pair D (integralOver C)))
    (hred : ∀ z ∈ A, ∀ y : (labelSpace k).Points 𝒪U, (∀ i, polyMap Q z (Fin.natAdd m i) = ((labelSpaceCoords y i : 𝒪U) : VFU)) →
      ∀ j, w (z (π j) - ((MvPolynomial.aeval (labelSpaceCoords y) (φ (MvPolynomial.X j)) : 𝒪U) : VFU)) < 1) :
    volLog c (KVF.cls (tubeOver f c hc π A hA)) = (vol D hD * CoeffAlg.a Lunit ^ k) •
      RefinedModule.of Lunit (RS.ofK0 _ (K0.constructibleCls ⟨labelSpace k, p⟩ C hC ((labelSpace_trivial k).invariant C))) := by
  rw [cls_tubeOver_eq f c hc p C hC π hA hD Q hQ, volLog_smul, volLog_flatTube, smul_smul]
  · rfl
  intro z hz y hy
  obtain ⟨x, hx, hr⟩ := exists_reduction φ y (fun j => z (π j)) (hred z hz y hy)
  refine ⟨x, hx, ?_⟩
  rw [← hr]
  refine congrArg reduceLocalPoint (Object.Points.ext ?_)
  change (y.hom ≫ p.hom) ≫ (locusInclusion f).hom = y.hom ≫ _
  rw [Category.assoc, hφ]

/-! ### Coordinates along the lines -/

/-- The coordinate along the line `L_i`. -/
def lineParam : Fin 3 → VFU → VFU → VFU := ![fun _ y => y, fun x _ => x, fun x _ => x]

/-- The equation of the line `L_i`, up to sign. -/
def lineEq : Fin 3 → VFU → VFU → VFU := ![fun x _ => x, fun _ y => y, fun x y => -(x + y)]

theorem cubic_line (i : Fin 3) (x y : VFU) : cubic (lineParam i x y) (lineEq i x y) = cubic x y := by
  fin_cases i <;> simp only [cubic, lineParam, lineEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> ring

theorem exists_line (i : Fin 3) (s e : VFU) : ∃ x y, lineParam i x y = s ∧ lineEq i x y = e := by
  fin_cases i
  · exact ⟨e, s, rfl, rfl⟩
  · exact ⟨s, e, rfl, rfl⟩
  · exact ⟨s, -s - e, rfl, by change -(s + (-s - e)) = e; ring⟩

theorem line_injective (i : Fin 3) {x y x' y' : VFU} (h1 : lineParam i x y = lineParam i x' y') (h2 : lineEq i x y = lineEq i x' y') :
    x = x' ∧ y = y' := by
  fin_cases i
  · exact ⟨h2, h1⟩
  · exact ⟨h1, h2⟩
  · change x = x' at h1
    change -(x + y) = -(x' + y') at h2
    refine ⟨h1, ?_⟩
    rw [neg_inj, h1] at h2
    exact add_left_cancel h2

/-- The points near the punctured line `L_i ∖ o`. -/
def NearLine (i : Fin 3) (x y : VFU) : Prop := w (lineEq i x y) < 1 ∧ w (lineParam i x y) = 1

theorem w_cubic_line {i : Fin 3} {x y : VFU} (h : NearLine i x y) : w (cubic x y) < 1 := by
  rw [← cubic_line i, w_cubic (by rw [h.2]; exact h.1), h.2, one_pow, one_mul]
  exact h.1

/-- Hensel's lemma along a line. -/
theorem exists_nearLine (i : Fin 3) {s u : VFU} (hs : w s = 1) (hu : w u < 1) : ∃ x y, NearLine i x y ∧ lineParam i x y = s ∧ cubic x y = u := by
  have h0 : s ≠ 0 := w.ne_zero_iff.mp (by rw [hs]; exact one_ne_zero)
  obtain ⟨e, ⟨he, hc⟩, _⟩ := existsUnique_arm h0 (z := u) (by rw [hs, one_pow]; exact hu)
  obtain ⟨x, y, h1, h2⟩ := exists_line i s e
  refine ⟨x, y, ⟨?_, ?_⟩, h1, ?_⟩
  · rw [h2, ← hs]
    exact he
  · rw [h1, hs]
  · rw [← cubic_line i, h1, h2, hc]

theorem nearLine_unique (i : Fin 3) {x y x' y' : VFU} (h : NearLine i x y) (h' : NearLine i x' y') (h1 : lineParam i x y = lineParam i x' y')
    (h2 : cubic x y = cubic x' y') : x = x' ∧ y = y' := by
  have h0 : lineParam i x y ≠ 0 := w.ne_zero_iff.mp (by rw [h.2]; exact one_ne_zero)
  refine line_injective i h1 ?_
  refine (existsUnique_arm h0 (z := cubic x y) ?_).unique ⟨?_, cubic_line i x y⟩ ⟨?_, ?_⟩
  · rw [h.2, one_pow]
    exact w_cubic_line h
  · rw [h.2]
    exact h.1
  · rw [h.2]
    exact h'.1
  · rw [h1, cubic_line, h2]

/-- Near an integral point `(x, y)` where `xy(x + y)` is small, either both coordinates are small or the point is near one of the punctured lines. -/
theorem near_cases {x y : VFU} (hx : w x ≤ 1) (hy : w y ≤ 1) (h : w (cubic x y) < 1) : (w x < 1 ∧ w y < 1) ∨ ∃ i, NearLine i x y := by
  rcases hx.lt_or_eq with hx | hx
  · rcases hy.lt_or_eq with hy | hy
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨0, hx, hy⟩
  · rcases hy.lt_or_eq with hy | hy
    · exact Or.inr ⟨1, hy, hx⟩
    · refine Or.inr ⟨2, ?_, hx⟩
      change w (-(x + y)) < 1
      rw [Valuation.map_neg]
      rwa [cubic, map_mul, map_mul, hx, hy, one_mul, one_mul] at h

theorem nearLine_disjoint {i j : Fin 3} (hij : i ≠ j) {x y : VFU} (h : NearLine i x y) : ¬ NearLine j x y := by
  have hadd (h1 : w x < 1) (h2 : w (-(x + y)) < 1) : w y < 1 := by
    rw [Valuation.map_neg] at h2
    have h3 := w.map_sub_lt h2 h1
    rwa [add_sub_cancel_left] at h3
  have hadd' (h1 : w y < 1) (h2 : w (-(x + y)) < 1) : w x < 1 := by
    rw [Valuation.map_neg] at h2
    have h3 := w.map_sub_lt h2 h1
    rwa [add_sub_cancel_right] at h3
  intro h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · exact h1.ne h4
  · exact h1.ne h4
  · exact h3.ne h2
  · exact (hadd' h1 h3).ne h2
  · exact h3.ne h2
  · exact (hadd' h3 h1).ne h2

theorem nearLine_not_origin {i : Fin 3} {x y : VFU} (h : NearLine i x y) : ¬ (w x < 1 ∧ w y < 1) := by
  rintro ⟨h1, h2⟩
  obtain ⟨-, h3⟩ := h
  fin_cases i
  · exact h2.ne h3
  · exact h1.ne h3
  · exact h1.ne h3

/-! ### The parts of the two tubes over the punctured lines -/

/-- The coordinate along `L_i`, as a polynomial. -/
def lineParamPoly {n : ℕ} (a b : Fin n) : Fin 3 → MvPolynomial (Fin (n + 1)) ℂ := ![Z b, Z a, Z a]

/-- The equation of `L_i`, as a polynomial. -/
def lineEqPoly {n : ℕ} (a b : Fin n) : Fin 3 → MvPolynomial (Fin (n + 1)) ℂ := ![Z a, Z b, -(Z a + Z b)]

theorem tval_lineParamPoly {n : ℕ} (a b : Fin n) (i : Fin 3) (x : Fin n → VFU) : tval (lineParamPoly a b i) x = lineParam i (x a) (x b) := by
  fin_cases i <;> exact tval_Z x _

theorem tval_lineEqPoly {n : ℕ} (a b : Fin n) (i : Fin 3) (x : Fin n → VFU) : tval (lineEqPoly a b i) x = lineEq i (x a) (x b) := by
  fin_cases i
  · exact tval_Z x _
  · exact tval_Z x _
  · exact (tval_neg _ x).trans (by rw [tval_add, tval_Z, tval_Z]; rfl)

theorem nearLine_def {n : ℕ} (a b : Fin n) (i : Fin 3) : Def {x : Fin n → VFU | NearLine i (x a) (x b)} :=
  ((def_wlt (lineEqPoly a b i) 1).inter (def_weq (lineParamPoly a b i) 1)).congr fun z => by
    change w (tval _ z.1) < w (tval 1 z.1) ∧ w (tval _ z.1) = w (tval 1 z.1) ↔ _
    rw [tval_lineEqPoly, tval_lineParamPoly, tval_one, map_one]
    rfl

/-- The part of the nearby tube over `L_i ∖ o`. -/
def nearBranch (i : Fin 3) : Set (Fin 2 → VFU) := {p | NearLine i (p 0) (p 1)} ∩ {p | rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 tU}

theorem nearBranch_def (i : Fin 3) : Def (nearBranch i) :=
  (nearLine_def 0 1 i).inter ((def_rv (cubicPolyAt 0 1) T).congr fun z => by
    change rv 𝕌 (tval _ z.1) = rv 𝕌 (tval _ z.1) ↔ _
    rw [tval_mul, tval_mul, tval_add, tval_Z, tval_Z, tval_T]
    rfl)

/-- The part of the thickened tube over `L_i ∖ o`. -/
def thickBranch (i : Fin 3) : Set (Fin 3 → VFU) :=
  {p | NearLine i (p 0) (p 1)} ∩ {p | p 2 ≠ 0 ∧ rv 𝕌 (cubic (p 0) (p 1)) = rv 𝕌 (tU * p 2 ^ 3)}

theorem thickBranch_def (i : Fin 3) : Def (thickBranch i) :=
  (nearLine_def 0 1 i).inter (((def_eq (Z 2) 0).not.inter (def_rv (cubicPolyAt 0 1) (T * Z 2 ^ 3))).congr fun z => by
    change (¬ tval _ z.1 = tval _ z.1) ∧ rv 𝕌 (tval _ z.1) = rv 𝕌 (tval _ z.1) ↔ _
    rw [tval_mul, tval_mul, tval_add, tval_Z, tval_Z, tval_Z, tval_zero, tval_mul, tval_pow, tval_Z, tval_T]
    rfl)

/-- The pairs `(u, ω)` with `rv u = rv (t ω³)` and `u` in the maximal ideal. -/
def thickBall : Set (Fin 2 → VFU) := {p | w (p 0) < 1 ∧ p 1 ≠ 0 ∧ rv 𝕌 (p 0) = rv 𝕌 (tU * p 1 ^ 3)}

theorem thickBall_def : Def thickBall :=
  ((def_wlt (Z 0) 1).inter ((def_eq (Z 1) 0).not.inter (def_rv (Z 0) (T * Z 1 ^ 3)))).congr fun z => by
    change w (tval _ z.1) < w (tval _ z.1) ∧ (¬ tval _ z.1 = tval _ z.1) ∧ rv 𝕌 (tval _ z.1) = rv 𝕌 (tval _ z.1) ↔ _
    rw [tval_Z, tval_Z, tval_one, tval_zero, map_one, tval_mul, tval_pow, tval_Z, tval_T]
    rfl

/-- The refined volume of `thickBall` is `a · a P`, by `(u, ω) ↦ (u ω³, ω)`. -/
theorem vol_thickBall : vol thickBall thickBall_def = CoeffAlg.a Lunit * (CoeffAlg.a Lunit * CoeffAlg.P Lunit) := by
  rw [← vol_puncturedBall 3 (-1)]
  nth_rw 1 [← vol_leadingBall]
  rw [← vol_pair]
  symm
  refine vol_bijOn _ _ ![Z 0 * Z 1 ^ 3, Z 1] ?_
  have h (p : Fin 2 → VFU) : polyMap ![Z 0 * Z 1 ^ 3, Z 1] p = ![p 0 * p 1 ^ 3, p 1] := by simp [polyMap_two]
  have hm (p : Fin 2 → VFU) : p ∈ pair leadingBall puncturedDisc ↔ rv 𝕌 (p 0) = rv 𝕌 tU ∧ p 1 ≠ 0 ∧ w tU * w (p 1) ^ 3 < 1 :=
    mem_pair.trans (and_congr Iff.rfl (mem_puncturedDisc _))
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun u hu => ?_⟩
  · rw [h]
    obtain ⟨h1, h2, h3⟩ := (hm p).mp hp
    refine ⟨?_, h2, (rv_mul_right_iff tU_ne_zero (pow_ne_zero 3 h2)).mpr h1⟩
    change w (p 0 * p 1 ^ 3) < 1
    rwa [map_mul, map_pow, w_eq_of_rv tU_ne_zero h1]
  · rw [h, h] at hpq
    have h1 : p 1 = q 1 := congrFun hpq 1
    have h0 : p 0 * p 1 ^ 3 = q 0 * q 1 ^ 3 := congrFun hpq 0
    rw [← h1] at h0
    have h2 := mul_right_cancel₀ (pow_ne_zero 3 ((hm p).mp hp).2.1) h0
    funext i
    fin_cases i
    · exact h2
    · exact h1
  · obtain ⟨h1, h2, h3⟩ := hu
    have h4 : u 1 ^ 3 ≠ 0 := pow_ne_zero 3 h2
    refine ⟨![u 0 / u 1 ^ 3, u 1], (hm _).mpr ⟨?_, h2, ?_⟩, ?_⟩
    · change rv 𝕌 (u 0 / u 1 ^ 3) = _
      rwa [← rv_mul_right_iff tU_ne_zero h4, div_mul_cancel₀ _ h4]
    · change w tU * w (u 1) ^ 3 < 1
      rwa [← map_pow, ← map_mul, ← w_eq_of_rv (mul_ne_zero tU_ne_zero h4) h3]
    · rw [h]
      change ![u 0 / u 1 ^ 3 * u 1 ^ 3, u 1] = u
      rw [div_mul_cancel₀ _ h4, vec_two]

/-- The punctured line, in the line. -/
def puncturedSet : Set (labelSpace 1).scheme := (PrimeSpectrum.zeroLocus {(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)})ᶜ

theorem puncturedSet_constructible : Topology.IsConstructible puncturedSet :=
  (isConstructible_of_isClosed (Y := labelSpace 1) (PrimeSpectrum.isClosed_zeroLocus {(MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)})).compl

theorem isUnit_iff_w (x : 𝒪U) : IsUnit x ↔ w (x : VFU) = 1 := by
  have h1 : IsUnit x ↔ ¬ w (x : VFU) < 1 := by
    rw [← one_lt_val, ← mem_maximalIdeal_𝒪U_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  rw [h1, not_lt]
  exact ⟨fun h => le_antisymm ((mem_integers _).mp x.2) h, fun h => h.ge⟩

theorem mem_integralOver_punctured (x : Fin 1 → VFU) : x ∈ integralOver puncturedSet ↔ w (x 0) = 1 := by
  have hc (y : (labelSpace 1).Points 𝒪U) : y.closedImage ∈ puncturedSet ↔ IsUnit (labelSpaceCoords y 0) := by
    have h1 := labelSpace_closedImage_mem_basicOpen_iff y (MvPolynomial.X 0)
    rw [MvPolynomial.aeval_X] at h1
    rw [← h1]
    exact not_congr ((PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff)
  constructor
  · rintro ⟨y, hy, h⟩
    rw [h 0, ← isUnit_iff_w]
    exact (hc y).mp hy
  · intro h
    have h1 : x 0 ∈ 𝒪U := (mem_integers _).mpr h.le
    refine ⟨labelSpacePoint fun _ => ⟨x 0, h1⟩, (hc _).mpr ?_, fun i => ?_⟩
    · rw [labelSpaceCoords_point, isUnit_iff_w]
      exact h
    · rw [labelSpaceCoords_point, Subsingleton.elim i 0]

theorem lineSource_fac (i : Fin 3) : (lineSource i).map.hom ≫ (locusInclusion triplePoly).hom = (affineMorphism (lineHom i)).hom :=
  immersionLift_fac triplePair.i (lineInclusion i) (line_subset i)

/-- A point near `L_i ∖ o` has the reduction of its projection to `L_i`. -/
theorem line_reduction (i : Fin 3) {x y : VFU} (h : NearLine i x y) (z : (labelSpace 1).Points 𝒪U)
    (hz : lineParam i x y = ((labelSpaceCoords z 0 : 𝒪U) : VFU)) (j : Fin 2) :
    w (![x, y] j - ((MvPolynomial.aeval (labelSpaceCoords z) (lineHom i (MvPolynomial.X j)) : 𝒪U) : VFU)) < 1 := by
  have h1 : ((MvPolynomial.aeval (labelSpaceCoords z) (lineHom i (MvPolynomial.X j)) : 𝒪U) : VFU) =
      algebraMap ℂ VFU (lineDirection i j) * lineParam i x y := by
    rw [lineHom, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hz]
    rfl
  rw [h1]
  have h2 := h.1
  fin_cases i <;> fin_cases j
  · change w (x - algebraMap ℂ VFU 0 * y) < 1
    rwa [map_zero, zero_mul, sub_zero]
  · change w (y - algebraMap ℂ VFU 1 * y) < 1
    rw [map_one, one_mul, sub_self, map_zero]
    exact zero_lt_one
  · change w (x - algebraMap ℂ VFU 1 * x) < 1
    rw [map_one, one_mul, sub_self, map_zero]
    exact zero_lt_one
  · change w (y - algebraMap ℂ VFU 0 * x) < 1
    rwa [map_zero, zero_mul, sub_zero]
  · change w (x - algebraMap ℂ VFU 1 * x) < 1
    rw [map_one, one_mul, sub_self, map_zero]
    exact zero_lt_one
  · change w (y - algebraMap ℂ VFU (-1) * x) < 1
    rw [map_neg, map_one, neg_one_mul, sub_neg_eq_add, add_comm]
    change w (-(x + y)) < 1 at h2
    rwa [Valuation.map_neg] at h2

section Volumes

variable (c : ResidueChart tripleLocus)
  (hc : c.cover = nearbyZeroCoordinates (labelSpace_trivial 2) (originCheckFunction triplePoly) (spaceCoordinates 2))

/-- The class of the punctured line `L_i ∖ o` over `S`. -/
def puncturedLineClass (i : Fin 3) : RS tripleLocus :=
  RS.ofK0 _ (K0.constructibleCls (lineSource i) puncturedSet puncturedSet_constructible ((labelSpace_trivial 1).invariant _))

/-- The part of the nearby tube over `L_i ∖ o` has volume `a² [L_i ∖ o → S]`. -/
theorem volLog_nearBranch (i : Fin 3) : volLog c (KVF.cls (tubeOver triplePoly c hc id (nearBranch i) (nearBranch_def i))) =
    CoeffAlg.a Lunit ^ 2 • RefinedModule.of Lunit (puncturedLineClass i) := by
  have hQ (p : Fin 2 → VFU) : polyMap ![cubicPolyAt 0 1, lineParamPoly 0 1 i] p = ![cubic (p 0) (p 1), lineParam i (p 0) (p 1)] := by
    rw [polyMap_two, tval_lineParamPoly]
    simp only [tval_mul, tval_add, tval_Z, cubic]
  have hm (p : Fin 2 → VFU) : p ∈ pair leadingBall (integralOver puncturedSet) ↔ rv 𝕌 (p 0) = rv 𝕌 tU ∧ w (p 1) = 1 :=
    mem_pair.trans (and_congr Iff.rfl (mem_integralOver_punctured _))
  refine (volLog_tubeOver (m := 1) triplePoly c hc (lineSource i).map puncturedSet puncturedSet_constructible id (nearBranch_def i) leadingBall_def
    ![cubicPolyAt 0 1, lineParamPoly 0 1 i] (lineHom i) (lineSource_fac i) ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun u hu => ?_⟩ ?_).trans ?_
  · rw [hQ]
    exact (hm _).mpr ⟨hp.2, hp.1.2⟩
  · rw [hQ, hQ] at hpq
    obtain ⟨h1, h2⟩ := nearLine_unique i hp.1 hq.1 (congrFun hpq 1) (congrFun hpq 0)
    funext j
    fin_cases j
    · exact h1
    · exact h2
  · obtain ⟨h1, h2⟩ := (hm u).mp hu
    obtain ⟨x, y, h3, h4, h5⟩ := exists_nearLine i h2 (u := u 0) (by rw [w_eq_of_rv tU_ne_zero h1]; exact w_tU_lt_one)
    refine ⟨![x, y], ⟨h3, ?_⟩, ?_⟩
    · change rv 𝕌 (cubic x y) = _
      rw [h5, h1]
    · rw [hQ]
      change ![cubic x y, lineParam i x y] = u
      rw [h4, h5, vec_two]
  · intro p hp y hy j
    have h1 := hy 0
    rw [hQ] at h1
    have h2 := line_reduction i hp.1 y h1 j
    rwa [vec_two] at h2
  · rw [vol_leadingBall, pow_one, ← pow_two]
    rfl

/-- The part of the thickened tube over `L_i ∖ o` has volume `a P · a² [L_i ∖ o → S]`. -/
theorem volLog_thickBranch (i : Fin 3) : volLog c (KVF.cls (tubeOver triplePoly c hc Fin.castSucc (thickBranch i) (thickBranch_def i))) =
    (CoeffAlg.a Lunit * CoeffAlg.P Lunit) • CoeffAlg.a Lunit ^ 2 • RefinedModule.of Lunit (puncturedLineClass i) := by
  have hQ (p : Fin 3 → VFU) : polyMap ![cubicPolyAt 0 1, Z 2, lineParamPoly 0 1 i] p = ![cubic (p 0) (p 1), p 2, lineParam i (p 0) (p 1)] := by
    rw [polyMap_three, tval_lineParamPoly]
    simp only [tval_mul, tval_add, tval_Z, cubic]
  have hm (p : Fin 3 → VFU) : p ∈ pair thickBall (integralOver puncturedSet) ↔
      (w (p 0) < 1 ∧ p 1 ≠ 0 ∧ rv 𝕌 (p 0) = rv 𝕌 (tU * p 1 ^ 3)) ∧ w (p 2) = 1 :=
    mem_pair.trans (and_congr Iff.rfl (mem_integralOver_punctured _))
  refine (volLog_tubeOver (m := 2) triplePoly c hc (lineSource i).map puncturedSet puncturedSet_constructible Fin.castSucc (thickBranch_def i)
    thickBall_def ![cubicPolyAt 0 1, Z 2, lineParamPoly 0 1 i] (lineHom i) (lineSource_fac i)
    ⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun u hu => ?_⟩ ?_).trans ?_
  · rw [hQ]
    exact (hm _).mpr ⟨⟨w_cubic_line hp.1, hp.2⟩, hp.1.2⟩
  · rw [hQ, hQ] at hpq
    obtain ⟨h1, h2⟩ := nearLine_unique i hp.1 hq.1 (congrFun hpq 2) (congrFun hpq 0)
    funext j
    fin_cases j
    · exact h1
    · exact h2
    · exact congrFun hpq 1
  · obtain ⟨⟨h0, h1, h1'⟩, h2⟩ := (hm u).mp hu
    obtain ⟨x, y, h3, h4, h5⟩ := exists_nearLine i h2 h0
    refine ⟨![x, y, u 1], ⟨h3, h1, ?_⟩, ?_⟩
    · change rv 𝕌 (cubic x y) = _
      rw [h5, h1']
      rfl
    · rw [hQ]
      change ![cubic x y, u 1, lineParam i x y] = u
      rw [h4, h5, vec_three]
  · intro p hp y hy j
    have h1 := hy 0
    rw [hQ] at h1
    have h2 := line_reduction i hp.1 y h1 j
    rwa [show ![p 0, p 1] j = p (Fin.castSucc j) by fin_cases j <;> rfl] at h2
  · rw [vol_thickBall, smul_smul]
    refine congrArg₂ (fun r (x : RefinedModule Lunit (RS tripleLocus)) => r • x) ?_ rfl
    ring

end Volumes

end MotivicDuality.Section8
