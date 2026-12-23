import Batteries.Tactic.OpenPrivate
import MotivicDualitySection7.TubeFamily
import MotivicDualitySection8.OriginVolumes
import MotivicDualitySection8.Basic
import MotivicDualitySection6.Axes

/-!
# Absolute smooth tubes

Let `C` be an invariant constructible subset of an affine space with weights `q = b / N`. The twisted tube of `C` consists of the tuples
`(s ^ b_i x_i)`, where `s ^ N = t` and `x` is an integral tuple whose reduction is in `C`. Its refined volume is `a ^ n [C]`.

This gives the volume of the central cell of `xy(x + y)`, which is the tube of the curve `V = {XY(X + Y) = 1}` with the action
`ζ (X, Y) = (ζ X, ζ Y)`, and the volume of the annulus `v(x) = 1/3`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open Classical AlgebraicGeometry CategoryTheory
open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section7
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Hm (Rloc Lunit)
open DiamondIntegral.Section8.Closed (ambient)
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3

/-- The class of an affine space with a diagonal action is `𝕃 ^ n`; here for the line. -/
theorem rClass_weightedLine (q : Fin 1 → ℚ) : rClass (rationalAffineObject q) = (Lunit : Rloc) := by
  rw [Lunit_eq]
  exact congrArg (algebraMap ModifiedRing Rloc) (Ideal.Quotient.eq.mpr (rational_diagonal_difference_mem q))

open private ptLocalized_ofK0 from MotivicDualitySection2.BaseVolumes

section Tube

variable {n : ℕ} {q : Fin n → ℚ}

/-- The identity of an affine space, as an embedding. -/
def identityEmbedding (q : Fin n → ℚ) : Morphism (rationalAffineObject q) (rationalAffineObject q) := Morphism.id _

instance identityEmbedding_isClosedImmersion : IsClosedImmersion (identityEmbedding q).hom := by
  change IsClosedImmersion (𝟙 _)
  infer_instance

instance weightedSpace_smooth : SmoothOfRelativeDimension n (rationalAffineObject q).toC := MotivicDuality.Section6.affineSpace_smooth n

/-- The closed image of an integral point lies in a principal open set if and only if the polynomial has a unit value at the point. -/
theorem closedImage_mem_basicOpen (x : (rationalAffineObject q).Points 𝒪U) (p : MvPolynomial (Fin n) ℂ) :
    x.closedImage ∈ PrimeSpectrum.basicOpen p ↔ IsUnit (MvPolynomial.aeval (affinePointsEquiv q 𝒪U x) p) := by
  have h := congrArg Object.Points.hom ((affinePointsEquiv q 𝒪U).symm_apply_apply x)
  have h1 : x.closedImage = PrimeSpectrum.comap (MvPolynomial.aeval (R := ℂ) (affinePointsEquiv q 𝒪U x)).toRingHom (IsLocalRing.closedPoint 𝒪U) :=
    (congrArg (fun g : Spec (.of 𝒪U) ⟶ (rationalAffineObject q).scheme => g (IsLocalRing.closedPoint 𝒪U)) h).symm
  rw [h1, PrimeSpectrum.mem_basicOpen]
  exact IsLocalRing.notMem_maximalIdeal

theorem closedImage_mem_zeroLocus (x : (rationalAffineObject q).Points 𝒪U) (p : MvPolynomial (Fin n) ℂ) :
    x.closedImage ∈ PrimeSpectrum.zeroLocus {p} ↔ w (MvPolynomial.aeval (fun i => (affinePointsEquiv q 𝒪U x i : VFU)) p) < 1 := by
  have h1 : MvPolynomial.aeval (fun i => (affinePointsEquiv q 𝒪U x i : VFU)) p = ((MvPolynomial.aeval (affinePointsEquiv q 𝒪U x) p : 𝒪U) : VFU) :=
    aeval_coe_𝒪U _ _
  rw [h1, ← one_lt_val, ← mem_maximalIdeal_𝒪U_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← closedImage_mem_basicOpen,
    PrimeSpectrum.mem_basicOpen, not_not, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  rfl

theorem ptRefined_ofK0 (x : K0 pt) : ptRefined (RefinedModule.of Lunit (RS.ofK0 pt x)) =
    CoeffAlg.ofR Lunit (algebraMap ModifiedRing Rloc (K0.ptRing x)) := by
  rw [ptRefined_of]
  exact congrArg _ (ptLocalized_ofK0 x)

theorem affinePointsEquiv_baseChange {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] (φ : R →ₐ[ℂ] R')
    (x : (rationalAffineObject q).Points R) : affinePointsEquiv q R' (x.baseChange φ) = φ ∘ affinePointsEquiv q R x := by
  obtain ⟨a, rfl⟩ := (affinePointsEquiv q R).symm.surjective x
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
  apply Object.Points.ext
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) a).toRingHom) =
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) (φ ∘ a)).toRingHom)
  have h : MvPolynomial.aeval (φ ∘ a) = φ.comp (MvPolynomial.aeval (R := ℂ) a) := by
    ext i
    simp
  rw [h, specMapAlgHom_comp]

theorem embedded_coords (x : (rationalAffineObject q).Points 𝒪U) (i : Fin n) :
    affinePointsEquiv q VFU ((x.baseChange ambientIntegralInclusion).map (identityEmbedding q)) i = (affinePointsEquiv q 𝒪U x i : VFU) := by
  have h : (x.baseChange ambientIntegralInclusion).map (identityEmbedding q) = x.baseChange ambientIntegralInclusion :=
    Object.Points.ext (Category.comp_id _)
  rw [h, affinePointsEquiv_baseChange]
  rfl

/-- The class of the twisted tube of an invariant constructible subset `C` of an affine space of dimension `n` is bounded of degree `n`: it lies in the
subgroup generated by the lifts of doubly bounded objects of that degree. Its bounded volume is the class of `C`. -/
theorem twistedTube_class (N : ℕ+) (b : Fin n → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) (C : Set (rationalAffineObject q).scheme)
    (hC : Topology.IsConstructible C) (hCinv : (rationalAffineObject q).Invariant C) {A : Set (Fin n → VFU)} (hA : Def A)
    (h : ∀ z, z ∈ A ↔ ∃ (s : VFU) (x : (rationalAffineObject q).Points 𝒪U), s ^ (N : ℕ) = tU ∧ x.closedImage ∈ C ∧
      ∀ i, z i = s ^ b i * (affinePointsEquiv q 𝒪U x i : VFU)) :
    KVF.ptEquiv.symm (cl A hA) ∈ KVF.boundedOfDegree ResidueChart.point n ∧
      volB ResidueChart.point (KVF.ptEquiv.symm (cl A hA)) = K0.constructibleCls (Rel.toPt (rationalAffineObject q)) C hC hCinv := by
  let X := smoothTube (identityEmbedding q) N b (Rel.toPt (rationalAffineObject q)).map ResidueChart.point C hb pt_trivial hC
  have h1 : vfClass (X.piece PUnit.unit).A = cl A hA := by
    refine vfClass_eq_cl (A := (X.piece PUnit.unit).A) rfl _ _ fun u : Tup n => ?_
    refine (smoothTube_piece_mem_iff (identityEmbedding q) (Rel.toPt (rationalAffineObject q)).map ResidueChart.point C hC PUnit.unit N b hb
      pt_trivial u).trans (Iff.trans ?_ (h u.1).symm)
    refine exists_congr fun s => exists_congr fun x => and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h1 i => ?_, fun h1 => ⟨?_, fun i => ?_⟩⟩)
    · rw [← embedded_coords]
      exact h1.2 i
    · have hs : Function.Surjective (ResidueChart.point.pres.inclusion PUnit.unit).hom := fun p => ⟨p, rfl⟩
      exact hs _
    · rw [embedded_coords]
      exact h1 i
  have h2 : KVF.ptEquiv.symm (cl A hA) = KVF.cls X := by rw [← h1, ← KVF.ptEquiv_cls, AddEquiv.symm_apply_apply]
  rw [h2]
  exact ⟨smoothTube_bounded (identityEmbedding q) N b (Rel.toPt (rationalAffineObject q)).map ResidueChart.point C hb pt_trivial hC hCinv,
    smoothTube_volB (n := n) (identityEmbedding q) _ _ N b hb pt_trivial C hC hCinv⟩

/-- The refined volume of the twisted tube of an invariant constructible subset of an affine space. -/
theorem vol_twistedTube (N : ℕ+) (b : Fin n → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) (C : Set (rationalAffineObject q).scheme)
    (hC : Topology.IsConstructible C) (hCinv : (rationalAffineObject q).Invariant C) {A : Set (Fin n → VFU)} (hA : Def A)
    (h : ∀ z, z ∈ A ↔ ∃ (s : VFU) (x : (rationalAffineObject q).Points 𝒪U), s ^ (N : ℕ) = tU ∧ x.closedImage ∈ C ∧
      ∀ i, z i = s ^ b i * (affinePointsEquiv q 𝒪U x i : VFU)) :
    vol A hA = CoeffAlg.a Lunit ^ n *
      CoeffAlg.ofR Lunit (algebraMap ModifiedRing Rloc (K0.ptRing (K0.constructibleCls (Rel.toPt (rationalAffineObject q)) C hC hCinv))) := by
  obtain ⟨h1, h2⟩ := twistedTube_class N b hb C hC hCinv hA h
  have h3 : cl A hA = KVF.ptEquiv (KVF.ptEquiv.symm (cl A hA)) := (AddEquiv.apply_symm_apply _ _).symm
  rw [vol, h3, ← volLog_point, volLog_of_boundedOfDegree h1, h2, map_smul, ptRefined_ofK0]
  rfl

/-- Over the point, the class of the range of an immersion is the class of its source. -/
theorem constructibleCls_range {W Y : Object} (i : Morphism W Y) [IsImmersion i.hom] {C : Set Y.scheme} (h : C = Set.range i.hom)
    (hC : Topology.IsConstructible C) (hCinv : Y.Invariant C) :
    K0.constructibleCls (Rel.toPt Y) C hC hCinv = K0.cls (Rel.toPt W) := by
  subst h
  refine (K0.constructibleCls_of_immersion (Rel.toPt Y) i hC).trans (congrArg K0.cls ?_)
  exact congrArg (fun f => (⟨W, f⟩ : Rel pt)) (toPt_unique _ _)

/-- The class of the range of an immersion, over the point. -/
theorem ptRing_range {W Y : Object} (i : Morphism W Y) [IsImmersion i.hom] {C : Set Y.scheme} (h : C = Set.range i.hom)
    (hC : Topology.IsConstructible C) (hCinv : Y.Invariant C) :
    K0.ptRing (K0.constructibleCls (Rel.toPt Y) C hC hCinv) = K0.ringClass W := by
  subst h
  exact (congrArg K0.ptRing (K0.constructibleCls_of_immersion (Rel.toPt Y) i hC)).trans (K0.ptRing_cls _)

theorem isConstructible_of_isClosed {Y : Object} {C : Set Y.scheme} (h : IsClosed C) : Topology.IsConstructible C := by
  let _noetherian : TopologicalSpace.NoetherianSpace Y.scheme := Y.noetherian
  exact ((TopologicalSpace.NoetherianSpace.isCompact Cᶜ).isConstructible h.isOpen_compl).of_compl

end Tube

/-! ### The central cell and the annulus -/

/-- The closed ball `v(x) ≥ 1/3`. -/
def closedThird : Set (Fin 1 → VFU) := {x | w (x 0) ^ 3 ≤ w tU}

theorem closedThird_def : Def closedThird :=
  (def_wle (Z 0 ^ 3) T).congr fun z => by
    change w (tval _ z.1) ≤ w (tval _ z.1) ↔ _
    rw [tval_pow, tval_Z, tval_T, map_pow]
    rfl

theorem exists_cubeRoot : ∃ s : VFU, s ^ 3 = tU := by
  have _ : IsAlgClosed VFU := VFAlgClosed.isAlgClosed_vfType
  exact IsAlgClosed.exists_pow_nat_eq tU (by norm_num)

theorem ne_zero_of_pow_eq {s : VFU} (h : s ^ 3 = tU) : s ≠ 0 := fun h0 => tU_ne_zero (by rw [← h, h0, zero_pow three_ne_zero])

theorem vol_closedThird : vol closedThird closedThird_def = CoeffAlg.a Lunit * CoeffAlg.ofR Lunit (Lunit : Rloc) := by
  let q : Fin 1 → ℚ := fun _ => ((1 : ℤ) : ℚ) / ((3 : ℕ+) : ℕ)
  rw [vol_twistedTube (q := q) 3 (fun _ => 1) (fun _ => rfl) Set.univ Topology.IsConstructible.univ (Object.Invariant.univ _) closedThird_def ?_]
  · rw [ptRing_range (identityEmbedding q) (Set.range_eq_univ.mpr fun p => ⟨p, rfl⟩).symm, pow_one]
    exact congrArg (fun r => CoeffAlg.a Lunit * CoeffAlg.ofR Lunit r) (rClass_weightedLine q)
  · intro z
    constructor
    · intro hz
      obtain ⟨s, hs⟩ := exists_cubeRoot
      have hs0 := ne_zero_of_pow_eq hs
      have hx : z 0 / s ∈ 𝒪U := by
        rw [mem_integers, map_div₀]
        refine (div_le_one₀ (zero_lt_iff.mpr (w.ne_zero_iff.mpr hs0))).mpr ?_
        refine (pow_le_pow_iff_left₀ zero_le zero_le three_ne_zero).mp ?_
        rw [← map_pow w s, hs]
        exact hz
      refine ⟨s, (affinePointsEquiv q 𝒪U).symm fun _ => ⟨z 0 / s, hx⟩, hs, Set.mem_univ _, fun i => ?_⟩
      rw [Equiv.apply_symm_apply, zpow_one, Subsingleton.elim i 0]
      exact (mul_div_cancel₀ _ hs0).symm
    · rintro ⟨s, x, hs, _, h⟩
      change w (z 0) ^ 3 ≤ w tU
      rw [h 0, zpow_one, map_mul, mul_pow, ← map_pow w s, show s ^ 3 = tU from hs]
      exact mul_le_of_le_one_right' (pow_le_one₀ zero_le ((mem_integers _).mp (affinePointsEquiv q 𝒪U x 0).2))

/-- The refined volume of the annulus `v(x) = 1/3` is `a (𝕃 - 1)`. -/
theorem vol_annulus : vol annulus annulus_def = CoeffAlg.a Lunit * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) := by
  have h : closedThird = annulus ∪ ball 3 1 := by
    ext x
    have h1 : x ∈ ball 3 1 ↔ w (x 0) ^ 3 < w tU := by
      change w (x 0) ^ ((3 : ℕ+) : ℕ) < w tU ^ (1 : ℤ) ↔ _
      rw [zpow_one]
      rfl
    rw [Set.mem_union, h1]
    exact le_iff_eq_or_lt
  have hd : Disjoint annulus (ball 3 1) := Set.disjoint_left.mpr fun x h h' => by
    have h3 : w (x 0) ^ ((3 : ℕ+) : ℕ) < w tU ^ (1 : ℤ) := h'
    rw [zpow_one] at h3
    exact h3.ne h
  have h2 := vol_union closedThird_def annulus_def (ball_def 3 1) h hd
  rw [vol_closedThird, vol_ball] at h2
  rw [map_sub, map_one]
  linear_combination -h2

/-- The central cell is the twisted tube of `{XY(X + Y) = 1}`. -/
theorem centralCell_tube (z : Fin 2 → VFU) : z ∈ centralCell ↔ ∃ (s : VFU) (x : (rationalAffineObject scalingWeight).Points 𝒪U),
    s ^ ((3 : ℕ+) : ℕ) = tU ∧ x.closedImage ∈ levelSet ∧ ∀ i, z i = s ^ (1 : ℤ) * (affinePointsEquiv scalingWeight 𝒪U x i : VFU) := by
  have hcub (s x y : VFU) (hs : s ^ 3 = tU) : cubic (s * x) (s * y) = tU * cubic x y := by
    rw [← hs]
    simp only [cubic]
    ring
  have hrv (r : VFU) : rv 𝕌 (tU * r) = rv 𝕌 tU ↔ w (r - 1) < 1 := by
    rw [rv_eq_iff tU_ne_zero, show tU * r - tU = tU * (r - 1) by ring, map_mul]
    exact mul_lt_iff_lt_one_right w_tU_pos
  have hlev (x : scalingPlane.Points 𝒪U) : x.closedImage ∈ levelSet ↔
      w (cubic (affinePointsEquiv scalingWeight 𝒪U x 0 : VFU) (affinePointsEquiv scalingWeight 𝒪U x 1 : VFU) - 1) < 1 := by
    refine (closedImage_mem_zeroLocus x (triplePoly - 1)).trans ?_
    rw [map_sub, map_one, aeval_triplePoly]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨s, hs⟩ := exists_cubeRoot
    have hs0 := ne_zero_of_pow_eq hs
    have hws : w s ≠ 0 := w.ne_zero_iff.mpr hs0
    have h4 : w (z 0) = w s := by
      have h5 : w (z 0) ^ 3 = w s ^ 3 := by rw [← w_central h1 h2, w_eq_of_rv tU_ne_zero h3, ← map_pow w s, hs]
      exact (pow_left_inj₀ zero_le zero_le three_ne_zero).mp h5
    have hx (i : Fin 2) : z i / s ∈ 𝒪U := by
      rw [mem_integers, map_div₀]
      have h5 : w (z i) = w s := by
        fin_cases i
        · exact h4
        · exact h1.symm.trans h4
      rw [h5, div_self hws]
    have hz (i : Fin 2) : s * (z i / s) = z i := mul_div_cancel₀ _ hs0
    refine ⟨s, (affinePointsEquiv scalingWeight 𝒪U).symm fun i => ⟨z i / s, hx i⟩, hs, ?_, fun i => ?_⟩
    · rw [hlev, Equiv.apply_symm_apply, ← hrv, ← hcub s _ _ hs]
      change rv 𝕌 (cubic (s * (z 0 / s)) (s * (z 1 / s))) = _
      rw [hz, hz]
      exact h3
    · rw [Equiv.apply_symm_apply, zpow_one]
      exact (hz i).symm
  · rintro ⟨s, x, hs, hx, h⟩
    let X : VFU := (affinePointsEquiv scalingWeight 𝒪U x 0 : VFU)
    let Y : VFU := (affinePointsEquiv scalingWeight 𝒪U x 1 : VFU)
    have hz0 : z 0 = s * X := by rw [h 0, zpow_one]
    have hz1 : z 1 = s * Y := by rw [h 1, zpow_one]
    have hu : w (cubic X Y - 1) < 1 := (hlev x).mp hx
    have h1 : w (cubic X Y) = 1 := by
      rw [show cubic X Y = 1 + (cubic X Y - 1) by ring, w.map_add_eq_of_lt_left (by rwa [map_one]), map_one]
    have hX : w X ≤ 1 := (mem_integers _).mp (affinePointsEquiv scalingWeight 𝒪U x 0).2
    have hY : w Y ≤ 1 := (mem_integers _).mp (affinePointsEquiv scalingWeight 𝒪U x 1).2
    have hXY : w (X + Y) ≤ 1 := (w.map_add X Y).trans (max_le hX hY)
    have h2 : w X * w Y * w (X + Y) = 1 := by rw [← map_mul, ← map_mul]; exact h1
    have hX1 : w X = 1 := le_antisymm hX (by
      rw [← h2, mul_assoc]
      exact mul_le_of_le_one_right' (mul_le_one' hY hXY))
    have hY1 : w Y = 1 := le_antisymm hY (by
      rw [← h2, mul_comm (w X), mul_assoc]
      exact mul_le_of_le_one_right' (mul_le_one' hX hXY))
    have hXY1 : w (X + Y) = 1 := by rwa [hX1, hY1, one_mul, one_mul] at h2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hz0, hz1, map_mul, map_mul, hX1, hY1]
    · rw [hz0, hz1, ← mul_add, map_mul, map_mul, hX1, hXY1]
    · rw [hz0, hz1, hcub s _ _ hs, hrv]
      exact hu

/-- The class of the central cell is bounded of degree two, with bounded volume the class of `V`. -/
theorem centralCell_class : KVF.ptEquiv.symm (cl centralCell centralCell_def) ∈ KVF.boundedOfDegree ResidueChart.point 2 ∧
    volB ResidueChart.point (KVF.ptEquiv.symm (cl centralCell centralCell_def)) = K0.cls (Rel.toPt levelCurve) := by
  obtain ⟨h1, h2⟩ := twistedTube_class (q := scalingWeight) 3 (fun _ => 1) (fun _ => rfl) levelSet (isConstructible_of_isClosed levelSet_isClosed)
    levelSet_invariant centralCell_def centralCell_tube
  exact ⟨h1, h2.trans (constructibleCls_range levelInclusion levelInclusion_range.symm _ _)⟩

/-- The refined volume of the central cell is `a² [V]`, where `V` carries the action `ζ (X, Y) = (ζ X, ζ Y)`. -/
theorem vol_centralCell : vol centralCell centralCell_def = CoeffAlg.a Lunit ^ 2 * CoeffAlg.ofR Lunit (rClass levelCurve) := by
  rw [vol_twistedTube (q := scalingWeight) 3 (fun _ => 1) (fun _ => rfl) levelSet (isConstructible_of_isClosed levelSet_isClosed)
    levelSet_invariant centralCell_def centralCell_tube, ptRing_range levelInclusion levelInclusion_range.symm]
  rfl

/-- The refined volume of the part over the origin of the nearby tube of `xy(x + y)`: `a² ([V] - 3 (𝕃 - 1))`. -/
theorem vol_nearOrigin : vol nearOrigin nearOrigin_def =
    CoeffAlg.a Lunit ^ 2 * CoeffAlg.ofR Lunit (rClass levelCurve - 3 * ((Lunit : Rloc) - 1)) := by
  rw [vol_nearOrigin_cells, vol_centralCell, vol_armTwo, vol_armThree, vol_armOne, vol_armRange, vol_annulus]
  simp only [map_sub, map_mul, map_ofNat, map_one]
  ring

end MotivicDuality.Section8
