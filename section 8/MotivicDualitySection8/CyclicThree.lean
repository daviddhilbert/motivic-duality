import MotivicDualitySection8.LocalClass

/-!
# The cyclic cover of degree three

For `m = 3` the thickened boundary tube of `z³ = xy(x + y)` has refined volume `a³ P ψ_f` over `S`. It follows that the normalized boundary
of the class `β₃` of the cover is `ψ_f`. The value `m = 3` is treated directly, by the bijections of the four cells of the tube.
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

/-! ### Volumes over the origin -/

/-- The bounded volume of a definable set of tuples. -/
def volBounded {n : ℕ} (A : Set (Fin n → VFU)) (hA : Def A) : Rloc :=
  RS.ptEquiv (RS.ofK0 pt (volB ResidueChart.point (KVF.ptEquiv.symm (cl A hA))))

/-- The geometric volume of a definable set of tuples. -/
def volGeometric {n : ℕ} (A : Set (Fin n → VFU)) (hA : Def A) : Rloc :=
  RS.ptEquiv (volG ResidueChart.point (KVF.ptEquiv.symm (cl A hA)))

theorem vol_eq_ptRefined {n : ℕ} (A : Set (Fin n → VFU)) (hA : Def A) :
    vol A hA = ptRefined (volLog ResidueChart.point (KVF.ptEquiv.symm (cl A hA))) := by
  rw [volLog_point]
  exact congrArg volLogAbs (Equiv.apply_symm_apply _ _).symm

/-- The bounded and the geometric volumes are the two evaluations of the refined volume. -/
theorem volBounded_eq {n : ℕ} (A : Set (Fin n → VFU)) (hA : Def A) : volBounded A hA = CoeffAlg.eb Lunit (vol A hA) := by
  rw [vol_eq_ptRefined, volBounded, ← eb_volLog]
  rfl

theorem volGeometric_eq {n : ℕ} (A : Set (Fin n → VFU)) (hA : Def A) : volGeometric A hA = CoeffAlg.eg Lunit (vol A hA) := by
  rw [vol_eq_ptRefined, volGeometric, ← eg_volLog]
  generalize volLog ResidueChart.point (KVF.ptEquiv.symm (cl A hA)) = z
  rw [RefinedModule.eg_apply, map_add, map_smul, CoeffAlg.eg_apply]
  rfl

theorem localCoefficient_eq : localCoefficient = RS.ptEquiv tripleStalk := by
  rw [tripleStalk_open, localCoefficient]
  ring

/-- The refined volume of `A_o` is `a² ψ_{f,o}`. -/
theorem vol_nearOrigin_stalk : vol nearOrigin nearOrigin_def = CoeffAlg.a Lunit ^ 2 * CoeffAlg.ofR Lunit (RS.ptEquiv tripleStalk) := by
  rw [vol_nearOrigin, ← localCoefficient_eq]
  rfl

/-- The contributions of the four cells of `A_o` to the refined volume. -/
theorem vol_nearOrigin_table :
    vol centralCell centralCell_def = CoeffAlg.a Lunit ^ 2 * CoeffAlg.ofR Lunit (rClass levelCurve) ∧
      vol armOne armOne_def = -(CoeffAlg.a Lunit ^ 2 * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1)) ∧
      vol armTwo armTwo_def = -(CoeffAlg.a Lunit ^ 2 * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1)) ∧
      vol armThree armThree_def = -(CoeffAlg.a Lunit ^ 2 * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1)) := by
  have h : vol armOne armOne_def = -(CoeffAlg.a Lunit ^ 2 * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1)) := by
    rw [vol_armOne, vol_armRange, vol_annulus]
    ring
  exact ⟨vol_centralCell, h, vol_armTwo.trans h, vol_armThree.trans h⟩

/-- The refined volume of `B_{3,o}` is `a³ P ψ_{f,o}`. -/
theorem vol_thickOrigin_stalk : vol thickOrigin thickOrigin_def =
    CoeffAlg.a Lunit ^ 3 * CoeffAlg.P Lunit * CoeffAlg.ofR Lunit (RS.ptEquiv tripleStalk) := by
  rw [vol_thickOrigin, vol_nearOrigin_stalk]
  ring

/-- The contributions of the four cells of `B_{3,o}` to the refined volume. -/
theorem vol_thickOrigin_table :
    vol thickCentral thickCentral_def = CoeffAlg.a Lunit ^ 3 * CoeffAlg.P Lunit * CoeffAlg.ofR Lunit (rClass levelCurve) ∧
      vol thickArmOne thickArmOne_def = -(CoeffAlg.a Lunit ^ 3 * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) * CoeffAlg.P Lunit) ∧
      vol thickArmTwo thickArmTwo_def = -(CoeffAlg.a Lunit ^ 3 * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) * CoeffAlg.P Lunit) ∧
      vol thickArmThree thickArmThree_def = -(CoeffAlg.a Lunit ^ 3 * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) * CoeffAlg.P Lunit) := by
  refine ⟨?_, vol_thickArmOne, vol_thickArmTwo.trans vol_thickArmOne, vol_thickArmThree.trans vol_thickArmOne⟩
  rw [vol_thickCentral, vol_centralCell]
  ring

/-! ### The joint shear -/

section Shear

variable {G : Type*} [CommGroup G]

/-- The monomial automorphism `(α, β, ω) ↦ (α, α³ β ω⁻³, ω)`. -/
def jointShear : G × G × G ≃* G × G × G where
  toFun p := (p.1, p.1 ^ 3 * p.2.1 * (p.2.2 ^ 3)⁻¹, p.2.2)
  invFun p := (p.1, (p.1 ^ 3)⁻¹ * p.2.1 * p.2.2 ^ 3, p.2.2)
  left_inv p := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change (p.1 ^ 3)⁻¹ * (p.1 ^ 3 * p.2.1 * (p.2.2 ^ 3)⁻¹) * p.2.2 ^ 3 = p.2.1
    group
  right_inv p := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change p.1 ^ 3 * ((p.1 ^ 3)⁻¹ * p.2.1 * p.2.2 ^ 3) * (p.2.2 ^ 3)⁻¹ = p.2.1
    group
  map_mul' p q := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change (p.1 * q.1) ^ 3 * (p.2.1 * q.2.1) * ((p.2.2 * q.2.2) ^ 3)⁻¹ =
      p.1 ^ 3 * p.2.1 * (p.2.2 ^ 3)⁻¹ * (q.1 ^ 3 * q.2.1 * (q.2.2 ^ 3)⁻¹)
    simp only [mul_pow, mul_inv]
    ac_rfl

theorem jointShear_apply (α β ω : G) : jointShear (α, β, ω) = (α, α ^ 3 * β * (ω ^ 3)⁻¹, ω) := rfl

/-- The exponents of the shear. -/
def shearMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 3, 1, -3; 0, 0, 1]

theorem shearMatrix_det : shearMatrix.det = 1 := by simp [shearMatrix, Matrix.det_fin_three]

theorem jointShear_eq_monomial (α β ω : G) : jointShear (α, β, ω) =
    (∏ j, ![α, β, ω] j ^ shearMatrix 0 j, ∏ j, ![α, β, ω] j ^ shearMatrix 1 j, ∏ j, ![α, β, ω] j ^ shearMatrix 2 j) := by
  rw [jointShear_apply]
  simp only [Fin.prod_univ_three, shearMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zpow_one, zpow_zero,
    mul_one, one_mul, zpow_neg]
  norm_cast

/-- The shear takes the locus `α³ β = τ ω³` to the locus where the middle coordinate is `τ`. -/
theorem jointShear_equation (α β ω τ : G) : α ^ 3 * β = τ * ω ^ 3 ↔ (jointShear (α, β, ω)).2.1 = τ := by
  rw [jointShear_apply]
  exact mul_inv_eq_iff_eq_mul.symm

end Shear

/-- The shear on leading terms: with `x = ξ` and `y = ξ u`, the equation `rv f = rv (t ω³)` is `rv (ξ³ v) = rv (t ω³)` for the coordinate
`v = u (1 + u)`, and becomes `rv (ξ³ v ω⁻³) = rv t`. -/
theorem rv_shear (ξ u ω : VFU) (hω : ω ≠ 0) :
    (rv 𝕌 (cubic ξ (ξ * u)) = rv 𝕌 (tU * ω ^ 3) ↔ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 (tU * ω ^ 3)) ∧
      (rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 (tU * ω ^ 3) ↔ rv 𝕌 (ξ ^ 3 * (u * (1 + u)) * (ω ^ 3)⁻¹) = rv 𝕌 tU) := by
  constructor
  · rw [show cubic ξ (ξ * u) = ξ ^ 3 * (u * (1 + u)) by rw [cubic]; ring]
  · rw [← rv_mul_right_iff tU_ne_zero (pow_ne_zero 3 hω), inv_mul_cancel_right₀ (pow_ne_zero 3 hω)]

/-! ### Volumes over `S` -/

section Volumes

variable (c : ResidueChart tripleLocus)
  (hc : c.cover = nearbyZeroCoordinates (labelSpace_trivial 2) (originCheckFunction triplePoly) (spaceCoordinates 2))

/-- The refined volume of the nearby tube is `a² ψ_f`. -/
theorem volLog_nearTube_eq : volLog c (KVF.cls (nearbyTube (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2) c hc)) =
    CoeffAlg.a Lunit ^ 2 • RefinedModule.of Lunit tripleNearby := by
  rw [volLog_nearTube, tripleNearby_eq_tubeClass]

theorem volLog_thickTube_smul : volLog c (KVF.cls (thickTubeSet (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2) c hc 3)) =
    (CoeffAlg.a Lunit * CoeffAlg.P Lunit) •
      volLog c (KVF.cls (nearbyTube (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2) c hc)) := by
  rw [volLog_thickTube, volLog_nearTube]

/-- `Vol_{log,S}(B_3) = a³ P ψ_f`. -/
theorem volLog_thickTube_eq : volLog c (KVF.cls (thickTubeSet (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2) c hc 3)) =
    (CoeffAlg.a Lunit ^ 3 * CoeffAlg.P Lunit) • RefinedModule.of Lunit tripleNearby := by
  rw [volLog_thickTube, ← tripleNearby_eq_tubeClass, smul_smul]
  congr 1
  ring

/-- `Vol_{log,S}(C_3) = a² P ψ_f`, for the tube in the coordinates of the plane. -/
theorem volLog_cyclicTubeSet_three : volLog c (KVF.cls (cyclicTubeSet (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2) c hc 3)) =
    CoeffAlg.a Lunit ^ 2 • CoeffAlg.P Lunit • RefinedModule.of Lunit tripleNearby :=
  volLog_cyclicTubeSet_of_thick (labelSpace_trivial 2) tripleFunction (d := 2) (spaceCoordinates 2) c hc 3 (volLog_thickTube_smul c hc)

/-- The tubes over the open part `S°` of `S`. -/
theorem volLog_nearOpen : volLog c (KVF.cls (tubeOver triplePoly c hc id (nearBranch 0 ∪ (nearBranch 1 ∪ nearBranch 2))
      ((nearBranch_def 0).union ((nearBranch_def 1).union (nearBranch_def 2))))) =
    CoeffAlg.a Lunit ^ 2 • RefinedModule.of Lunit tripleOpenClass := by
  rw [cls_tubeOver_union triplePoly c hc id _ (nearBranch_def 0) ((nearBranch_def 1).union (nearBranch_def 2)) rfl (Set.disjoint_union_right.mpr
      ⟨nearBranch_disjoint (by decide), nearBranch_disjoint (by decide)⟩),
    cls_tubeOver_union triplePoly c hc id _ (nearBranch_def 1) (nearBranch_def 2) rfl (nearBranch_disjoint (by decide)),
    map_add, map_add, volLog_nearBranch, volLog_nearBranch, volLog_nearBranch, ← sum_puncturedLineClass, map_add, map_add, smul_add, smul_add]

theorem volLog_thickOpen : volLog c (KVF.cls (tubeOver triplePoly c hc Fin.castSucc (thickBranch 0 ∪ (thickBranch 1 ∪ thickBranch 2))
      ((thickBranch_def 0).union ((thickBranch_def 1).union (thickBranch_def 2))))) =
    (CoeffAlg.a Lunit ^ 3 * CoeffAlg.P Lunit) • RefinedModule.of Lunit tripleOpenClass := by
  rw [cls_tubeOver_union triplePoly c hc Fin.castSucc _ (thickBranch_def 0) ((thickBranch_def 1).union (thickBranch_def 2)) rfl
      (Set.disjoint_union_right.mpr ⟨thickBranch_disjoint (by decide), thickBranch_disjoint (by decide)⟩),
    cls_tubeOver_union triplePoly c hc Fin.castSucc _ (thickBranch_def 1) (thickBranch_def 2) rfl (thickBranch_disjoint (by decide)),
    map_add, map_add, volLog_thickBranch, volLog_thickBranch, volLog_thickBranch, ← sum_puncturedLineClass, map_add, map_add, smul_add, smul_add,
    show CoeffAlg.a Lunit ^ 3 * CoeffAlg.P Lunit = (CoeffAlg.a Lunit * CoeffAlg.P Lunit) * CoeffAlg.a Lunit ^ 2 by ring]
  simp only [mul_smul]

end Volumes

/-! ### The boundary of the class of the cover -/

/-- The class `β₃` of the cover `z³ = xy(x + y)` of the complement of `S`, with the inverse deck action. -/
abbrev betaThree : RS (nearbyOpen (labelSpace_trivial 2) tripleFunction) := beta (labelSpace_trivial 2) tripleFunction 3

/-- `Vol_{log,S}(C_3) = a² P ψ_f`, for the part over `S` of the twist of the cover, on any residue chart of the plane. -/
theorem volLog_cyclicTube_three (c₀ : ResidueChart (labelSpace 2)) :
    volLog (c₀.restrict triplePair.i triplePair.trivial_S) (cyclicTube (labelSpace_trivial 2) tripleFunction c₀ 3) =
      CoeffAlg.a Lunit ^ 2 • CoeffAlg.P Lunit • RefinedModule.of Lunit tripleNearby := by
  obtain ⟨c, hc⟩ := exists_nearbyResidueChart (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2)
  rw [volLog_cyclicTube (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2) c hc 3 c₀, volLog_cyclicTubeSet_three]

/-- `Λ_F β₃ = P ψ_f`, `∂ β₃ = ψ_f` and `Λ β₃ = (1 - 𝕃) ψ_f`. -/
theorem boundaries_betaThree :
    triplePair.boundaryF (RefinedModule.of Lunit betaThree) = CoeffAlg.P Lunit • RefinedModule.of Lunit tripleNearby ∧
      triplePair.boundary betaThree = tripleNearby ∧
      triplePair.ordinaryBoundary betaThree = (1 - (Lunit : Rloc)) • tripleNearby :=
  boundaries_of_cyclicTube (labelSpace_trivial 2) tripleFunction (d := 2) (someChart (labelSpace_trivial 2)) 3
    (volLog_cyclicTube_three (someChart (labelSpace_trivial 2)))

/-- `D_U β₃ = 𝕃⁻² β₃`. -/
theorem relDuality_betaThree : relDuality triplePair.trivial_U betaThree = (↑(Lunit⁻¹ ^ 2) : Rloc) • betaThree :=
  relDuality_smoothProper triplePair.trivial_U (cyclicMap (labelSpace_trivial 2) tripleFunction 3) 2

/-- `D_S ψ_f = 𝕃 ∂ (D_U β₃) = 𝕃⁻¹ ψ_f`, from the boundary of the smooth cover. -/
theorem relDuality_tripleNearby_boundary (hC : EquivariantCompactification) :
    relDuality tripleLocus_trivial tripleNearby = (Lunit : Rloc) • triplePair.boundary (relDuality triplePair.trivial_U betaThree) ∧
      (Lunit : Rloc) • triplePair.boundary (relDuality triplePair.trivial_U betaThree) = (↑(Lunit⁻¹) : Rloc) • tripleNearby := by
  constructor
  · rw [← triplePair.relDuality_boundary hC, boundaries_betaThree.2.1]
  · rw [relDuality_betaThree, triplePair.boundary_smul hC, boundaries_betaThree.2.1, smul_smul]
    congr 1
    rw [← Units.val_mul]
    congr 1
    group

end MotivicDuality.Section8
