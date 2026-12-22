import MotivicDualitySection5.Formalism
import MotivicDualitySection5.OpenClosedPairs
import MotivicDualitySection4.RefinedTheorem

/-!
# The refined extension and the normalized boundary of an open-closed pair

For an open-closed pair `(X, U, S)` of varieties this file defines `j_*^F = F_X j_! F_U`, `Λ_F = i^* j_*^F` and the normalized boundary `∂`, which takes the
coefficient of `P` in `Λ_F`. The definitions use no hypothesis from the literature. The first part contains what follows from the constructions
alone; the second part grants equivariant smooth compactifications, constructs the interface `RefinedInvolution.Pair`, and derives
Lemma 5.1 and Theorem 1.2.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section5

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

/-- (5.4): `F_S (P α) = -𝕃⁻¹ P D_S α`. -/
theorem FS_P_smul_of {S : Object} (hS : TrivialAction S) (x : RS S) :
    FS hS (CoeffAlg.P Lunit • RefinedModule.of Lunit x) =
      -(CoeffAlg.P Lunit • RefinedModule.of Lunit ((↑(Lunit⁻¹) : Rloc) • relDuality hS x)) := by
  rw [FS_smul, Fpt_P, neg_smul, mul_smul, RefinedModule.P_smul, eg_FS_of, RefinedModule.ofR_smul_ofP, RefinedModule.P_smul_of]

/-- The two evaluations of a puncture direction: `P F_S(α) = P D_S α` for `α` in `R_S`. -/
theorem P_smul_FS_of {S : Object} (hS : TrivialAction S) (x : RS S) :
    CoeffAlg.P Lunit • FS hS (RefinedModule.of Lunit x) = CoeffAlg.P Lunit • RefinedModule.of Lunit (relDuality hS x) := by
  rw [RefinedModule.P_smul, eg_FS_of, RefinedModule.P_smul_of]

/-! ### The extraordinary pullback -/

/-- The extraordinary pullback `v^! = D_{X'} v^* D_X` along an immersion `v : X' → X`. -/
def extraordinaryRestrict {X X' : Object} (hX' : TrivialAction X') (hX : TrivialAction X) (v : Morphism X' X) [IsImmersion v.hom] :
    RS X →+ RS X' :=
  (relDuality hX').toAddMonoidHom.comp ((RS.restrict v).toAddMonoidHom.comp (relDuality hX).toAddMonoidHom)

theorem extraordinaryRestrict_apply {X X' : Object} (hX' : TrivialAction X') (hX : TrivialAction X) (v : Morphism X' X) [IsImmersion v.hom]
    (x : RS X) : extraordinaryRestrict hX' hX v x = relDuality hX' (RS.restrict v (relDuality hX x)) := rfl

/-- Duality exchanges the two pullbacks: `D_{X'} v^* = v^! D_X`. -/
theorem relDuality_restrict_eq (hC : EquivariantCompactification) {X X' : Object} (hX' : TrivialAction X') (hX : TrivialAction X)
    (v : Morphism X' X) [IsImmersion v.hom] (x : RS X) :
    relDuality hX' (RS.restrict v x) = extraordinaryRestrict hX' hX v (relDuality hX x) := by
  rw [extraordinaryRestrict_apply, relDuality_relDuality hC]

/-- Duality exchanges the two pullbacks: `D_{X'} v^! = v^* D_X`. -/
theorem relDuality_extraordinaryRestrict (hC : EquivariantCompactification) {X X' : Object} (hX' : TrivialAction X') (hX : TrivialAction X)
    (v : Morphism X' X) [IsImmersion v.hom] (x : RS X) :
    relDuality hX' (extraordinaryRestrict hX' hX v x) = RS.restrict v (relDuality hX x) := by
  rw [extraordinaryRestrict_apply, relDuality_relDuality hC]

/-- For an open immersion the two pullbacks agree. -/
theorem extraordinaryRestrict_eq_restrict (hC : EquivariantCompactification) {X X' : Object} (hX' : TrivialAction X') (hX : TrivialAction X)
    (v : Morphism X' X) [IsOpenImmersion v.hom] (x : RS X) : extraordinaryRestrict hX' hX v x = RS.restrict v x := by
  rw [extraordinaryRestrict_apply, relDuality_restrict hX hX', relDuality_relDuality hC]

namespace OpenClosedPair

variable {X U S : Object} (T : OpenClosedPair X U S)

/-! ### The operations -/

/-- `j^* j_! = id` on the refined groups. -/
theorem map_restrict_push_j (z : MS U) :
    RefinedModule.map (RS.restrict T.j) (RefinedModule.map (L := Lunit) (RS.push T.j) z) = z := by
  ext
  · exact T.restrict_push_j _
  · exact T.restrict_push_j _

/-- `i^* i_! = id` on the refined groups. -/
theorem map_restrict_push_i (z : MS S) :
    RefinedModule.map (RS.restrict T.i) (RefinedModule.map (L := Lunit) (RS.push T.i) z) = z := by
  ext
  · exact T.restrict_push_i _
  · exact T.restrict_push_i _

/-- `i^* j_! = 0` on the refined groups. -/
theorem map_restrict_i_push_j (z : MS U) :
    RefinedModule.map (RS.restrict T.i) (RefinedModule.map (L := Lunit) (RS.push T.j) z) = 0 := by
  ext
  · exact T.restrict_i_push_j _
  · exact T.restrict_i_push_j _

/-- Scissors on the refined groups: `j_! j^* + i_! i^* = id`. -/
theorem map_scissors (z : MS X) :
    RefinedModule.map (RS.push T.j) (RefinedModule.map (L := Lunit) (RS.restrict T.j) z) +
      RefinedModule.map (RS.push T.i) (RefinedModule.map (RS.restrict T.i) z) = z := by
  ext
  · exact T.scissors _
  · exact T.scissors _

/-- (5.1): `j_*^F = F_X j_! F_U`. -/
def jStarF : MS U →+ MS X :=
  (FS T.trivial).toAddMonoidHom.comp ((RefinedModule.map (L := Lunit) (RS.push T.j)).toAddMonoidHom.comp (FS T.trivial_U).toAddMonoidHom)

theorem jStarF_apply (z : MS U) : T.jStarF z = FS T.trivial (RefinedModule.map (RS.push T.j) (FS T.trivial_U z)) := rfl

/-- (5.1): `Λ_F = i^* j_*^F`. -/
def boundaryF : MS U →+ MS S := (RefinedModule.map (L := Lunit) (RS.restrict T.i)).toAddMonoidHom.comp T.jStarF

theorem boundaryF_apply (z : MS U) : T.boundaryF z = RefinedModule.map (RS.restrict T.i) (T.jStarF z) := rfl

/-- The normalized boundary `∂_{X,S}` of Theorem 1.2: the coefficient of `P` in `Λ_F`. -/
def boundary : RS U →+ RS S where
  toFun x := (T.boundaryF (RefinedModule.of Lunit x)).im
  map_zero' := by rw [map_zero, map_zero]; rfl
  map_add' x y := by rw [map_add, map_add]; rfl

theorem boundary_apply (x : RS U) : T.boundary x = (T.boundaryF (RefinedModule.of Lunit x)).im := rfl

/-- The ordinary extension `j_* = D_X j_! D_U`. -/
def jStar : RS U →+ RS X :=
  (relDuality T.trivial).toAddMonoidHom.comp ((RS.push T.j).toAddMonoidHom.comp (relDuality T.trivial_U).toAddMonoidHom)

theorem jStar_apply (x : RS U) : T.jStar x = relDuality T.trivial (RS.push T.j (relDuality T.trivial_U x)) := rfl

/-- The ordinary boundary operation `Λ = i^* j_*`. -/
def ordinaryBoundary : RS U →+ RS S := (RS.restrict T.i).toAddMonoidHom.comp T.jStar

theorem ordinaryBoundary_apply (x : RS U) : T.ordinaryBoundary x = RS.restrict T.i (T.jStar x) := rfl

/-! ### Consequences of the construction -/

/-- `F_X i_! = i_! F_S`. -/
theorem FS_push_i (z : MS S) :
    FS T.trivial (RefinedModule.map (RS.push T.i) z) = RefinedModule.map (RS.push T.i) (FS T.trivial_S z) :=
  FS_push T.trivial_S T.trivial T.i z

/-- `j^* F_X = F_U j^*`. -/
theorem restrict_j_FS (z : MS X) :
    RefinedModule.map (RS.restrict T.j) (FS T.trivial z) = FS T.trivial_U (RefinedModule.map (RS.restrict T.j) z) :=
  (FS_restrict T.trivial T.trivial_U T.j z).symm

/-- Each operation contains two `F`-semilinear maps. -/
theorem jStarF_smul' (t : CoeffAlg Lunit) (z : MS U) : T.jStarF (t • z) = Fpt (Fpt t) • T.jStarF z := by
  rw [jStarF_apply, FS_smul, map_smul, FS_smul, jStarF_apply]

theorem boundaryF_smul' (t : CoeffAlg Lunit) (z : MS U) : T.boundaryF (t • z) = Fpt (Fpt t) • T.boundaryF z := by
  rw [boundaryF_apply, jStarF_smul', map_smul, boundaryF_apply]

/-- The geometric specialization of `j_*^F` is `j_*`. -/
theorem eg_jStarF (z : MS U) :
    RefinedModule.eg Lunit (RS X) (T.jStarF z) = T.jStar (RefinedModule.eg Lunit (RS U) z) := by
  rw [jStarF_apply, eg_FS, RefinedModule.eg_map, eg_FS, jStar_apply]

/-- The geometric specialization of `Λ_F` is `Λ`. -/
theorem eg_boundaryF (z : MS U) :
    RefinedModule.eg Lunit (RS S) (T.boundaryF z) = T.ordinaryBoundary (RefinedModule.eg Lunit (RS U) z) := by
  rw [boundaryF_apply, RefinedModule.eg_map, eg_jStarF, ordinaryBoundary_apply]

/-- If `F_X x = a ^ n x`, then `Λ_F (j^* x) = i^* x - a ^ (-n) F_S (i^* x)`. -/
theorem boundaryF_restrict {n : ℕ} {x : RS X}
    (h : FS T.trivial (RefinedModule.of Lunit x) = CoeffAlg.a Lunit ^ n • RefinedModule.of Lunit x) :
    T.boundaryF (RefinedModule.of Lunit (RS.restrict T.j x)) = RefinedModule.of Lunit (RS.restrict T.i x) -
      (((CoeffAlg.aUnit Lunit)⁻¹ : (CoeffAlg Lunit)ˣ) : CoeffAlg Lunit) ^ n •
        FS T.trivial_S (RefinedModule.of Lunit (RS.restrict T.i x)) := by
  have hU : FS T.trivial_U (RefinedModule.of Lunit (RS.restrict T.j x)) =
      CoeffAlg.a Lunit ^ n • RefinedModule.of Lunit (RS.restrict T.j x) := by
    rw [← RefinedModule.map_of, ← restrict_j_FS, h, map_smul]
  have hj : RefinedModule.map (RS.push T.j) (RefinedModule.of Lunit (RS.restrict T.j x)) =
      RefinedModule.of Lunit x - RefinedModule.map (RS.push T.i) (RefinedModule.of Lunit (RS.restrict T.i x)) := by
    rw [RefinedModule.map_of, RefinedModule.map_of, ← map_sub]
    exact congrArg _ (eq_sub_of_add_eq (T.scissors x))
  have hu : (((CoeffAlg.aUnit Lunit)⁻¹ : (CoeffAlg Lunit)ˣ) : CoeffAlg Lunit) ^ n * CoeffAlg.a Lunit ^ n = 1 := by
    rw [← mul_pow, ← CoeffAlg.coe_aUnit, Units.inv_mul, one_pow]
  rw [boundaryF_apply, jStarF_apply, hU, map_smul, FS_smul, Fpt_a_pow, hj, map_sub, h, FS_push_i, smul_sub, smul_smul, hu, one_smul,
    map_sub, map_smul, map_restrict_push_i, RefinedModule.map_of]

/-- The boundary of `j^* x`, for a class `x` on `X` with `F_X x = a ^ n x` whose restriction to `S` is a combination of classes `z_ν` with
`F_S z_ν = a ^ (r_ν) z_ν`, `r_ν ≤ n`. -/
theorem boundary_restrict {ι : Type*} (s : Finset ι) (m : ι → ℤ) (r : ι → ℕ) (z : ι → RS S) {n : ℕ} {x : RS X}
    (h : FS T.trivial (RefinedModule.of Lunit x) = CoeffAlg.a Lunit ^ n • RefinedModule.of Lunit x)
    (hz : ∀ ν ∈ s, FS T.trivial_S (RefinedModule.of Lunit (z ν)) = CoeffAlg.a Lunit ^ r ν • RefinedModule.of Lunit (z ν))
    (hr : ∀ ν ∈ s, r ν ≤ n) (hx : RS.restrict T.i x = ∑ ν ∈ s, m ν • z ν) :
    T.boundary (RS.restrict T.j x) = ∑ ν ∈ s, m ν • (∑ q ∈ Finset.range (n - r ν), (Lunit : Rloc) ^ q) • z ν := by
  have key : T.boundaryF (RefinedModule.of Lunit (RS.restrict T.j x)) =
      RefinedModule.ofP Lunit (∑ ν ∈ s, m ν • (∑ q ∈ Finset.range (n - r ν), (Lunit : Rloc) ^ q) • z ν) := by
    rw [T.boundaryF_restrict h, hx]
    simp only [map_sum, map_zsmul, Finset.smul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have hsplit : (((CoeffAlg.aUnit Lunit)⁻¹ : (CoeffAlg Lunit)ˣ) : CoeffAlg Lunit) ^ n * CoeffAlg.a Lunit ^ r ν =
        (((CoeffAlg.aUnit Lunit)⁻¹ : (CoeffAlg Lunit)ˣ) : CoeffAlg Lunit) ^ (n - r ν) := by
      conv_lhs => rw [← Nat.sub_add_cancel (hr ν hν)]
      rw [pow_add, mul_assoc, ← mul_pow, ← CoeffAlg.coe_aUnit, Units.inv_mul, one_pow, mul_one]
    rw [hz ν hν, smul_comm _ (m ν), smul_smul, hsplit, ← smul_sub]
    congr 1
    rw [← one_smul (CoeffAlg Lunit) (RefinedModule.of Lunit (z ν)), smul_smul, mul_one, ← sub_smul, CoeffAlg.one_sub_aInv_pow,
      mul_smul, RefinedModule.ofR_smul_of, RefinedModule.P_smul_of]
  rw [boundary_apply, key, RefinedModule.ofP_im]

/-! ### The interface -/

section Literature

variable (hC : EquivariantCompactification)

/-- The refined involutions and the operations of an open-closed pair of varieties. -/
def toPair : (refinedInvolution hC).Pair (RS X) (RS U) (RS S) where
  FX := refinedOnModule hC T.trivial
  FU := refinedOnModule hC T.trivial_U
  FS := refinedOnModule hC T.trivial_S
  jPush := RS.push T.j
  jPull := RS.restrict T.j
  iPush := RS.push T.i
  iPull := RS.restrict T.i
  jPull_jPush := T.restrict_push_j
  iPull_iPush := T.restrict_push_i
  iPull_jPush := T.restrict_i_push_j
  scissors := T.scissors
  FX_iPush := T.FS_push_i
  jPull_FX := T.restrict_j_FS

theorem toPair_jStar (z : MS U) : (T.toPair hC).jStar z = T.jStarF z := rfl

theorem toPair_boundaryF (z : MS U) : (T.toPair hC).boundaryF z = T.boundaryF z := rfl

theorem toPair_boundary (x : RS U) : (T.toPair hC).boundary x = T.boundary x := rfl

theorem toPair_ordinaryBoundary (x : RS U) : (T.toPair hC).ordinaryBoundary x = T.ordinaryBoundary x := by
  change RS.restrict T.i ((refinedOnModule hC T.trivial).D (RS.push T.j ((refinedOnModule hC T.trivial_U).D x))) = _
  rw [refinedOnModule_D, refinedOnModule_D]
  rfl

include hC

/-- `j_*^F` is linear for external coefficients. -/
theorem jStarF_smul (t : CoeffAlg Lunit) (z : MS U) : T.jStarF (t • z) = t • T.jStarF z := by rw [jStarF_smul', Fpt_Fpt hC]

/-- `Λ_F` is linear for external coefficients. -/
theorem boundaryF_smul (t : CoeffAlg Lunit) (z : MS U) : T.boundaryF (t • z) = t • T.boundaryF z := by
  rw [boundaryF_smul', Fpt_Fpt hC]

/-- `∂` is linear over `R`. -/
theorem boundary_smul (r : Rloc) (x : RS U) : T.boundary (r • x) = r • T.boundary x := (T.toPair hC).boundary.map_smul r x

/-- Both extensions restrict to the given class on `U`. -/
theorem restrict_jStarF (z : MS U) : RefinedModule.map (RS.restrict T.j) (T.jStarF z) = z := (T.toPair hC).jPull_jStar z

/-- (5.3): `j_*^F β - j_! β = i_! Λ_F β`. -/
theorem jStarF_sub (z : MS U) :
    T.jStarF z - RefinedModule.map (RS.push T.j) z = RefinedModule.map (RS.push T.i) (T.boundaryF z) := (T.toPair hC).jStar_sub z

/-- The first exchange identity: `F_X j_*^F = j_! F_U`. -/
theorem FS_jStarF (z : MS U) : FS T.trivial (T.jStarF z) = RefinedModule.map (RS.push T.j) (FS T.trivial_U z) :=
  (T.toPair hC).FX_jStar z

/-- The second exchange identity: `F_X j_! = j_*^F F_U`. -/
theorem FS_push_j (z : MS U) : FS T.trivial (RefinedModule.map (RS.push T.j) z) = T.jStarF (FS T.trivial_U z) :=
  (T.toPair hC).FX_jPush z

/-- Lemma 5.1, (5.2): `F_S Λ_F β = -Λ_F (F_U β)`. -/
theorem FS_boundaryF (z : MS U) : FS T.trivial_S (T.boundaryF z) = -T.boundaryF (FS T.trivial_U z) := (T.toPair hC).lemma_5_1 z

/-- The bounded evaluation of `Λ_F` vanishes on `R_U`. -/
theorem eb_boundaryF (x : RS U) : RefinedModule.eb Lunit (RS S) (T.boundaryF (RefinedModule.of Lunit x)) = 0 :=
  (T.toPair hC).eb_boundaryF x

/-- Theorem 1.2, (5.5): `Λ_F β = P ∂ β`. -/
theorem boundaryF_of (x : RS U) :
    T.boundaryF (RefinedModule.of Lunit x) = CoeffAlg.P Lunit • RefinedModule.of Lunit (T.boundary x) := (T.toPair hC).boundaryF_of x

/-- Theorem 1.2: `∂` is the only map with `Λ_F β = P ∂ β`. -/
theorem boundary_unique (d : RS U → RS S)
    (h : ∀ x, T.boundaryF (RefinedModule.of Lunit x) = CoeffAlg.P Lunit • RefinedModule.of Lunit (d x)) (x : RS U) :
    d x = T.boundary x := congrFun ((T.toPair hC).boundary_unique d h) x

/-- (5.6): `Λ_F z = P ∂ (e_g z)`. -/
theorem boundaryF_eq (z : MS U) :
    T.boundaryF z = CoeffAlg.P Lunit • RefinedModule.of Lunit (T.boundary (RefinedModule.eg Lunit (RS U) z)) :=
  (T.toPair hC).boundaryF_eq z

/-- Theorem 1.2, (1.7): `D_S ∂ = 𝕃 ∂ D_U`. -/
theorem relDuality_boundary (x : RS U) :
    relDuality T.trivial_S (T.boundary x) = (Lunit : Rloc) • T.boundary (relDuality T.trivial_U x) := by
  have h := (T.toPair hC).D_boundary x
  change (refinedOnModule hC T.trivial_S).D _ = _ • (T.toPair hC).boundary ((refinedOnModule hC T.trivial_U).D x) at h
  rwa [refinedOnModule_D, refinedOnModule_D, toPair_boundary, toPair_boundary] at h

/-- Theorem 1.2, (1.8): `D_S ∂ [Y → U] = 𝕃 ^ (1 - n) ∂ [Y → U]` for a smooth source of pure dimension `n`, proper over `U`, with any good
action. -/
theorem relDuality_boundary_smoothProper {Y : Object} (p : Morphism Y U) [IsProper p.hom] (n : ℕ)
    [SmoothOfRelativeDimension n Y.toC] :
    relDuality T.trivial_S (T.boundary (RS.cls ⟨Y, p⟩)) = (↑(Lunit ^ (1 - (n : ℤ))) : Rloc) • T.boundary (RS.cls ⟨Y, p⟩) := by
  rw [relDuality_boundary T hC, relDuality_smoothProper T.trivial_U p n, boundary_smul T hC, smul_smul, ← Units.val_mul, zpow_sub, zpow_one,
    zpow_natCast, inv_pow]

/-- (5.7): `i^* j_* β = (1 - 𝕃) ∂ β`. -/
theorem ordinaryBoundary_eq (x : RS U) : T.ordinaryBoundary x = (1 - (Lunit : Rloc)) • T.boundary x := by
  rw [← toPair_ordinaryBoundary T hC]
  exact (T.toPair hC).ordinaryBoundary_eq x

/-! ### The ordinary operations -/

/-- `j_*` is linear over `R`. -/
theorem jStar_smul (r : Rloc) (x : RS U) : T.jStar (r • x) = r • T.jStar x := by
  rw [jStar_apply, relDuality_smul, map_smul, relDuality_smul, duality_duality hC, jStar_apply]

/-- `Λ = i^* j_*` is linear over `R`. -/
theorem ordinaryBoundary_smul (r : Rloc) (x : RS U) : T.ordinaryBoundary (r • x) = r • T.ordinaryBoundary x := by
  rw [ordinaryBoundary_apply, jStar_smul T hC, map_smul, ordinaryBoundary_apply]

/-- Duality exchanges the two extensions: `D_X j_* = j_! D_U`. -/
theorem relDuality_jStar (x : RS U) : relDuality T.trivial (T.jStar x) = RS.push T.j (relDuality T.trivial_U x) := by
  rw [jStar_apply, relDuality_relDuality hC]

/-- Duality exchanges the two extensions: `D_X j_! = j_* D_U`. -/
theorem relDuality_push_j (x : RS U) : relDuality T.trivial (RS.push T.j x) = T.jStar (relDuality T.trivial_U x) := by
  rw [jStar_apply, relDuality_relDuality hC]

/-- `j_* - j_! = i_! Λ`. -/
theorem jStar_sub (x : RS U) : T.jStar x - RS.push T.j x = RS.push T.i (T.ordinaryBoundary x) := by
  have h := congrArg (RefinedModule.eg Lunit (RS X)) (T.jStarF_sub hC (RefinedModule.of Lunit x))
  rwa [map_sub, eg_jStarF, RefinedModule.eg_map, RefinedModule.eg_map, eg_boundaryF, RefinedModule.eg_of] at h

/-- `D_S Λ = -Λ D_U`. -/
theorem relDuality_ordinaryBoundary (x : RS U) :
    relDuality T.trivial_S (T.ordinaryBoundary x) = -T.ordinaryBoundary (relDuality T.trivial_U x) := by
  have h := congrArg (RefinedModule.eg Lunit (RS S)) (T.FS_boundaryF hC (RefinedModule.of Lunit x))
  rwa [eg_FS, map_neg, eg_boundaryF, eg_boundaryF, eg_FS, RefinedModule.eg_of] at h

/-- The normalized boundary as a linear map. -/
def boundaryLinear : RS U →ₗ[Rloc] RS S where
  __ := T.boundary
  map_smul' := T.boundary_smul hC

theorem boundaryLinear_apply (x : RS U) : T.boundaryLinear hC x = T.boundary x := rfl

/-- After `1 - 𝕃` is inverted, `∂ = (1 - 𝕃)⁻¹ i^* j_*`. -/
theorem boundary_localized (x : RS U) (s : Submonoid.powers (1 - (Lunit : Rloc))) :
    LocalizedModule.map (Submonoid.powers (1 - (Lunit : Rloc))) (T.boundaryLinear hC) (LocalizedModule.mk x s) =
      LocalizedModule.mk (T.ordinaryBoundary x) (⟨1 - (Lunit : Rloc), Submonoid.mem_powers _⟩ * s) := by
  rw [LocalizedModule.map_mk, boundaryLinear_apply, T.ordinaryBoundary_eq hC]
  exact (LocalizedModule.mk_cancel_common_left ⟨1 - (Lunit : Rloc), Submonoid.mem_powers _⟩ s (T.boundary x)).symm

end Literature

end OpenClosedPair

end MotivicDuality.Section5
