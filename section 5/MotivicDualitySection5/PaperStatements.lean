import MotivicDualitySection5.Boundaries
import MotivicDualitySection5.Naturality
import MotivicDualitySection5.BasicPuncture
import MotivicDualitySection5.Literature

/-!
# Paper statements for Section 5 (normalized boundaries) and Theorem 1.2

The statements of Section 5 of *Motivic duality and punctured neighborhoods*, and those of Theorem 1.2 of the introduction, in the numbering of the
paper, under the paper's names, proved from the modules of `MotivicDualitySection5`. All of them are about the Grothendieck groups of
varieties.

## How the objects are represented

* **Open-closed pairs.** `OpenClosedPair X U S` consists of an open immersion `j : U → X` and a closed immersion `i : S → X` whose image is the
  complement of `U`, for a variety `X` with trivial action. Varieties are reduced by definition, so `S` is the reduced complement. There is no hypothesis
  of smoothness or density, and `U` or `S` may be empty. `pair_of_open`, `pair_of_open_subset` and `pair_of_closed` show that every open immersion, every open subset
  and every closed immersion occurs, and `pair_complement_unique` that the closed part is determined by the open one.
* **The operations.** `j_!, i_!` are `RS.push T.j`, `RS.push T.i`, and `j^*, i^*` are `RS.restrict T.j`, `RS.restrict T.i`, on the localized groups
  `R_S = RS S`. On `𝓜_S = MS S` they act on both coefficients, through `RefinedModule.map`. `F_S` is `FS` and `D_S` is `relDuality`.
* **(5.1).** `j_*^F` is `T.jStarF` and `Λ_F` is `T.boundaryF`. `j_*` is `T.jStar` and `i^* j_*` is `T.ordinaryBoundary`.
* **Theorem 1.2.** `∂_{X,S}` is `T.boundary`, defined as the coefficient of `P` in `Λ_F`. It is an additive map by construction; `T.boundaryLinear` is the
  same map as an `R`-linear one.
* **Proposition 5.2.** `OpenClosedPair.Map T' T` is a morphism `p : X' → X` with its restrictions `p_U`, `p_S` to the open and the closed parts. The condition that
  `U'` and `S'` are the inverse images of `U` and `S` is then automatic (`map_open_part`, `map_closed_part`), and every morphism to `X` gives such a map of pairs
  (`pair_preimage`, `map_of_preimage`).

## Proved from the literature input

The statements with an argument `hC` assume `EquivariantCompactification`, the hypothesis of Section 3: `eq_5_1_linear`, `lemma_5_1_restrict`, `eq_5_3`, `exchange`,
`lemma_5_1_difference`, `lemma_5_1`, `bounded_evaluation`, `eq_5_5`, `theorem_1_2`, `eq_1_7`, `eq_1_7_chain`, `eq_1_8`, `eq_5_6`, `eq_5_6_eg`, `eq_5_7`, `theorem_1_2_localized`,
`ordinary_exchange`, `ordinary_scissors`, `ordinary_duality`, `extraordinary_exchange`. Everything else is unconditional; in particular Proposition 5.2, (5.4) and the basic puncture are.

## Differences from the text

* The two parts of Proposition 5.2 are proved from the same naturality of `Λ_F` as in the text. Base change is derived from scissors, not from fibre squares.
* After Proposition 5.2: the text says that the second identity does not extend to closed immersions. `proposition_5_2_not_closed` computes the two sides in an example, where they are the
  elements `1` and `0` of `R`, and `proposition_5_2_closed_collapse` says that `1 = 0` in `R` if the identity holds there. That `R` is not the zero ring is not proved, so the failure
  itself is not a theorem here.
* The remark that division by `1 - 𝕃` is unavailable in `R` is not formalized: that `1 - 𝕃` is not a unit of `R` is not proved. No statement depends on it.
* The comparison of `j_*` and `i^* j_*` with the operations in the literature is a remark and is not formalized.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section5

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

variable {X U S X' U' S' : Object}

/-! ### Open-closed pairs -/

/-- Every open immersion into a variety with trivial action has a reduced closed complement. -/
theorem pair_of_open (hX : TrivialAction X) (j : Morphism U X) [IsOpenImmersion j.hom] :
    ∃ (S : Object) (T : OpenClosedPair X U S), T.j = j := ⟨_, OpenClosedPair.ofOpen hX j, rfl⟩

/-- Every open subset of a variety with trivial action is the open part of a pair. -/
theorem pair_of_open_subset (hX : TrivialAction X) (V : X.scheme.Opens) :
    ∃ (U S : Object) (T : OpenClosedPair X U S), Set.range T.j.hom = V := by
  refine ⟨_, _, OpenClosedPair.ofClosedSet hX (V : Set X.scheme)ᶜ V.isOpen.isClosed_compl, ?_⟩
  rw [OpenClosedPair.range_j, OpenClosedPair.ofClosedSet_range_i, compl_compl]

/-- Every closed immersion into a variety with trivial action is the closed part of a pair. -/
theorem pair_of_closed (hX : TrivialAction X) (i : Morphism S X) [IsClosedImmersion i.hom] :
    ∃ (U : Object) (T : OpenClosedPair X U S), T.i = i := ⟨_, OpenClosedPair.ofClosed hX i, rfl⟩

/-- The closed part of a pair is determined by the open part, up to an isomorphism over `X`. -/
alias pair_complement_unique := OpenClosedPair.complement_unique

/-- The identities `j^* j_! = id`, `i^* i_! = id`, `i^* j_! = 0`, and scissors `j_! j^* + i_! i^* = id`. -/
theorem pair_identities (T : OpenClosedPair X U S) :
    (∀ x, RS.restrict T.j (RS.push T.j x) = x) ∧ (∀ x, RS.restrict T.i (RS.push T.i x) = x) ∧
      (∀ x, RS.restrict T.i (RS.push T.j x) = 0) ∧
      ∀ x, RS.push T.j (RS.restrict T.j x) + RS.push T.i (RS.restrict T.i x) = x :=
  ⟨T.restrict_push_j, T.restrict_push_i, T.restrict_i_push_j, T.scissors⟩

/-- The same identities on the groups `𝓜`. -/
theorem pair_identities_refined (T : OpenClosedPair X U S) :
    (∀ z : MS U, RefinedModule.map (RS.restrict T.j) (RefinedModule.map (RS.push T.j) z) = z) ∧
      (∀ z : MS S, RefinedModule.map (RS.restrict T.i) (RefinedModule.map (RS.push T.i) z) = z) ∧
      (∀ z : MS U, RefinedModule.map (RS.restrict T.i) (RefinedModule.map (RS.push T.j) z) = 0) ∧
      ∀ z : MS X, RefinedModule.map (RS.push T.j) (RefinedModule.map (RS.restrict T.j) z) +
        RefinedModule.map (RS.push T.i) (RefinedModule.map (RS.restrict T.i) z) = z :=
  ⟨T.map_restrict_push_j, T.map_restrict_push_i, T.map_restrict_i_push_j, T.map_scissors⟩

/-! ### Section 5.1: a difference of extensions -/

/-- (5.1): `j_*^F = F_X j_! F_U` and `Λ_F = i^* j_*^F`. -/
theorem eq_5_1 (T : OpenClosedPair X U S) (z : MS U) :
    T.jStarF z = FS T.trivial (RefinedModule.map (RS.push T.j) (FS T.trivial_U z)) ∧
      T.boundaryF z = RefinedModule.map (RS.restrict T.i) (T.jStarF z) := ⟨rfl, rfl⟩

/-- After (5.1): `j_*^F` and `Λ_F` are linear for external coefficients in `𝓡`. -/
theorem eq_5_1_linear (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (t : CoeffAlg Lunit) (z : MS U) :
    T.jStarF (t • z) = t • T.jStarF z ∧ T.boundaryF (t • z) = t • T.boundaryF z :=
  ⟨T.jStarF_smul hC t z, T.boundaryF_smul hC t z⟩

/-- Lemma 5.1, (5.2): `F_S Λ_F β = -Λ_F (F_U β)` for `β` in `𝓜_U`. -/
theorem lemma_5_1 (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (β : MS U) :
    FS T.trivial_S (T.boundaryF β) = -T.boundaryF (FS T.trivial_U β) := T.FS_boundaryF hC β

/-- Proof of Lemma 5.1: `j_! β` and `j_*^F β` restrict to `β` on `U`. -/
theorem lemma_5_1_restrict (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (β : MS U) :
    RefinedModule.map (RS.restrict T.j) (RefinedModule.map (RS.push T.j) β) = β ∧ RefinedModule.map (RS.restrict T.j) (T.jStarF β) = β :=
  ⟨T.map_restrict_push_j β, T.restrict_jStarF hC β⟩

/-- (5.3): `j_*^F β - j_! β = i_! Λ_F β`. -/
theorem eq_5_3 (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (β : MS U) :
    T.jStarF β - RefinedModule.map (RS.push T.j) β = RefinedModule.map (RS.push T.i) (T.boundaryF β) := T.jStarF_sub hC β

/-- Proof of Lemma 5.1, the exchange identities: `F_X j_*^F = j_! F_U` and `F_X j_! = j_*^F F_U`. -/
theorem exchange (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (β : MS U) :
    FS T.trivial (T.jStarF β) = RefinedModule.map (RS.push T.j) (FS T.trivial_U β) ∧
      FS T.trivial (RefinedModule.map (RS.push T.j) β) = T.jStarF (FS T.trivial_U β) := ⟨T.FS_jStarF hC β, T.FS_push_j hC β⟩

/-- Proof of Lemma 5.1: `F_X i_! = i_! F_S`. -/
theorem lemma_5_1_closed (T : OpenClosedPair X U S) (z : MS S) :
    FS T.trivial (RefinedModule.map (RS.push T.i) z) = RefinedModule.map (RS.push T.i) (FS T.trivial_S z) := T.FS_push_i z

/-- Proof of Lemma 5.1, after applying `F_X` to (5.3): `i_! F_S Λ_F β = j_! F_U β - j_*^F F_U β = -i_! Λ_F (F_U β)`. -/
theorem lemma_5_1_difference (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (β : MS U) :
    RefinedModule.map (RS.push T.i) (FS T.trivial_S (T.boundaryF β)) =
        RefinedModule.map (RS.push T.j) (FS T.trivial_U β) - T.jStarF (FS T.trivial_U β) ∧
      RefinedModule.map (RS.push T.j) (FS T.trivial_U β) - T.jStarF (FS T.trivial_U β) =
        -RefinedModule.map (RS.push T.i) (T.boundaryF (FS T.trivial_U β)) := by
  refine ⟨?_, by rw [← T.jStarF_sub hC, neg_sub]⟩
  rw [← T.FS_push_i, ← T.jStarF_sub hC, map_sub, T.FS_jStarF hC, T.FS_push_j hC]

/-- The basic puncture `𝔾ₘ ⊂ 𝔸¹`, for the class `β` of the identity of `𝔾ₘ`: `j_! β = [𝔸¹] - [0]` and `j_*^F β = [𝔸¹] - a⁻¹ [0]`. -/
theorem basic_puncture :
    RS.push puncture.j punctureUnit = lineClass - originClass ∧
      puncture.jStarF (RefinedModule.of Lunit punctureUnit) = RefinedModule.of Lunit lineClass -
        (((CoeffAlg.aUnit Lunit)⁻¹ : (CoeffAlg Lunit)ˣ) : CoeffAlg Lunit) • RefinedModule.of Lunit originClass :=
  ⟨puncture_push_j, puncture_jStarF⟩

/-- The basic puncture: `Λ_F β = 1 - a⁻¹ = P`, in the group `𝓜` of the origin, which is `𝓡`. So `∂ β = 1`. -/
theorem basic_puncture_boundary :
    ptRefined (puncture.boundaryF (RefinedModule.of Lunit punctureUnit)) = 1 - (((CoeffAlg.aUnit Lunit)⁻¹ : (CoeffAlg Lunit)ˣ) : CoeffAlg Lunit) ∧
      ptRefined (puncture.boundaryF (RefinedModule.of Lunit punctureUnit)) = CoeffAlg.P Lunit ∧
      RS.ptEquiv (puncture.boundary punctureUnit) = 1 :=
  ⟨puncture_boundaryF_point.trans CoeffAlg.P_eq_one_sub, puncture_boundaryF_point, puncture_boundary_point⟩

/-- The geometric specialization of the class of the basic puncture is `1 - 𝕃`, which is the ordinary boundary class `i^* j_* β`. -/
theorem basic_puncture_specialization :
    CoeffAlg.eg Lunit (ptRefined (puncture.boundaryF (RefinedModule.of Lunit punctureUnit))) = 1 - (Lunit : Rloc) ∧
      RS.ptEquiv (puncture.ordinaryBoundary punctureUnit) = 1 - (Lunit : Rloc) := by
  refine ⟨?_, puncture_ordinaryBoundary⟩
  rw [puncture_boundaryF_point, CoeffAlg.eg_P]

/-- (5.4): `F_S (P α) = -𝕃⁻¹ P D_S α` for `α` in `R_S`. -/
alias eq_5_4 := FS_P_smul_of

/-- Before Section 5.2: `P F_S(α) = P D_S α` for `α` in `R_S`. -/
alias eq_5_4_evaluation := P_smul_FS_of

/-! ### Section 5.2: the boundary coefficient, and Theorem 1.2 -/

/-- Proof of Theorem 1.2: `e_b F_T = e_b` on `𝓜_T` for every base `T`, and `e_b (Λ_F β) = i^* j_! β = 0` for `β` in `R_U`. -/
theorem bounded_evaluation (hC : EquivariantCompactification) (T : OpenClosedPair X U S) :
    (∀ (B : Object) (hB : TrivialAction B) (z : MS B), RefinedModule.eb Lunit (RS B) (FS hB z) = RefinedModule.eb Lunit (RS B) z) ∧
      ∀ β : RS U, RefinedModule.eb Lunit (RS S) (T.boundaryF (RefinedModule.of Lunit β)) = RS.restrict T.i (RS.push T.j β) ∧
        RS.restrict T.i (RS.push T.j β) = 0 :=
  ⟨fun _ hB => eb_FS hC hB, fun β => ⟨(T.eb_boundaryF hC β).trans (T.restrict_i_push_j β).symm, T.restrict_i_push_j β⟩⟩

/-- Proof of Theorem 1.2: the kernel of `e_b` is `P R_S`, and the coefficient is unique. -/
theorem bounded_kernel (z : MS S) :
    RefinedModule.eb Lunit (RS S) z = 0 ↔ ∃! h : RS S, z = CoeffAlg.P Lunit • RefinedModule.of Lunit h := by
  simp only [RefinedModule.P_smul_of]
  constructor
  · intro hz
    have h := (RefinedModule.eb_eq_zero_iff z).mp hz
    exact ⟨z.im, h, fun h' hh => RefinedModule.ofP_injective (hh.symm.trans h)⟩
  · rintro ⟨h, rfl, -⟩
    rfl

/-- (5.5): `Λ_F β = P ∂ β` for `β` in `R_U`. -/
theorem eq_5_5 (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (β : RS U) :
    T.boundaryF (RefinedModule.of Lunit β) = CoeffAlg.P Lunit • RefinedModule.of Lunit (T.boundary β) := T.boundaryF_of hC β

/-- **Theorem 1.2**, existence and uniqueness: there is an `R`-linear operator `∂ : R_U → R_S` with `Λ_F β = P ∂ β`, namely `T.boundary`, and
every map with this property, linear or not, is equal to it. -/
theorem theorem_1_2 (hC : EquivariantCompactification) (T : OpenClosedPair X U S) :
    ∃ d : RS U →ₗ[Rloc] RS S, (∀ β, d β = T.boundary β) ∧
      (∀ β, T.boundaryF (RefinedModule.of Lunit β) = CoeffAlg.P Lunit • RefinedModule.of Lunit (d β)) ∧
      ∀ d' : RS U → RS S, (∀ β, T.boundaryF (RefinedModule.of Lunit β) = CoeffAlg.P Lunit • RefinedModule.of Lunit (d' β)) →
        d' = d :=
  ⟨T.boundaryLinear hC, fun _ => rfl, T.boundaryF_of hC, fun d' h => funext (T.boundary_unique hC d' h)⟩

/-- **Theorem 1.2**, (1.7): `D_S ∂ = 𝕃 ∂ D_U`. -/
theorem eq_1_7 (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (β : RS U) :
    relDuality T.trivial_S (T.boundary β) = (Lunit : Rloc) • T.boundary (relDuality T.trivial_U β) := T.relDuality_boundary hC β

/-- Proof of (1.7): `-𝕃⁻¹ P D_S ∂ β = F_S Λ_F β = -Λ_F (F_U β) = -P ∂ (D_U β)`. -/
theorem eq_1_7_chain (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (β : RS U) :
    -(CoeffAlg.P Lunit • RefinedModule.of Lunit ((↑(Lunit⁻¹) : Rloc) • relDuality T.trivial_S (T.boundary β))) =
        FS T.trivial_S (T.boundaryF (RefinedModule.of Lunit β)) ∧
      FS T.trivial_S (T.boundaryF (RefinedModule.of Lunit β)) = -T.boundaryF (FS T.trivial_U (RefinedModule.of Lunit β)) ∧
      -T.boundaryF (FS T.trivial_U (RefinedModule.of Lunit β)) =
        -(CoeffAlg.P Lunit • RefinedModule.of Lunit (T.boundary (relDuality T.trivial_U β))) := by
  refine ⟨?_, T.FS_boundaryF hC _, ?_⟩
  · rw [T.boundaryF_of hC, FS_P_smul_of]
  · rw [T.boundaryF_eq hC, eg_FS_of]

/-- **Theorem 1.2**, (1.8): `D_S ∂ [Y → U] = 𝕃 ^ (1 - n) ∂ [Y → U]` for `Y` smooth of pure dimension `n` and proper over `U`, with any good action. -/
theorem eq_1_8 (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (n : ℕ) (Y : Rel U) (hY : Y.IsSmoothProper n) :
    relDuality T.trivial_S (T.boundary (RS.cls Y)) = (↑(Lunit ^ (1 - (n : ℤ))) : Rloc) • T.boundary (RS.cls Y) := by
  have := hY.smooth
  have := hY.proper
  exact T.relDuality_boundary_smoothProper hC Y.map n

/-- (5.6): `Λ_F (β + P γ) = P ∂ (β - c γ)`, and `β - c γ = e_g (β + P γ)`. -/
theorem eq_5_6 (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (β γ : RS U) :
    T.boundaryF (RefinedModule.of Lunit β + CoeffAlg.P Lunit • RefinedModule.of Lunit γ) =
        CoeffAlg.P Lunit • RefinedModule.of Lunit (T.boundary (β - ((Lunit : Rloc) - 1) • γ)) ∧
      RefinedModule.eg Lunit (RS U) (RefinedModule.of Lunit β + CoeffAlg.P Lunit • RefinedModule.of Lunit γ) =
        β - ((Lunit : Rloc) - 1) • γ := by
  have h : RefinedModule.eg Lunit (RS U) (RefinedModule.of Lunit β + CoeffAlg.P Lunit • RefinedModule.of Lunit γ) =
      β - ((Lunit : Rloc) - 1) • γ := by
    have hL : 1 - (Lunit : Rloc) = -((Lunit : Rloc) - 1) := by ring
    rw [RefinedModule.P_smul_of, map_add, RefinedModule.eg_of, RefinedModule.eg_ofP, hL, neg_smul, ← sub_eq_add_neg]
  exact ⟨by rw [T.boundaryF_eq hC, h], h⟩

/-- (5.6) on all of `𝓜_U`: `Λ_F z = P ∂ (e_g z)`. -/
theorem eq_5_6_eg (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (z : MS U) :
    T.boundaryF z = CoeffAlg.P Lunit • RefinedModule.of Lunit (T.boundary (RefinedModule.eg Lunit (RS U) z)) := T.boundaryF_eq hC z

/-- The ordinary operations of the introduction: `j_* = D_X j_! D_U` and `i^* j_*`. -/
theorem ordinary_operations (T : OpenClosedPair X U S) (β : RS U) :
    T.jStar β = relDuality T.trivial (RS.push T.j (relDuality T.trivial_U β)) ∧ T.ordinaryBoundary β = RS.restrict T.i (T.jStar β) :=
  ⟨rfl, rfl⟩

/-- The geometric specializations of `j_*^F` and `Λ_F` are `j_*` and `i^* j_*`. -/
theorem geometric_specialization (T : OpenClosedPair X U S) (z : MS U) :
    RefinedModule.eg Lunit (RS X) (T.jStarF z) = T.jStar (RefinedModule.eg Lunit (RS U) z) ∧
      RefinedModule.eg Lunit (RS S) (T.boundaryF z) = T.ordinaryBoundary (RefinedModule.eg Lunit (RS U) z) :=
  ⟨T.eg_jStarF z, T.eg_boundaryF z⟩

/-- (5.7): `i^* j_* β = (1 - 𝕃) ∂ β`. -/
theorem eq_5_7 (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (β : RS U) :
    T.ordinaryBoundary β = (1 - (Lunit : Rloc)) • T.boundary β := T.ordinaryBoundary_eq hC β

/-- After Theorem 1.2: on the modules obtained by inverting `1 - 𝕃`, the operator `∂` is `(1 - 𝕃)⁻¹ i^* j_*`. -/
theorem theorem_1_2_localized (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (β : RS U)
    (s : Submonoid.powers (1 - (Lunit : Rloc))) :
    LocalizedModule.map (Submonoid.powers (1 - (Lunit : Rloc))) (T.boundaryLinear hC) (LocalizedModule.mk β s) =
      LocalizedModule.mk (T.ordinaryBoundary β) (⟨1 - (Lunit : Rloc), Submonoid.mem_powers _⟩ * s) := T.boundary_localized hC β s

/-- Before Theorem 1.2: duality exchanges the two extensions, `D_X j_* = j_! D_U` and `D_X j_! = j_* D_U`. -/
theorem ordinary_exchange (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (β : RS U) :
    relDuality T.trivial (T.jStar β) = RS.push T.j (relDuality T.trivial_U β) ∧
      relDuality T.trivial (RS.push T.j β) = T.jStar (relDuality T.trivial_U β) := ⟨T.relDuality_jStar hC β, T.relDuality_push_j hC β⟩

/-- Before Theorem 1.2: `i_! i^* j_* = j_* - j_!`. -/
theorem ordinary_scissors (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (β : RS U) :
    RS.push T.i (T.ordinaryBoundary β) = T.jStar β - RS.push T.j β := (T.jStar_sub hC β).symm

/-- Before Theorem 1.2: `D_S Λ = -Λ D_U` for `Λ = i^* j_*`. -/
theorem ordinary_duality (hC : EquivariantCompactification) (T : OpenClosedPair X U S) (β : RS U) :
    relDuality T.trivial_S (T.ordinaryBoundary β) = -T.ordinaryBoundary (relDuality T.trivial_U β) := T.relDuality_ordinaryBoundary hC β

/-! ### Proposition 5.2 -/

/-- The inverse image of a pair under a morphism `p : X' → X` is a pair, and `p` is a map of pairs. -/
theorem pair_preimage (T : OpenClosedPair X U S) (hX' : TrivialAction X') (p : Morphism X' X) :
    ∃ (U' S' : Object) (T' : OpenClosedPair X' U' S') (m : OpenClosedPair.Map T' T), m.p = p ∧
      Set.range T'.j.hom = p.hom ⁻¹' Set.range T.j.hom ∧ Set.range T'.i.hom = p.hom ⁻¹' Set.range T.i.hom :=
  ⟨_, _, T.preimage p hX', T.preimageMap p hX', rfl, (T.preimageMap p hX').range_j', (T.preimageMap p hX').range_i'⟩

/-- If `U'` is the inverse image of `U` under `p`, then `p` restricts to a map of pairs, in one way. -/
theorem map_of_preimage (T' : OpenClosedPair X' U' S') (T : OpenClosedPair X U S) (p : Morphism X' X)
    (h : Set.range T'.j.hom = p.hom ⁻¹' Set.range T.j.hom) : ∃! m : OpenClosedPair.Map T' T, m.p = p :=
  ⟨OpenClosedPair.Map.ofRange T' T p h, rfl, fun _ hm => OpenClosedPair.Map.ext_p hm⟩

/-- For a map of pairs, `U' = p⁻¹(U)`. -/
alias map_open_part := OpenClosedPair.Map.range_j'

/-- For a map of pairs, `S' = p⁻¹(S)_red`. -/
alias map_closed_part := OpenClosedPair.Map.range_i'

/-- **Proposition 5.2**, proper maps: `(p_S)_! ∂_{X',S'} = ∂_{X,S} (p_U)_!`. -/
theorem proposition_5_2_proper {T' : OpenClosedPair X' U' S'} {T : OpenClosedPair X U S} (m : OpenClosedPair.Map T' T)
    [IsProper m.p.hom] (β : RS U') : RS.push m.pS (T'.boundary β) = T.boundary (RS.push m.pU β) := m.boundary_push β

/-- **Proposition 5.2**, open immersions: `(v_S)^* ∂_{X,S} = ∂_{X',S'} (v_U)^*`. -/
theorem proposition_5_2_open {T' : OpenClosedPair X' U' S'} {T : OpenClosedPair X U S} (m : OpenClosedPair.Map T' T)
    [IsOpenImmersion m.p.hom] (β : RS U) : RS.restrict m.pS (T.boundary β) = T'.boundary (RS.restrict m.pU β) := m.restrict_boundary β

/-- Proof of Proposition 5.2, base change: `i^* p_! = (p_S)_! i'^*` for every map of pairs. -/
alias proposition_5_2_base_change := OpenClosedPair.Map.restrict_i_push

/-- Proof of Proposition 5.2, base change: `v^* j_! = j'_! (v_U)^*` for an immersion `v`. -/
alias proposition_5_2_base_change_open := OpenClosedPair.Map.restrict_push_j

/-- Proof of Proposition 5.2, proper maps: `j_*^F (p_U)_! = p_! j'_*^F` and `Λ_F (p_U)_! = (p_S)_! Λ'_F`. -/
theorem proposition_5_2_proper_refined {T' : OpenClosedPair X' U' S'} {T : OpenClosedPair X U S} (m : OpenClosedPair.Map T' T)
    [IsProper m.p.hom] (z : MS U') :
    T.jStarF (RefinedModule.map (RS.push m.pU) z) = RefinedModule.map (RS.push m.p) (T'.jStarF z) ∧
      T.boundaryF (RefinedModule.map (RS.push m.pU) z) = RefinedModule.map (RS.push m.pS) (T'.boundaryF z) :=
  ⟨m.jStarF_push z, m.boundaryF_push z⟩

/-- Proof of Proposition 5.2, open immersions: `(v_S)^* Λ_F = Λ'_F (v_U)^*`. -/
theorem proposition_5_2_open_refined {T' : OpenClosedPair X' U' S'} {T : OpenClosedPair X U S} (m : OpenClosedPair.Map T' T)
    [IsOpenImmersion m.p.hom] (z : MS U) :
    RefinedModule.map (RS.restrict m.pS) (T.boundaryF z) = T'.boundaryF (RefinedModule.map (RS.restrict m.pU) z) := m.restrict_boundaryF z

/-- After Proposition 5.2, on closed immersions. For the inclusion of the origin in the affine line, with `U = 𝔾ₘ`, and the class `β` of the identity
of `𝔾ₘ`, the left side of the second identity is the element `1` of `R` and the right side is `0`. -/
alias proposition_5_2_not_closed := boundary_restrict_origin

/-- After Proposition 5.2: if the second identity held for the inclusion of the origin in the affine line, then `1 = 0` in `R`. -/
alias proposition_5_2_closed_collapse := one_eq_zero_of_restrict_origin

/-- After Proposition 5.2: duality exchanges the pullback `v^*` along an immersion with the extraordinary pullback `v^! = D v^* D`. -/
theorem extraordinary_exchange (hC : EquivariantCompactification) (hX' : TrivialAction X') (hX : TrivialAction X) (v : Morphism X' X)
    [IsImmersion v.hom] (x : RS X) :
    relDuality hX' (RS.restrict v x) = extraordinaryRestrict hX' hX v (relDuality hX x) ∧
      relDuality hX' (extraordinaryRestrict hX' hX v x) = RS.restrict v (relDuality hX x) :=
  ⟨relDuality_restrict_eq hC hX' hX v x, relDuality_extraordinaryRestrict hC hX' hX v x⟩

end MotivicDuality.Section5
