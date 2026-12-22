import MotivicDualitySection3.TwistRules
import MotivicDualitySection3.ProperTubeResidue
import MotivicDualitySection3.DualityTheorem
import MotivicDualitySection3.PuncturedLine
import MotivicDualitySection3.Evaluations

/-!
# Paper statements for Section 3 (duality by tame descent)

The statements of Section 3 of *Motivic duality and punctured neighborhoods*, in the numbering of the paper, under the paper's names,
proved from the modules of `MotivicDualitySection3`.

## How the objects are represented

* **(3.1), the twist.** The twist is formalized through its points and their coordinates; the variety obtained by descent is not constructed
  as a scheme. The points of the twist of `Y` over the algebraic closure are the points `y` of `Y`, through a compatible system of
  roots of `t`. For an equivariant closed embedding of an affine variety with weights `q_i = b_i / N`, the point `y` has the invariant
  coordinates `s ^ b_i * y_i` with `s ^ N = t` (`frame`), and the set of these coordinates is defined over the ground field and does not
  depend on `s`, `N` or `b` (`eq_3_1`, `eq_3_1_level`); two pairs `(s, y)` have the same coordinates exactly when they are in one orbit of the
  action of (3.1) (`eq_3_1_orbits`). For a general variety a set of points is measured on a finite family of embedded affine charts that
  covers each point once; the class is independent of the family (`lemma_3_1_charts`).
* **(3.2).** `T_S(Y)` is a class in `KVF S c`, the group of objects labelled by the base through a residue chart `c`; it is independent of
  the chart (`eq_3_2_chart`).
* **(3.5).** `duality` is the map `D` on `Rloc` and `relDuality` is `D_S` on `RS S`.

## Proved from the literature input

`theorem_3_3_generation`, `theorem_3_3`, `theorem_3_3_unique`, `theorem_3_3_unique_point`, `eq_3_8`, `eq_3_8_point` and `eq_3_8_localized` assume
`EquivariantCompactification` (`Literature`). Everything else is unconditional.

## Identification with Bittner's duality

Bittner's duality is not defined separately. It is an additive map that inverts `𝕃` and has the normalization (3.6), and by
`theorem_3_3_unique` and `theorem_3_3_unique_point` there is only one such map.

## Proved in a corrected form

* **Lemma 3.2, the last sentence** (before evaluation, the tube has the residue-field representative of degree `n`) is false for
  nontrivial actions: for the sign action on the projective line, the class of the tube is not the class of the residue points placed in
  degree one. It is proved for trivial action (`lemma_3_2_unevaluated`), as an equality of classes of labelled VF objects: the tube is the
  lift of the object of residue points. The evaluated formulas (3.6), and the bound on the degree, hold
  for every good action (`lemma_3_2_b`, `lemma_3_2_g`, `lemma_3_2_bounded`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

/-! ### The canonical twist -/

/-- (3.1): the invariant coordinates of the points of the twist form the twisted set of the embedding, for every level `N` and all integral
weights `b`. -/
alias eq_3_1 := range_frame

/-- (3.1): the twisted set does not depend on the level and the integral weights. -/
alias eq_3_1_level := twistedSet_level

/-- (3.1): two pairs of a root of `t` and a point have the same invariant coordinates exactly when they are in one orbit of the action
`(s, y) ↦ (ζ s, ρ(ζ)⁻¹ y)`. -/
alias eq_3_1_orbits := twisted_fibre_iff_action

/-- The example after (3.1): the twist of `z ^ m = h(u)`, with `z ↦ ζ z`, is `w ^ m = t h(u)`. -/
alias eq_3_1_example := twistedSet_cyclicCover

/-- The example after (3.1), for the class of the twist. -/
alias eq_3_1_example_class := twist_cyclicCover

/-- Lemma 3.1: `T` is a ring homomorphism from the equivariant Grothendieck ring of varieties to the Grothendieck ring of the valued
field; it sends the class of a variety with good action to the class of the points of its twist. -/
theorem lemma_3_1 : ∃ T : ModifiedRing →+* KVFStar S_base, ∀ W : Object, T (K0.ringClass W) = twist W :=
  ⟨twistHom, twistHom_ringClass⟩

/-- Lemma 3.1: the class of the twist is computed by every finite family of embedded affine charts covering each point once. -/
alias lemma_3_1_charts := twist_eq_sum

/-- Lemma 3.1: for an embedded affine variety, the class of the twist is the class of the twisted set, for every equivariant embedding, level
and choice of integral weights. -/
alias lemma_3_1_affine := twist_eq_twistedSet

/-- Lemma 3.1: additivity for an invariant closed subset and its complement. -/
alias lemma_3_1_scissor := twist_scissor

/-- Lemma 3.1: compatibility with products. -/
alias lemma_3_1_product := twist_product

/-- Lemma 3.1: an equivariant affine bundle of rank `r` multiplies the class by the class of the `r`-dimensional affine space. -/
alias lemma_3_1_affineBundle := twist_affineBundle

/-! ### The relative twist -/

/-- (3.2): a point of the twist belongs to `T_S(Y)` when its image in the base is integral, and its label is the residue of the image. -/
alias eq_3_2 := mem_relTwist_iff

/-- (3.2): the additive realization, on the class of a variety over the base. -/
alias eq_3_2_class := relTwist_cls

/-- (3.2): the class with its labels does not depend on the residue chart of the base. -/
alias eq_3_2_chart := relTwist_chart

/-- (3.2): compatibility with external products. -/
alias eq_3_2_product := relTwist_extProd

/-- (3.2): semilinearity over the absolute twist. -/
alias eq_3_2_smul := relTwist_smul

/-- (3.3): for a proper map of bases, the twist over the target is the twist over the source with its label composed with the map. -/
alias eq_3_3 := relTwist_push

/-- (3.4): over an open subset of the base, the twist is the part with label in the subset. -/
alias eq_3_4 := relTwist_restrict

/-- (3.3) on labelled points. -/
alias eq_3_3_points := mem_pullback_baseSet_proper

/-- (3.4) on labelled points. -/
alias eq_3_4_points := mem_pullback_baseSet_restrict

/-- (3.4) on labelled points: each point with label in the open subset comes from exactly one point of the restriction. -/
alias eq_3_4_points_unique := existsUnique_restrict_point

/-- (3.3) after bounded evaluation. -/
alias eq_3_3_b := volB_relTwist_push

/-- (3.4) after bounded evaluation. -/
alias eq_3_4_b := volB_relTwist_restrict

/-- (3.3) after evaluation with a weight. -/
alias eq_3_3_w := volW_relTwist_push

/-- (3.4) after evaluation with a weight. -/
alias eq_3_4_w := volW_relTwist_restrict

/-! ### Construction and normalization -/

/-- (3.5), absolute: `D` is the geometric volume of the twist. -/
theorem eq_3_5 (r : ModifiedRing) : duality (algebraMap ModifiedRing Rloc r) = vol_g (twistHom r) := duality_algebraMap r

/-- (3.5), relative: `D_S` is the geometric volume over `S` of the relative twist. -/
alias eq_3_5_relative := relDuality_ofK0

/-- (3.5), affine bundles with the label in the base retained. -/
alias eq_3_5_affineBundle := relTwist_affineBundle

/-- (3.5): the external scalar of an affine bundle of rank `r` is `Vol_g(VF) ^ r`. -/
alias eq_3_5_affineBundle_g := relDuality_affineBundle

/-- Lemma 3.2, the first formula of (3.6), for every good action. -/
alias lemma_3_2_b := volB_relTwist_proper

/-- Lemma 3.2, the second formula of (3.6), for every good action. -/
alias lemma_3_2_g := relDuality_smoothProper

/-- Lemma 3.2: the class of `T_S(Y)` is bounded of degree `n`. -/
alias lemma_3_2_bounded := relTwist_mem_boundedOfDegree

/-- Lemma 3.2: before evaluation, with labels, `T_S(Y)` is the class of the smooth tubes of `Y`, for every good action. -/
alias lemma_3_2_tube := relTwist_eq_smoothTubeClass

/-- Lemma 3.2, the last sentence, for trivial action. -/
alias lemma_3_2_unevaluated := relTwist_residue_representative

/-- Lemma 3.2, the last sentence, for trivial action: the points, labels and structural map of the representative. -/
alias lemma_3_2_representative := residueObject_represents

/-- (3.7): `D(𝕃) = Vol_g(VF) = 1 - (𝕃 - 1) 𝕃⁻¹ = 𝕃⁻¹`. -/
theorem eq_3_7 : duality (Lunit : Rloc) = vol_g (vfClass vfLine) ∧
    vol_g (vfClass vfLine) = 1 - ((Lunit : Rloc) - 1) * ↑(Lunit⁻¹) ∧ vol_g (vfClass vfLine) = ↑(Lunit⁻¹) :=
  ⟨duality_Lunit.trans vol_g_vfLine.symm, by rw [vol_g_vfLine, sub_mul, one_mul, Units.mul_inv, sub_sub_cancel], vol_g_vfLine⟩

/-- Generation of `R_S` by the classes of smooth varieties proper over `S`, with the powers of `𝕃` and `𝕃⁻¹`. -/
alias theorem_3_3_generation := closure_smoothProper_localized

/-- Theorem 3.3: `D` is a ring involution of `R`, and over every base `D_S` is an additive involution of `R_S`, semilinear over `D`, with the
normalization (3.6). (`duality` is a ring homomorphism and `relDuality` is additive by construction.) -/
theorem theorem_3_3 (hC : EquivariantCompactification) :
    (∀ r, duality (duality r) = r) ∧
      ∀ (S : Object) (hS : TrivialAction S),
        (∀ x, relDuality hS (relDuality hS x) = x) ∧
        (∀ (r : Rloc) (x : RS S), relDuality hS (r • x) = duality r • relDuality hS x) ∧
        ∀ (n : ℕ) (Y : Rel S), Y.IsSmoothProper n → relDuality hS (RS.cls Y) = (↑(Lunit⁻¹ ^ n) : Rloc) • RS.cls Y :=
  ⟨duality_duality hC, fun _ hS => ⟨relDuality_relDuality hC hS, relDuality_smul hS, relDuality_normalized hS⟩⟩

/-- Theorem 3.3: `D_S` commutes with proper pushforward. -/
alias theorem_3_3_push := relDuality_push

/-- Theorem 3.3: `D_S` commutes with open restriction. -/
alias theorem_3_3_restrict := relDuality_restrict

/-- Theorem 3.3: over a point, `D_S` is `D`. -/
alias theorem_3_3_point := ptEquiv_relDuality

/-- Theorem 3.3, uniqueness: an additive map which inverts `𝕃` and has the normalization (3.6) is `D_S`. -/
alias theorem_3_3_unique := relDuality_unique

/-- Theorem 3.3, uniqueness over a point: a ring endomorphism with the normalization on smooth proper varieties is `D`. -/
alias theorem_3_3_unique_point := duality_unique

/-- (3.8): the bounded volume of the relative twist is the identity on the unlocalized group. -/
alias eq_3_8 := volB_relTwist

/-- (3.8), over a point. -/
alias eq_3_8_point := vol_b_twistHom

/-- (3.8), on the localized group. -/
alias eq_3_8_localized := volB_relTwist_localized

/-- (3.8): `Vol_b T(𝕃) = Vol_b(VF) = 𝕃`. -/
alias eq_3_8_line := vol_b_vfLine

/-! ### The boundary visible in the tube -/

/-- Section 3.3: over the affine line, the realization of the punctured line is the set of nonzero integral elements. -/
alias section_3_3_over_line := realization_punctured_over_line

/-- Section 3.3: over itself, the realization of the punctured line is the set of units. -/
alias section_3_3_over_itself := realization_punctured

/-- Section 3.3: the realization over the affine line is strictly larger than the realization over the punctured line. -/
alias section_3_3_larger := realization_punctured_ssubset

/-- Section 3.3: when the source is required to be integral, there is no boundary term. -/
alias section_3_3_source_integral := volG_relabel_punctured

/-- Section 3.3: the fibre over the origin is the set of nonzero elements of the maximal ideal. -/
alias section_3_3_fibre := realization_punctured_over_origin

/-- Section 3.3: the fibre over the origin has geometric volume `𝕃⁻¹ - 1`. -/
alias section_3_3_fibre_volume := volG_punctured_over_origin

/-- Section 3.3: the duality map on the punctured line over the affine line, with its two forms. -/
theorem section_3_3_duality :
    relDuality affineLine_trivial puncturedClass =
        (↑(Lunit⁻¹) : Rloc) • puncturedClass + ((↑(Lunit⁻¹) : Rloc) - 1) • originClass ∧
      relDuality affineLine_trivial puncturedClass = (↑(Lunit⁻¹) : Rloc) • lineClass - originClass :=
  ⟨relDuality_puncturedClass_boundary, relDuality_puncturedClass⟩

end MotivicDuality.Section3
