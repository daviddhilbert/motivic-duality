import MotivicDualitySection2.Background

/-!
# Literature used in Section 2

Section 2 assumes no published result as a hypothesis: there is no structure of named literature hypotheses for this section.
Every result of the literature that the text of Section 2 cites, and that the formalization uses, is proved in one of the
dependencies (`diamond_integral`, `fubini_theorems`, `integration_in_acvf`, `special_transformations`) or in this library.
This module records where. The numbering is that of the cited works:

* [FY] A. Forey and Y. Yin, *Bounded integral and motivic Milnor fiber*, arXiv:1910.12764v2.
* [HK] E. Hrushovski and D. Kazhdan, *Integration in valued fields*, Progr. Math. 253 (2006).
* [HL] E. Hrushovski and F. Loeser, *Monodromy and the Lefschetz fixed point formula*, Ann. Sci. ÉNS 48 (2015).
* [NP] J. Nicaise and S. Payne, *A tropical motivic Fubini theorem with applications to Donaldson–Thomas theory*,
  Duke Math. J. 168 (2019).

## Definable sets and the Grothendieck rings (§2.1)

* C-minimality and the orthogonality of the residue field and the value group ([HK]): `c_minimality`,
  `residue_gamma_orthogonality` (`Background`; from `diamond_integral` section 2 `CMinimality` and
  `FubiniTheorems.Prerequisites.Grothendieck.ResidueGammaTupleRectangles`).
* [FY] Definitions 3.1, 3.4, 3.8, 3.10, 3.13 (scissor monoids, VF, RV, RES and Γ objects): `grothendieckMonoid`, `VFObject`,
  `RVObject`, `RESObject`, `GammaObject`, `GammaHom`, `FiniteGammaObject` (`Background`).
* [FY] Proposition 3.18, (2.1), the RES–Γ presentation, modulo the coefficient translations (2.1′) (the kernel is generated
  by translations of the value set by values available on the coefficient: `eq_2_1_kernel`, from
  `gammaGroundUnmeasuredCoefficientCongruence_eq_ker`): `eq_2_1`, `eq_2_1_graded`, `eq_2_1_product`, `eq_2_1_ring`.
* [FY] Theorem 3.22, [HK] (the lifting map and its kernel, the special congruence, (2.2)–(2.3)): `specialCongruence_eq_ker`,
  `eq_2_3`, `eq_2_3_lift_class`, `eq_2_3_characterization`.

## The two Euler characteristics and the volumes (§2.2)

* [FY] Section 4, Notation 4.5 (the bounded and geometric Euler characteristics and their table): `chi_b`, `chi_g`,
  `chi_geometric_cells`, `chi_bounded_stabilizes`, `chi_agree_on_bounded_support`, `chiTable_*`, `chi_point_ray`, `chi_line_ray`.
* [FY] Remark 5.13, [HL] Proposition 4.3.1 and the construction before (4.3.1) (the action convention (2.4), the Galois action on
  the roots, twistback): `eq_2_4`, `eq_2_4_root_change`, `eq_2_4_galois` (from `PuiseuxOriginal.remark_5_13`).
* [FY] Notation 5.14 (the comparison of RES classes with equivariant classes of varieties): `resToVariety`,
  `resToVarietyLocalized`.
* (2.5), (2.6), `Vol_b`, `Vol_g`: `eq_2_5`, `eq_2_6`, `vol_b`, `vol_g`.

## The bounded integral (§2.3)

* [FY] Theorem 7.26, (2.7): `eq_2_7`, `eq_2_7_graded` (`Closed.theorem_7_26`).
* [FY] Corollary 7.27, Lemma 6.21, Definition 6.2 (proper invariance; existence of measured lifts), Proposition 2.1:
  `proposition_2_1_integrals`, `proposition_2_1`, and the paper's form `proposition_2_1_paper` (`BoundedContraction`).
* [FY] Remark 7.28, (2.8): `eq_2_8`, `eq_2_8_volume`.

## Cited but proved in this library

* Theorem 2.2, the labelled integral, with structural maps finite-to-one on the fibres of the label: proved here
  (`Labelled.integral`), with the evaluations over a base (`volB`, `volG`, `volW`). No result of [HK] or [FY] with labels is assumed.
* [NP] Theorem 2.5.1, claim (a) (the smooth-model calculation): Lemma 2.4 is proved here directly (`SmoothTube*`, `EtaleCharts`,
  `HenselGraph`, `SmoothTubeStrata`): (2.16) for trivial action, (2.16′) and (2.17) for every good action.

## Cited for Proposition 2.3 (the arc comparison)

* [FY] Theorem 8.11, Remark 8.14, Lemma 8.5, Lemma 8.6, Remark 8.8, and [HL] Proposition 8.5.2 (rationality of the lattice
  series): available at a point in `diamond_integral` section 8 (`Closed.theorem_8_11`, `Closed.remark_8_14`, `Lemma86`); the
  relative version is proved here (`prop23FirstFormula` in `NearbyComparison`), and at the origin of affine space it agrees with
  the library's class (`originCheck` in `NearbyOriginCheck`).
-/
