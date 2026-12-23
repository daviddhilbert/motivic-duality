# Section 3 · Duality by tame descent

Import `MotivicDualitySection3` for all declarations. The statements of the paper are gathered in
`MotivicDualitySection3/PaperStatements.lean`, whose header explains how the objects are represented, which statements assume the
literature hypothesis below, and the forms of Lemma 3.2.

## Literature hypothesis

One published result is assumed as a named hypothesis, `EquivariantCompactification` (`MotivicDualitySection3/Literature.lean`, with
sources): a smooth variety with good action over a base with trivial action has a smooth equivariant compactification proper over the
base. It is used only to show that smooth sources proper over the base generate the relative Grothendieck group. The rows marked †
depend on it; all others are unconditional.

## Coverage

| Item | Lean | File | Status |
| --- | --- | --- | --- |
| (3.1), the twist, independent of the root of `t`, and of the level and the integral weights that represent the given rational weights | `eq_3_1`, `eq_3_1_level`, `eq_3_1_orbits` | `Frames`; Section 2 `TwistedPoints` (`eq_3_1_orbits`) | done, for the points of the twist with their invariant coordinates; the twisted variety is not constructed as a scheme |
| The example after (3.1) | `eq_3_1_example`, `eq_3_1_example_class` | `TwistRules` | done |
| Lemma 3.1 | `lemma_3_1`, `lemma_3_1_charts`, `lemma_3_1_affine`, `lemma_3_1_scissor`, `lemma_3_1_product`, `lemma_3_1_affineBundle` | `AbsoluteTwist`, `TwistRules` | done for every variety with good action |
| (3.2), the relative twist with its residue label | `eq_3_2`, `eq_3_2_class`, `eq_3_2_chart`, `eq_3_2_product`, `eq_3_2_smul` | `BaseSets`, `RelativeTwist`, `Duality` (`relTwist_chart`), `ExternalTwists`, `AbsoluteTwist` (`relTwist_smul`) | done |
| (3.3), proper maps | `eq_3_3_points`, `eq_3_3`, `eq_3_3_b`, `eq_3_3_w` | `Relabelling`, `Evaluations` | done on points, on classes and after evaluation |
| (3.4), open restriction | `eq_3_4_points`, `eq_3_4_points_unique`, `eq_3_4`, `eq_3_4_b`, `eq_3_4_w` | `Relabelling`, `Evaluations` | done on points, on classes and after evaluation |
| (3.5), the duality maps | `duality`, `relDuality`, `eq_3_5`, `eq_3_5_relative`, `eq_3_5_affineBundle`, `eq_3_5_affineBundle_g` | `Duality`, `TwistRules` | done |
| Lemma 3.2, (3.6) | `lemma_3_2_b`, `lemma_3_2_g`, `lemma_3_2_bounded`, `lemma_3_2_tube` | `ProperTube`, `Duality` | done for every good action |
| Lemma 3.2, before evaluation, (2.16′) for `T_S(Y)` | `lemma_3_2_strata` | `PaperStatements`, `ProperTube`; Section 2 `SmoothTubeStrata` | done for every good action, as an equality of classes of labelled VF objects, with the residue points, labels and leading terms of each piece |
| Lemma 3.2, the representative `[Y → S]_n` for the trivial action | `lemma_3_2_unevaluated`, `lemma_3_2_lift`, `lemma_3_2_representative` | `TubeLift`, `ProperTubeResidue` | done, as an equality of classes of labelled VF objects; the object whose lift is `T_S(Y)` in `lemma_3_2_lift` is the one that `lemma_3_2_representative` describes |
| (3.7) | `eq_3_7` | `Duality`, `TwistRules` | done, by the class of the projective line |
| Generation by smooth proper sources | `closure_smoothProper`, `theorem_3_3_generation` | `Generation`, `DualityTheorem` | done † |
| Theorem 3.3, involution, semilinearity, normalization | `theorem_3_3` | `DualityTheorem` | done †; the semilinearity and the normalization are unconditional |
| Theorem 3.3, proper pushforward and open restriction | `theorem_3_3_push`, `theorem_3_3_restrict`, `theorem_3_3_point` | `Duality` | done |
| Theorem 3.3, uniqueness | `theorem_3_3_unique`, `theorem_3_3_unique_point` | `DualityTheorem` | done †; Bittner's definition is not formalized separately, and the identification with it is by these properties |
| (3.8) | `eq_3_8`, `eq_3_8_point`, `eq_3_8_localized`, `eq_3_8_line` | `DualityTheorem`, `TwistRules` | done †; the formula for `𝕃` (`eq_3_8_line` with `twistHom_affineLine`) is unconditional |
| Section 3.3, the sets, the volume of the fibre, the boundary term | `section_3_3_over_line`, `section_3_3_over_itself`, `section_3_3_larger`, `section_3_3_source_integral`, `section_3_3_fibre`, `section_3_3_fibre_volume`, `section_3_3_duality` | `PuncturedLine` | done |
