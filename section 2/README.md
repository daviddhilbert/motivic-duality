# Section 2 · Integration and residue-field coefficients

Import `MotivicDualitySection2` for all declarations. The statements of the paper are gathered in
`MotivicDualitySection2/PaperStatements.lean`, whose header lists those proved in a corrected or weaker form.
`MotivicDualitySection2/Literature.lean` records where each cited result is proved: the section assumes none of them as a
hypothesis.

## Coverage

| Item | Lean | File | Status |
| --- | --- | --- | --- |
| Opening: relative Grothendieck groups of varieties with good action, by isomorphisms, scissors and linear actions on affine factors | `Rel`, `K0`, `K0.cls`, `cls_scissor`, `cls_linear`; `K0.ptEquiv` (over a point) | `RelativeClasses`, `Point` | done |
| Opening: the relation for every equivariant affine bundle with affine-linear action | `EquivariantAffineBundle`, `K0.cls_affineBundle`, `opening_affine_bundle` | `AffineBundles`, `EquivariantFrames` | done |
| Opening: localized coefficients, module structure, external products | `RS`, `K0.extProd`, `extProd_cls`, `push_extProd` | `Localized`, `ModuleStructure`, `ProductObjects`, `ExternalProducts` | done |
| Opening: direct and inverse images | `K0.push`, `K0.restrict`, `K0.pullback`, `pullback_push` | `RelativeClasses`, `Pullback` | done |
| Constructible bases and label maps | `K0.supported`, `K0.restrictTo`, `PiecewiseMorphism.push` | `RelativeConstructible`, `ConstructibleBases` | done |
| §2.1, (2.1) | `eq_2_1`, `eq_2_1_graded`, `eq_2_1_kernel` | `Background` | done, with the coefficient translations added to the relations |
| §2.1, (2.2), (2.3) | `specialCongruence_eq_ker`, `eq_2_3`, `eq_2_3_characterization` | `Background` | done |
| §2.2, (2.4)–(2.6), the two Euler characteristics and volumes | `chi_b`, `chi_g`, `chiTable_*`, `eq_2_4`, `eq_2_5`, `eq_2_6`, `vol_b`, `vol_g` | `Background` | done |
| (2.7), Proposition 2.1, (2.8) | `eq_2_7`, `proposition_2_1`, `proposition_2_1_paper`, `eq_2_8_volume` | `Background`, `BoundedContraction` | done |
| Theorem 2.2, the integral with labels | `Labelled.integral`, `theorem_2_2_integral_eq`, `theorem_2_2_cut`, `theorem_2_2_integral_product` | `Labelled*`, `ResidueKernel`, `FibreComparison` | done in a coarser group, where the structural map is finite-to-one on each fibre of the label; the target of the paper, and composition of labels before evaluation, are open |
| Theorem 2.2, the volumes over a base with trivial action, (2.9), (2.10) | `volB`, `volG`, `eq_2_9`, `eq_2_9_piecewise`, `eq_2_10_constructible`, `volB_prod` | `BaseClasses`, `BaseVolumes`, `BaseBounded`, `BaseCut` | done |
| Theorem 2.2, evaluations that respect the relations | `GammaWeight`, `volW`, `theorem_2_2_bounded_w` | `WeightedVolume`, `BaseWeighted` | done when the image of the degree-one point is invertible, which covers the evaluations of the paper; open without this |
| (2.11), the nearby class by arcs | `arcObject`, `arcClass`, `zetaCoeff`, `HasLimitM`, `psi`, `arcClass_independent` | `NearbyArcs`, `NearbyArcsIndependence` | done |
| Proposition 2.3, (2.12) | `prop23FirstFormula`, `prop_2_3_b`, `prop_2_3_psi`, `prop_2_3_g`; `nearbyTube` | `NearbyComparison`, `NearbyTube`, `NearbyTubeIndependence` | done |
| (2.13), (2.14), (2.15) in the proof of Proposition 2.3 | `eq_2_13`, `eq_2_14`, `eq_2_14_lift`, `prop_2_3_lattice_decomposition`, `relZeta_hasLimitM_labelledVolB` | `NearbyTruncClass`, `NearbyJetTrace`, `NearbyLimit`, `NearbyLimitFormula`, `LabelledLatticeDecomposition` | done |
| Consistency check: at the origin of affine space the nearby class is the Milnor class of diamond-integral | `originCheck`, `originCheck_volume` | `NearbyOriginCheck` | done |
| Lemma 2.4, (2.17) | `lemma_2_4_b`, `lemma_2_4_g`, `lemma_2_4_bounded` | `SmoothTube*`, `EtaleCharts`, `HenselGraph`, `TwistedPoints` | done for every good action |
| Lemma 2.4, (2.16) | `eq_2_16` | `SmoothTubeResidue` | done for the trivial action |
