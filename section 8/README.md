# Section 8 · The ordinary triple point: two calculations

Import `MotivicDualitySection8` for all declarations. The statements of the paper are gathered in
`MotivicDualitySection8/PaperStatements.lean`, whose header explains how the objects are represented and lists the differences from
the text. They are about the function `f = xy(x + y)` on the affine plane and the Grothendieck groups of varieties with their actions.

## Literature hypothesis

This section adds none. The two rows marked † assume `EquivariantCompactification`, the hypothesis of
[Section 3](../section%203/README.md): the second proof of the duality of `ψ_f`, through Theorem 1.2, and the linearity of the costalk. All other
rows are unconditional. The resolution formula for the nearby fibre, which the text uses for comparison, is not assumed: the formulas for `ψ_f`
are proved by integration.

## Coverage

| Item | Lean | File | Status |
| --- | --- | --- | --- |
| The function `f = xy(x + y)`, its zero locus `S = L₁ ∪ L₂ ∪ L₃` | `function_value`, `special_fibre` | `Lines`, `FunctionValues` | done |
| (8.1), the curves `V` and `W` with their actions; smooth, `W` proper | `eq_8_1_V`, `eq_8_1_W`, `action_V`, `action_W`, `residue_curves_smooth` | `Basic`, `ProjectivePlane`, `ResidueCurve` | done |
| The three fixed points `D = W ∖ V` | `points_at_infinity` | `ResidueCurve` | done |
| (8.2) `[V] = [W] - 3` | `eq_8_2` | `ResidueCurve`, `ClosedFormula` | done |
| The two actions on `W` are not isomorphic | `actions_not_isomorphic` | `TwoActions` | done, by the tangent character at a fixed point |
| (8.3), the blowup on its two charts, the multiplicities and the three transverse crossings | `eq_8_3`, `blowup_multiplicities`, `blowup_directions`, `blowup_crossings` | `BlowupChart` | done on the charts |
| The cover `λ³ u(1 + u) = 1` is equivariantly isomorphic to `V` | `exceptional_cover` | `BlowupChart` | done |
| (8.4), (8.5), (8.6), the formulas for `ψ_f` and `ψ_{f,o}`, the completion of the strata | `eq_8_4`, `eq_8_5`, `strata_completion`, `eq_8_6`, `eq_8_6_sources` | `ClosedFormula`, `LocalClass` | done, by integration |
| (8.7) `D_S ψ_f = 𝕃⁻¹ ψ_f`, from the closed formula | `eq_8_7` | `ClosedFormula` | done |
| (8.7), from the boundary of the smooth cyclic cover | `eq_8_7_boundary`, `duality_beta` | `CyclicThree` | done † |
| The tube `A_o`, the range `0 < r ≤ 1/3`, its four cells; the central cell is bounded of degree two, with bounded volume `[V]` | `tube_origin`, `tube_origin_range`, `tube_origin_cells`, `central_cell`, `central_cell_class` | `OriginVolumes`, `TubeVolumes`, `ArmCoordinates` | done |
| (8.8), the Hensel coordinate `v = u(1 + u)` on the three arms, with its derivative, value and leading term | `hensel_coordinate`, `hensel_coordinate_derivative`, `eq_8_8`, `arm_angular` | `ArmCoordinates`, `CellGeometry` | done |
| The table of contributions of the cells; the interval `(0, 1/3)` with `χ_b = χ_g = -1` | `interval_cell`, `value_cells_images`, `cell_table`, `cell_table_bounded` | `ValueCells`, `CellGeometry`, `TubeVolumes`, `CyclicThree` | done; the homogeneous presentations of the cells are not stated |
| (8.9) `Vol_b(A_o) = ψ_{f,o}`, `Vol_g(A_o) = 𝕃⁻² ψ_{f,o}` | `eq_8_9` | `TubeVolumes`, `CyclicThree` | done |
| `f` is smooth outside the origin; the calculation over `S°`, with the residue labels | `smooth_outside_origin`, `branch_coordinate`, `tube_relative` | `CellGeometry`, `BranchVolumes`, `TripleVolumes` | done |
| `D_k [V] = 𝕃⁻¹ [W] - 3 = 𝕃⁻¹ [V] + 3(𝕃⁻¹ - 1)` | `duality_V` | `LocalClass` | done |
| (8.10) `F_k [V] = a [V] + 3 a P = a [W] - 3`, with the contributions of `V` and of the three missing points | `eq_8_10`, `missing_points` | `EscapingPoints`, `LocalClass` | done, by integration and by completion |
| The points of the twist of `V` specialize to `V` or to one of the three missing points of `W` | `missing_points_specialization`, `missing_point_coordinate` | `Specialization`, `EscapingPoints` | done |
| The cover `U₃` with the inverse deck action | `cyclic_cover` | `FunctionValues` | done |
| The thickened tube `B_{3,o}`, its radius, its four cells and their contributions | `thick_origin`, `thick_origin_range`, `thick_central_cell`, `thick_arms`, `thick_cell_table` | `ThickOrigin`, `ArmCoordinates`, `CellGeometry` | done |
| The value cells `H` and `Q`, with `(χ_b, χ_g) = (0, -1)` and `(0, 1)`, `G₁(H) = P`, `G₂(Q) = -c P` | `ray_cell`, `cone_cell`, `value_cells_images`, `cone_quadrant` | `ValueCells`, `CellGeometry` | done |
| (8.11), the joint shear of leading terms, induced by the coordinate change of an arm | `eq_8_11`, `shear_on_cells` | `CyclicThree`, `ArmCoordinates`, `CellGeometry` | done |
| (8.12) `Vol_log(B_{3,o}) = a³ P ψ_{f,o}` | `eq_8_12` | `ThickOrigin`, `CyclicThree` | done |
| `Vol_{log,S}(B₃) = a³ P ψ_f` and `B₃ ≅ C₃ × (1 + 𝔪)` | `thick_relative`, `thick_product_points`, `thick_product` | `TripleVolumes`, `CyclicThree`, `CellGeometry` | done, on points and on classes |
| (8.13) `Vol_{log,S}(C₃) = a² P ψ_f`, `Λ_F β₃ = P ψ_f`, `∂ β₃ = ψ_f` | `eq_8_13`, `eq_8_13_twist`, `eq_8_13_boundaries` | `CyclicThree` | done |
| (8.14), the boundary class of the identity cover, the difference with `ψ_f` | `eq_8_14`, `two_solutions_difference` | `ArrangementClass` | done |
| Both classes satisfy the duality equation, and they are different | `two_solutions` | `ArrangementClass`, `PointCount` | done, by counting points instead of Euler characteristics |
| `D_k ψ_{f,o} = 𝕃⁻¹ [V]` and the nonzero defect `3(1 - 𝕃⁻¹)` | `local_duality`, `local_defect`, `local_class_ne_level` | `LocalClass` | done |
| The costalk: `i_o^! ψ_f = [V]`, `D_k ψ_{f,o} = 𝕃⁻¹ i_o^! ψ_f` | `costalk_sources`, `local_costalk` | `LocalClass` | done |
| The costalk is linear over `R` | `costalk_linear` | `LocalClass` | done † |
| The genus of `W`; the projection of `W` to the projective line; the blowup as a global variety, the normalization of its covers | | | not formalized |

## How the proof is organised

* `ExplicitSets`, `LocalVolumes`: subsets of `VFⁿ` given by polynomial conditions on values and leading terms; polynomial bijections preserve
  classes; the volumes of balls, punctured balls and the ball `{rv x = rv t}`.
* `Basic`, `ProjectivePlane`, `ResidueCurve`: the curves with their actions. `W` is smooth because its affine charts are covered by open sets
  that are standard étale over a line, and the complement of `V` is three rational points.
* `OriginVolumes`, `TubeVolumes`: the four cells of `A_o`. The central cell is the smooth tube of `V` at the level `s³ = t`, of volume `a² [V]`; an arm
  is the product of `{rv z = rv t}` with the annulus range `0 < v(x) < 1/3`, by `(x, y) ↦ (f(x, y), x)`.
* `ThickOrigin`: the same for the thickened tube; the central cell is a product with a punctured disc, and the arms become a product of a ball with
  two punctured discs after the shear.
* `LabelledTubes`, `NearbyTubeSets`, `BranchVolumes`, `TripleVolumes`: the tubes with their residue labels, over the origin and over the three
  punctured lines, where the coordinate along the line and `f(x, y)` together give a bijection.
* `ClosedFormula`, `LocalClass`, `CyclicThree`, `ArrangementClass`: the formulas in the Grothendieck groups.
* `EscapingPoints`: the curve `{xy(x + y) = t}`, the twist of `V`, cut into the points that specialize to `V` and the three punctured discs.
* `Specialization`: the point `[x : y : s]` of `W` for a point of that curve, its unique extension over the valuation ring and its reduction.
* `ValueCells`: the Euler characteristics of the value cells, from the calculus of rays and from the lemma on cones of Section 7.
* `CellGeometry`: the remaining geometry of the cells, and `B₃ ≅ C₃ × (1 + 𝔪)` on points, by cube roots of principal units.
* `PointCount`: the class of `W` differs from that of the projective line, by restriction to a finite field where `W` has a number of points
  different from `q + 1`.
* `TwoActions`: the tangent space at a fixed point, through points over the dual numbers.
