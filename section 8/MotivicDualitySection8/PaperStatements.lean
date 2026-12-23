import MotivicDualitySection8.ArrangementClass
import MotivicDualitySection8.ArmCoordinates
import MotivicDualitySection8.FunctionValues
import MotivicDualitySection8.BlowupChart
import MotivicDualitySection8.TwoActions
import MotivicDualitySection8.ValueCells
import MotivicDualitySection8.CellGeometry
import MotivicDualitySection8.Specialization

/-!
# Paper statements for Section 8 (the ordinary triple point)

The statements of Section 8 of *Motivic duality and punctured neighborhoods*, in the numbering of the paper, for the function
`f = xy(x + y)` on the affine plane. The formulas are identities in the Grothendieck groups of varieties with their actions; the other statements are
the calculations with points, coordinates and values which the text uses.

## How the objects are represented

* **The function.** `f` is `tripleFunction`, the global function on the plane `labelSpace 2` (trivial action) given by the polynomial
  `triplePoly = X₀ X₁ (X₀ + X₁)`; `function_value` is its value at a point. `S` is `tripleLocus`, `U` its complement, `triplePair` the
  open-closed pair. The lines `L₁ = {x = 0}`, `L₂ = {y = 0}`, `L₃ = {x + y = 0}` are `lineSource i → S`, with source the affine line,
  for `i = 0, 1, 2`. The origin is the closed point `tripleOrigin : pt → S`. The class `[Y → o → S]` is `RS.cls (overOrigin Y)`, and
  `[S° → S]` is `tripleOpenClass`.
* **The residue curves.** `V` is `levelCurve`, the closed subvariety `{XY(X + Y) = 1}` of the plane `scalingPlane` on which `ζ` acts by
  `(ζ X, ζ Y)` for `ζ ∈ μ₃`. `W` is `residueCurve`, the reduced closed subvariety `{XY(X + Y) = Z³}` of the projective plane
  `weightedPlane` with the action `ζ [X : Y : Z] = [ζ X : ζ Y : Z]`. `rClass Y` is the class of `Y` in the coefficient ring `R = Rloc`,
  with its action. Actions are actions of the inverse limit of the groups `μ_n` (`CompatibleRoots`); here they factor through `μ₃`.
* **The nearby class.** `ψ_f` is `tripleNearby`, the class `nearbyClass` of Section 7: the bounded volume over `S` of the tube
  `{rv f(x) = rv t}` with its residue labels. It is the class defined by the arc zeta series (Section 2, Proposition 2.3). `ψ_{f,o}` is its
  restriction `tripleStalk` to the origin, an element of `R` through `RS.ptEquiv`.
* **Sets over the valued field.** Explicit subsets of `VFⁿ` are written with the multiplicative valuation `w` of the ambient field `VFU`:
  `w x < 1` means `v(x) > 0`. `tU` is the element `t`, and `rv 𝕌` the leading-term map. `Def A` says that `A` is definable over the ground
  field `ℂ((t))`; the conditions used here involve only complex constants and `t`. For such a set, `vol A` is its refined volume in the coefficient algebra, and `volBounded A`, `volGeometric A`
  are its bounded and geometric volumes in `R`; `volBounded_eq`, `volGeometric_eq` say that these are the two evaluations of `vol A`.
* **Relative volumes.** `c` is a residue chart of `S` adapted to the coordinates of the plane (`hc`); such charts exist
  (`exists_adapted_chart`). `Vol_{log,S}` is `volLog c`. The tube of `ψ_f`, the tube `C₃` and the thickened tube `B₃` are Section 7's
  `nearbyTube`, `cyclicTubeSet … 3` and `thickTubeSet … 3`.
* **Coefficients and boundaries.** `a`, `P` are `CoeffAlg.a Lunit`, `CoeffAlg.P Lunit`, and `c = 𝕃 - 1`; `CoeffAlg.ofR` is the inclusion of
  `R` in the coefficient algebra. `Λ_F`, `∂`, `Λ` are `boundaryF`, `boundary`, `ordinaryBoundary` of the pair; `D_S` is `relDuality`, `D_k` is
  `duality`, `F_k` is `FS` over the point.

## Proved from the literature input

`eq_8_7_boundary` (the second proof of the duality of `ψ_f`, through the normalized boundary) and `costalk_linear` (the linearity of the
costalk over `R`) assume `EquivariantCompactification` (Section 3). All other statements are unconditional. In particular (8.4)–(8.7), the
refined volumes, the boundary of the cyclic cover, (8.14) and the values of the costalk are.

## Differences from the text

* **(8.4)–(8.6)** are proved by integration on the tube (the text's second method), not from the resolution formula of Denef and Loeser, which
  the text uses for comparison only and which is not assumed here. The blowup is not constructed as a global variety. It is represented by its two standard
  charts: the form of `f` on them (8.3), the orders of vanishing along `E₀` and the strict transforms, the crossings with their Jacobian
  determinants, and the three distinct directions of the crossings. The gluing of the charts is not stated, so that there are no other
  intersections is stated on each chart only. The explicit affine cover `λ³ u(1 + u) = 1` is equivariantly isomorphic to
  `V`; no morphism from it to a constructed stratum `E₀°` is given. The normalization of the cover over `E₀`, and the covers of the other
  strata, are not formalized.
* **The curve `W`.** Its smoothness, properness, equation, action and the three points at infinity are proved. That its genus is one, and that
  its projection to the projective line is cyclic of degree three and totally ramified over three points, are not formalized.
* **The two actions on `W`** are distinguished by the character on the tangent space at a fixed point (`[1 : 0 : 0]`, where the tangent
  coordinate `Z / X` is multiplied by `ζ⁻¹`), not by the eigenvalue on the space of holomorphic differentials.
* **The valuation cells.** The value-group cells, their Euler characteristics and their weights are stated for the sets of values of the coordinates
  (`interval_cell`, `ray_cell`, `cone_cell`, and `value_cells_images`; `χ` is the Euler characteristic of Section 7, and the value group is
  written multiplicatively). The
  volumes of the cells are not derived from them: they are computed by explicit bijections with products of balls, punctured balls, annuli and
  tubes of residue varieties. The results are the contributions of the text's table, in refined form. For the central cell of `A_o` it is also
  stated that its class lies in the subgroup generated by the lifts of doubly bounded objects of degree two, and that its bounded volume is the class
  `[V]` before localization (`central_cell_class`). The individual homogeneous presentations of the cells, with their separate degrees in the residue
  field and in the value group, are not stated.
* **The shear (8.11).** The volumes of the arms of `B_{3,o}` are computed with the maps `(x, y, ω) ↦ (f(x, y), x, ω)` and `(z, x, ω) ↦ (z ω³, x, ω)`
  of the valued field. `shear_on_cells` says that together they induce the shear on leading terms. The shear in two coordinates on the arms of `A_o` is
  its restriction to `ω = 1` (`arm_angular`); the shear along the smooth branches is used in the volumes and not stated separately.
* **Smoothness of `f`** outside the origin is stated as the Jacobian criterion at the points over all fields (`smooth_outside_origin`).
* **Values.** Conditions on values are written multiplicatively: `0 < v(ξ) < 1/3` is `w ξ < 1 ∧ w t < w ξ ^ 3`. The product `rv(ξ)³ rv(v)` is
  written as `rv (ξ³ v)`.
* **The third arm.** Its volume is computed from that of the first by the substitution `y ↦ -(x + y)`, which preserves `f`; the coordinate
  `v = u(1 + u)` on it is stated separately (`eq_8_8`).
* **(8.10)** is proved twice: from the completion `W`, and by integration on the curve `{xy(x + y) = t}` (`missing_points`). On the arm in the
  direction `[1 : 0]` the coordinate is `t / x`, with range `v > 2/3`; it is `t` times the text's invariant coordinate `1 / x`, with range `v > -1/3`.
  The equivariant affine-bundle relation is not needed on the tube. The specialization to `W` is stated for the point `[x : y : s]`, where `s` is a cube
  root of `t` (`missing_points_specialization`). That `Z / X` is a uniformizer of `W` at `[1 : 0 : 0]` is not stated in terms of local rings; the
  coordinates at the two other missing points are obtained from the symmetries of `f`.
* **(8.14).** The text distinguishes the two classes by the Euler characteristic with compact supports of the difference of the stalks,
  `0 - 2 = -2`. Here they are distinguished by restricting to the origin, forgetting the action and counting points over finite fields: the
  classes of `W` and of the projective line are different. The value `-2` is not stated.
* **The defect** `3(1 - 𝕃⁻¹)` is shown to be nonzero in `R` itself.
* The remark that the translation action on `μ_r` does not detect inversion concerns the function `x^r` and is not stated in this section.
* The sentence that geometric evaluation alone would give the duality of `ψ_f` only up to the factor `1 - 𝕃` is a comment on the method and is not
  stated; `eq_8_13_boundaries` contains the ordinary boundary `(1 - 𝕃) ψ_f`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open MotivicDuality.Section6 MotivicDuality.Section7
open DiamondIntegral.Section4 (EulerKind)
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm (Rloc Lunit)
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4

/-! ### The residue curve and its monodromy -/

section Curves

variable {R : Type} [Field R] [Algebra ℂ R]

/-- The function is `f(x, y) = xy(x + y)`. -/
theorem function_value (x : (labelSpace 2).Points R) :
    kummerFunctionValue tripleFunction x = labelSpaceCoords x 0 * labelSpaceCoords x 1 * (labelSpaceCoords x 0 + labelSpaceCoords x 1) :=
  tripleFunction_value x

/-- `S = L₁ ∪ L₂ ∪ L₃`, where the lines are the closed immersions of the affine line onto the zero sets of `x`, `y` and `x + y`. -/
theorem special_fibre : Set.range triplePair.i.hom = ⋃ i, lineSet i ∧
    (∀ i, IsClosedImmersion (lineInclusion i).hom ∧ Set.range (lineInclusion i).hom = lineSet i) ∧
    ∀ i (p : (labelSpace 2).scheme), p ∈ lineSet i ↔ ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1] i ∈
      PrimeSpectrum.asIdeal (R := MvPolynomial (Fin 2) ℂ) p :=
  ⟨range_triplePair, fun i => ⟨inferInstance, range_lineInclusion i⟩, fun _ _ => mem_lineSet⟩

/-- (8.1), the curve `V = {XY(X + Y) = 1}`. -/
theorem eq_8_1_V {A : Type} [CommRing A] [Algebra ℂ A] [_root_.IsReduced A] (a : Fin 2 → A) :
    (∃ x : levelCurve.Points A, affinePointsEquiv scalingWeight A (x.map levelInclusion) = a) ↔ a 0 * a 1 * (a 0 + a 1) = 1 :=
  mem_embeddedPoints_levelCurve a

/-- The action on `V` is `ζ (X, Y) = (ζ X, ζ Y)`. -/
theorem action_V {A : Type} [CommRing A] [Algebra ℂ A] (η : CompatibleRoots ℂ) (x : levelCurve.Points A) (i : Fin 2) :
    affinePointsEquiv scalingWeight A ((pointAction η x).map levelInclusion) i =
      algebraMap ℂ A (η.val 3 : ℂˣ) * affinePointsEquiv scalingWeight A (x.map levelInclusion) i :=
  levelCurve_action η x i

/-- (8.1), the curve `W = {XY(X + Y) = Z³}`: `planePoint v i hi` is the point `[v₀ : v₁ : v₂]` of the projective plane, where `v_i` is a unit. -/
theorem eq_8_1_W {A : Type} [CommRing A] [Algebra ℂ A] [_root_.IsReduced A] (v : Fin 3 → A) (i : Fin 3) (hi : IsUnit (v i)) :
    (∃ x : residueCurve.Points A, x.map residueInclusion = planePoint v i hi) ↔ v 0 * v 1 * (v 0 + v 1) = v 2 ^ 3 :=
  planePoint_mem_residueCurve_iff v i hi

/-- The action on the projective plane, and so on `W`, is `ζ [X : Y : Z] = [ζ X : ζ Y : Z]`. -/
theorem action_W {A : Type} [CommRing A] [Algebra ℂ A] (η : CompatibleRoots ℂ) (v : Fin 3 → A) (i : Fin 3) (hi : IsUnit (v i)) :
    ∃ hi', pointAction η (planePoint v i hi) =
      planePoint ![algebraMap ℂ A (η.val 3 : ℂˣ) * v 0, algebraMap ℂ A (η.val 3 : ℂˣ) * v 1, v 2] i hi' :=
  ⟨_, planePoint_action η v i hi⟩

/-- `V` and `W` are smooth curves, and `W` is proper. -/
theorem residue_curves_smooth : SmoothOfRelativeDimension 1 levelCurve.toC ∧ SmoothOfRelativeDimension 1 residueCurve.toC ∧ IsProper residueCurve.toC :=
  ⟨levelCurve_smooth, residueCurve_smooth, residueCurve_isProper⟩

/-- `V` is the open part `Z ≠ 0` of `W`, by the equivariant map `(X, Y) ↦ [X : Y : 1]`, and its complement `D` consists of the three points
`[1 : 0 : 0]`, `[0 : 1 : 0]` and `[1 : -1 : 0]`, which are distinct. The points are equivariant maps from the point with trivial action: they are fixed. -/
theorem points_at_infinity :
    (IsOpenImmersion levelToResidue.hom ∧ ∀ (x : levelCurve.Points R),
      (x.map levelToResidue).map residueInclusion =
        planePoint ![affinePointsEquiv scalingWeight R (x.map levelInclusion) 0, affinePointsEquiv scalingWeight R (x.map levelInclusion) 1, 1] 2
          isUnit_one) ∧
      (Set.range levelToResidue.hom)ᶜ = ⋃ k, Set.range (infinityPoint k).hom ∧ Function.Injective infinityPoint ∧
      ∀ k, ∃ i hi, (⟨(infinityPoint k).hom, (infinityPoint k).overC⟩ : residueCurve.Points ℂ).map residueInclusion =
        planePoint ((![![1, 0, 0], ![0, 1, 0], ![1, -1, 0]] : Fin 3 → Fin 3 → ℂ) k) i hi :=
  ⟨⟨inferInstance, levelToResidue_point⟩, range_levelToResidue_compl, infinityPoint_injective, fun k => ⟨_, _, infinityPoint_coords k⟩⟩

/-- (8.2): `[V] = [W] - 3`, in the equivariant Grothendieck ring before any localization, and in `R`. -/
theorem eq_8_2 : objectClass levelCurve = objectClass residueCurve - 3 ∧ rClass levelCurve = rClass residueCurve - 3 :=
  ⟨by rw [objectClass_residueCurve, add_sub_cancel_right], rClass_levelCurve⟩

/-- `W` with the inverse action is not equivariantly isomorphic to `W`. -/
theorem actions_not_isomorphic : ¬ Nonempty (Iso residueCurve (inverseObject residueCurve)) := residueCurve_not_iso_inverse

end Curves

/-! ### The blowup calculation and the closed formula -/

section Blowup

open MvPolynomial

/-- (8.3): on the chart `x = ξ`, `y = ξ u` of the blowup, `f = ξ³ u(1 + u)`; and the same on the chart `y = ξ`, `x = ξ u`. -/
theorem eq_8_3 : aeval ![X 0, X 0 * X 1] triplePoly = (X 0 ^ 3 * (X 1 * (1 + X 1)) : MvPolynomial (Fin 2) ℂ) ∧
    aeval ![X 1 * X 0, X 1] triplePoly = (X 1 ^ 3 * (X 0 * (1 + X 0)) : MvPolynomial (Fin 2) ℂ) :=
  ⟨triplePoly_blowupChart, triplePoly_blowupChart'⟩

/-- On both charts the total transform vanishes to order three along `E₀`, and to order one along each strict transform. -/
theorem blowup_multiplicities :
    (∀ p : MvPolynomial (Fin 2) ℂ, p = aeval ![X 0, X 0 * X 1] triplePoly →
      (X 0 ^ 3 ∣ p ∧ ¬ X 0 ^ 4 ∣ p) ∧ (X 1 ∣ p ∧ ¬ X 1 ^ 2 ∣ p) ∧ ((1 + X 1) ∣ p ∧ ¬ (1 + X 1) ^ 2 ∣ p)) ∧
    (∀ p : MvPolynomial (Fin 2) ℂ, p = aeval ![X 1 * X 0, X 1] triplePoly →
      (X 1 ^ 3 ∣ p ∧ ¬ X 1 ^ 4 ∣ p) ∧ (X 0 ∣ p ∧ ¬ X 0 ^ 2 ∣ p) ∧ ((1 + X 0) ∣ p ∧ ¬ (1 + X 0) ^ 2 ∣ p)) :=
  blowupChart_multiplicities

/-- The crossings on `E₀`, seen as the line of directions `[a : b]`, are the three distinct directions `[1 : 0]`, `[0 : 1]`, `[1 : -1]`. -/
theorem blowup_directions (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) :
    a * b * (a + b) = 0 ↔ ∃! k : Fin 3, ∃ c : ℂ, c ≠ 0 ∧ ![a, b] = c • (![![1, 0], ![0, 1], ![1, -1]] : Fin 3 → Fin 2 → ℂ) k :=
  crossing_directions a b h

/-- On `E₀ = {ξ = 0}` the crossings with the strict transforms are the points `u = 0` and `u = -1` of the first chart, and `u = 0` of the second, and
they are transverse: the Jacobian determinant of `(ξ, u(1 + u))` is `1`, `-1` and `1` there. -/
theorem blowup_crossings : (∀ u : ℂ, u * (1 + u) = 0 ↔ u = 0 ∨ u = -1) ∧
    aeval ![0, 0] (pderiv 0 (X 0 : MvPolynomial (Fin 2) ℂ) * pderiv 1 (X 1 * (1 + X 1)) - pderiv 1 (X 0) * pderiv 0 (X 1 * (1 + X 1))) = (1 : ℂ) ∧
    aeval ![0, -1] (pderiv 0 (X 0 : MvPolynomial (Fin 2) ℂ) * pderiv 1 (X 1 * (1 + X 1)) - pderiv 1 (X 0) * pderiv 0 (X 1 * (1 + X 1))) = (-1 : ℂ) ∧
    aeval ![0, 0] (pderiv 1 (X 1 : MvPolynomial (Fin 2) ℂ) * pderiv 0 (X 0 * (1 + X 0)) - pderiv 0 (X 1) * pderiv 1 (X 0 * (1 + X 0))) = (1 : ℂ) :=
  ⟨blowupChart_crossings, blowupChart_transverse⟩

/-- The cover `λ³ u(1 + u) = 1` of `E₀°`, with the action on `λ` by `ζ`, is equivariantly isomorphic to `V` by `(λ, u) ↦ (λ, λ u)`. -/
theorem exceptional_cover {A : Type} [CommRing A] [Algebra ℂ A] :
    (∀ a : Fin 2 → A, (∃ x : exceptionalCover.Points A, affinePointsEquiv exceptionalWeight A (x.map exceptionalInclusion) = a) ↔
        a 0 ^ 3 * (a 1 * (1 + a 1)) = 1) ∧
      (∀ (η : CompatibleRoots ℂ) (x : exceptionalCover.Points A),
        affinePointsEquiv exceptionalWeight A ((pointAction η x).map exceptionalInclusion) =
          ![algebraMap ℂ A (η.val 3 : ℂˣ) * affinePointsEquiv exceptionalWeight A (x.map exceptionalInclusion) 0,
            affinePointsEquiv exceptionalWeight A (x.map exceptionalInclusion) 1]) ∧
      ∀ x : exceptionalCover.Points A, affinePointsEquiv scalingWeight A ((x.map exceptionalIso.toMorphism).map levelInclusion) =
        ![affinePointsEquiv exceptionalWeight A (x.map exceptionalInclusion) 0,
          affinePointsEquiv exceptionalWeight A (x.map exceptionalInclusion) 0 * affinePointsEquiv exceptionalWeight A (x.map exceptionalInclusion) 1] :=
  ⟨mem_embeddedPoints_exceptionalCover, fun η x => exceptionalCover_action η x, fun x => exceptionalIso_coords x⟩

end Blowup

/-- (8.4): `ψ_f = [S° → S] + [V → o → S] + 3(1 - 𝕃) [o → S]`. -/
theorem eq_8_4 : nearbyClass (labelSpace_trivial 2) tripleFunction =
    tripleOpenClass + RS.cls (overOrigin levelCurve) + (3 * (1 - (Lunit : Rloc))) • RS.cls (overOrigin pt) := tripleNearby_open

/-- (8.5): `ψ_{f,o} = [V] + 3(1 - 𝕃) = [W] - 3𝕃`. -/
theorem eq_8_5 : RS.ptEquiv (RS.restrict tripleOrigin tripleNearby) = rClass levelCurve + 3 * (1 - (Lunit : Rloc)) ∧
    RS.ptEquiv (RS.restrict tripleOrigin tripleNearby) = rClass residueCurve - 3 * (Lunit : Rloc) :=
  ⟨tripleStalk_open, tripleStalk_closed⟩

/-- The completion of the strata: `[S° → S] = Σ [L_i → S] - 3 [o → S]`, and the coefficient of `[o → S]` left at each crossing is
`(1 - 𝕃) - 2 = -[ℙ¹]`. -/
theorem strata_completion : tripleOpenClass = (∑ i, RS.cls (lineSource i)) - 3 • RS.cls (overOrigin pt) ∧
    (1 - (Lunit : Rloc)) - 2 = -rClass (projSpace 1) :=
  ⟨tripleOpenClass_eq, by rw [rClass_projLine]; ring⟩

/-- (8.6): `ψ_f = Σ [L_i → S] + [W → o → S] - 3 [ℙ¹ → o → S]`. -/
theorem eq_8_6 : nearbyClass (labelSpace_trivial 2) tripleFunction =
    (∑ i, RS.cls (lineSource i)) + RS.cls (overOrigin residueCurve) - 3 • RS.cls (overOrigin (projSpace 1)) := tripleNearby_closed

/-- The sources in (8.6) are smooth curves, proper over `S`. -/
theorem eq_8_6_sources : (∀ i, (lineSource i).IsSmoothProper 1) ∧ (overOrigin residueCurve).IsSmoothProper 1 ∧
    (overOrigin (projSpace 1)).IsSmoothProper 1 :=
  ⟨lineSource_isSmoothProper, residueSource_isSmoothProper, projSource_isSmoothProper⟩

/-- (8.7): `D_S ψ_f = 𝕃⁻¹ ψ_f`, from the closed formula. -/
theorem eq_8_7 : relDuality tripleLocus_trivial (nearbyClass (labelSpace_trivial 2) tripleFunction) =
    (↑(Lunit⁻¹) : Rloc) • nearbyClass (labelSpace_trivial 2) tripleFunction := relDuality_tripleNearby

/-! ### Direct integration on the original tube -/

/-- The tube `A_o = {(x, y) ∈ 𝔪² : rv (xy(x + y)) = rv t}`. -/
theorem tube_origin (x y : VFU) : ![x, y] ∈ nearOrigin ↔ (w x < 1 ∧ w y < 1) ∧ rv 𝕌 (x * y * (x + y)) = rv 𝕌 tU := Iff.rfl

/-- On `A_o` none of `x`, `y`, `x + y` vanishes, and `r = min(v(x), v(y))` satisfies `0 < r ≤ 1/3`, with `r = 1/3` exactly on the central cell. -/
theorem tube_origin_range {p : Fin 2 → VFU} (h : p ∈ nearOrigin) :
    (p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 0) ∧ max (w (p 0)) (w (p 1)) < 1 ∧ w tU ≤ max (w (p 0)) (w (p 1)) ^ 3 ∧
      (p ∈ centralCell ↔ max (w (p 0)) (w (p 1)) ^ 3 = w tU) := radius_range h

/-- `A_o` is the disjoint union of the central cell and of the cells in the directions `[1 : 0]`, `[0 : 1]` and `[1 : -1]`. -/
theorem tube_origin_cells : nearOrigin = centralCell ∪ (armOne ∪ (armTwo ∪ armThree)) ∧
    Disjoint centralCell (armOne ∪ (armTwo ∪ armThree)) ∧ Disjoint armOne (armTwo ∪ armThree) ∧ Disjoint armTwo armThree :=
  ⟨nearOrigin_eq, disjoint_centralCell, disjoint_armOne, disjoint_armTwo_armThree⟩

/-- The central cell: for a cube root `s` of `t`, it consists of the points `(s X, s Y)` with `X`, `Y` integral and `X̄ Ȳ (X̄ + Ȳ) = 1` in the residue
field. -/
theorem central_cell {s : VFU} (hs : s ^ 3 = tU) (x y : VFU) : ![x, y] ∈ centralCell ↔
    ∃ X Y : 𝒪U, x = s * X ∧ y = s * Y ∧ IsLocalRing.residue 𝒪U (X * Y * (X + Y)) = 1 := mem_centralCell_iff hs x y

/-- The class of the central cell lies in the subgroup generated by the lifts of doubly bounded objects of degree two, and its bounded volume is the
class `[V]`, already in the Grothendieck group of varieties before localization. -/
theorem central_cell_class : KVF.ptEquiv.symm (cl centralCell centralCell_def) ∈ KVF.boundedOfDegree ResidueChart.point 2 ∧
    volB ResidueChart.point (KVF.ptEquiv.symm (cl centralCell centralCell_def)) = K0.cls (Rel.toPt levelCurve) := centralCell_class

/-- The derivative `1 + 2u` of `v = u(1 + u)` reduces to `1` on `𝔪` and to `-1` on `-1 + 𝔪`. -/
theorem hensel_coordinate_derivative (u : VFU) :
    (w u < 1 → w ((1 + 2 * u) - 1) < 1) ∧ (w (u + 1) < 1 → w ((1 + 2 * u) - -1) < 1) := hensel_derivative u

/-- Hensel's lemma: `u ↦ v = u(1 + u)` is a bijection from `𝔪`, and from `-1 + 𝔪`, onto `𝔪`. -/
theorem hensel_coordinate : Set.BijOn (fun u : VFU => u * (1 + u)) {u | w u < 1} {v | w v < 1} ∧
    Set.BijOn (fun u : VFU => u * (1 + u)) {u | w (u + 1) < 1} {v | w v < 1} := ⟨bijOn_hensel_zero, bijOn_hensel_neg_one⟩

/-- (8.8): in the coordinates `(ξ, u)` of each of the three directions, the conditions on the cell are that `u` is in the residue disc, that
`0 < v(ξ) < 1/3`, and that `rv (ξ³ v) = rv t` for `v = u(1 + u)`. -/
theorem eq_8_8 (ξ u : VFU) :
    (![ξ, ξ * u] ∈ armOne ↔ w u < 1 ∧ (w ξ < 1 ∧ w tU < w ξ ^ 3) ∧ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 tU) ∧
      (![ξ * u, ξ] ∈ armTwo ↔ w u < 1 ∧ (w ξ < 1 ∧ w tU < w ξ ^ 3) ∧ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 tU) ∧
      (![ξ, ξ * u] ∈ armThree ↔ w (u + 1) < 1 ∧ (w ξ < 1 ∧ w tU < w ξ ^ 3) ∧ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 tU) :=
  ⟨mem_armOne_iff ξ u, mem_armTwo_iff ξ u, mem_armThree_iff ξ u⟩

/-- On the arms `v(v) = 1 - 3 v(ξ)`. For the leading terms `α`, `β` of `ξ` and `v`, the change `(α, β) ↦ (α, α³ β)`, which is the case `ω = 1` of (8.11),
has determinant one and makes the second coordinate the leading term of `t`; and `β` is determined by `α`. -/
theorem arm_angular : (∀ ξ v : VFU, rv 𝕌 (ξ ^ 3 * v) = rv 𝕌 tU → w v = w tU / w ξ ^ 3) ∧
    (∀ α β : LeadingTerms, jointShear (α, β, 1) = (α, α ^ 3 * β, 1)) ∧ (!![1, 0; 3, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
    (∀ ξ v : VFUˣ, rv 𝕌 ((ξ : VFU) ^ 3 * v) = rv 𝕌 tU ↔ lead ξ ^ 3 * lead v = lead (Units.mk0 tU tU_ne_zero)) ∧
    ∀ α β τ : LeadingTerms, α ^ 3 * β = τ ↔ β = (α ^ 3)⁻¹ * τ :=
  ⟨fun _ _ => w_hensel_coordinate tU_ne_zero, jointShear_one, by simp [Matrix.det_fin_two], lead_arm_equation, fun _ _ _ => eq_inv_mul_iff_mul_eq.symm⟩

/-- The condition on the value of `ξ` in (8.8) defines the open interval `(0, 1/3)`, both of whose Euler characteristics are `-1`; its weight in
degree one is `-c`. By `value_cells_images` it is the set of values of `ξ` on each of the three cells. -/
theorem interval_cell : (∀ {ξ : VFU} (hξ : ξ ≠ 0), ![valueOf ξ hξ] ∈ valueInterval ↔ w ξ < 1 ∧ w tU < w ξ ^ 3) ∧
    χ .bounded 1 valueInterval valueInterval_def = -1 ∧ χ .geometric 1 valueInterval valueInterval_def = -1 ∧
      gammaWeight Lunit 1 (χ .bounded 1 valueInterval valueInterval_def) (χ .geometric 1 valueInterval valueInterval_def) =
        -CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) :=
  ⟨mem_valueInterval_iff, euler_valueInterval _, euler_valueInterval _, weights_valueCells.1⟩

/-- The table of contributions, in refined form: `a² [V]` for the central cell and `-a² c` for each of the three others. -/
theorem cell_table :
    vol centralCell centralCell_def = CoeffAlg.a Lunit ^ 2 * CoeffAlg.ofR Lunit (rClass levelCurve) ∧
      vol armOne armOne_def = -(CoeffAlg.a Lunit ^ 2 * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1)) ∧
      vol armTwo armTwo_def = -(CoeffAlg.a Lunit ^ 2 * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1)) ∧
      vol armThree armThree_def = -(CoeffAlg.a Lunit ^ 2 * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1)) := vol_nearOrigin_table

private theorem eb_ofR' (r : Rloc) : CoeffAlg.eb Lunit (CoeffAlg.ofR Lunit r) = r := rfl

/-- The table of contributions to the bounded volume: `[V]`, `-c`, `-c`, `-c`. -/
theorem cell_table_bounded : volBounded centralCell centralCell_def = rClass levelCurve ∧
    volBounded armOne armOne_def = -((Lunit : Rloc) - 1) ∧ volBounded armTwo armTwo_def = -((Lunit : Rloc) - 1) ∧
      volBounded armThree armThree_def = -((Lunit : Rloc) - 1) := by
  obtain ⟨h, h1, h2, h3⟩ := cell_table
  simp only [volBounded_eq, h, h1, h2, h3, map_neg, map_mul, map_pow, CoeffAlg.eb_a, eb_ofR', one_pow, one_mul, and_self]

/-- (8.9): `Vol_b(A_o) = [V] - 3c = ψ_{f,o}` and `Vol_g(A_o) = 𝕃⁻² ψ_{f,o}`. -/
theorem eq_8_9 : volBounded nearOrigin nearOrigin_def = rClass levelCurve - 3 * ((Lunit : Rloc) - 1) ∧
    volBounded nearOrigin nearOrigin_def = RS.ptEquiv tripleStalk ∧
      volGeometric nearOrigin nearOrigin_def = (↑(Lunit⁻¹ ^ 2) : Rloc) * RS.ptEquiv tripleStalk := by
  have h : volBounded nearOrigin nearOrigin_def = RS.ptEquiv tripleStalk := by
    rw [volBounded_eq, vol_nearOrigin_stalk, map_mul, map_pow, CoeffAlg.eb_a, eb_ofR', one_pow, one_mul]
  refine ⟨h.trans localCoefficient_eq.symm, h, ?_⟩
  rw [volGeometric_eq, vol_nearOrigin_stalk, map_mul, map_pow, CoeffAlg.eg_a, CoeffAlg.eg_ofR]
  rfl

section Relative

/-- `f` is smooth outside the origin: its two partial derivatives vanish together only there. -/
theorem smooth_outside_origin {F : Type} [Field F] [Algebra ℂ F] (a : Fin 2 → F) :
    (MvPolynomial.aeval a (MvPolynomial.pderiv 0 triplePoly) = 0 ∧ MvPolynomial.aeval a (MvPolynomial.pderiv 1 triplePoly) = 0) ↔ a 0 = 0 ∧ a 1 = 0 := triplePoly_smooth a

/-- Along the branch `y = 0`, over a unit `x`, the map `y ↦ f(x, y)` is a bijection of `𝔪`, and its derivative `x² + 2xy` is a unit. -/
theorem branch_coordinate {x : VFU} (hx : w x = 1) :
    Set.BijOn (fun y => x * y * (x + y)) {y | w y < 1} {z | w z < 1} ∧ ∀ y, w y < 1 → w (x ^ 2 + 2 * x * y) = 1 := bijOn_branch hx

/-- Residue charts of `S` adapted to the coordinates of the plane exist. -/
theorem exists_adapted_chart : ∃ c : ResidueChart tripleLocus,
    c.cover = nearbyZeroCoordinates (labelSpace_trivial 2) (originCheckFunction triplePoly) (spaceCoordinates 2) :=
  exists_nearbyResidueChart (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2)

variable (c : ResidueChart tripleLocus)
  (hc : c.cover = nearbyZeroCoordinates (labelSpace_trivial 2) (originCheckFunction triplePoly) (spaceCoordinates 2))

/-- The tube over the whole of `S`, with its labels, has refined volume `a² ψ_f`. Its part over `o`, which is `A_o`, contributes
`a² ψ_{f,o} [o → S]`, and its part over `S°` contributes `a² [S° → S]`. -/
theorem tube_relative :
    volLog c (KVF.cls (nearbyTube (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2) c hc)) =
        CoeffAlg.a Lunit ^ 2 • RefinedModule.of Lunit tripleNearby ∧
      volLog c (KVF.cls (tubeOver triplePoly c hc id nearOrigin nearOrigin_def)) =
        CoeffAlg.a Lunit ^ 2 • RefinedModule.of Lunit (RS.ptEquiv tripleStalk • RS.cls (overOrigin pt)) ∧
      volLog c (KVF.cls (tubeOver triplePoly c hc id (nearBranch 0 ∪ (nearBranch 1 ∪ nearBranch 2))
          ((nearBranch_def 0).union ((nearBranch_def 1).union (nearBranch_def 2))))) =
        CoeffAlg.a Lunit ^ 2 • RefinedModule.of Lunit tripleOpenClass :=
  ⟨volLog_nearTube_eq c hc, localCoefficient_eq ▸ volLog_nearOrigin c hc, volLog_nearOpen c hc⟩

end Relative

/-! ### Duality as the contribution of missing points -/

/-- `D_k [V] = 𝕃⁻¹ [W] - 3 = 𝕃⁻¹ [V] + 3(𝕃⁻¹ - 1)`. -/
theorem duality_V : duality (rClass levelCurve) = (↑(Lunit⁻¹) : Rloc) * rClass residueCurve - 3 ∧
    duality (rClass levelCurve) = (↑(Lunit⁻¹) : Rloc) * rClass levelCurve + 3 * ((↑(Lunit⁻¹) : Rloc) - 1) :=
  ⟨duality_levelCurve, duality_levelCurve'⟩

/-- (8.10): `F_k [V] = a [V] + 3 a P = a [W] - 3`. -/
theorem eq_8_10 : ptRefined (FS pt_trivial (RefinedModule.of Lunit (RS.cls (Rel.toPt levelCurve)))) =
      CoeffAlg.a Lunit * CoeffAlg.ofR Lunit (rClass levelCurve) + 3 * (CoeffAlg.a Lunit * CoeffAlg.P Lunit) ∧
    ptRefined (FS pt_trivial (RefinedModule.of Lunit (RS.cls (Rel.toPt levelCurve)))) =
      CoeffAlg.a Lunit * CoeffAlg.ofR Lunit (rClass residueCurve) - 3 := by
  have h := FS_levelCurve_tube.trans vol_levelTube
  refine ⟨h, h.trans ?_⟩
  have h1 := CoeffAlg.a_eq_one_add_a_mul_P (L := Lunit)
  rw [rClass_levelCurve, map_sub, map_ofNat]
  linear_combination (-3 : CoeffAlg Lunit) * h1

/-- The integration behind (8.10): `T_k(V)` is the curve `{xy(x + y) = t}`; its points specializing to `V` contribute `a [V]`, and those escaping
to each of the three missing points contribute `a P`, the refined volume of a punctured disc. -/
theorem missing_points : twist levelCurve = cl levelTube levelTube_def ∧ levelTube = levelNear ∪ (escapeOne ∪ (escapeTwo ∪ escapeThree)) ∧
    vol levelNear levelNear_def = CoeffAlg.a Lunit * CoeffAlg.ofR Lunit (rClass levelCurve) ∧
      vol escapeOne escapeOne_def = CoeffAlg.a Lunit * CoeffAlg.P Lunit ∧
      vol escapeTwo escapeTwo_def = CoeffAlg.a Lunit * CoeffAlg.P Lunit ∧
      vol escapeThree escapeThree_def = CoeffAlg.a Lunit * CoeffAlg.P Lunit :=
  ⟨twist_levelCurve, levelTube_eq, vol_levelNear, vol_escapeOne, vol_escapeTwo.trans vol_escapeOne, vol_escapeThree.trans vol_escapeOne⟩

/-- Specialization to `W`. For a cube root `s` of `t`, the point `[x : y : s]` of `W` over the valued field extends to exactly one point `z` over the
valuation ring. Its reduction is a point of `V` exactly for the points of `levelNear`, and it is the missing point `[1:0:0]`, `[0:1:0]`, `[1:-1:0]`
exactly for the points of the first, second, third cell of `missing_points`. -/
theorem missing_points_specialization {s : VFU} (hs : s ^ 3 = tU) {p : Fin 2 → VFU} (hp : p ∈ levelTube) :
    (∃! z : residueCurve.Points 𝒪U, (z.baseChange ambientIntegralInclusion).map residueInclusion =
      planePoint ![p 0, p 1, s] 2 (isUnit_root hs)) ∧
    ∀ z : residueCurve.Points 𝒪U, (z.baseChange ambientIntegralInclusion).map residueInclusion = planePoint ![p 0, p 1, s] 2 (isUnit_root hs) →
      (p ∈ levelNear ↔ ∃ y : levelCurve.Points ResidueF, reduceLocalPoint z = y.map levelToResidue) ∧
        ∀ k : Fin 3, p ∈ ![escapeOne, escapeTwo, escapeThree] k ↔ reduceLocalPoint z = infinityPointOver k ResidueF :=
  ⟨existsUnique_specialization hs hp, fun _ hz => specialization_iff hs hp hz⟩

/-- On the arm of `{xy(x + y) = t}` in the direction `[1 : 0]`, the function `y(x + y)` is `t / x`, and is a bijection onto the punctured disc
`v > 2/3`. -/
theorem missing_point_coordinate : (∀ p ∈ escapeOne, p 0 * (p 1 * (p 0 + p 1)) = tU) ∧
    Set.BijOn (fun p : Fin 2 → VFU => p 1 * (p 0 + p 1)) escapeOne {q | q ≠ 0 ∧ w q ^ 3 < w tU ^ 2} :=
  ⟨fun _ hp => mul_escape hp.2, bijOn_escapeOne⟩

/-! ### The angular data through the cyclic boundary -/

section Cyclic

variable {R : Type} [Field R] [Algebra ℂ R]

/-- The cover `U₃ = {z³ = xy(x + y)}` with the inverse deck action `ζ (x, y, z) = (x, y, ζ⁻¹ z)`. -/
theorem cyclic_cover : (∀ y : (cyclicCover (labelSpace_trivial 2) tripleFunction 3).Points R,
      (coverPoints y).val.1 = y.map (cyclicMap (labelSpace_trivial 2) tripleFunction 3) ∧
      (coverPoints y).val.2 ^ 3 = openCoords (coverPoints y).val.1 0 * openCoords (coverPoints y).val.1 1 *
        (openCoords (coverPoints y).val.1 0 + openCoords (coverPoints y).val.1 1)) ∧
    ∀ (η : CompatibleRoots ℂ) (y : (cyclicCover (labelSpace_trivial 2) tripleFunction 3).Points R),
      (coverPoints (pointAction η y)).val = ((coverPoints y).val.1, (algebraMap ℂ R (η.val 3 : ℂ))⁻¹ * (coverPoints y).val.2) :=
  ⟨fun y => ⟨rfl, (coverPoints y).property⟩, coverPoints_action⟩

/-- The thickened tube `B_{3,o} = {(x, y, ω) ∈ 𝔪² × VF^× : rv (xy(x + y)) = rv (t ω³)}`. -/
theorem thick_origin (x y ω : VFU) : ![x, y, ω] ∈ thickOrigin ↔
    (w x < 1 ∧ w y < 1) ∧ ω ≠ 0 ∧ rv 𝕌 (x * y * (x + y)) = rv 𝕌 (tU * ω ^ 3) := Iff.rfl

/-- On `B_{3,o}` none of `x`, `y`, `x + y` vanishes, `v(ω) > -1/3`, and `0 < r ≤ v(ω) + 1/3`, with equality exactly on the central cell. -/
theorem thick_origin_range {p : Fin 3 → VFU} (h : p ∈ thickOrigin) :
    (p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 + p 1 ≠ 0) ∧ w (tU * p 2 ^ 3) < 1 ∧
      max (w (p 0)) (w (p 1)) < 1 ∧ w (tU * p 2 ^ 3) ≤ max (w (p 0)) (w (p 1)) ^ 3 ∧
      (p ∈ thickCentral ↔ max (w (p 0)) (w (p 1)) ^ 3 = w (tU * p 2 ^ 3)) := thick_radius_range h

/-- The central cell of `B_{3,o}`: `x = s ω X`, `y = s ω Y` with `X̄ Ȳ (X̄ + Ȳ) = 1`, for `v(ω) > -1/3`. -/
theorem thick_central_cell {s : VFU} (hs : s ^ 3 = tU) (x y : VFU) {ω : VFU} (hω : ω ≠ 0) : ![x, y, ω] ∈ thickCentral ↔
    w (s * ω) < 1 ∧ ∃ X Y : 𝒪U, x = s * ω * X ∧ y = s * ω * Y ∧ IsLocalRing.residue 𝒪U (X * Y * (X + Y)) = 1 :=
  mem_thickCentral_iff hs x y hω

/-- The condition on the value of `ω` on the central cell of `B_{3,o}` defines the ray `H = {γ > -1/3}`, with `(χ_b(H), χ_g(H)) = (0, -1)` and
`G₁(H) = P`. -/
theorem ray_cell : (∀ {s ω : VFU} (_ : s ^ 3 = tU) (hω : ω ≠ 0), ![valueOf ω hω] ∈ valueRay ↔ w (s * ω) < 1) ∧
    χ .bounded 1 valueRay valueRay_def = 0 ∧ χ .geometric 1 valueRay valueRay_def = -1 ∧
      gammaWeight Lunit 1 (χ .bounded 1 valueRay valueRay_def) (χ .geometric 1 valueRay valueRay_def) = CoeffAlg.P Lunit :=
  ⟨mem_valueRay_iff, euler_valueRay.1, euler_valueRay.2, weights_valueCells.2.1⟩

/-- The three other cells of `B_{3,o}`: the coordinate `v = u(1 + u)`, the range `0 < v(ξ) < v(ω) + 1/3`, and the equation
`rv (ξ³ v) = rv (t ω³)`. -/
theorem thick_arms (ξ u : VFU) {ω : VFU} (hω : ω ≠ 0) :
    (![ξ, ξ * u, ω] ∈ thickArmOne ↔
        w u < 1 ∧ (w ξ < 1 ∧ w (tU * ω ^ 3) < w ξ ^ 3) ∧ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 (tU * ω ^ 3)) ∧
      (![ξ * u, ξ, ω] ∈ thickArmTwo ↔
        w u < 1 ∧ (w ξ < 1 ∧ w (tU * ω ^ 3) < w ξ ^ 3) ∧ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 (tU * ω ^ 3)) ∧
      (![ξ, ξ * u, ω] ∈ thickArmThree ↔
        w (u + 1) < 1 ∧ (w ξ < 1 ∧ w (tU * ω ^ 3) < w ξ ^ 3) ∧ rv 𝕌 (ξ ^ 3 * (u * (1 + u))) = rv 𝕌 (tU * ω ^ 3)) :=
  ⟨mem_thickArmOne_iff ξ u hω, mem_thickArmTwo_iff ξ u hω, mem_thickArmThree_iff ξ u hω⟩

/-- (8.11): the automorphism `(α, β, ω) ↦ (α, α³ β ω⁻³, ω)` of the third power of the group of leading terms is monomial with a matrix of
determinant one, and takes the equation `rv (ξ³ v) = rv (t ω³)` to: the middle coordinate is `rv t`. -/
theorem eq_8_11 : (∀ α β ω : LeadingTerms, jointShear (α, β, ω) = (α, α ^ 3 * β * (ω ^ 3)⁻¹, ω)) ∧
    (∀ α β ω : LeadingTerms, jointShear (α, β, ω) = (∏ j, ![α, β, ω] j ^ shearMatrix 0 j, ∏ j, ![α, β, ω] j ^ shearMatrix 1 j,
      ∏ j, ![α, β, ω] j ^ shearMatrix 2 j)) ∧ shearMatrix.det = 1 ∧
    ∀ ξ v ω t : VFUˣ, rv 𝕌 ((ξ : VFU) ^ 3 * v) = rv 𝕌 ((t : VFU) * (ω : VFU) ^ 3) ↔ (jointShear (lead ξ, lead v, lead ω)).2.1 = lead t :=
  ⟨jointShear_apply, jointShear_eq_monomial, shearMatrix_det, jointShear_lead⟩

/-- The coordinate change `(x, y, ω) ↦ (x, z, ω)` of an arm, where `z ω³ = f(x, y)`, `x = ξ`, `y = ξ u` and `v = u(1 + u)`, induces the shear (8.11) on
leading terms. -/
theorem shear_on_cells (ξ ω v z : VFUˣ) (u : VFU) (hv : (v : VFU) = u * (1 + u)) (hz : (z : VFU) * (ω : VFU) ^ 3 = ξ * (ξ * u) * (ξ + ξ * u)) :
    jointShear (lead ξ, lead v, lead ω) = (lead ξ, lead z, lead ω) := jointShear_arm ξ ω v z u hv hz

/-- The conditions on the values of `(ω, ξ)` on the three other cells of `B_{3,o}` define the cone `Q = {(γ, r) : γ > -1/3, 0 < r < γ + 1/3}`, with
`(χ_b(Q), χ_g(Q)) = (0, 1)` and `G₂(Q) = -c P`. -/
theorem cone_cell : (∀ {ω ξ : VFU} (hω : ω ≠ 0) (hξ : ξ ≠ 0), ![valueOf ω hω, valueOf ξ hξ] ∈ valueCone ↔
      w ξ < 1 ∧ w (tU * ω ^ 3) < w ξ ^ 3) ∧
    χ .bounded 2 valueCone valueCone_def = 0 ∧ χ .geometric 2 valueCone valueCone_def = 1 ∧
      gammaWeight Lunit 2 (χ .bounded 2 valueCone valueCone_def) (χ .geometric 2 valueCone valueCone_def) =
        -(CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) * CoeffAlg.P Lunit) :=
  ⟨mem_valueCone_iff, euler_valueCone.1, euler_valueCone.2, weights_valueCells.2.2⟩

/-- The value cells are the images of the cells: the interval is the set of values of the long coordinate `ξ` on each arm of `A_o`, the ray `H` is the set of
values of `ω` on the central cell of `B_{3,o}`, and the cone `Q` is the set of values of `(ω, ξ)` on each arm of `B_{3,o}`. -/
theorem value_cells_images :
    (valueInterval = {z | ∃ (ξ : VFU) (hξ : ξ ≠ 0) (y : VFU), ![ξ, y] ∈ armOne ∧ z = ![valueOf ξ hξ]} ∧
      valueInterval = {z | ∃ (ξ : VFU) (hξ : ξ ≠ 0) (x : VFU), ![x, ξ] ∈ armTwo ∧ z = ![valueOf ξ hξ]} ∧
      valueInterval = {z | ∃ (ξ : VFU) (hξ : ξ ≠ 0) (y : VFU), ![ξ, y] ∈ armThree ∧ z = ![valueOf ξ hξ]}) ∧
    valueRay = {z | ∃ (ω : VFU) (hω : ω ≠ 0) (x : VFU), (∃ y, ![x, y, ω] ∈ thickCentral) ∧ z = ![valueOf ω hω]} ∧
    (valueCone = {z | ∃ (ω ξ : VFU) (hω : ω ≠ 0) (hξ : ξ ≠ 0) (y : VFU), ![ξ, y, ω] ∈ thickArmOne ∧ z = ![valueOf ω hω, valueOf ξ hξ]} ∧
      valueCone = {z | ∃ (ω ξ : VFU) (hω : ω ≠ 0) (hξ : ξ ≠ 0) (x : VFU), ![x, ξ, ω] ∈ thickArmTwo ∧ z = ![valueOf ω hω, valueOf ξ hξ]} ∧
      valueCone = {z | ∃ (ω ξ : VFU) (hω : ω ≠ 0) (hξ : ξ ≠ 0) (y : VFU), ![ξ, y, ω] ∈ thickArmThree ∧ z = ![valueOf ω hω, valueOf ξ hξ]}) :=
  ⟨valueInterval_eq_image, valueRay_eq_image, valueCone_eq_image⟩

/-- The affine change `(γ, r) ↦ (r, γ + 1/3 - r)` is a bijection from `Q` onto the open quadrant; `a` is the value `1/3`. -/
theorem cone_quadrant {a : GammaU} (ha : a ^ 3 = DiamondIntegral.Section8.Milnor.piV ambient) :
    Set.BijOn (fun z : Fin 2 → GammaU => ![z 1, z 0 * a / z 1]) valueCone {z | 1 < z 0 ∧ 1 < z 1} := bijOn_valueCone ha

/-- The contributions of the cells of `B_{3,o}`: `a³ P [V]` and three times `-a³ c P`. -/
theorem thick_cell_table :
    vol thickCentral thickCentral_def = CoeffAlg.a Lunit ^ 3 * CoeffAlg.P Lunit * CoeffAlg.ofR Lunit (rClass levelCurve) ∧
      vol thickArmOne thickArmOne_def = -(CoeffAlg.a Lunit ^ 3 * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) * CoeffAlg.P Lunit) ∧
      vol thickArmTwo thickArmTwo_def = -(CoeffAlg.a Lunit ^ 3 * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) * CoeffAlg.P Lunit) ∧
      vol thickArmThree thickArmThree_def = -(CoeffAlg.a Lunit ^ 3 * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) * CoeffAlg.P Lunit) :=
  vol_thickOrigin_table

/-- (8.12): `Vol_log(B_{3,o}) = a³ P [V] - 3 a³ c P = a³ P ψ_{f,o}`. -/
theorem eq_8_12 : vol thickOrigin thickOrigin_def = CoeffAlg.a Lunit ^ 3 * CoeffAlg.P Lunit * CoeffAlg.ofR Lunit (rClass levelCurve) -
      3 * (CoeffAlg.a Lunit ^ 3 * CoeffAlg.ofR Lunit ((Lunit : Rloc) - 1) * CoeffAlg.P Lunit) ∧
    vol thickOrigin thickOrigin_def = CoeffAlg.a Lunit ^ 3 * CoeffAlg.P Lunit * CoeffAlg.ofR Lunit (RS.ptEquiv tripleStalk) := by
  refine ⟨?_, vol_thickOrigin_stalk⟩
  rw [vol_thickOrigin_stalk, ← localCoefficient_eq, localCoefficient, map_sub, map_mul, map_ofNat]
  ring

variable (c : ResidueChart tripleLocus)
  (hc : c.cover = nearbyZeroCoordinates (labelSpace_trivial 2) (originCheckFunction triplePoly) (spaceCoordinates 2))

/-- The thickened tube over `S°` contributes `a³ P [S° → S]`, and over the whole of `S`, `Vol_{log,S}(B₃) = a³ P ψ_f`. -/
theorem thick_relative :
    volLog c (KVF.cls (tubeOver triplePoly c hc Fin.castSucc (thickBranch 0 ∪ (thickBranch 1 ∪ thickBranch 2))
          ((thickBranch_def 0).union ((thickBranch_def 1).union (thickBranch_def 2))))) =
        (CoeffAlg.a Lunit ^ 3 * CoeffAlg.P Lunit) • RefinedModule.of Lunit tripleOpenClass ∧
      volLog c (KVF.cls (thickTubeSet (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2) c hc 3)) =
        (CoeffAlg.a Lunit ^ 3 * CoeffAlg.P Lunit) • RefinedModule.of Lunit tripleNearby :=
  ⟨volLog_thickOpen c hc, volLog_thickTube_eq c hc⟩

/-- For each point of `B₃` there is exactly one `h ∈ 1 + 𝔪` with `f = t (ω h)³`, and `(x, y, ω) ↦ ((x, y, ω h), h)` is a bijection from `B₃` onto
`C₃ × (1 + 𝔪)`, whose inverse is `((x, y, ω'), h) ↦ (x, y, ω' h⁻¹)`. The coordinates `x`, `y`, hence the specialization label, do not change. -/
theorem thick_product_points : (∀ p ∈ thickPoints, ∃! h : VFU, w (h - 1) < 1 ∧ p 0 * p 1 * (p 0 + p 1) = tU * (p 2 * h) ^ 3) ∧
    Set.BijOn (fun q : (Fin 3 → VFU) × VFU => (![q.1 0, q.1 1, q.1 2 * q.2⁻¹] : Fin 3 → VFU)) (cyclicPoints ×ˢ {h | w (h - 1) < 1}) thickPoints :=
  ⟨fun _ => thickPoints_root, bijOn_thickPoints⟩

/-- `B₃ ≅ C₃ × (1 + 𝔪)`: on classes with labels in `S`, `B₃` is the product of `C₃` with an open ball, of volume `a`. -/
theorem thick_product : KVF.cls (thickTubeSet (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2) c hc 3) =
      KVF.smul c (vfClass (smoothTubeOpenBall 1 (gammaDefinableClosure_one S_base)))
        (KVF.cls (cyclicTubeSet (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2) c hc 3)) ∧
    volLog c (KVF.cls (thickTubeSet (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2) c hc 3)) =
      CoeffAlg.a Lunit • volLog c (KVF.cls (cyclicTubeSet (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2) c hc 3)) :=
  ⟨cls_thickTubeSet _ _ _ c hc 3, volLog_thickTubeSet _ _ _ c hc 3⟩

/-- (8.13), first equality: `Vol_{log,S}(C₃) = a² P ψ_f`, for the tube in the coordinates of the plane. -/
theorem eq_8_13 : volLog c (KVF.cls (cyclicTubeSet (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2) c hc 3)) =
    CoeffAlg.a Lunit ^ 2 • CoeffAlg.P Lunit • RefinedModule.of Lunit tripleNearby := volLog_cyclicTubeSet_three c hc

/-- (8.13), first equality, for `C₃` defined as the part over `S` of the twist of `U₃`, on any residue chart of the plane. -/
theorem eq_8_13_twist (c₀ : ResidueChart (labelSpace 2)) :
    volLog (c₀.restrict triplePair.i triplePair.trivial_S) (cyclicTube (labelSpace_trivial 2) tripleFunction c₀ 3) =
      CoeffAlg.a Lunit ^ 2 • CoeffAlg.P Lunit • RefinedModule.of Lunit tripleNearby := volLog_cyclicTube_three c₀

/-- (8.13), second equality, and its consequences: `Λ_F β₃ = P ψ_f`, `∂ β₃ = ψ_f`, and `Λ β₃ = (1 - 𝕃) ψ_f`. -/
theorem eq_8_13_boundaries :
    triplePair.boundaryF (RefinedModule.of Lunit (beta (labelSpace_trivial 2) tripleFunction 3)) =
        CoeffAlg.P Lunit • RefinedModule.of Lunit tripleNearby ∧
      triplePair.boundary (beta (labelSpace_trivial 2) tripleFunction 3) = tripleNearby ∧
      triplePair.ordinaryBoundary (beta (labelSpace_trivial 2) tripleFunction 3) = (1 - (Lunit : Rloc)) • tripleNearby :=
  boundaries_betaThree

/-- `D_U β₃ = 𝕃⁻² β₃`. -/
theorem duality_beta : relDuality triplePair.trivial_U (beta (labelSpace_trivial 2) tripleFunction 3) =
    (↑(Lunit⁻¹ ^ 2) : Rloc) • beta (labelSpace_trivial 2) tripleFunction 3 := relDuality_betaThree

/-- (8.7) from the boundary: `D_S ψ_f = 𝕃 ∂ (D_U β₃) = 𝕃⁻¹ ψ_f`. -/
theorem eq_8_7_boundary (hC : EquivariantCompactification) :
    relDuality tripleLocus_trivial tripleNearby =
        (Lunit : Rloc) • triplePair.boundary (relDuality triplePair.trivial_U (beta (labelSpace_trivial 2) tripleFunction 3)) ∧
      (Lunit : Rloc) • triplePair.boundary (relDuality triplePair.trivial_U (beta (labelSpace_trivial 2) tripleFunction 3)) =
        (↑(Lunit⁻¹) : Rloc) • tripleNearby := relDuality_tripleNearby_boundary hC

end Cyclic

/-! ### Two solutions on the same special fibre -/

/-- (8.14): the boundary class of the identity cover of `U` is `α = Σ [L_i → S] - 2 [ℙ¹ → o → S]`. -/
theorem eq_8_14 : ambientBoundary triplePair = (∑ i, RS.cls (lineSource i)) - 2 • RS.cls (overOrigin (projSpace 1)) := arrangementClass_eq

/-- `ψ_f - α = [W → o → S] - [ℙ¹ → o → S]`. -/
theorem two_solutions_difference : tripleNearby - ambientBoundary triplePair = RS.cls (overOrigin residueCurve) - RS.cls (overOrigin (projSpace 1)) :=
  tripleNearby_sub_arrangementClass

/-- Both classes satisfy `D_S x = 𝕃⁻¹ x`, and they are different, already after restriction to `o`. -/
theorem two_solutions : relDuality tripleLocus_trivial tripleNearby = (↑(Lunit⁻¹) : Rloc) • tripleNearby ∧
    relDuality tripleLocus_trivial (ambientBoundary triplePair) = (↑(Lunit⁻¹) : Rloc) • ambientBoundary triplePair ∧
      tripleNearby ≠ ambientBoundary triplePair ∧ rClass residueCurve ≠ rClass (projSpace 1) :=
  ⟨relDuality_tripleNearby, relDuality_arrangementClass, tripleNearby_ne_arrangementClass, by
    rw [rClass_projLine, add_comm]
    exact rClass_residueCurve_ne⟩

/-! ### The local class -/

/-- `D_k ψ_{f,o} = 𝕃⁻¹ [W] - 3 𝕃⁻¹ = 𝕃⁻¹ [V]`, whereas `𝕃⁻¹ ψ_{f,o} = 𝕃⁻¹ [W] - 3`. -/
theorem local_duality : duality (RS.ptEquiv tripleStalk) = (↑(Lunit⁻¹) : Rloc) * rClass residueCurve - 3 * (↑(Lunit⁻¹) : Rloc) ∧
    duality (RS.ptEquiv tripleStalk) = (↑(Lunit⁻¹) : Rloc) * rClass levelCurve ∧
      (↑(Lunit⁻¹) : Rloc) * RS.ptEquiv tripleStalk = (↑(Lunit⁻¹) : Rloc) * rClass residueCurve - 3 :=
  ⟨duality_tripleStalk.1, duality_tripleStalk.2, inv_mul_tripleStalk⟩

/-- The defect `D_k ψ_{f,o} - 𝕃⁻¹ ψ_{f,o} = 3(1 - 𝕃⁻¹)` is not zero. -/
theorem local_defect : duality (RS.ptEquiv tripleStalk) - (↑(Lunit⁻¹) : Rloc) * RS.ptEquiv tripleStalk = 3 * (1 - (↑(Lunit⁻¹) : Rloc)) ∧
    (3 * (1 - (↑(Lunit⁻¹) : Rloc)) : Rloc) ≠ 0 := ⟨tripleStalk_defect, tripleStalk_defect_ne_zero⟩

/-- The values of the costalk `i_o^! = D_k i_o^* D_S` on the sources of (8.6): `𝕃` for each line, `[W]` and `[ℙ¹]` for the others. -/
theorem costalk_sources : (∀ i, RS.ptEquiv (costalk tripleLocus_trivial tripleOrigin (RS.cls (lineSource i))) = (Lunit : Rloc)) ∧
    RS.ptEquiv (costalk tripleLocus_trivial tripleOrigin (RS.cls (overOrigin residueCurve))) = rClass residueCurve ∧
      RS.ptEquiv (costalk tripleLocus_trivial tripleOrigin (RS.cls (overOrigin (projSpace 1)))) = 1 + (Lunit : Rloc) :=
  ⟨costalk_line, costalk_overOrigin _ residueCurve_smooth residueCurve_isProper,
    (costalk_overOrigin _ (projSpace_smooth 1) (projSpace_proper 1)).trans rClass_projLine⟩

/-- The costalk is additive, and linear over `R`. -/
theorem costalk_linear (hC : EquivariantCompactification) (r : Rloc) (x y : RS tripleLocus) :
    costalk tripleLocus_trivial tripleOrigin (r • x + y) =
      r • costalk tripleLocus_trivial tripleOrigin x + costalk tripleLocus_trivial tripleOrigin y := by
  rw [costalk_add, costalk_smul hC]

/-- `i_o^! ψ_f = 3𝕃 + [W] - 3(1 + 𝕃) = [V]`, and `D_k ψ_{f,o} = 𝕃⁻¹ i_o^! ψ_f`. -/
theorem local_costalk : RS.ptEquiv (costalk tripleLocus_trivial tripleOrigin tripleNearby) =
      3 * (Lunit : Rloc) + rClass residueCurve - 3 * (1 + (Lunit : Rloc)) ∧
    RS.ptEquiv (costalk tripleLocus_trivial tripleOrigin tripleNearby) = rClass levelCurve ∧
      duality (RS.ptEquiv tripleStalk) = (↑(Lunit⁻¹) : Rloc) * RS.ptEquiv (costalk tripleLocus_trivial tripleOrigin tripleNearby) :=
  ⟨costalk_tripleNearby.1, costalk_tripleNearby.2, duality_tripleStalk_costalk⟩

/-- The local nearby class is not the class of the level `V = f⁻¹(1)`: the three interval contributions `3(1 - 𝕃)` are not zero. -/
theorem local_class_ne_level : RS.ptEquiv tripleStalk ≠ rClass levelCurve := tripleStalk_ne

end MotivicDuality.Section8
