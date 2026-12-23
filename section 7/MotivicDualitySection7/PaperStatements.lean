import MotivicDualitySection7.CyclicVolume
import MotivicDualitySection7.Corollaries
import MotivicDualitySection7.PowerCheck

/-!
# Paper statements for Section 7 (cyclic covers and the nearby tube)

The statements of Section 7 of *Motivic duality and punctured neighborhoods*, and the sentences of the introduction that announce
them, in the numbering of the paper, proved from the modules of `MotivicDualitySection7`. All of them are about the Grothendieck
groups of varieties.

## How the objects are represented

* **The data.** `X : Object` with `hX : TrivialAction X` and `[SmoothOfRelativeDimension d X.toC]` (smooth of pure dimension `d`; `X` is
  neither assumed affine nor connected), `f : Γ(X.scheme, ⊤)`. `S = f⁻¹(0)_red` is `nearbyZero hX f` (trivial action), `U` is
  `nearbyOpen hX f`, and the open-closed pair is `nearbyPair hX f`. Nothing is assumed on `f`: components on which `f` is constant, an
  empty `S` and an empty `U` are covered by the same statements.
* **The nearby class.** `ψ_f` is `nearbyClass hX f`, the bounded volume over `S` of the tube `A_f = {x ∈ X(𝒪) : rv f(x) = rv t}` with
  its residue labels (Section 2). It does not depend on the charts (`nearbyClass_eq`), and it is the class `−lim Z_f(T)` defined by the
  arc zeta series (`nearbyClass_eq_psi`, Proposition 2.3).
* **The cover.** For `m : ℕ+`, `U_m → U` is `cyclicCover hX f m → nearbyOpen hX f` (`cyclicMap`), the fibre product of `U` with the
  power map of `𝔾ₘ` along `f`, with the inverse deck action (`kummerPointsEquiv_action`: `ζ` acts by `z ↦ ζ⁻¹ z`). `β_m = beta hX f m`.
* **The tubes.** `C_m` is `cyclicTube hX f c₀ m`, for any residue chart `c₀` of `X`: the part over `S` of the twist of `j_! β_m`
  (`KVF.restrictLabel` of `relTwist`), which is the text's definition. On a residue chart of `S` adapted to affine coordinates of `X`,
  it is the class of the explicit set `cyclicTubeSet` (7.3). `B_m` is `thickTubeSet`, `W_m` is `cyclicDisc m`.
* **Lemma 7.2.** The tube `A_τ` is cut into the finitely many strata of Section 2 (a residue piece `j` and an étale coordinate stratum
  `k`); `stratumCodes` is the family of all these strata over the parameter `τ`. For each stratum, `baseObject` is the RV object of
  the bounded lift at `t` (degree `d`, totally finite, doubly bounded, `integral_graph`), and `jointObject` the RV object of the
  stratum of `B_m` (degree `d + 1`, structural map `(p(v), r)`, `integral_thickStratum`). `JointPresentation` packages the two
  decompositions of Lemma 7.2 for one stratum.
* **Evaluations.** `Vol_{log,S}` is `volLog`, `Vol_{g,S}` is `volG`, the coefficients `a`, `P` are `CoeffAlg.a Lunit`,
  `CoeffAlg.P Lunit`; `Λ_F`, `∂_{X,S}`, `Λ` are `boundaryF`, `boundary`, `ordinaryBoundary` of the pair (Section 5); `D_S` is
  `relDuality`; `G_n(S)` is `Section6.geom S n`.
* **Lemma 7.1** is stated in the library's saturated ambient model `𝕌`, which contains `ℂ((t))`: `k` is the image `CCs` of `ℂ`.

## Proved from the literature input

Among the paper statements, `theorem_1_1`, `intro_main` and `corollary_7_7` assume `EquivariantCompactification` (Section 3), through
Theorem 1.2 and Theorem 6.1; so do the auxiliary forms for a given `m`, `theorem_1_1_of_cyclicTube` and `relDuality_of_volLog`. All other
statements are unconditional; in particular Lemmas 7.1–7.3, Propositions 7.4 and 7.5, (1.10) and the check for `f = x^r` are.

## Differences from the text

* **Lemma 7.1** is proved with a tuple of residue-field elements as extra arguments, which the normalization (7.5) needs. Its
  parameters must be field elements of the trivially valued field: with an RV parameter of positive value the statement is false.
* **Lemma 7.2** is stated stratum by stratum (the pieces of the text are unions over the strata), for one fixed base presentation
  `lemma_7_2_base` (`BasePresentation`: a relative decomposition of the object at `t` whose value-group pieces are the fibres at `v(t)` of
  families `F_ν` definable over `ℂ`).
  * The first display: `lemma_7_2_at` gives, for every nonzero `τ` of positive valuation, a presentation `PresentationAt` of the object
    of the stratum of `A_τ` (transported lift, `transportedLiftMap`) with pieces `V_{ν,τ} × (gammaFibre (F_ν) (v τ))^♯`, label-preserving
    bijections definable over `ℂ ∪ {τ}`, residue factors of degree `d − ℓ_ν` with finite structural fibres; at `τ = t` it is the base
    decomposition (`lemma_7_2_at_uniformizer`). Since `τ` is not in the ground, this is a structure on definable sets, not a
    `RelativeDecomposition`. The value-group pieces carrying a nonempty residue factor are bounded (`lemma_7_2_gammaFibre_bounded`), and
    refining the residue factors by finitely many patterns gives one value vector per piece, with coordinates `v(τ)^{q}`, `q` rational, or
    zero (`lemma_7_2_residue_patterns`).
  * (7.4): `lemma_7_2_base_joint` and `lemma_7_2_all` (one `N` for all residue pieces and strata): for every `m` divisible by `N` the joint
    object of `B_m` has a decomposition (`JointPresentation`) with the same residue objects and labels (as objects) and, as value-group
    pieces, the cones over the same families.
  * The bounded lift is chosen over `ℂ ∪ {t}` instead of the henselization of `k(t)`, and transported to every `τ` by Lemma 7.1 applied to
    definable sets of parameters; no automorphism is used. The monomial map (7.5), its formula and the action it induces are steps of the
    proof, not separate statements. The integer `N` clears the denominators of the rational values of the residue factors, which also
    takes care of the finite monodromy.
* **Lemma 7.3** is proved for any family of value-group sets definable over `ℂ` with positive radial coordinate, without
  boundedness: the cone has `χ_b = 0` and `χ_g = −χ_g` of the fibre (`lemma_7_3_general`); with a bounded fibre, `χ_g = −χ_b`
  (`lemma_7_3`). (7.7) is `gammaWeight_cone` of Section 4 and its form `P_mul_gammaWeight` without boundedness.
* **Finiteness.** The presentations use totally finite objects (structural maps finite on the whole domain), the text's condition
  (`baseObject_totallyFinite`, `jointObject_totallyFinite`). The unevaluated labelled integrals `integral_graph`, `integral_thickStratum`
  take values in Section 2's group, in which structural maps need only be finite over each label (see Section 2's `PaperStatements`);
  the evaluated formulas do not depend on this.
* **(7.3).** The twisted variety `Tw(U_m)` is represented through its points over the valued field and their frames (Section 3), not as a
  variety over `K`. The valuation condition `v(w) > -1/m` of `C_m` and the fibres of its projection to `W_m` are not stated separately;
  they follow from `cyclicTubeSet_mem_iff`.
* **Constant components.** No special treatment is needed; `nearbyClass_zero` records that `ψ_f = 0` when `f = 0`.
* **Proposition 7.4** holds for every residue chart `c₀` of `X`; (7.9), (7.10) are stated on adapted charts.
* **Corollary 7.7.** A closed point is an immersion `x : pt → S`, and the costalk is `costalk hS x ψ = D_k (x^* (D_S ψ))`.
* **The check for `f = x^r`** is proved for every `m = r h`, by a direct computation, not through Proposition 7.4. Its `μ_r` is the cover
  of `1` with the inverse deck action; that its class is that of `μ_r` with the standard action, which the text notes, is not stated.
  The normalization into branches `x = ξ z^h` with the action `(ξ, z) ↦ (ζ^h ξ, ζ⁻¹ z)`, and the remark that `r ∣ N`, are not
  formalized: the boundary is computed directly from `C_m ≅ {y^r = t} × W_m`.
* **Remark 7.6** (the analogy with the Wang sequence) is not formalized; no statement depends on it.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section7

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open Classical AlgebraicGeometry CategoryTheory FirstOrder FirstOrder.Language
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Remark815 (EE EE_value CC_mem CC_complex)
open MotivicDuality.Section2.Labelled (𝕌 VFU)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3

section Statements

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) {d : ℕ} [hXd : SmoothOfRelativeDimension d X.toC]

/-- (7.1): the cover `U_m → U` is étale and finite, so its source is smooth of dimension `d` and proper over `U`. The inverse deck
action is `kummerPointsEquiv_action`. -/
theorem eq_7_1 (m : ℕ+) :
    Etale (cyclicMap hX f m).hom ∧ IsFinite (cyclicMap hX f m).hom ∧
      (⟨cyclicCover hX f m, cyclicMap hX f m⟩ : Rel (nearbyOpen hX f)).IsSmoothProper d :=
  ⟨cyclicMap_etale hX f m, cyclicMap_isFinite hX f m, cyclicCover_isSmoothProper hX f m⟩

omit hXd in
/-- (7.3): on a residue chart of `S` adapted to affine coordinates of `X`, the part over `S` of `T_X(j_! β_m)` is the class of
`C_m = {(x, w) : x ∈ X(𝒪), res x ∈ S, w ≠ 0, f(x) = t w^m}`, labelled by `res x`. -/
theorem eq_7_3 (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a)
    (m : ℕ+) (c₀ : ResidueChart X) :
    KVF.relabel (Morphism.id _) (c₀.restrict (nearbyPair hX f).i (nearbyPair hX f).trivial_S) c (cyclicTube hX f c₀ m) =
      KVF.cls (cyclicTubeSet hX f a c hc m) :=
  cyclicTube_eq hX f a c hc m c₀

/-- (7.8): `Vol_{log,S}(C_m) = a^d P ψ_f` for `m` divisible by `N`, for every residue chart of `X`. -/
theorem eq_7_8 : ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ+, N ∣ (m : ℕ) → ∀ c₀ : ResidueChart X,
    volLog (c₀.restrict (nearbyPair hX f).i (nearbyPair hX f).trivial_S) (cyclicTube hX f c₀ m) =
      CoeffAlg.a Lunit ^ d • CoeffAlg.P Lunit • RefinedModule.of Lunit (nearbyClass hX f) :=
  proposition_7_4 hX f

include hXd in
/-- (1.10), the main integration calculation of the introduction: for sufficiently divisible `m`, `∂_{X,S}(β_m) = ψ_f` and
`Λ_F(β_m) = P ψ_f`; and `Λ(β_m) = (1 - 𝕃) ψ_f`. -/
theorem intro_boundary : ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ+, N ∣ (m : ℕ) →
    (nearbyPair hX f).boundary (beta hX f m) = nearbyClass hX f ∧
      (nearbyPair hX f).boundaryF (RefinedModule.of Lunit (beta hX f m)) =
        CoeffAlg.P Lunit • RefinedModule.of Lunit (nearbyClass hX f) ∧
      (nearbyPair hX f).ordinaryBoundary (beta hX f m) = (1 - (Lunit : Rloc)) • nearbyClass hX f := by
  obtain ⟨N, hN, h⟩ := proposition_7_5 (d := d) hX f
  exact ⟨N, hN, fun m hm => ⟨(h m hm).2.1, (h m hm).1, (h m hm).2.2⟩⟩

/-- (1.4), Theorem 1.1: `D_S ψ_f = 𝕃^{1-d} ψ_f` in `R_S`. -/
theorem intro_main (hC : EquivariantCompactification) :
    relDuality (nearbyPair hX f).trivial_S (nearbyClass hX f) = (↑(Lunit ^ (1 - (d : ℤ))) : Rloc) • nearbyClass hX f :=
  (theorem_1_1 hX f hC).1

/-- **Corollary 7.7** (7.13): at a closed point `x` of `S`, `D_k ψ_{f,x} = 𝕃^{1-d} i_x^! ψ_f`; and if `S → pt` is proper,
`D_k (p_! ψ_f) = 𝕃^{1-d} p_! ψ_f`. -/
theorem corollary_7_7 (hC : EquivariantCompactification) :
    (∀ (x : Morphism pt (nearbyZero hX f)) [IsImmersion x.hom],
      relDuality pt_trivial (RS.restrict x (nearbyClass hX f)) =
        (↑(Lunit ^ (1 - (d : ℤ))) : Rloc) • costalk (nearbyPair hX f).trivial_S x (nearbyClass hX f)) ∧
    (∀ (p : Morphism (nearbyZero hX f) pt) [IsProper p.hom],
      relDuality pt_trivial (RS.push p (nearbyClass hX f)) =
        (↑(Lunit ^ (1 - (d : ℤ))) : Rloc) • RS.push p (nearbyClass hX f)) :=
  ⟨fun x _ => relDuality_stalk_of_eigen _ _ _ (theorem_1_1 hX f hC).1 x,
    fun p _ => relDuality_push_of_eigen _ _ _ (theorem_1_1 hX f hC).1 p⟩

end Statements

section Constant

attribute [local instance] chartAlgebra

variable {X : Object} (hX : TrivialAction X)

/-- On a variety where `f` vanishes identically the nearby class is zero: the tube `{rv f(x) = rv t}` is empty. (The other constant
case, `f` a nonzero constant, has `S = ∅`.) -/
theorem nearbyClass_zero : nearbyClass hX (0 : Γ(X.scheme, ⊤)) = 0 := by
  have hcls : KVF.cls (nearbyTube hX 0 stdCoords (stdNearbyChart hX 0) (stdNearbyChart_cover hX 0)) = 0 := by
    funext j
    apply KLabelledVF.cls_eq_zero_of_carrier_empty
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨x, hx, _, hrv, _⟩ := (nearbyTube_mem_iff hX 0 stdCoords (stdNearbyChart hX 0) (stdNearbyChart_cover hX 0) j z).mp hz
    rw [nearbyFunctionValue_eq_chartFunction, stdCoords.aeval_coords, AlgHom.comp_apply, chartFunction_spec, map_zero,
      map_zero] at hrv
    have h0 : DiamondIntegral.Section2.rv 𝕌 twistUniformizer = DiamondIntegral.Section2.rv 𝕌 (0 : VFU) := by
      rw [← hrv]
      rfl
    exact DiamondIntegral.Section8.Remark815.rvt_ne_zero ambient
      ((congrArg Subtype.val h0).trans ((CanonicalRV.encodedRv_zero_iff 0).mpr rfl))
  rw [nearbyClass, hcls, map_zero, map_zero]

end Constant

/-- **Lemma 7.1** in the ambient model: all nonzero elements of positive valuation have the same type over `ℂ`, also with a tuple of
residue-field elements as extra arguments. -/
theorem lemma_7_1 {n : ℕ} (U : Set (Fin (n + 1) → 𝕌)) (hU : CCs.Definable LRV U)
    {τ τ' : VFU} (hτ0 : τ ≠ 0) (hτ0' : τ' ≠ 0) (hτ : 1 < Values.vfValueHom τ) (hτ' : 1 < Values.vfValueHom τ')
    (ys : Fin n → 𝕌) (hys : ∀ j, iRV (ys j))
    (hres : ∀ j, ys j = iRVZero ∨ Values.vrv (⟨ys j, hys j⟩ : CanonicalRV.RVSort 𝕌) = 1) :
    (Fin.cons τ.val ys : Fin (n + 1) → 𝕌) ∈ U ↔ (Fin.cons τ'.val ys : Fin (n + 1) → 𝕌) ∈ U := by
  have hC : ∀ c ∈ CCs, ∃ h : iVF c, (⟨c, h⟩ : VFU) ∈ EE ambient := by
    rintro _ ⟨c, rfl⟩
    exact ⟨(ambientComplexFieldHom ambient.e c).property, CC_mem ambient _ (CC_complex ambient c) _⟩
  exact positive_type (EE ambient) (EE_value ambient) ambient.hc hC U hU hτ0 hτ0' hτ hτ' ys hys hres

end MotivicDuality.Section7
