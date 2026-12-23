import MotivicDualitySection7.CyclicCover
import MotivicDualitySection7.TubeFamily
import MotivicDualitySection4.UnitBall

/-! # The cyclic and thickened tubes -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section7

open Classical AlgebraicGeometry CategoryTheory
open FirstOrder FirstOrder.Language
open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open MotivicDuality.Section3 MotivicDuality.Section4
open DiamondIntegral.Section2 (rv vfValue)
open DiamondIntegral.Section3 DiamondIntegral.Section5 EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section6 (mixedValues_preimage_definable rv_eq_iff_value_close)
open DiamondIntegral.Section8.Closed (ambient ValueGroup)
open DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.Milnor (tN_mem)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4

open private nearbyTubeCentres_constructible nearbyTubeLabelPoint_closedImage
  nearbyTubeCentres_subset nearbyFunctionValue_eq_global from MotivicDualitySection2.NearbyTube
open private leadingTermMap from MotivicDualitySection2.ResidueCharts

/-- The integral chart coordinates of a tube point: all but the last field coordinate. -/
abbrev tubeBaseTuple {n : ℕ} (z : (rawMixedSpace (M := 𝕌) (n + 1) 0).Carrier) :
    (rawMixedSpace (M := 𝕌) n 0).Carrier :=
  (z.1 ∘ Fin.castSucc, z.2)

private theorem tubeEquation_definable {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (m : ℕ+) (thick : Bool) :
    GammaGroundDefinable ambient.hc S_base (rawMixedSpace (M := 𝕌) (n + 1) 0)
      {z | z.1 (Fin.last n) ≠ 0 ∧
        if thick then rv 𝕌 (MvPolynomial.aeval (tubeBaseTuple z).1 p : VFU) =
          rv 𝕌 (twistUniformizer * z.1 (Fin.last n) ^ (m : ℕ))
        else (MvPolynomial.aeval (tubeBaseTuple z).1 p : VFU) =
          twistUniformizer * z.1 (Fin.last n) ^ (m : ℕ)} := by
  let k : Fin (n + 1) ⊕ Fin 0 := .inl (Fin.last n)
  let g : Fin n → Fin (n + 1) ⊕ Fin 0 := fun i => .inl i.castSucc
  let M : MvPolynomial (Fin 2) ℂ := .X 0 * .X 1 ^ (m : ℕ)
  let F : ChartCode (n + 1) → ChartCode 2 := fun u =>
    Sum.elim (![twistUniformizer.val, u k]) Fin.elim0
  have hCC : CCs ⊆ S_base.real := DiamondIntegral.Section8.Remark815.CC_sub_real ambient
  have hF : S_base.real.DefinableMap LRV F := by
    intro i
    rcases i with i | i
    · fin_cases i
      · exact LRV.definableFun_const _ (tN_mem ambient)
      · exact Set.DefinableFun.proj LRV
    · exact i.elim0
  have hl : S_base.real.DefinableFun LRV (polyCode g p) := (polyCode_definableFun g p).mono hCC
  have hr : S_base.real.DefinableFun LRV (fun u => polyCode Sum.inl M (F u)) :=
    Set.DefinableFun.comp hF ((polyCode_definableFun Sum.inl M).mono hCC)
  have hn : S_base.real.Definable LRV {u : ChartCode (n + 1) | u k ≠ (0 : VFU).val} :=
    ((Set.DefinableFun.proj (A := S_base.real) LRV (i := k)).ofPred_eq
      (LRV.definableFun_const _ (hCC (DiamondIntegral.Section8.Remark815.CC_zero ambient)))).compl
  have hleft (z : (rawMixedSpace (M := 𝕌) (n + 1) 0).Carrier) :
      polyCode g p (mixedValues z) = (MvPolynomial.aeval (tubeBaseTuple z).1 p : VFU).val :=
    polyCode_eq g p _ _ (fun _ => rfl)
  have hright (z : (rawMixedSpace (M := 𝕌) (n + 1) 0).Carrier) :
      polyCode Sum.inl M (F (mixedValues z)) =
        (twistUniformizer * z.1 (Fin.last n) ^ (m : ℕ)).val := by
    rw [polyCode_eq Sum.inl M _ (![twistUniformizer, z.1 (Fin.last n)])]
    · simp [M]
    · intro i
      fin_cases i <;> rfl
  cases thick
  · apply (GammaGroundDefinable.of_real
      (mixedValues_preimage_definable _ (hn.inter (hl.ofPred_eq hr)))).congr
    intro z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
      hleft, hright, Bool.false_eq_true, ↓reduceIte]
    change (z.1 (Fin.last n)).val ≠ (0 : VFU).val ∧ _ ↔ _
    simp only [ne_eq, Subtype.val_inj]
  · apply (GammaGroundDefinable.of_real (mixedValues_preimage_definable _
      (hn.inter ((rvFun_definableFun hl).ofPred_eq (rvFun_definableFun hr))))).congr
    intro z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
      hleft, hright, ↓reduceIte]
    change (z.1 (Fin.last n)).val ≠ (0 : VFU).val ∧ _ ↔ _
    simp only [ne_eq, Subtype.val_inj]
    refine and_congr Iff.rfl ?_
    change (rv 𝕌 (MvPolynomial.aeval (tubeBaseTuple z).1 p : VFU)).val =
      (rv 𝕌 (twistUniformizer * z.1 (Fin.last n) ^ (m : ℕ))).val ↔ _
    exact Subtype.val_inj

section Sets

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a)
variable (m : ℕ+)

private abbrev tubeReductionDomain (j : c.pres.index) :=
  a.integralReductionPoints (nearbyTubeChart hX f a c hc j) (nearbyTubeCentres hX f c j)
    (nearbyTubeCentres_constructible hX f c j)

private def tubeDomain (thick : Bool) (j : c.pres.index) :
    GammaGroundDefSet ambient.hc S_base
      (rawMixedSpace (M := 𝕌) (a.n (nearbyTubeChart hX f a c hc j) + 1) 0) :=
  ⟨_, ((tubeReductionDomain hX f a c hc j).definable.preimage
      (universalMixedCoordinateMap S_base.real Fin.castSucc id)).inter
      (tubeEquation_definable (chartFunction f a (nearbyTubeChart hX f a c hc j)) m thick)⟩

private theorem tubeDomain_mem_iff (thick : Bool) (j : c.pres.index)
    (z : (rawMixedSpace (M := 𝕌) (a.n (nearbyTubeChart hX f a c hc j) + 1) 0).Carrier) :
    z ∈ (tubeDomain hX f a c hc m thick j).carrier ↔
      ∃ (x : X.Points 𝒪U) (hx : a.InChart (nearbyTubeChart hX f a c hc j) x),
        x.closedImage ∈ nearbyTubeCentres hX f c j ∧ z.1 (Fin.last _) ≠ 0 ∧
        (if thick then rv 𝕌 (nearbyFunctionValue f a _ x hx : VFU) =
          rv 𝕌 (twistUniformizer * z.1 (Fin.last _) ^ (m : ℕ))
        else (nearbyFunctionValue f a _ x hx : VFU) =
          twistUniformizer * z.1 (Fin.last _) ^ (m : ℕ)) ∧
        (a.integralPointsEquiv _ ⟨x, hx⟩).val = tubeBaseTuple z := by
  let i := nearbyTubeChart hX f a c hc j
  change tubeBaseTuple z ∈ (tubeReductionDomain hX f a c hc j).carrier ∧ _ ↔ _
  have he (x : {x : X.Points 𝒪U // a.InChart i x})
      (hx : (a.integralPointsEquiv i x).val = tubeBaseTuple z) :
      (MvPolynomial.aeval (tubeBaseTuple z).1 (chartFunction f a i) : VFU) =
        (nearbyFunctionValue f a i x.val x.property : VFU) := by
    rw [← hx, a.integralPointsEquiv_coords, aeval_coe_𝒪U,
      nearbyFunctionValue_eq_chartFunction]
  constructor
  · rintro ⟨⟨hz, hcentre⟩, hw, hf⟩
    let x := (a.integralPointsEquiv i).symm ⟨tubeBaseTuple z, hz⟩
    have hx : (a.integralPointsEquiv i x).val = tubeBaseTuple z :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    exact ⟨x.val, x.property, hcentre, hw, he x hx ▸ hf, hx⟩
  · rintro ⟨x, hx, hcentre, hw, hf, hz⟩
    refine ⟨?_, hw, (he ⟨x, hx⟩ hz).symm ▸ hf⟩
    rw [← hz]
    exact (a.integralPointsEquiv_mem_integralReductionPoints i _ _ ⟨x, hx⟩).mpr hcentre

private def tubeRawLabel (thick : Bool) (j : c.pres.index) :
    GammaGroundMap (tubeDomain hX f a c hc m thick j)
      (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) (c.dim j))) :=
  let D := tubeDomain hX f a c hc m thick j
  let π := nativeMixedCoordinateMap D Fin.castSucc (id : Fin 0 → Fin 0)
  let P := nearbyTubePolynomials hX f a c hc j
  let p := nativeVFPolynomialMap _
    (fun l => MvPolynomial.map (ambientComplexFieldHom ambient.e) (P l))
    (fun l k => DiamondIntegral.Section8.Milnor.fN_coeff_mem ambient (P l) k)
  (leadingTermMap _).comp (p.comp π)

private theorem tubeRawLabel_apply (thick : Bool) (j : c.pres.index)
    (z : tubeDomain hX f a c hc m thick j) :
    (tubeRawLabel hX f a c hc m thick j z).val = fun l =>
      rv 𝕌 (MvPolynomial.aeval (tubeBaseTuple z.val).1 (nearbyTubePolynomials hX f a c hc j l)) := by
  funext l
  change rv 𝕌 (MvPolynomial.eval (tubeBaseTuple z.val).1
      (MvPolynomial.map (ambientComplexFieldHom ambient.e) (nearbyTubePolynomials hX f a c hc j l))) = _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  rfl

private theorem tubeRawLabel_mem (thick : Bool) (j : c.pres.index)
    (z : tubeDomain hX f a c hc m thick j) :
    (tubeRawLabel hX f a c hc m thick j z).val ∈ (c.labels j).carrier := by
  obtain ⟨x, hx, hcentre, _, _, hz⟩ :=
    (tubeDomain_mem_iff hX f a c hc m thick j z.val).mp z.property
  let P := nearbyTubePolynomials hX f a c hc j
  let w := labelSpacePoint (fun l => MvPolynomial.aeval (a.coords _ x hx) (P l))
  have hu (l : Fin (c.dim j)) : IsUnit (labelSpaceCoords w l) := by
    simpa only [w, labelSpaceCoords_point] using nearbyTube_label_isUnit hX f a c hc j x hx hcentre l
  have hl := (mem_resPoints_iff_closedImage (c.image j) (c.image_constructible j)
    (c.image_subset_torusLocus j) w hu).mpr
      (nearbyTubeLabelPoint_closedImage hX f a c hc j x hx hcentre)
  rw [tubeRawLabel_apply, ← hz, a.integralPointsEquiv_coords]
  simp only [aeval_coe_𝒪U]
  simpa only [w, labelSpaceCoords_point, ResidueChart.labels] using hl

private def tubeSet (thick : Bool) : SVF (nearbyZero hX f) c where
  piece j :=
    ⟨⟨a.n (nearbyTubeChart hX f a c hc j) + 1, 0, tubeDomain hX f a c hc m thick j,
        fun _ => Set.toFinite _⟩,
      (tubeRawLabel hX f a c hc m thick j).corestrict (tubeRawLabel_mem hX f a c hc m thick j)⟩

/-- The cyclic tube, with the normalized Kummer coordinate after the integral chart coordinates. -/
def cyclicTubeSet : SVF (nearbyZero hX f) c :=
  tubeSet hX f a c hc m false

/-- A cyclic tube tuple represents an integral point in the residue piece and a nonzero normalized root. -/
theorem cyclicTubeSet_mem_iff (j : c.pres.index)
    (z : (rawMixedSpace (M := 𝕌) (a.n (nearbyTubeChart hX f a c hc j) + 1) 0).Carrier) :
    z ∈ ((cyclicTubeSet hX f a c hc m).piece j).A.domain.carrier ↔
      ∃ (x : X.Points 𝒪U) (hx : a.InChart (nearbyTubeChart hX f a c hc j) x),
        x.closedImage ∈ nearbyTubeCentres hX f c j ∧ z.1 (Fin.last _) ≠ 0 ∧
        (nearbyFunctionValue f a _ x hx : VFU) = twistUniformizer * z.1 (Fin.last _) ^ (m : ℕ) ∧
        (a.integralPointsEquiv _ ⟨x, hx⟩).val = tubeBaseTuple z :=
  tubeDomain_mem_iff hX f a c hc m false j z

/-- The cyclic tube label depends only on the integral chart coordinates. -/
theorem cyclicTubeSet_label (j : c.pres.index) (z : ((cyclicTubeSet hX f a c hc m).piece j).A.domain) :
    (((cyclicTubeSet hX f a c hc m).piece j).h z).val =
      fun l => rv 𝕌 (MvPolynomial.aeval (tubeBaseTuple z.val).1 (nearbyTubePolynomials hX f a c hc j l)) :=
  tubeRawLabel_apply hX f a c hc m false j z

/-- The thickened tube uses the leading term of the normalized Kummer equation. -/
def thickTubeSet : SVF (nearbyZero hX f) c :=
  tubeSet hX f a c hc m true

/-- A thickened tube tuple satisfies the Kummer equation on leading terms. -/
theorem thickTubeSet_mem_iff (j : c.pres.index)
    (z : (rawMixedSpace (M := 𝕌) (a.n (nearbyTubeChart hX f a c hc j) + 1) 0).Carrier) :
    z ∈ ((thickTubeSet hX f a c hc m).piece j).A.domain.carrier ↔
      ∃ (x : X.Points 𝒪U) (hx : a.InChart (nearbyTubeChart hX f a c hc j) x),
        x.closedImage ∈ nearbyTubeCentres hX f c j ∧ z.1 (Fin.last _) ≠ 0 ∧
        rv 𝕌 (nearbyFunctionValue f a _ x hx : VFU) =
          rv 𝕌 (twistUniformizer * z.1 (Fin.last _) ^ (m : ℕ)) ∧
        (a.integralPointsEquiv _ ⟨x, hx⟩).val = tubeBaseTuple z :=
  tubeDomain_mem_iff hX f a c hc m true j z

/-- The thickened tube has the same residue label as the integral chart coordinates. -/
theorem thickTubeSet_label (j : c.pres.index) (z : ((thickTubeSet hX f a c hc m).piece j).A.domain) :
    (((thickTubeSet hX f a c hc m).piece j).h z).val =
      fun l => rv 𝕌 (MvPolynomial.aeval (tubeBaseTuple z.val).1 (nearbyTubePolynomials hX f a c hc j l)) :=
  tubeRawLabel_apply hX f a c hc m true j z

end Sets

open private nearbyFunctionRestriction from MotivicDualitySection2.NearbyTube
open private affinePointEval affinePointEval_spec from MotivicDualitySection2.TwistedPoints

section CyclicChart

attribute [local instance] chartAlgebra

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (i : Fin a.m)

private abbrev cyclicBaseOpen : X.scheme.Opens :=
  X.scheme.basicOpen (nearbyFunctionRestriction f a i)

private theorem cyclicBaseOpen_eq :
    cyclicBaseOpen f a i = a.U i ⊓ X.scheme.basicOpen f :=
  X.scheme.basicOpen_res f (homOfLE (le_top : a.U i ≤ ⊤)).op

private theorem cyclicBaseAffine : IsAffineOpen (cyclicBaseOpen f a i) :=
  (a.affine i).basicOpen _

private abbrev cyclicBaseObject : Object :=
  haveI _cyclicAmbientReduced : IsReduced X.scheme := X.reduced
  invariantImmersedObject X (cyclicBaseAffine f a i).fromSpec (hX.invariant _)

private def cyclicBaseInclusion : Morphism (cyclicBaseObject hX f a i) X :=
  haveI _cyclicAmbientReduced : IsReduced X.scheme := X.reduced
  invariantImmersedInclusion X (cyclicBaseAffine f a i).fromSpec (hX.invariant _)

private instance cyclicBaseInclusion_open : IsOpenImmersion (cyclicBaseInclusion hX f a i).hom :=
  inferInstanceAs (IsOpenImmersion (cyclicBaseAffine f a i).fromSpec)

private theorem cyclicOpen_range :
    Set.range (nearbyPair hX f).j.hom = (X.scheme.basicOpen f : Set X.scheme) := by
  rw [(nearbyPair hX f).range_j]
  change (Set.range (nearbyZeroInclusion hX f).hom)ᶜ = _
  rw [nearbyZeroInclusion_range, compl_compl]

private theorem cyclicBaseInclusion_range :
    Set.range (cyclicBaseInclusion hX f a i).hom = (cyclicBaseOpen f a i : Set X.scheme) :=
  (cyclicBaseAffine f a i).range_fromSpec

private theorem cyclicBaseInclusion_range_le :
    Set.range (cyclicBaseInclusion hX f a i).hom ⊆ Set.range (nearbyPair hX f).j.hom := by
  rw [cyclicBaseInclusion_range, cyclicOpen_range, cyclicBaseOpen_eq]
  exact inf_le_right

private def cyclicBaseMap : Morphism (cyclicBaseObject hX f a i) (nearbyOpen hX f) where
  hom := IsOpenImmersion.lift (nearbyPair hX f).j.hom (cyclicBaseInclusion hX f a i).hom
    (cyclicBaseInclusion_range_le hX f a i)
  overC := by
    rw [← (nearbyPair hX f).j.overC, IsOpenImmersion.lift_fac_assoc,
      (cyclicBaseInclusion hX f a i).overC]
  equivariant η := by
    rw [((nearbyPair hX f).trivial_U) η, (hX.of_mono (cyclicBaseInclusion hX f a i)) η]
    simp

private theorem cyclicBaseMap_comp :
    (nearbyPair hX f).j.comp (cyclicBaseMap hX f a i) = cyclicBaseInclusion hX f a i :=
  morphism_ext (IsOpenImmersion.lift_fac _ _ _)

private abbrev cyclicBaseRestriction :
    Γ(X.scheme, a.U i) ⟶ Γ(X.scheme, cyclicBaseOpen f a i) :=
  X.scheme.presheaf.map (homOfLE (X.scheme.basicOpen_le (nearbyFunctionRestriction f a i))).op

private def cyclicBasePolynomial :
    MvPolynomial (Fin (a.n i + 1)) ℂ →ₐ[ℂ] Γ(X.scheme, cyclicBaseOpen f a i) :=
  haveI _cyclicBaseLocalization : IsLocalization.Away (nearbyFunctionRestriction f a i)
      Γ(X.scheme, cyclicBaseOpen f a i) := (a.affine i).isLocalization_basicOpen _
  MvPolynomial.aeval (Fin.snoc (fun k => cyclicBaseRestriction f a i (a.coord i k))
    (IsLocalization.Away.invSelf (nearbyFunctionRestriction f a i)))

private theorem cyclicBasePolynomial_surj : Function.Surjective (cyclicBasePolynomial f a i) := by
  have _cyclicBaseLocalization : IsLocalization.Away (nearbyFunctionRestriction f a i)
      Γ(X.scheme, cyclicBaseOpen f a i) := (a.affine i).isLocalization_basicOpen _
  let g := nearbyFunctionRestriction f a i
  let r := cyclicBaseRestriction f a i
  let P := cyclicBasePolynomial f a i
  have hr : r.hom.comp (chartToC X (a.U i)).hom = (chartToC X (cyclicBaseOpen f a i)).hom := by
    change ((chartToC X (a.U i)) ≫ r).hom = _
    dsimp only [chartToC, r, cyclicBaseRestriction]
    rw [Category.assoc, Scheme.Hom.appLE_map]
  let R : Γ(X.scheme, a.U i) →ₐ[ℂ] Γ(X.scheme, cyclicBaseOpen f a i) :=
    ⟨r.hom, RingHom.congr_fun hr⟩
  have hcomp : P.comp (MvPolynomial.rename (Fin.castSucc : Fin (a.n i) → Fin (a.n i + 1))) =
      R.comp (a.polynomialMap i) := by
    ext k
    simp [P, R, cyclicBasePolynomial, AffineCoordinates.polynomialMap, r]
  intro b
  obtain ⟨n, s, hs⟩ := IsLocalization.Away.surj g b
  obtain ⟨p, hp⟩ := a.polynomialMap_surjective i s
  let u : Γ(X.scheme, cyclicBaseOpen f a i) := IsLocalization.Away.invSelf g
  have hu : (algebraMap Γ(X.scheme, a.U i) Γ(X.scheme, cyclicBaseOpen f a i) g) ^ n * u ^ n = 1 := by
    rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
  refine ⟨MvPolynomial.rename Fin.castSucc p * MvPolynomial.X (Fin.last _) ^ n, ?_⟩
  change P _ = b
  have hlast : P (MvPolynomial.X (Fin.last _)) = u := by
    simp [P, cyclicBasePolynomial, u, g]
  rw [map_mul, map_pow, ← AlgHom.comp_apply, hcomp, AlgHom.comp_apply, hp, hlast]
  change (algebraMap Γ(X.scheme, a.U i) Γ(X.scheme, cyclicBaseOpen f a i) s) * u ^ n = b
  rw [← hs, mul_assoc, hu, mul_one]

private def cyclicBaseEmbedding :
    Morphism (cyclicBaseObject hX f a i) (labelSpace (a.n i + 1)) where
  hom := Spec.map (CommRingCat.ofHom (cyclicBasePolynomial f a i).toRingHom)
  overC := by
    change Spec.map (CommRingCat.ofHom (cyclicBasePolynomial f a i).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin (a.n i + 1)) ℂ))) =
      (cyclicBaseAffine f a i).fromSpec ≫ X.toC
    rw [← chartToC_spec X (cyclicBaseAffine f a i), ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact (cyclicBasePolynomial f a i).comp_algebraMap
  equivariant η := by
    rw [(hX.of_mono (cyclicBaseInclusion hX f a i)) η, labelSpace_trivial _ η]
    simp

/-- The principal open in an ambient chart is embedded by adjoining the inverse of the function. -/
private abbrev cyclicBaseChart : Chart (nearbyOpen hX f) where
  U := cyclicBaseObject hX f a i
  u := cyclicBaseMap hX f a i
  n := a.n i + 1
  q := fun _ => 0
  f := cyclicBaseEmbedding hX f a i
  closed := IsClosedImmersion.spec_of_surjective _ (cyclicBasePolynomial_surj f a i)

private theorem cyclicBaseChart_unique_iff (x : (nearbyOpen hX f).Points VFU) :
    (∃! y : (cyclicBaseChart hX f a i).U.Points VFU, y.map (cyclicBaseChart hX f a i).u = x) ↔
      a.InChart i (x.map (nearbyPair hX f).j) := by
  have hmap (y : (cyclicBaseChart hX f a i).U.Points VFU) :
      (y.map (cyclicBaseChart hX f a i).u).map (nearbyPair hX f).j =
        y.map (cyclicBaseInclusion hX f a i) := by
    rw [Object.Points.map_comp]
    exact congrArg y.map (cyclicBaseMap_comp hX f a i)
  rw [a.inChart_iff_closedImage]
  constructor
  · rintro ⟨y, hy, _⟩
    have hr : (x.map (nearbyPair hX f).j).closedImage ∈ Set.range (cyclicBaseInclusion hX f a i).hom :=
      ⟨y.closedImage, congrArg Object.Points.closedImage ((hmap y).symm.trans (congrArg
        (fun p => p.map (nearbyPair hX f).j) hy))⟩
    rw [cyclicBaseInclusion_range, cyclicBaseOpen_eq] at hr
    exact hr.1
  · intro hx
    have hy : (x.map (nearbyPair hX f).j).closedImage ∈ Set.range (cyclicBaseInclusion hX f a i).hom := by
      rw [cyclicBaseInclusion_range, cyclicBaseOpen_eq]
      exact ⟨hx, cyclicOpen_range hX f ▸ Set.mem_range_self x.closedImage⟩
    obtain ⟨y, hy, hu⟩ := existsUnique_lift_immersion (cyclicBaseInclusion hX f a i)
      (x.map (nearbyPair hX f).j) hy
    refine ⟨y, points_map_injective (nearbyPair hX f).j ((hmap y).trans hy), fun y' hy' => hu y' ?_⟩
    exact (hmap y').symm.trans (congrArg (fun p => p.map (nearbyPair hX f).j) hy')

private theorem frame_cyclicBaseChart (y : (cyclicBaseChart hX f a i).U.Points VFU)
    (hx : a.InChart i ((y.map (cyclicBaseChart hX f a i).u).map (nearbyPair hX f).j))
    (k : Fin (a.n i)) :
    frame (cyclicBaseChart hX f a i).f y k.castSucc =
      a.coords i ((y.map (cyclicBaseChart hX f a i).u).map (nearbyPair hX f).j) hx k := by
  let x := (y.map (cyclicBaseChart hX f a i).u).map (nearbyPair hX f).j
  have hcomp : x = y.map (cyclicBaseInclusion hX f a i) := by
    dsimp only [x]
    rw [Object.Points.map_comp]
    exact congrArg y.map (cyclicBaseMap_comp hX f a i)
  let e : Γ(X.scheme, cyclicBaseOpen f a i) →ₐ[ℂ] VFU :=
    specOverAlgHom y.hom (by
      change y.hom ≫ Spec.map (chartToC X (cyclicBaseOpen f a i)) = _
      rw [chartToC_spec X (cyclicBaseAffine f a i)]
      exact y.overC)
  have he := specOverAlgHom_map y.hom (show y.hom ≫ Spec.map (chartToC X (cyclicBaseOpen f a i)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ VFU)) from
    by rw [chartToC_spec X (cyclicBaseAffine f a i)]; exact y.overC)
  change Spec.map (CommRingCat.ofHom e.toRingHom) = y.hom at he
  let r := cyclicBaseRestriction f a i
  have hr : Spec.map r ≫ (a.affine i).fromSpec = (cyclicBaseAffine f a i).fromSpec :=
    (a.affine i).map_fromSpec (cyclicBaseAffine f a i) _
  have heval : (a.eval i x hx).toRingHom = e.toRingHom.comp r.hom := by
    apply CommRingCat.hom_ext_iff.mp
    apply Spec.map_injective
    apply (cancel_mono (a.affine i).fromSpec).mp
    change Spec.map (CommRingCat.ofHom (a.eval i x hx).toRingHom) ≫ (a.affine i).fromSpec =
      Spec.map (r ≫ CommRingCat.ofHom e.toRingHom) ≫ (a.affine i).fromSpec
    rw [a.eval_spec, Spec.map_comp, Category.assoc, hr, he, hcomp]
    rfl
  have hpoint : affinePointEval (fun _ : Fin (a.n i + 1) => 0) (y.map (cyclicBaseChart hX f a i).f) =
      e.comp (cyclicBasePolynomial f a i) := by
    apply specMapAlgHom_injective
    change Spec.map (CommRingCat.ofHom (affinePointEval _ (y.map (cyclicBaseChart hX f a i).f)).toRingHom) =
      Spec.map (CommRingCat.ofHom (e.comp (cyclicBasePolynomial f a i)).toRingHom)
    rw [affinePointEval_spec, specMapAlgHom_comp, he]
    rfl
  change tPow 0 * (affinePointEval _ (y.map (cyclicBaseChart hX f a i).f)) (MvPolynomial.X k.castSucc) =
    a.eval i x hx (a.coord i k)
  have hk : cyclicBasePolynomial f a i (MvPolynomial.X k.castSucc) = r (a.coord i k) := by
    simp [cyclicBasePolynomial, r]
  rw [tPow_zero, one_mul, hpoint, AlgHom.comp_apply, hk]
  exact (RingHom.congr_fun heval (a.coord i k)).symm

end CyclicChart

section Transport

open scoped BigOperators

attribute [local instance] ImmersedPresentation.finite

variable {X S Y : Object}

/-- Residue coordinates of a point on a chart piece. -/
private abbrev tubeResidueLabel (c : ResidueChart S) (j : c.pres.index)
    (b : (c.pres.piece j).Points KU) : Fin (c.dim j) → RV0U :=
  resRV (labelSpaceCoords (b.map (c.emb j)))

private theorem tubeRelabelResidue (c d : ResidueChart S) (j : c.pres.index) (k : d.pres.index)
    (b : (c.pres.piece j).Points KU) (z : (d.pres.piece k).Points KU)
    (hb : b.map (c.pres.inclusion j) = z.map (d.pres.inclusion k)) :
    ∃ h : tubeResidueLabel c j b ∈
        (ResidueChart.relabelDomain (.ofMorphism (.id S)) c d j k).carrier,
      (ResidueChart.relabelLabels (.ofMorphism (.id S)) c d j k ⟨_, h⟩).val = tubeResidueLabel d k z := by
  let g := PiecewiseMorphism.ofMorphism (Morphism.id S)
  have hbz : (b.map (c.pres.inclusion j)).map (Morphism.id S) = z.map (d.pres.inclusion k) := by
    rwa [Object.Points.map_id]
  obtain ⟨v, ⟨hv1, hv2⟩, _⟩ := existsUnique_pullbackPoint (c.pres.inclusion j) (g.inclusion PUnit.unit) b
    (b.map (c.pres.inclusion j)) (Object.Points.map_id _).symm
  obtain ⟨u, ⟨hu1, hu2⟩, _⟩ := existsUnique_pullbackPoint
    ((g.map PUnit.unit).comp (pullbackSnd (c.pres.inclusion j) (g.inclusion PUnit.unit)))
    (d.pres.inclusion k) v z (by
      rw [← hbz, ← hv2]
      exact (Object.Points.map_comp _ _ _).symm)
  let p := ResidueChart.relabelMap g c d j k
  have h1 : u.map (p.inclusion PUnit.unit) = b.map (c.emb j) := by
    change u.map ((c.emb j).comp ((pullbackFst (c.pres.inclusion j) (g.inclusion PUnit.unit)).comp
      (pullbackFst ((g.map PUnit.unit).comp (pullbackSnd (c.pres.inclusion j) (g.inclusion PUnit.unit)))
        (d.pres.inclusion k)))) = _
    rw [← Object.Points.map_comp, ← Object.Points.map_comp, hu1, hv1]
  have h2 : u.map (p.map PUnit.unit) = z.map (d.emb k) := by
    change u.map ((d.emb k).comp (pullbackSnd ((g.map PUnit.unit).comp
      (pullbackSnd (c.pres.inclusion j) (g.inclusion PUnit.unit))) (d.pres.inclusion k))) = _
    rw [← Object.Points.map_comp, hu2]
  have hmem : resRV (labelSpaceCoords (u.map (p.inclusion PUnit.unit))) ∈
      (ResidueChart.relabelDomain g c d j k).carrier := by
    refine (resRV_mem_resPoints_iff _ _ _ _ ?_).mpr (p.contained PUnit.unit ⟨u.closedImage, rfl⟩)
    rw [h1]
    exact IsLabel.coords_ne_zero c j b
  have hmap := resMap_resRV _ _ (d.image_constructible k) (d.image_subset_torusLocus k)
    p (ResidueChart.relabelMap_mem g c d j k) PUnit.unit u hmem
  rw [h2] at hmap
  have key (a : Fin (c.dim j) → RV0U)
      (ha : resRV (labelSpaceCoords (u.map (p.inclusion PUnit.unit))) = a) :
      ∃ h : a ∈ (ResidueChart.relabelDomain g c d j k).carrier,
        (ResidueChart.relabelLabels g c d j k ⟨a, h⟩).val = tubeResidueLabel d k z := by
    subst a
    exact ⟨hmem, hmap⟩
  exact key _ (by rw [h1])

private theorem tubeRelabelResidueLift (c d : ResidueChart S) (j : c.pres.index) (k : d.pres.index)
    (b : (c.pres.piece j).Points KU)
    (h : tubeResidueLabel c j b ∈ (ResidueChart.relabelDomain (.ofMorphism (.id S)) c d j k).carrier) :
    ∃ z : (d.pres.piece k).Points KU, z.map (d.pres.inclusion k) = b.map (c.pres.inclusion j) := by
  let g := PiecewiseMorphism.ofMorphism (Morphism.id S)
  have hb := (resRV_mem_resPoints_iff _ _ _ _ (IsLabel.coords_ne_zero c j b)).mp h
  obtain ⟨v, z, hv, _, hz⟩ := (ResidueChart.relabelMap_graph g c d j k _ _).mp ⟨hb, rfl⟩
  let tubeLabelImmersion := c.emb_immersion j
  obtain rfl : v = b.closedImage := (c.emb j).hom.isEmbedding.injective hv
  have he : (c.pres.inclusion j).hom b.closedImage = (d.pres.inclusion k).hom z := by
    rw [PiecewiseMorphism.pointMap_ofMorphism] at hz
    exact hz
  let tubeResidueImmersion := d.pres.immersion k
  obtain ⟨z', hz', _⟩ := existsUnique_lift_immersion (d.pres.inclusion k) (b.map (c.pres.inclusion j)) ⟨z, he.symm⟩
  exact ⟨z', hz'⟩

private def tubeRestrictionPart (i : Morphism S X) [tubeRestrictImmersion : IsImmersion i.hom] (p : Morphism Y X)
    (hX : TrivialAction X) (hS : TrivialAction S) (c₀ : ResidueChart X)
    (k : (c₀.restrict i hS).pres.index) :
    TwistedSet Y ((c₀.restrict i hS).labels k).toGammaGroundDefSet :=
  ((baseSet hX c₀ (c₀.restrictParent i hS k)).pullback p).relabel (c₀.restrictLabelMap i hS k)

open private ResidueChart.restrictLabelPiecewise ResidueChart.restrictLabelPiecewise_mem
  from MotivicDualitySection2.BaseClasses

private theorem tubeRestrictionPart_mem (i : Morphism S X) [tubeRestrictImmersion : IsImmersion i.hom] (p : Morphism Y X)
    (hX : TrivialAction X) (hS : TrivialAction S) (c₀ : ResidueChart X)
    (k : (c₀.restrict i hS).pres.index) (y : Y.Points VFU) (ρ : Fin ((c₀.restrict i hS).dim k) → RV0U) :
    (y, ρ) ∈ (tubeRestrictionPart i p hX hS c₀ k).graph ↔
      ∃ (x : X.Points 𝒪U) (z : ((c₀.restrict i hS).pres.piece k).Points KU),
        x.baseChange ambientIntegralInclusion = y.map p ∧
        (z.map ((c₀.restrict i hS).pres.inclusion k)).map i = reduceLocalPoint x ∧
        ρ = tubeResidueLabel (c₀.restrict i hS) k z := by
  let d := c₀.restrict i hS
  let l := c₀.restrictParent i hS k
  let q := c₀.restrictToParent i hS k
  have hq (z : (d.pres.piece k).Points KU) :
      (z.map q).map (c₀.pres.inclusion l) = (z.map (d.pres.inclusion k)).map i := by
    rw [Object.Points.map_comp, Object.Points.map_comp]
    exact congrArg z.map (Section3.morphism_ext (c₀.restrictToParent_fac i hS k))
  have hm (z : (d.pres.piece k).Points KU) :
      tubeResidueLabel c₀ l (z.map q) ∈ (resPoints (c₀.restrictLabelLocus i hS k) (c₀.restrictLabelLocus_constructible i hS k)
        ((c₀.restrictLabelLocus_subset i hS k).trans (c₀.image_subset_torusLocus l))).carrier := by
    refine (resRV_mem_resPoints_iff _ _ _ _ (IsLabel.coords_ne_zero c₀ l (z.map q))).mpr ?_
    exact ⟨z.closedImage, rfl⟩
  have hl (z : (d.pres.piece k).Points KU) :
      (c₀.restrictLabelMap i hS k ⟨_, hm z⟩).val = tubeResidueLabel d k z :=
    resMap_resRV _ _ _ _ (ResidueChart.restrictLabelPiecewise c₀ i hS k)
      (ResidueChart.restrictLabelPiecewise_mem c₀ i hS k) PUnit.unit z (hm z)
  constructor
  · rintro ⟨⟨ρ₀, hρ₀⟩, ⟨x, hx, hlabel⟩, he⟩
    obtain ⟨z₀, hz₀⟩ := hlabel.exists_parent_point i hS hρ₀
    let j := i.comp (d.pres.inclusion k)
    let tubePieceImmersion := d.pres.immersion k
    let tubeCentreImmersion : IsImmersion j.hom := Morphism.comp_immersion _ _
    have hz' : (reduceLocalPoint x).closedImage ∈ Set.range j.hom := by
      rw [reduceLocalPoint_closedImage]
      exact ⟨z₀, hz₀⟩
    obtain ⟨z, hz, _⟩ := existsUnique_lift_immersion j (reduceLocalPoint x) hz'
    rw [← Object.Points.map_comp] at hz
    have h₀ : ρ₀ = tubeResidueLabel c₀ l (z.map q) :=
      hlabel.unique ⟨z.map q, (hq z).trans hz, rfl⟩
    subst ρ₀
    exact ⟨x, z, hx, hz, he.symm.trans (hl z)⟩
  · rintro ⟨x, z, hx, hz, rfl⟩
    exact ⟨⟨_, hm z⟩, ⟨x, hx, z.map q, (hq z).trans hz, rfl⟩, hl z⟩

private def tubeTransferPart (i : Morphism S X) [tubeRestrictImmersion : IsImmersion i.hom] (p : Morphism Y X)
    (hX : TrivialAction X) (hS : TrivialAction S) (c₀ : ResidueChart X) (c : ResidueChart S)
    (j : c.pres.index) (k : (c₀.restrict i hS).pres.index) :
    TwistedSet Y (c.labels j).toGammaGroundDefSet :=
  (tubeRestrictionPart i p hX hS c₀ k).relabel
    (ResidueChart.relabelLabels (.ofMorphism (.id S)) (c₀.restrict i hS) c k j)

private theorem tubeTransferPart_mem (i : Morphism S X) [tubeRestrictImmersion : IsImmersion i.hom] (p : Morphism Y X)
    (hX : TrivialAction X) (hS : TrivialAction S) (c₀ : ResidueChart X) (c : ResidueChart S)
    (j : c.pres.index) (k : (c₀.restrict i hS).pres.index)
    (y : Y.Points VFU) (ρ : Fin (c.dim j) → RV0U) :
    (y, ρ) ∈ (tubeTransferPart i p hX hS c₀ c j k).graph ↔
      ∃ (x : X.Points 𝒪U) (z : (c.pres.piece j).Points KU),
        x.baseChange ambientIntegralInclusion = y.map p ∧
        (z.map (c.pres.inclusion j)).map i = reduceLocalPoint x ∧
        ρ = tubeResidueLabel c j z ∧
        (z.map (c.pres.inclusion j)).closedImage ∈ Set.range ((c₀.restrict i hS).pres.inclusion k).hom := by
  let d := c₀.restrict i hS
  let g := PiecewiseMorphism.ofMorphism (Morphism.id S)
  change (y, ρ) ∈ ((tubeRestrictionPart i p hX hS c₀ k).relabel
    (ResidueChart.relabelLabels g d c k j)).graph ↔ _
  rw [TwistedSet.mem_relabel_iff]
  constructor
  · rintro ⟨⟨σ, hσ⟩, h, he⟩
    obtain ⟨x, b, hx, hb, rfl⟩ := (tubeRestrictionPart_mem i p hX hS c₀ k y σ).mp h
    obtain ⟨z, hz⟩ := tubeRelabelResidueLift d c k j b hσ
    obtain ⟨_, hmap⟩ := tubeRelabelResidue d c k j b z hz.symm
    exact ⟨x, z, hx, (congrArg (Object.Points.map · i) hz).trans hb,
      he.symm.trans hmap, ⟨b.closedImage, (congrArg Object.Points.closedImage hz).symm⟩⟩
  · rintro ⟨x, z, hx, hz, rfl, hk⟩
    let tubePartImmersion := d.pres.immersion k
    obtain ⟨b, hb, _⟩ := existsUnique_lift_immersion (d.pres.inclusion k) (z.map (c.pres.inclusion j)) hk
    obtain ⟨hσ, hmap⟩ := tubeRelabelResidue d c k j b z hb
    exact ⟨⟨_, hσ⟩, (tubeRestrictionPart_mem i p hX hS c₀ k y _).mpr
      ⟨x, b, hx, (congrArg (Object.Points.map · i) hb).trans hz, rfl⟩, hmap⟩

private def tubeTwistedSet (i : Morphism S X) [tubeRestrictImmersion : IsImmersion i.hom] (p : Morphism Y X)
    (hX : TrivialAction X) (hS : TrivialAction S) (c₀ : ResidueChart X) (c : ResidueChart S)
    (j : c.pres.index) : TwistedSet Y (c.labels j).toGammaGroundDefSet where
  graph := {a | ∃ (x : X.Points 𝒪U) (z : (c.pres.piece j).Points KU),
    x.baseChange ambientIntegralInclusion = a.1.map p ∧
    (z.map (c.pres.inclusion j)).map i = reduceLocalPoint x ∧ a.2 = tubeResidueLabel c j z}
  functional := by
    rintro y ρ σ ⟨x, z, hx, hz, rfl⟩ ⟨x', z', hx', hz', rfl⟩
    obtain rfl := integralExtension_unique (hx.trans hx'.symm)
    let tubeCentreImmersion := c.pres.immersion j
    obtain rfl : z = z' := points_map_injective (c.pres.inclusion j)
      (points_map_injective i (hz.trans hz'.symm))
    rfl
  mem_label := by
    rintro y ρ ⟨x, z, hx, hz, rfl⟩
    exact (resRV_mem_resPoints_iff _ _ _ _ (IsLabel.coords_ne_zero c j z)).mpr ⟨z.closedImage, rfl⟩
  tame C := by
    have h : ({a | ∃ (x : X.Points 𝒪U) (z : (c.pres.piece j).Points KU),
        x.baseChange ambientIntegralInclusion = a.1.map p ∧
        (z.map (c.pres.inclusion j)).map i = reduceLocalPoint x ∧ a.2 = tubeResidueLabel c j z} : PointSet Y _) =
        ⋃ k, (tubeTransferPart i p hX hS c₀ c j k).graph := by
      ext ⟨y, ρ⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, tubeTransferPart_mem]
      constructor
      · rintro ⟨x, z, hx, hz, rfl⟩
        obtain ⟨k, hk, _⟩ := ((c₀.restrict i hS).pres.partition (z.map (c.pres.inclusion j)).closedImage).mp trivial
        exact ⟨k, x, z, hx, hz, rfl, hk⟩
      · rintro ⟨k, x, z, hx, hz, rfl, _⟩
        exact ⟨x, z, hx, hz, rfl⟩
    rw [h]
    change GDef (framed C.f (pull C.u (⋃ k, (tubeTransferPart i p hX hS c₀ c j k).graph)))
    have hpull : pull C.u (⋃ k, (tubeTransferPart i p hX hS c₀ c j k).graph) =
        ⋃ k, pull C.u (tubeTransferPart i p hX hS c₀ c j k).graph := by
      ext ⟨y, ρ⟩
      simp only [mem_pull, Set.mem_iUnion]
    rw [hpull, framed_iUnion]
    exact GammaGroundDefinable.iUnion (fun k => (tubeTransferPart i p hX hS c₀ c j k).tame C)

private theorem cls_tubeTwistedSet (i : Morphism S X) [tubeRestrictImmersion : IsImmersion i.hom] (p : Morphism Y X)
    (hX : TrivialAction X) (hS : TrivialAction S) (c₀ : ResidueChart X) (c : ResidueChart S)
    (j : c.pres.index) :
    (tubeTwistedSet i p hX hS c₀ c j).cls =
      KVF.relabel (Morphism.id S) (c₀.restrict i hS) c
        (KVF.restrictLabel i c₀ hS (relTwist hX c₀ (K0.cls ⟨Y, p⟩))) j := by
  change _ = ∑ k, KLabelledVF.partialRelabel (ResidueChart.relabelLabels (.ofMorphism (.id S)) _ c k j)
    (KLabelledVF.partialRelabel (c₀.restrictLabelMap i hS k)
      (relTwist hX c₀ (K0.cls ⟨Y, p⟩) (c₀.restrictParent i hS k)))
  simp only [relTwist_cls, ← TwistedSet.cls_relabel]
  change (tubeTwistedSet i p hX hS c₀ c j).cls = ∑ k, (tubeTransferPart i p hX hS c₀ c j k).cls
  refine TwistedSet.cls_partition _ _ (fun k => ?_) ?_
  · rintro ⟨y, ρ⟩ h
    obtain ⟨x, z, hx, hz, rfl, _⟩ := (tubeTransferPart_mem i p hX hS c₀ c j k y ρ).mp h
    exact ⟨x, z, hx, hz, rfl⟩
  · rintro ⟨y, ρ⟩ ⟨x, z, hx, hz, rfl⟩
    have hp := ((c₀.restrict i hS).pres.partition (z.map (c.pres.inclusion j)).closedImage).mp trivial
    obtain ⟨k, hk, hu⟩ := hp
    refine ⟨k, (tubeTransferPart_mem i p hX hS c₀ c j k y _).mpr ⟨x, z, hx, hz, rfl, hk⟩, ?_⟩
    intro k' hk'
    obtain ⟨x', z', hx', hz', _, hpiece'⟩ := (tubeTransferPart_mem i p hX hS c₀ c j k' y _).mp hk'
    obtain rfl := integralExtension_unique (hx.trans hx'.symm)
    let tubeCentreImmersion := c.pres.immersion j
    obtain rfl : z' = z := points_map_injective (c.pres.inclusion j)
      (points_map_injective i (hz'.trans hz.symm))
    exact hu k' hpiece'

end Transport

section KummerPoints

open scoped AlgebraicGeometry

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))

private theorem nearbyGenericValue (a : AffineCoordinates X) (i : Fin a.m)
    (x : X.Points 𝒪U) (hx : a.InChart i x) :
    (((x.baseChange ambientIntegralInclusion).hom.appTop ≫ (Scheme.ΓSpecIso (.of VFU)).hom) f) =
      (nearbyFunctionValue f a i x hx : VFU) := by
  rw [nearbyFunctionValue_eq_global]
  change (((Spec.map (CommRingCat.ofHom ambientIntegralInclusion.toRingHom) ≫ x.hom).appTop ≫ _)
    f) = _
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc]
  rfl

private theorem nearbyKummerValue (a : AffineCoordinates X) (i : Fin a.m)
    (x : X.Points 𝒪U) (hx : a.InChart i x) (u : (nearbyOpen hX f).Points VFU)
    (hu : u.map (nearbyPair hX f).j = x.baseChange ambientIntegralInclusion) :
    kummerFunctionValue ((nearbyPair hX f).j.hom.appTop f) u =
      (nearbyFunctionValue f a i x hx : VFU) := by
  rw [← nearbyGenericValue f a i x hx, ← hu]
  change (u.hom.appTop ≫ (Scheme.ΓSpecIso (.of VFU)).hom) ((nearbyPair hX f).j.hom.appTop f) =
    ((u.hom ≫ (nearbyPair hX f).j.hom).appTop ≫ (Scheme.ΓSpecIso (.of VFU)).hom) f
  rw [Scheme.Hom.comp_appTop, Category.assoc]
  rfl

private theorem nearbyOpenPoint_iff (a : AffineCoordinates X) (i : Fin a.m)
    (x : X.Points 𝒪U) (hx : a.InChart i x) :
    (∃! u : (nearbyOpen hX f).Points VFU,
      u.map (nearbyPair hX f).j = x.baseChange ambientIntegralInclusion) ↔
      (nearbyFunctionValue f a i x hx : VFU) ≠ 0 := by
  let y := x.baseChange ambientIntegralInclusion
  have hbasic : y.closedImage ∈ Set.range (nearbyPair hX f).j.hom ↔
      (nearbyFunctionValue f a i x hx : VFU) ≠ 0 := by
    rw [(nearbyPair hX f).range_j]
    change y.closedImage ∈ (Set.range (nearbyZeroInclusion hX f).hom)ᶜ ↔ _
    rw [nearbyZeroInclusion_range, compl_compl]
    change IsLocalRing.closedPoint VFU ∈ y.hom ⁻¹ᵁ X.scheme.basicOpen f ↔ _
    rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine', PrimeSpectrum.mem_basicOpen]
    change ((y.hom.appTop ≫ (Scheme.ΓSpecIso (.of VFU)).hom) f) ∉
      IsLocalRing.maximalIdeal VFU ↔ _
    rw [nearbyGenericValue, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  constructor
  · rintro ⟨u, hu, _⟩
    exact hbasic.mp ⟨u.closedImage, (congrArg Object.Points.closedImage hu)⟩
  · intro h
    exact existsUnique_lift_immersion (nearbyPair hX f).j y (hbasic.mpr h)

private theorem nearbyKummerRootInv (m : ℕ+) :
    tPow (-(1 : ℚ) / (m : ℚ)) = (tRoot m)⁻¹ := by
  rw [neg_div, tPow_neg]
  rfl

private theorem nearbyKummerRescalePow (m : ℕ+) (z : VFU) :
    twistUniformizer * (tPow (-(1 : ℚ) / (m : ℚ)) * z) ^ (m : ℕ) = z ^ (m : ℕ) := by
  rw [nearbyKummerRootInv, mul_pow, inv_pow, tRoot_pow, ← mul_assoc,
    mul_inv_cancel₀ twistUniformizer_ne_zero, one_mul]

private theorem nearbyKummerRescaleCancel (m : ℕ+) (w : VFU) :
    tPow (-(1 : ℚ) / (m : ℚ)) * (tRoot m * w) = w := by
  rw [nearbyKummerRootInv, ← mul_assoc, inv_mul_cancel₀ (show tRoot m ≠ 0 from tPow_ne_zero _), one_mul]

private theorem nearbyCyclicPoint_iff (a : AffineCoordinates X) (i : Fin a.m)
    (x : X.Points 𝒪U) (hx : a.InChart i x) (m : ℕ+) (w : VFU) :
    (∃ y : (cyclicCover hX f m).Points VFU,
      y.map ((nearbyPair hX f).j.comp (cyclicMap hX f m)) =
        x.baseChange ambientIntegralInclusion ∧
      tPow (-(1 : ℚ) / (m : ℚ)) *
        (kummerPointsEquiv (nearbyPair hX f).trivial_U _ (nearbyUnit hX f) m y).val.2 = w) ↔
      w ≠ 0 ∧ (nearbyFunctionValue f a i x hx : VFU) = twistUniformizer * w ^ (m : ℕ) := by
  let T := nearbyPair hX f
  let e : (cyclicCover hX f m).Points VFU ≃ _ :=
    kummerPointsEquiv T.trivial_U (T.j.hom.appTop f) (nearbyUnit hX f) m
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hu : (e y).val.1.map T.j = x.baseChange ambientIntegralInclusion :=
      (Object.Points.map_comp y (cyclicMap hX f m) T.j).trans hy
    have hvalue : (e y).val.2 ^ (m : ℕ) = (nearbyFunctionValue f a i x hx : VFU) :=
      (e y).property.trans (nearbyKummerValue hX f a i x hx _ hu)
    have hu' : (nearbyFunctionValue f a i x hx : VFU) ≠ 0 :=
      (nearbyOpenPoint_iff hX f a i x hx).mp
        ⟨(e y).val.1, hu, fun v hv => points_map_injective T.j (hv.trans hu.symm)⟩
    change tPow (-(1 : ℚ) / (m : ℚ)) * (e y).val.2 ≠ 0 ∧
      (nearbyFunctionValue f a i x hx : VFU) =
        twistUniformizer * (tPow (-(1 : ℚ) / (m : ℚ)) * (e y).val.2) ^ (m : ℕ)
    refine ⟨mul_ne_zero (tPow_ne_zero _) ?_, by rw [nearbyKummerRescalePow, hvalue]⟩
    intro hz
    exact hu' (hvalue.symm.trans (by rw [hz, zero_pow m.ne_zero]))
  · rintro ⟨hw, hval⟩
    have hfu : (nearbyFunctionValue f a i x hx : VFU) ≠ 0 :=
      hval.symm ▸ mul_ne_zero twistUniformizer_ne_zero (pow_ne_zero _ hw)
    obtain ⟨u, hu, _⟩ := (nearbyOpenPoint_iff hX f a i x hx).mpr hfu
    let p : {p : (nearbyOpen hX f).Points VFU × VFU //
        p.2 ^ (m : ℕ) = kummerFunctionValue (T.j.hom.appTop f) p.1} :=
      ⟨(u, tRoot m * w), by
        rw [mul_pow, tRoot_pow, nearbyKummerValue hX f a i x hx u hu, hval]⟩
    refine ⟨e.symm p, ?_, ?_⟩
    · rw [← Object.Points.map_comp]
      change (e (e.symm p)).val.1.map T.j = _
      rw [e.apply_symm_apply]
      exact hu
    · change tPow (-(1 : ℚ) / (m : ℚ)) * (e (e.symm p)).val.2 = _
      rw [e.apply_symm_apply]
      exact nearbyKummerRescaleCancel m w

end KummerPoints

section Comparison

set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 1200000

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))
  (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f))
  (hc : c.cover = nearbyZeroCoordinates hX f a) (m : ℕ+)
  (c₀ : ResidueChart X) (j : c.pres.index)

local notation "I" => nearbyTubeChart hX f a c hc j
local notation "J" => (nearbyPair hX f).j
local notation "S₀" => (nearbyPair hX f).i
local notation "G" => (J).hom.appTop f
local notation "H" => (nearbyPair hX f).trivial_U
local notation "P" => (J).comp (cyclicMap hX f m)
local notation "E" => kummerPointsEquiv (R := VFU) H G (nearbyUnit hX f) m
local notation "T" => tubeTwistedSet S₀ P hX (nearbyPair hX f).trivial_S c₀ c j
local notation "A" => (cyclicTubeSet hX f a c hc m).piece j

private theorem cyclicTubeLabelAtCentre (x : X.Points 𝒪U) (hx : a.InChart I x)
    (hcentre : x.closedImage ∈ nearbyTubeCentres hX f c j)
    (b : (c.pres.piece j).Points KU)
    (hb : (b.map (c.pres.inclusion j)).map S₀ = reduceLocalPoint x)
    (z : (A).A.domain)
    (hz : (a.integralPointsEquiv I ⟨x, hx⟩).val = tubeBaseTuple z.val) :
    ((A).h z).val = tubeResidueLabel c j b := by
  obtain ⟨b', hb', he⟩ := nearbyTube_label_residue hX f a c hc j x hx hcentre
  let tubePieceImmersion := c.pres.immersion j
  have hbEq : b' = b := points_map_injective (c.pres.inclusion j)
    (points_map_injective S₀ (hb'.trans hb.symm))
  subst b'
  let l : Fin (c.dim j) → 𝒪U := fun k => MvPolynomial.aeval (a.coords I x hx)
    (nearbyTubePolynomials hX f a c hc j k)
  have hcoord : labelSpaceCoords (b.map (c.emb j)) = fun k => IsLocalRing.residue 𝒪U (l k) := by
    rw [← he]
    change labelSpaceCoords ((labelSpacePoint l).baseChange (IsScalarTower.toAlgHom ℂ 𝒪U KU)) = _
    rw [labelSpaceCoords_baseChange, labelSpaceCoords_point]
    rfl
  rw [cyclicTubeSet_label, ← hz, a.integralPointsEquiv_coords, tubeResidueLabel, hcoord,
    resRV_residue l (nearbyTube_label_isUnit hX f a c hc j x hx hcentre)]
  funext k
  rw [aeval_coe_𝒪U]

variable (B : Chart (nearbyOpen hX f)) (hB : ∀ i, B.q i = 0)
  (β : Fin (a.n I) → Fin B.n)

local notation "C" => kummerChart H G (nearbyUnit hX f) m B hB
local notation "C₁" => kummerChartBase H G (nearbyUnit hX f) m B hB

private abbrev cyclicFrameIndex : Fin (a.n I + 1) → Fin (B.n + 1) :=
  Fin.snoc (fun k => (β k).castSucc) (Fin.last B.n)

private abbrev cyclicFrameTuple (p : (C).U.Points VFU) : Mix (a.n I + 1) 0 :=
  (frame (C).f p ∘ cyclicFrameIndex hX f a c hc j B β, Fin.elim0)

variable (hframe : ∀ (y : B.U.Points VFU) (hx : a.InChart I ((y.map B.u).map J)) (k : Fin (a.n I)),
    frame B.f y (β k) = a.coords I ((y.map B.u).map J) hx k)

include hframe in
private theorem cyclicFrame_coords (p : (C).U.Points VFU) (x : X.Points 𝒪U)
    (hx : a.InChart I x) (hp : x.baseChange ambientIntegralInclusion = (p.map (C).u).map P) :
    (a.integralPointsEquiv I ⟨x, hx⟩).val = tubeBaseTuple (cyclicFrameTuple hX f a c hc m j B hB β p) := by
  have hb : ((p.map C₁).map B.u).map J = x.baseChange ambientIntegralInclusion := by
    rw [kummerChart_comm, Object.Points.map_comp]
    exact hp.symm
  have hh : a.InChart I (((p.map C₁).map B.u).map J) := hb.symm ▸
    a.inChart_baseChange I x hx ambientIntegralInclusion
  apply Prod.ext
  · rw [a.integralPointsEquiv_coords]
    funext k
    change ((a.coords I x hx k : 𝒪U) : VFU) =
      frame (C).f p (cyclicFrameIndex hX f a c hc j B β k.castSucc)
    rw [cyclicFrameIndex, Fin.snoc_castSucc, frame_kummerChart H G (nearbyUnit hX f) m B hB p (p.map C₁) rfl,
      Fin.snoc_castSucc, hframe (p.map C₁) hh]
    revert hh
    rw [hb]
    intro h
    exact (congrFun (a.coords_baseChange I x hx ambientIntegralInclusion) k).symm
  · exact Subsingleton.elim _ _

private theorem cyclicFrame_root (p : (C).U.Points VFU) :
    (cyclicFrameTuple hX f a c hc m j B hB β p).1 (Fin.last (a.n I)) =
      tPow (-(1 : ℚ) / (m : ℚ)) * (E (p.map (C).u)).val.2 := by
  change frame (C).f p (cyclicFrameIndex hX f a c hc j B β (Fin.last _)) = _
  rw [cyclicFrameIndex, Fin.snoc_last, frame_kummerChart H G (nearbyUnit hX f) m B hB p (p.map C₁) rfl,
    Fin.snoc_last]

include hframe in
private theorem cyclicFrame_mem (p : (C).U.Points VFU) (ρ : Fin (c.dim j) → RV0U)
    (hp : (p.map (C).u, ρ) ∈ (T).graph) :
    ∃ h : cyclicFrameTuple hX f a c hc m j B hB β p ∈ (A).A.domain.carrier,
      ((A).h ⟨_, h⟩).val = ρ := by
  obtain ⟨x, b, hx, hb, rfl⟩ := hp
  have hcentre : x.closedImage ∈ nearbyTubeCentres hX f c j := by
    refine ⟨b.closedImage, ?_⟩
    exact (congrArg Object.Points.closedImage hb).trans (reduceLocalPoint_closedImage x)
  have hxi : a.InChart I x := (a.inChart_iff_closedImage _ _).mpr
    (nearbyTubeCentres_subset hX f a c hc j hcentre)
  have hcoords := cyclicFrame_coords hX f a c hc m j B hB β hframe p x hxi hx
  obtain ⟨hn, heq⟩ := (nearbyCyclicPoint_iff hX f a I x hxi m
    ((cyclicFrameTuple hX f a c hc m j B hB β p).1 (Fin.last (a.n I)))).mp
      ⟨p.map (C).u, hx.symm, (cyclicFrame_root hX f a c hc m j B hB β p).symm⟩
  have h : cyclicFrameTuple hX f a c hc m j B hB β p ∈ (A).A.domain.carrier :=
    (cyclicTubeSet_mem_iff hX f a c hc m j _).mpr ⟨x, hxi, hcentre, hn, heq, hcoords⟩
  exact ⟨h, cyclicTubeLabelAtCentre hX f a c hc m j x hxi hcentre b hb ⟨_, h⟩ hcoords⟩

variable (hcover : ∀ u : (nearbyOpen hX f).Points VFU,
    a.InChart I (u.map J) → ∃! y : B.U.Points VFU, y.map B.u = u)

include hcover in
private theorem cyclicFrame_covers (y : (cyclicCover hX f m).Points VFU) (ρ : Fin (c.dim j) → RV0U)
    (hy : (y, ρ) ∈ (T).graph) : ∃! p : (C).U.Points VFU, p.map (C).u = y := by
  obtain ⟨x, b, hx, hb, _⟩ := hy
  have hcentre : x.closedImage ∈ nearbyTubeCentres hX f c j :=
    ⟨b.closedImage, (congrArg Object.Points.closedImage hb).trans (reduceLocalPoint_closedImage x)⟩
  have hxi := (a.inChart_iff_closedImage I x).mpr (nearbyTubeCentres_subset hX f a c hc j hcentre)
  apply (kummerChart_unique_iff H G (nearbyUnit hX f) m B hB y).mpr
  apply hcover
  rw [Object.Points.map_comp]
  change a.InChart I (y.map P)
  rw [← hx]
  exact a.inChart_baseChange I x hxi ambientIntegralInclusion

include hframe hcover in
private theorem cyclicFrame_surj (z : (A).A.domain) :
    ∃ p : (C).U.Points VFU, (p.map (C).u, ((A).h z).val) ∈ (T).graph ∧
      cyclicFrameTuple hX f a c hc m j B hB β p = z.val := by
  obtain ⟨x, hx, hcentre, hw, hf, hcoords⟩ := (cyclicTubeSet_mem_iff hX f a c hc m j z.val).mp z.property
  obtain ⟨b, hb, _⟩ := nearbyTube_label_residue hX f a c hc j x hx hcentre
  obtain ⟨y, hy, hroot⟩ := (nearbyCyclicPoint_iff hX f a I x hx m _).mpr ⟨hw, hf⟩
  have hrho := cyclicTubeLabelAtCentre hX f a c hc m j x hx hcentre b hb z hcoords
  have hyT : (y, ((A).h z).val) ∈ (T).graph := ⟨x, b, hy.symm, hb, hrho⟩
  obtain ⟨p, hp, _⟩ := cyclicFrame_covers hX f a c hc m c₀ j B hB hcover y ((A).h z).val hyT
  have hpt : x.baseChange ambientIntegralInclusion = (p.map (C).u).map P :=
    hy.symm.trans (congrArg (Object.Points.map · P) hp).symm
  have hcoord := (cyclicFrame_coords hX f a c hc m j B hB β hframe p x hx hpt).symm.trans hcoords
  refine ⟨p, hp ▸ hyT, Prod.ext ?_ (Subsingleton.elim _ _)⟩
  funext k
  refine Fin.lastCases ?_ (fun k => congrFun (congrArg Prod.fst hcoord) k) k
  rw [cyclicFrame_root, hp]
  exact hroot

include hframe hcover in
private theorem cyclicFrame_inj (p p' : (C).U.Points VFU) (ρ ρ' : Fin (c.dim j) → RV0U)
    (hp : (p.map (C).u, ρ) ∈ (T).graph) (hp' : (p'.map (C).u, ρ') ∈ (T).graph)
    (he : cyclicFrameTuple hX f a c hc m j B hB β p = cyclicFrameTuple hX f a c hc m j B hB β p') :
    p = p' := by
  have hpGraph := hp
  obtain ⟨x, b, hx, hb, _⟩ := hp
  obtain ⟨x', b', hx', hb', _⟩ := hp'
  have hcentre : x.closedImage ∈ nearbyTubeCentres hX f c j :=
    ⟨b.closedImage, (congrArg Object.Points.closedImage hb).trans (reduceLocalPoint_closedImage x)⟩
  have hcentre' : x'.closedImage ∈ nearbyTubeCentres hX f c j :=
    ⟨b'.closedImage, (congrArg Object.Points.closedImage hb').trans (reduceLocalPoint_closedImage x')⟩
  have hxi := (a.inChart_iff_closedImage I x).mpr (nearbyTubeCentres_subset hX f a c hc j hcentre)
  have hxi' := (a.inChart_iff_closedImage I x').mpr (nearbyTubeCentres_subset hX f a c hc j hcentre')
  have hcoords := cyclicFrame_coords hX f a c hc m j B hB β hframe p x hxi hx
  have hcoords' := cyclicFrame_coords hX f a c hc m j B hB β hframe p' x' hxi' hx'
  rw [he] at hcoords
  obtain rfl : x = x' := congrArg Subtype.val ((a.integralPointsEquiv I).injective
    (Subtype.ext (hcoords.trans hcoords'.symm)))
  have he1 : (p.map (C).u).map (cyclicMap hX f m) = (p'.map (C).u).map (cyclicMap hX f m) := by
    apply points_map_injective J
    exact (Object.Points.map_comp (p.map (C).u) (cyclicMap hX f m) J).trans
      ((hx.symm.trans hx').trans (Object.Points.map_comp (p'.map (C).u) (cyclicMap hX f m) J).symm)
  have he2 : (E (p.map (C).u)).val.2 = (E (p'.map (C).u)).val.2 := by
    have he' := congrArg (fun z : Mix (a.n I + 1) 0 => z.1 (Fin.last _)) he
    rw [cyclicFrame_root, cyclicFrame_root] at he'
    exact mul_left_cancel₀ (tPow_ne_zero _) he'
  have heU : p.map (C).u = p'.map (C).u :=
    (E).injective (Subtype.ext (Prod.ext he1 he2))
  obtain ⟨v, hv, huniq⟩ := cyclicFrame_covers hX f a c hc m c₀ j B hB hcover (p.map (C).u) ρ hpGraph
  exact (huniq p rfl).trans (huniq p' heU.symm).symm

include hB hframe hcover in
private theorem cyclicFramedClass :
    (T).cls = KLabelledVF.cls A := by
  have hC : (T).Covers (fun _ : Unit => C) := by
    intro y ρ hy
    obtain ⟨p, hp, huniq⟩ := cyclicFrame_covers hX f a c hc m c₀ j B hB hcover y ρ hy
    exact ⟨⟨(), p⟩, hp, fun ⟨(), p'⟩ hp' => by rw [huniq p' hp']⟩
  rw [(T).cls_eq_sum _ hC, Fintype.sum_unique]
  let Z := (T).obj C
  have hmem (z : Z.A.domain) :
      ∃ h : ((z.val.1 ∘ cyclicFrameIndex hX f a c hc j B β, Fin.elim0) : Mix (a.n I + 1) 0) ∈ (A).A.domain.carrier,
        ((A).h ⟨_, h⟩).val = (Z.h z).val := by
    obtain ⟨⟨p, ρ⟩, hp, hz⟩ := z.property
    have h₁ : z.val.1 = frame (C).f p := congrArg Prod.fst hz
    have h₂ : (Z.h z).val = ρ := congrArg Prod.snd hz
    rw [h₁, h₂]
    exact cyclicFrame_mem hX f a c hc m c₀ j B hB β hframe p ρ hp
  let F : GammaGroundMap Z.A.domain (A).A.domain := GammaGroundMap.ofGlobal _ _
    (universalMixedCoordinateMap S_base.real (cyclicFrameIndex hX f a c hc j B β) Fin.elim0)
    (fun z => (hmem z).choose)
  have hFval (z : Z.A.domain) :
      (F z).val = ((z.val.1 ∘ cyclicFrameIndex hX f a c hc j B β, Fin.elim0) : Mix (a.n I + 1) 0) :=
    Prod.ext rfl (Subsingleton.elim (α := Fin 0 → RV0U) _ _)
  have hF (z : Z.A.domain) : ((A).h (F z)).val = (Z.h z).val := (hmem z).choose_spec
  have he : Function.Bijective F := by
    constructor
    · intro z z' hz
      have hρ : (Z.h z).val = (Z.h z').val := by rw [← hF z, ← hF z', hz]
      obtain ⟨⟨p, ρ⟩, hp, hzp⟩ := z.property
      obtain ⟨⟨p', ρ'⟩, hp', hzp'⟩ := z'.property
      have h₁ : z.val.1 = frame (C).f p := congrArg Prod.fst hzp
      have h₁' : z'.val.1 = frame (C).f p' := congrArg Prod.fst hzp'
      have hh : cyclicFrameTuple hX f a c hc m j B hB β p =
          cyclicFrameTuple hX f a c hc m j B hB β p' := by
        have heq := congrArg Subtype.val hz
        rw [hFval, hFval, h₁, h₁'] at heq
        exact heq
      have hpp := cyclicFrame_inj hX f a c hc m c₀ j B hB β hframe hcover p p' ρ ρ' hp hp' hh
      exact Subtype.ext (Prod.ext (h₁.trans (congrArg (frame (C).f) hpp |>.trans h₁'.symm)) hρ)
    · intro z
      obtain ⟨p, hp, hz⟩ := cyclicFrame_surj hX f a c hc m c₀ j B hB β hframe hcover z
      let v : Z.A.domain := ⟨(frame (C).f p, ((A).h z).val), ⟨(p, ((A).h z).val), hp, rfl⟩⟩
      exact ⟨v, Subtype.ext ((hFval v).trans hz)⟩
  exact KLabelledVF.cls_iso ⟨⟨F, he⟩, fun z => Subtype.ext (hF z)⟩

end Comparison

section CyclicClass

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))
  (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f))
  (hc : c.cover = nearbyZeroCoordinates hX f a) (m : ℕ+)

/-- The restriction of the relative twist is represented by the cyclic tube with normalized root coordinate. -/
theorem cyclicTube_eq (c₀ : ResidueChart X) :
    KVF.relabel (Morphism.id _) (c₀.restrict (nearbyPair hX f).i (nearbyPair hX f).trivial_S) c (cyclicTube hX f c₀ m) =
      KVF.cls (cyclicTubeSet hX f a c hc m) := by
  funext j
  change KVF.relabel (Morphism.id _) (c₀.restrict (nearbyPair hX f).i (nearbyPair hX f).trivial_S) c
    (KVF.restrictLabel (nearbyPair hX f).i c₀ (nearbyPair hX f).trivial_S
      (relTwist hX c₀ (K0.cls ⟨cyclicCover hX f m, (nearbyPair hX f).j.comp (cyclicMap hX f m)⟩))) j = _
  rw [← cls_tubeTwistedSet]
  let i := nearbyTubeChart hX f a c hc j
  exact cyclicFramedClass hX f a c hc m c₀ j (cyclicBaseChart hX f a i) (fun _ => rfl)
    Fin.castSucc (frame_cyclicBaseChart hX f a i)
    (fun u => (cyclicBaseChart_unique_iff hX f a i u).mpr)

/-- The refined volume of the cyclic twist is the refined volume of its normalized tube. -/
theorem volLog_cyclicTube (c₀ : ResidueChart X) :
    volLog (c₀.restrict (nearbyPair hX f).i (nearbyPair hX f).trivial_S) (cyclicTube hX f c₀ m) =
      volLog c (KVF.cls (cyclicTubeSet hX f a c hc m)) := by
  rw [← cyclicTube_eq hX f a c hc m c₀, volLog_chart]

end CyclicClass

section PrincipalUnits

open SpecialTransformations.Section7

private theorem principalUnit_iff_residue_one {u : VFU} :
    1 < Values.vfValueHom (u - 1) ↔
      ∃ v : 𝒪U, (v : VFU) = u ∧ IsLocalRing.residue 𝒪U v = 1 := by
  have hclose := rv_eq_iff_value_close (M := 𝕌) (a := u) (b := 1) one_ne_zero
  change rv 𝕌 u = rv 𝕌 1 ↔ Values.vfValueHom 1 < Values.vfValueHom (u - 1) at hclose
  rw [map_one] at hclose
  rw [← hclose]
  simpa only [show ((1 : 𝒪U) : VFU) = 1 from rfl, mul_one, one_mul, map_one, eq_comm (a := u)] using
    smoothTube_scaled_nonzero_residue 1 one_ne_zero (1 : 𝒪U)
      (by rw [map_one]; exact one_ne_zero) u

private theorem principalUnit_ne_zero {q : VFU}
    (hq : 1 < Values.vfValueHom (q - 1)) : q ≠ 0 := by
  obtain ⟨x, rfl, hx⟩ := principalUnit_iff_residue_one.mp hq
  intro he
  have hz : x = 0 := Subtype.ext he
  rw [hz, map_zero] at hx
  exact zero_ne_one hx

private theorem principalUnit_pow (m : ℕ+) {q : VFU}
    (hq : 1 < Values.vfValueHom (q - 1)) : 1 < Values.vfValueHom (q ^ (m : ℕ) - 1) := by
  obtain ⟨x, rfl, hx⟩ := principalUnit_iff_residue_one.mp hq
  exact principalUnit_iff_residue_one.mpr ⟨x ^ (m : ℕ), rfl, by rw [map_pow, hx, one_pow]⟩

private theorem residue_natCast_ne_zero (m : ℕ+) :
    IsLocalRing.residue 𝒪U (m : ℕ) ≠ 0 := by
  rw [map_natCast]
  have h : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
  simpa only [map_natCast] using (map_ne_zero (algebraMap ℂ (IsLocalRing.ResidueField 𝒪U))).mpr h

/-- A principal unit has a unique principal root because the residue characteristic is zero. -/
private theorem principalUnit_pow_existsUnique (m : ℕ+) {u : VFU}
    (hu : 1 < Values.vfValueHom (u - 1)) :
    ∃! q : VFU, 1 < Values.vfValueHom (q - 1) ∧ q ^ (m : ℕ) = u := by
  let _ambientAlgClosed : IsAlgClosed VFU := VFAlgClosed.isAlgClosed_vfType
  let _ambientHenselian : HenselianLocalRing 𝒪U :=
    valuationRing_henselian (Valued.v : Valuation VFU ValueGroup)
  obtain ⟨v, rfl, hv⟩ := principalUnit_iff_residue_one.mp hu
  let p : Polynomial 𝒪U := Polynomial.X ^ (m : ℕ) - Polynomial.C v
  have hmonic : p.Monic := Polynomial.monic_X_pow_sub_C _ m.ne_zero
  have hsmall : p.eval 1 ∈ IsLocalRing.maximalIdeal 𝒪U := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp [p, hv]
  have hderiv : IsUnit (p.derivative.eval 1) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    simpa [p, Polynomial.derivative_X_pow] using residue_natCast_ne_zero m
  obtain ⟨q, hq, hclose⟩ := HenselianLocalRing.is_henselian p hmonic 1 hsmall hderiv
  have hqpow : q ^ (m : ℕ) = v := by
    simpa [Polynomial.IsRoot, p, sub_eq_zero] using hq
  have hqres : IsLocalRing.residue 𝒪U q = 1 := by
    have h := (IsLocalRing.residue_eq_zero_iff _).mpr hclose
    simpa [sub_eq_zero] using h
  refine ⟨q, ⟨principalUnit_iff_residue_one.mpr ⟨q, rfl, hqres⟩,
    congrArg Subtype.val hqpow⟩, ?_⟩
  rintro x ⟨hx, hxpow⟩
  obtain ⟨y, rfl, hy⟩ := principalUnit_iff_residue_one.mp hx
  have hpow : y ^ (m : ℕ) = q ^ (m : ℕ) := by
    rw [hqpow]
    exact Subtype.ext hxpow
  have hsum :
      IsLocalRing.residue 𝒪U (∑ i ∈ Finset.range (m : ℕ), y ^ i * q ^ ((m : ℕ) - 1 - i)) =
        IsLocalRing.residue 𝒪U (m : ℕ) := by
    simp [hy, hqres]
  have hsumne : (∑ i ∈ Finset.range (m : ℕ), y ^ i * q ^ ((m : ℕ) - 1 - i)) ≠ 0 := by
    intro h
    rw [h, map_zero] at hsum
    exact residue_natCast_ne_zero m hsum.symm
  have hzero := geom_sum₂_mul y q (m : ℕ)
  rw [hpow, sub_self] at hzero
  exact congrArg Subtype.val (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hsumne))

private theorem rv_eq_iff_principalUnit_div {a b : VFU} (hb : b ≠ 0) :
    rv 𝕌 a = rv 𝕌 b ↔ 1 < Values.vfValueHom (a / b - 1) := by
  have hmul : b * (a / b) = a := by rw [mul_comm, div_mul_cancel₀ _ hb]
  have hsub : a - b = b * (a / b - 1) := by rw [mul_sub, hmul, mul_one]
  rw [rv_eq_iff_value_close hb, hsub]
  change Values.vfValueHom b < Values.vfValueHom (b * (a / b - 1)) ↔ _
  rw [map_mul, lt_iff_not_ge, lt_iff_not_ge, mul_comm (Values.vfValueHom b)]
  nth_rw 2 [← one_mul (Values.vfValueHom b)]
  exact not_congr (DiamondIntegral.Section5.GammaQE.gammaTop_mul_le_mul_iff _ _ _ ((map_ne_zero _).mpr hb))

end PrincipalUnits

private abbrev TubeTuple (n : ℕ) := (rawMixedSpace (M := 𝕌) n 0).Carrier

private def tubeProductRelation {n : ℕ} (z : TubeTuple (n + 1))
    (p : TubeTuple 1 × TubeTuple (n + 1)) : Prop :=
  tubeBaseTuple p.2 = tubeBaseTuple z ∧ p.2.1 (Fin.last n) = z.1 (Fin.last n) * (1 + p.1.1 0)

open private realDefinable_forall from MotivicDualitySection2.VarietyPoints

private theorem tubeProductRelation_definable (n : ℕ) :
    GammaGroundDefinable ambient.hc S_base
      ((rawMixedSpace (M := 𝕌) (n + 1) 0).prod
        ((rawMixedSpace 1 0).prod (rawMixedSpace (n + 1) 0)))
      {z | tubeProductRelation z.1 z.2} := by
  let s := n + 1
  let S := rawMixedSpace (M := 𝕌) s 0
  let P := rawMixedSpace (M := 𝕌) (s + (1 + s)) 0
  let pack := (mixedAppendMap S_base.real s 0 (1 + s) 0).comp
    (Map.prodUnivMap (Map.id (DefSet.univ S S_base.real)) (mixedAppendMap S_base.real 1 0 s 0))
  let left (k : Fin s) : Fin (s + (1 + s)) := Fin.castAdd (1 + s) k
  let extra : Fin (s + (1 + s)) := Fin.natAdd s (Fin.castAdd s (0 : Fin 1))
  let right (k : Fin s) : Fin (s + (1 + s)) := Fin.natAdd s (Fin.natAdd 1 k)
  have hbase : GammaGroundDefinable ambient.hc S_base P
      {p | ∀ k : Fin n, p.1 (right k.castSucc) = p.1 (left k.castSucc)} := by
    have h (k : Fin n) := ambientPolynomial_zero_definable
      (MvPolynomial.X (right k.castSucc) - MvPolynomial.X (left k.castSucc))
    have hd (k : Fin n) : P.Definable S_base.real
        {p | p.1 (right k.castSucc) = p.1 (left k.castSucc)} := by
      simpa only [map_sub, MvPolynomial.aeval_X, sub_eq_zero] using h k
    apply GammaGroundDefinable.of_real
    exact realDefinable_forall _ hd
  have hlast : GammaGroundDefinable ambient.hc S_base P
      {p | p.1 (right (Fin.last n)) = p.1 (left (Fin.last n)) * (1 + p.1 extra)} := by
    apply GammaGroundDefinable.of_real
    convert (ambientPolynomial_zero_definable
      (MvPolynomial.X (right (Fin.last n)) -
        MvPolynomial.X (left (Fin.last n)) * (1 + MvPolynomial.X extra))) using 1
    ext p
    change _ ↔ (MvPolynomial.aeval p.1) _ = (0 : VFU)
    simp only [map_sub, map_mul, map_add, map_one, MvPolynomial.aeval_X, sub_eq_zero]
    rfl
  apply ((hbase.inter hlast).preimage pack).congr
  intro z
  change ((∀ k : Fin n,
    (Fin.append z.1.1 (Fin.append z.2.1.1 z.2.2.1)) (right k.castSucc) =
      (Fin.append z.1.1 (Fin.append z.2.1.1 z.2.2.1)) (left k.castSucc)) ∧
    (Fin.append z.1.1 (Fin.append z.2.1.1 z.2.2.1)) (right (Fin.last n)) =
      (Fin.append z.1.1 (Fin.append z.2.1.1 z.2.2.1)) (left (Fin.last n)) *
        (1 + (Fin.append z.1.1 (Fin.append z.2.1.1 z.2.2.1)) extra)) ↔
      tubeProductRelation z.1 z.2
  simp only [left, right, extra, Fin.append_left, Fin.append_right, tubeProductRelation, tubeBaseTuple]
  constructor
  · rintro ⟨h, hw⟩
    exact ⟨Prod.ext (funext h) (Subsingleton.elim _ _), hw⟩
  · rintro ⟨h, hw⟩
    exact ⟨fun k => congrFun (congrArg Prod.fst h) k, hw⟩

private abbrev TubeDomain (n : ℕ) :=
  GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)

private abbrev tubeUnitBall : VFStarObject S_base :=
  smoothTubeOpenBall 1 (gammaDefinableClosure_one S_base)

private def tubeWithLast {n : ℕ} (u : TubeTuple (n + 1)) (w : VFU) : TubeTuple (n + 1) :=
  (Fin.snoc (tubeBaseTuple u).1 w, u.2)

@[simp] private theorem tubeBaseTuple_withLast {n : ℕ} (u : TubeTuple (n + 1)) (w : VFU) :
    tubeBaseTuple (tubeWithLast u w) = tubeBaseTuple u := by
  simp [tubeBaseTuple, tubeWithLast, Function.comp_def]

@[simp] private theorem tubeWithLast_last {n : ℕ} (u : TubeTuple (n + 1)) (w : VFU) :
    (tubeWithLast u w).1 (Fin.last n) = w := by
  simp [tubeWithLast]

private theorem tubeTuple_ext {n : ℕ} {u v : TubeTuple (n + 1)}
    (hbase : tubeBaseTuple u = tubeBaseTuple v) (hlast : u.1 (Fin.last n) = v.1 (Fin.last n)) :
    u = v := by
  refine Prod.ext (funext (Fin.lastCases hlast fun k => ?_)) (Subsingleton.elim _ _)
  exact congrFun (congrArg Prod.fst hbase) k

private theorem tubePowerRatio (m : ℕ+) {F w v q : VFU} (hw : w ≠ 0)
    (hv : v = w * q) (hF : F = twistUniformizer * v ^ (m : ℕ)) :
    q ^ (m : ℕ) = F / (twistUniformizer * w ^ (m : ℕ)) := by
  apply (eq_div_iff (mul_ne_zero twistUniformizer_ne_zero (pow_ne_zero _ hw))).2
  rw [hF, hv, mul_pow]
  ac_rfl

section ProductGraph

variable {n : ℕ} (m : ℕ+) (C B : TubeDomain (n + 1))
variable (D : TubeTuple n → Prop) (F : TubeTuple n → VFU)
variable (hC : ∀ z : TubeTuple (n + 1), z ∈ C.carrier ↔
  D (tubeBaseTuple z) ∧ z.1 (Fin.last n) ≠ 0 ∧
    F (tubeBaseTuple z) = twistUniformizer * z.1 (Fin.last n) ^ (m : ℕ))
variable (hB : ∀ z : TubeTuple (n + 1), z ∈ B.carrier ↔
  D (tubeBaseTuple z) ∧ z.1 (Fin.last n) ≠ 0 ∧
    rv 𝕌 (F (tubeBaseTuple z)) = rv 𝕌 (twistUniformizer * z.1 (Fin.last n) ^ (m : ℕ)))

include m D F hC hB in
private theorem tubeProduct_existsUnique_image (z : B) :
    ∃! p : tubeUnitBall.domain.prod C, tubeProductRelation z.val p.val := by
  let w := z.val.1 (Fin.last n)
  obtain ⟨hbase, hw, hrv⟩ := (hB z.val).mp z.property
  have hden := mul_ne_zero twistUniformizer_ne_zero (pow_ne_zero (m : ℕ) hw)
  obtain ⟨q, ⟨hq, hqpow⟩, huniq⟩ :=
    principalUnit_pow_existsUnique m ((rv_eq_iff_principalUnit_div hden).mp hrv)
  let e : TubeTuple 1 := (fun _ => q - 1, Fin.elim0)
  let v := tubeWithLast z.val (w * q)
  have he : e ∈ tubeUnitBall.domain.carrier := (mem_smoothTubeOpenBall _ _ _).mpr hq
  have hqsum : 1 + e.1 0 = q := by
    change 1 + (q - 1) = q
    abel
  have hv : v ∈ C.carrier := (hC v).mpr (by
    rw [tubeBaseTuple_withLast, tubeWithLast_last]
    refine ⟨hbase, mul_ne_zero hw (principalUnit_ne_zero hq), ?_⟩
    rw [mul_pow, ← mul_assoc, hqpow, mul_div_cancel₀ _ hden])
  refine ⟨⟨(e, v), he, hv⟩, ⟨tubeBaseTuple_withLast _ _, by rw [tubeWithLast_last, hqsum]⟩, ?_⟩
  rintro p ⟨hpbase, hplast⟩
  have hpsmall : 1 < Values.vfValueHom (p.val.1.1 (0 : Fin 1)) :=
    (mem_smoothTubeOpenBall _ _ _).mp p.property.1
  have hqp : 1 < Values.vfValueHom ((1 + p.val.1.1 (0 : Fin 1)) - 1) := by
    simpa only [add_sub_cancel_left] using hpsmall
  obtain ⟨_, _, hF⟩ := (hC p.val.2).mp p.property.2
  rw [hpbase] at hF
  have hqeq : 1 + p.val.1.1 (0 : Fin 1) = q := huniq _ ⟨hqp, tubePowerRatio m hw hplast hF⟩
  apply Subtype.ext
  apply Prod.ext
  · have hf (k : Fin 1) : p.val.1.1 k = e.1 k := by
      have hk : k = 0 := Subsingleton.elim _ _
      rw [hk]
      change p.val.1.1 (0 : Fin 1) = q - 1
      rw [← hqeq, add_sub_cancel_left]
    exact Prod.ext (funext hf) (Subsingleton.elim (α := Fin 0 → RV0U) _ _)
  · apply tubeTuple_ext (hpbase.trans (tubeBaseTuple_withLast _ _).symm)
    rw [tubeWithLast_last, hplast, hqeq]

include m D F hC hB in
private theorem tubeProduct_existsUnique_preimage (p : tubeUnitBall.domain.prod C) :
    ∃! z : B, tubeProductRelation z.val p.val := by
  let v := p.val.2.1 (Fin.last n)
  let q := 1 + p.val.1.1 (0 : Fin 1)
  obtain ⟨hbase, hv, hF⟩ := (hC p.val.2).mp p.property.2
  have hpsmall : 1 < Values.vfValueHom (p.val.1.1 (0 : Fin 1)) :=
    (mem_smoothTubeOpenBall _ _ _).mp p.property.1
  have hq : 1 < Values.vfValueHom (q - 1) := by
    simpa only [q, add_sub_cancel_left] using hpsmall
  have hq0 := principalUnit_ne_zero hq
  let w := v / q
  have hw : w ≠ 0 := div_ne_zero hv hq0
  have hmul : v = w * q := (div_mul_cancel₀ _ hq0).symm
  let z := tubeWithLast p.val.2 w
  have hz : z ∈ B.carrier := (hB z).mpr (by
    rw [tubeBaseTuple_withLast, tubeWithLast_last]
    refine ⟨hbase, hw, (rv_eq_iff_principalUnit_div
      (mul_ne_zero twistUniformizer_ne_zero (pow_ne_zero _ hw))).mpr ?_⟩
    rw [← tubePowerRatio m hw hmul hF]
    exact principalUnit_pow m hq)
  refine ⟨⟨z, hz⟩, ⟨(tubeBaseTuple_withLast _ _).symm, by rw [tubeWithLast_last]; exact hmul⟩, ?_⟩
  rintro u ⟨hbase', hlast'⟩
  apply Subtype.ext
  apply tubeTuple_ext (hbase'.symm.trans (tubeBaseTuple_withLast _ _).symm)
  rw [tubeWithLast_last]
  exact mul_right_cancel₀ hq0 (hlast'.symm.trans hmul)

private def tubeProductBijection : GammaGroundBijection B (tubeUnitBall.domain.prod C) := by
  let image (z : B) := (tubeProduct_existsUnique_image m C B D F hC hB z).exists.choose
  have himage (z : B) : tubeProductRelation z.val (image z).val :=
    (tubeProduct_existsUnique_image m C B D F hC hB z).exists.choose_spec
  refine ⟨⟨image, ?_⟩, ?_⟩
  · apply (((B.prod (tubeUnitBall.domain.prod C)).definable).inter
      (tubeProductRelation_definable n)).congr
    intro z
    change ((z.1 ∈ B.carrier ∧ z.2 ∈ (tubeUnitBall.domain.prod C).carrier) ∧
      tubeProductRelation z.1 z.2) ↔ ∃ u : B, u.val = z.1 ∧ (image u).val = z.2
    constructor
    · rintro ⟨⟨hBz, hCz⟩, hrel⟩
      let u : B := ⟨z.1, hBz⟩
      let p : tubeUnitBall.domain.prod C := ⟨z.2, hCz⟩
      have hp : image u = p :=
        (tubeProduct_existsUnique_image m C B D F hC hB u).unique (himage u)
          (show tubeProductRelation u.val p.val from hrel)
      refine ⟨u, rfl, ?_⟩
      change (image u).val = p.val
      rw [hp]
    · rintro ⟨u, hu, hv⟩
      rw [← hu, ← hv]
      exact ⟨⟨u.property, (image u).property⟩, himage u⟩
  · constructor
    · intro z w heq
      change image z = image w at heq
      exact (tubeProduct_existsUnique_preimage m C B D F hC hB (image z)).unique
        (himage z) (heq.symm ▸ himage w)
    · intro p
      obtain ⟨z, hz⟩ := (tubeProduct_existsUnique_preimage m C B D F hC hB p).exists
      exact ⟨z, (tubeProduct_existsUnique_image m C B D F hC hB z).unique (himage z) hz⟩

private theorem tubeProductBijection_base (z : B) :
    tubeBaseTuple ((tubeProductBijection m C B D F hC hB).map z).val.2 = tubeBaseTuple z.val :=
  (tubeProduct_existsUnique_image m C B D F hC hB z).exists.choose_spec.1

end ProductGraph


open private vfPack vfScale_label_pack from MotivicDualitySection2.BaseClasses

section ThickTubeProduct

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a)
variable (m : ℕ+)

/-- Multiplying the last coordinate by the principal root preserves the residue label. -/
private def thickTubeProductIso :
    SVF.Iso (thickTubeSet hX f a c hc m)
      (SVF.scale c tubeUnitBall (cyclicTubeSet hX f a c hc m)) where
  piece j := by
    let C := (cyclicTubeSet hX f a c hc m).piece j
    let B := (thickTubeSet hX f a c hc m).piece j
    let i := nearbyTubeChart hX f a c hc j
    let bij := tubeProductBijection m C.A.domain B.A.domain
      (fun z => z ∈ (tubeReductionDomain hX f a c hc j).carrier)
      (fun z => MvPolynomial.aeval z.1 (chartFunction f a i))
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    refine ⟨(vfPack _ _).comp bij, ?_⟩
    intro z
    change (C.scale tubeUnitBall).h ((vfPack _ _).map (bij.map z)) = B.h z
    rw [vfScale_label_pack]
    apply Subtype.ext
    have hz : tubeBaseTuple (bij.map z).val.2 = tubeBaseTuple z.val :=
      tubeProductBijection_base _ _ _ _ _ _ _ _
    change (((cyclicTubeSet hX f a c hc m).piece j).h
      ⟨(bij.map z).val.2, (bij.map z).property.2⟩).val =
      (((thickTubeSet hX f a c hc m).piece j).h z).val
    rw [cyclicTubeSet_label, thickTubeSet_label]
    change (fun l => rv 𝕌 (MvPolynomial.aeval (tubeBaseTuple (bij.map z).val.2).1
      (nearbyTubePolynomials hX f a c hc j l))) = _
    rw [hz]

/-- The class of the thickened tube is the cyclic tube class scaled by the open unit ball. -/
theorem cls_thickTubeSet : KVF.cls (thickTubeSet hX f a c hc m) =
    KVF.smul c (vfClass (smoothTubeOpenBall 1 (gammaDefinableClosure_one S_base)))
      (KVF.cls (cyclicTubeSet hX f a c hc m)) := by
  rw [KVF.smul_cls]
  exact KVF.cls_iso (thickTubeProductIso hX f a c hc m)

/-- The open unit ball contributes the coefficient `a` to the refined volume. -/
theorem volLog_thickTubeSet : volLog c (KVF.cls (thickTubeSet hX f a c hc m)) =
    CoeffAlg.a Lunit • volLog c (KVF.cls (cyclicTubeSet hX f a c hc m)) := by
  rw [cls_thickTubeSet, volLog_smul, volLogAbs_openBall]

end ThickTubeProduct

end MotivicDuality.Section7
