import MotivicDualitySection2.SmoothTube
import MotivicDualitySection2.BaseVolumes

/-! # Realization of smooth tube volumes

The canonical Puiseux root identifies the leading terms of a stratum with its
complex coordinates. Reinserting the vanishing coordinates identifies the framed
locus with the graph of the base label on the stratum over each base piece.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open FirstOrder FirstOrder.Language
open DiamondIntegral.Section3 DiamondIntegral.Section5 EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section4
open Labelled
open scoped AlgebraicGeometry BigOperators

attribute [local instance] chartAlgebra ImmersedPresentation.finite Object.reduced

local instance smoothTubeVolumeCanonicalStructure : LRV.Structure Carrier := canonicalInterpret
local instance smoothTubeVolumeCanonicalModel : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

local instance smoothTubeVolumePieceImmersion {B : Object} (c : ResidueChart B)
    (j : c.pres.index) : IsImmersion (c.pres.inclusion j).hom := c.pres.immersion j

local instance smoothTubeVolumeEmbImmersion {B : Object} (c : ResidueChart B)
    (j : c.pres.index) : IsImmersion (c.emb j).hom := c.emb_immersion j

private theorem smoothTubeVolume_closedImage_baseChange {X : Object} {R : Type}
    [CommRing R] [Algebra ℂ R] [IsLocalRing R] (x : X.Points ℂ) :
    (x.baseChange (Algebra.ofId ℂ R)).closedImage = x.closedImage := by
  change x.hom (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
    (IsLocalRing.closedPoint R)) = x.hom (IsLocalRing.closedPoint ℂ)
  congr 1
  exact Subsingleton.elim _ _

private theorem smoothTubeVolume_closedImage_map {X Y : Object} {R : Type}
    [CommRing R] [Algebra ℂ R] [IsLocalRing R] (x : X.Points R) (f : Morphism X Y) :
    (x.map f).closedImage = f.hom x.closedImage :=
  rfl

open private affinePointOfEval from MotivicDualitySection2.TwistedPoints

set_option maxHeartbeats 1000000 in
private theorem smoothTubeVolume_affine_closedImage {m : ℕ} (q : Fin m → ℚ)
    (z : Fin m → ℂ) :
    ((affinePointsEquiv q ℂ).symm z).closedImage = complexTupleSpectrumPoint z := by
  change (Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) z).toRingHom))
    (IsLocalRing.closedPoint ℂ) = _
  apply PrimeSpectrum.ext
  ext P
  change MvPolynomial.aeval z P ∈ IsLocalRing.maximalIdeal ℂ ↔
    P ∈ RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id ℂ) z)
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, RingHom.mem_ker]
  rfl

private theorem smoothTubeVolume_point_lift {X Y : Object} (i : Morphism X Y)
    [IsImmersion i.hom] (y : Y.Points ℂ) (hy : y.closedImage ∈ Set.range i.hom) :
    ∃ x : X.Points ℂ, x.map i = y := by
  have hr : Set.range y.hom ⊆ Set.range i.hom := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]
    exact hy
  obtain ⟨g, hg, _⟩ := reduced_immersion_lift i.hom y.hom hr
  have hC : g ≫ X.toC = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := by
    rw [← i.overC, ← Category.assoc, hg]
    exact y.overC
  exact ⟨⟨g, hC⟩, Object.Points.ext hg⟩

private theorem smoothTubeVolume_embedded_reduce {m : ℕ} {q : Fin m → ℚ} {U : Object}
    (f : Morphism U (rationalAffineObject q)) [IsClosedImmersion f.hom]
    (x : U.Points 𝒪U) (z : Fin m → ℂ)
    (hz : ∀ i, IsLocalRing.residue 𝒪U
      ((embeddingCoordinates f).coords 0 x (embeddingCoordinates_inChart f x) i) =
      algebraMap ℂ (IsLocalRing.ResidueField 𝒪U) (z i)) :
    ∃ y : U.Points ℂ, affinePointsEquiv q ℂ (y.map f) = z ∧
      reduceLocalPoint (y.baseChange (Algebra.ofId ℂ 𝒪U)) = reduceLocalPoint x := by
  let κ := IsLocalRing.ResidueField 𝒪U
  let a := embeddingCoordinates f
  let g := Algebra.ofId ℂ κ
  let w := (affinePointsEquiv q ℂ).symm z
  have hw : w.baseChange g = (reduceLocalPoint x).map f := by
    apply (affinePointsEquiv q κ).injective
    rw [← embeddingCoordinates_coords f (reduceLocalPoint x)]
    funext i
    rw [smoothTube_coords_reduce a 0 x (embeddingCoordinates_inChart f x)
      (embeddingCoordinates_inChart f (reduceLocalPoint x))]
    rw [hz]
    change affinePointsEquiv q κ (w.baseChange g) i = g (z i)
    rw [show w = affinePointOfEval q (MvPolynomial.aeval z) from rfl]
    change affinePointsEquiv q κ (w.baseChange g) i = _
    have he : w.baseChange g = affinePointOfEval q (g.comp (MvPolynomial.aeval z)) := by
      apply Object.Points.ext
      exact (Spec.map_comp _ _).symm
    rw [he, show affinePointOfEval q (g.comp (MvPolynomial.aeval z)) =
      (affinePointsEquiv q κ).symm (g ∘ z) by
        change affinePointOfEval q (g.comp (MvPolynomial.aeval z)) = affinePointOfEval q _
        congr 1
        ext k
        simp]
    exact congrFun ((affinePointsEquiv q κ).apply_symm_apply _) i
  have hw' : w.closedImage ∈ Set.range f.hom := by
    rw [← smoothTubeVolume_closedImage_baseChange (R := κ) w, hw]
    exact Set.mem_range_self (reduceLocalPoint x).closedImage
  obtain ⟨y, hy⟩ := smoothTubeVolume_point_lift f w hw'
  refine ⟨y, by rw [hy]; exact (affinePointsEquiv q ℂ).apply_symm_apply z, ?_⟩
  apply Object.Points.ext
  apply (cancel_mono f.hom).mp
  change ((reduceLocalPoint (y.baseChange (Algebra.ofId ℂ 𝒪U))).map f).hom =
    ((reduceLocalPoint x).map f).hom
  refine (congrArg Object.Points.hom (show
    (reduceLocalPoint (y.baseChange (Algebra.ofId ℂ 𝒪U))).map f = w.baseChange g from ?_)).trans
    (congrArg Object.Points.hom hw)
  unfold reduceLocalPoint
  rw [Object.Points.baseChange_comp, ← Object.Points.map_baseChange, hy]
  rfl

open private pointChart stratum_label_eq stratumCoords stratumCoords_field
  from MotivicDualitySection2.SmoothTube
open private ResidueChart.pieceLift ResidueChart.labelHom ResidueChart.labelSpacePoint_chart_hom
  rv_ambientComplex from MotivicDualitySection2.ResidueCharts

private theorem smoothTubeVolume_const_label {U B : Object} (p : Morphism U B)
    (c : ResidueChart B) (j : c.pres.index) (y : U.Points ℂ) (v : (c.pres.piece j).Points ℂ)
    (hv : v.map (c.pres.inclusion j) = y.map p)
    (hbase : ((y.baseChange (Algebra.ofId ℂ 𝒪U)).map p).closedImage ∈
      Set.range (c.pres.inclusion j).hom) :
    (c.labelOf j (smoothTubeImageTuple p c j (y.baseChange (Algebra.ofId ℂ 𝒪U)) hbase)).val =
      fun l => DiamondIntegral.Section2.rv 𝕌 (algebraMap ℂ VFU (labelSpaceCoords (v.map (c.emb j)) l)) := by
  let a := c.cover
  let k := c.chart j
  let x := y.baseChange (Algebra.ofId ℂ 𝒪U)
  have hc : a.InChart k (y.map p) := by
    apply (a.inChart_iff_closedImage k (y.map p)).mpr
    rw [← hv]
    exact c.sub_chart j (Set.mem_range_self v.closedImage)
  have hh : Spec.map (CommRingCat.ofHom (a.eval k (y.map p) hc).toRingHom) =
      v.hom ≫ ResidueChart.pieceLift c j := by
    apply (cancel_mono (a.affine k).fromSpec).mp
    rw [a.eval_spec, Category.assoc]
    change (y.map p).hom = v.hom ≫
      (residueChartLift a k (c.pres.inclusion j).hom (c.sub_chart j) ≫ (a.affine k).fromSpec)
    rw [residueChartLift_fac]
    exact (congrArg Object.Points.hom hv).symm
  have he : labelSpacePoint (fun l =>
      MvPolynomial.aeval (a.coords k (y.map p) hc) (c.fn j l)) = v.map (c.emb j) := by
    apply Object.Points.ext
    rw [ResidueChart.labelSpacePoint_chart_hom c, hh, Category.assoc]
    exact congrArg (v.hom ≫ ·) (c.emb_coords j)
  have hpoly (l : Fin (c.dim j)) :
      MvPolynomial.aeval (a.coords k (y.map p) hc) (c.fn j l) =
        labelSpaceCoords (v.map (c.emb j)) l := by
    rw [← he, labelSpaceCoords_point]
  rw [c.labelOf_apply]
  funext l
  have hcoords : (smoothTubeImageTuple p c j x hbase).val.1 =
      (algebraMap ℂ VFU) ∘ a.coords k (y.map p) hc := by
    rw [smoothTubeImageTuple, a.integralPointsEquiv_coords]
    have heq : (⟨x.map p, pointChart p c j x hbase⟩ : {w // a.InChart k w}) =
        ⟨(y.map p).baseChange (Algebra.ofId ℂ 𝒪U), a.inChart_baseChange k (y.map p) hc _⟩ :=
      Subtype.ext (Object.Points.map_baseChange y p _).symm
    have h := (congrArg (fun w : {w // a.InChart k w} => a.coords k w.val w.property) heq).trans
      (a.coords_baseChange k (y.map p) hc (Algebra.ofId ℂ 𝒪U))
    exact congrArg (fun t => ambientIntegralInclusion ∘ t) h
  rw [hcoords, ← hpoly]
  exact congrArg (DiamondIntegral.Section2.rv 𝕌)
    (MvPolynomial.comp_aeval_apply (a.coords k (y.map p) hc) (Algebra.ofId ℂ VFU) (c.fn j l)).symm

open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section8.PuiseuxValues (tSeries tSeries_coe)

private def smoothTubeVolumeMonomial : Multiplicative ℚ →* DiamondIntegral.Section5.PuiseuxSeries ℂ where
  toFun d := puiseuxMonomial d.toAdd 1
  map_one' := by
    apply Subtype.ext
    exact HahnSeries.single_zero_one
  map_mul' d e := by
    apply Subtype.ext
    change HahnSeries.single (d.toAdd + e.toAdd) (1 : ℂ) =
      HahnSeries.single d.toAdd (1 : ℂ) * HahnSeries.single e.toAdd 1
    rw [HahnSeries.single_mul_single, one_mul]

private def smoothTubeVolumeRoot (N : ℕ+) : VFU :=
  ambientPuiseuxFieldHom ambient.e (puiseuxMonomial (1 / (N : ℕ)) 1)

private theorem smoothTubeVolumeRoot_pow (N : ℕ+) :
    smoothTubeVolumeRoot N ^ (N : ℕ) = twistUniformizer := by
  change ambientPuiseuxFieldHom ambient.e
    (smoothTubeVolumeMonomial (Multiplicative.ofAdd (1 / (N : ℕ)))) ^ (N : ℕ) =
    ambientPuiseuxFieldHom ambient.e tSeries
  rw [← map_pow, ← map_pow]
  congr 1
  apply Subtype.ext
  change HahnSeries.single ((N : ℕ) • ((1 : ℚ) / (N : ℕ))) (1 : ℂ) =
    (tSeries : HahnSeries ℚ ℂ)
  rw [tSeries_coe, nsmul_eq_mul]
  congr 1
  have hN : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  field_simp

private theorem smoothTubeVolumeRoot_zpow (N : ℕ+) (b : ℤ) :
    smoothTubeVolumeRoot N ^ b =
      ambientPuiseuxFieldHom ambient.e (puiseuxMonomial ((b : ℚ) / (N : ℕ)) 1) := by
  change ambientPuiseuxFieldHom ambient.e
    (smoothTubeVolumeMonomial (Multiplicative.ofAdd (1 / (N : ℕ)))) ^ b = _
  rw [← map_zpow₀, ← map_zpow]
  congr 1
  apply Subtype.ext
  change HahnSeries.single (b • ((1 : ℚ) / (N : ℕ))) (1 : ℂ) =
    HahnSeries.single ((b : ℚ) / (N : ℕ)) 1
  rw [zsmul_eq_mul, mul_one_div]

private theorem smoothTubeVolumeMonomial_rv (q : ℚ) (a : ℂ) :
    rvOfField (puiseuxMonomial q a) = linePoint q a := by
  by_cases ha : a = 0
  · subst a
    have hzero : puiseuxMonomial q (0 : ℂ) = 0 := by
      apply Subtype.ext
      exact (HahnSeries.single q).map_zero
    rw [hzero, DiamondIntegral.Section8.Truncation.rvOfField_zero',
      DiamondIntegral.Section8.Truncation.linePoint_zero]
  let u := puiseuxMonomialUnit q (Units.mk0 a ha)
  have hne : puiseuxMonomial q a ≠ 0 := u.ne_zero
  rw [rvOfField, RVCalc.rv_of_ne hne]
  change some (puiseuxRVUnitEquiv (QuotientGroup.mk' _ u)) = _
  rw [puiseuxRVUnitEquiv_mk, puiseuxUnitLeadingTerm_monomial, linePoint, dite_eq_right ha]

private theorem smoothTubeVolumeFrame (N : ℕ+) (b : ℤ) (a : ℂ) :
    elementaryRVMap ambient.e (rvTag (linePoint ((b : ℚ) / (N : ℕ)) a)) =
      rv 𝕌 (smoothTubeVolumeRoot N ^ b * algebraMap ℂ VFU a) := by
  rw [smoothTubeVolumeRoot_zpow]
  change _ = rv 𝕌
    (ambientPuiseuxFieldHom ambient.e (puiseuxMonomial ((b : ℚ) / (N : ℕ)) 1) *
      ambientPuiseuxFieldHom ambient.e (puiseuxConstant a))
  rw [← map_mul]
  have hmul : puiseuxMonomial ((b : ℚ) / (N : ℕ)) 1 * puiseuxConstant a =
      puiseuxMonomial ((b : ℚ) / (N : ℕ)) a := by
    apply Subtype.ext
    change HahnSeries.single ((b : ℚ) / (N : ℕ)) (1 : ℂ) * (puiseuxConstant a : HahnSeries ℚ ℂ) = _
    rw [puiseuxConstant_coe]
    change HahnSeries.single ((b : ℚ) / (N : ℕ)) (1 : ℂ) * HahnSeries.single 0 a = _
    rw [HahnSeries.single_mul_single, add_zero, one_mul]
    rfl
  rw [hmul]
  apply Subtype.ext
  rw [show (rv 𝕌 (ambientPuiseuxFieldHom ambient.e (puiseuxMonomial ((b : ℚ) / (N : ℕ)) a))).val =
    ambient.e (Sum.inr (rvOfField (puiseuxMonomial ((b : ℚ) / (N : ℕ)) a))) from
      ambientPuiseux_rv_val ambient.e _, smoothTubeVolumeMonomial_rv]
  rfl

private theorem smoothTubeVolumeFrame_value (N : ℕ+) (b : ℤ)
    (r : CanonicalRV.RVSort Carrier)
    (h : Values.vrv (elementaryRVMap ambient.e r) =
      Values.vfValueHom (smoothTubeVolumeRoot N ^ b)) :
    value (taggedRVEquiv r) = (((b : ℚ) / (N : ℕ) : ℚ) : WithTop ℚ) := by
  have he : Values.vrv r = Values.vrv (rvTag (linePoint ((b : ℚ) / (N : ℕ)) 1)) := by
    apply elementaryGammaTopMap_injective ambient.e
    rw [elementaryGammaTopMap_vrv, elementaryGammaTopMap_vrv, h,
      smoothTubeVolumeFrame, map_one, mul_one]
    rfl
  rw [(vrv_eq_iff_value_eq _ _).mp he]
  change value (linePoint ((b : ℚ) / (N : ℕ)) 1) = _
  rw [linePoint_value, ite_eq_right one_ne_zero]

section CentreValues

open AlgebraicGeometry EquivariantVariety Topology
open private keptCount stratumKeep stratum_kept_value scaleValue stratumScaleValue_eq
  from MotivicDualitySection2.SmoothTube

variable {m n : ℕ} {q : Fin m → ℚ} {U B : Object}
variable (f : Morphism U (rationalAffineObject q)) [IsClosedImmersion f.hom]
variable (p : Morphism U B) (c : ResidueChart B) (C : Set U.scheme)
variable (hC : IsConstructible C) (j : c.pres.index)
variable (N : ℕ+) (b : Fin m → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ))
variable (hB : TrivialAction B) (hCinv : U.Invariant C)
variable (β : Fin n ↪ Fin m) (Z : Finset (Fin m))
variable (hstratum : C ⊆ (embeddingCoordinates f).etaleLocus 0 β ∩
  smoothTubeZeroPattern (embeddingCoordinates f) 0 Z)

private theorem smoothTubeVolume_centre_value
    (r : Fin (keptCount Z + c.dim j) → CanonicalRV.RVSort Carrier)
    (hr : elementaryRVMap ambient.e ∘ r ∈
      (smoothTubeStratumCentre f p c C hC j N b hb hB hCinv β Z hstratum).domain.carrier) :
    valuePattern r = Fin.append (fun i => (q (stratumKeep Z i) : WithTop ℚ))
      (fun _ : Fin (c.dim j) => 0) := by
  let X := smoothTubeStratumCentre f p c C hC j N b hb hB hCinv β Z hstratum
  funext i
  refine Fin.addCases (fun k => ?_) (fun l => ?_) i
  · rw [Fin.append_left]
    change value (taggedRVEquiv (r (Fin.castAdd (c.dim j) k))) = _
    rw [hb]
    apply smoothTubeVolumeFrame_value N
    obtain ⟨z, hz⟩ := hr
    change Fin.append (fun i => rv 𝕌 (z.val.1 (stratumKeep Z i)))
      ((smoothTube f N b p c C hb hB hC).piece j |>.h z).val = _ at hz
    have he := congrFun hz (Fin.castAdd (c.dim j) k)
    rw [Fin.append_left] at he
    change _ = elementaryRVMap ambient.e (r (Fin.castAdd (c.dim j) k)) at he
    rw [← he, stratum_kept_value f p c C hC j N b hb hB hCinv β Z hstratum,
      stratumScaleValue_eq N b hb (smoothTubeVolumeRoot_pow N)]
  · rw [Fin.append_right]
    let u : X.domain := ⟨_, hr⟩
    have he : Values.vrv (elementaryRVMap ambient.e (r (Fin.natAdd (keptCount Z) l))) = 1 :=
      (c.labels j).value_one _ (X.label u).property l
    have he' : Values.vrv (r (Fin.natAdd (keptCount Z) l)) = (1 : Values.Gamma (M := Carrier)).val := by
      apply elementaryGammaTopMap_injective ambient.e
      rw [elementaryGammaTopMap_vrv, elementaryGammaTopMap_one]
      exact he
    simpa only [valuePattern, gammaRational_one, WithTop.coe_zero] using
      (gammaRational_vrv_iff 1 _).mp he'

end CentreValues

private theorem tubeVolume_affineClosedImage {d : ℕ} (r : Fin d → ℚ)
    (x : (rationalAffineObject r).Points ℂ) :
    x.closedImage = complexTupleSpectrumPoint (affinePointsEquiv r ℂ x) := by
  conv_lhs => rw [← (affinePointsEquiv r ℂ).symm_apply_apply x]
  exact smoothTubeVolume_affine_closedImage r _

private theorem tubeVolume_constructibleCls_image {X Y L : Object}
    (f : Morphism X Y) [IsImmersion f.hom] (k : Morphism Y L)
    (C : Set X.scheme) (hC : IsConstructible C) (hiC : X.Invariant C)
    (D : Set Y.scheme) (hD : IsConstructible D) (hiD : Y.Invariant D)
    (he : D = f.hom '' C) :
    K0.constructibleCls ⟨Y, k⟩ D hD hiD =
      K0.constructibleCls ⟨X, k.comp f⟩ C hC hiC := by
  let d := Classical.choice (invariant_constructible_immersed_presentation X C hC hiC)
  let e : ImmersedPresentation Y D :=
    { index := d.index
      finite := d.finite
      piece := d.piece
      inclusion := fun j => f.comp (d.inclusion j)
      immersion := fun j => by
        let tubeVolumePieceImmersion := d.immersion j
        change IsImmersion ((d.inclusion j).hom ≫ f.hom)
        infer_instance
      contained := fun j => by
        rintro _ ⟨x, rfl⟩
        rw [he]
        exact ⟨(d.inclusion j).hom x, d.contained j (Set.mem_range_self x), rfl⟩
      partition := fun y => by
        constructor
        · rw [he]
          rintro ⟨x, hx, rfl⟩
          obtain ⟨j, ⟨z, hz⟩, hj⟩ := (d.partition x).mp hx
          refine ⟨j, ⟨z, congrArg f.hom hz⟩, ?_⟩
          rintro l ⟨w, hw⟩
          exact hj l ⟨w, f.hom.isEmbedding.injective hw⟩
        · rintro ⟨j, ⟨x, hx⟩, _⟩
          rw [he]
          exact ⟨(d.inclusion j).hom x, d.contained j (Set.mem_range_self x), hx⟩ }
  rw [K0.constructibleCls_eq _ _ _ _ e, K0.constructibleCls_eq _ _ _ _ d]
  let tubeVolumePresentationFinite := d.finite
  change (∑ j, K0.cls ⟨_, k.comp (f.comp (d.inclusion j))⟩) =
    ∑ j, K0.cls ⟨_, (k.comp f).comp (d.inclusion j)⟩
  apply Finset.sum_congr rfl
  intro j _
  congr 2

private theorem tubeVolume_constructible_image {X Y : Object}
    (f : Morphism X Y) [IsImmersion f.hom] (C : Set X.scheme)
    (hC : IsConstructible C) (hiC : X.Invariant C) : IsConstructible (f.hom '' C) := by
  let d := Classical.choice (invariant_constructible_immersed_presentation X C hC hiC)
  let tubeVolumePresentationFinite := d.finite
  have h : f.hom '' C = ⋃ j, Set.range (f.comp (d.inclusion j)).hom := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, ⟨z, rfl⟩, _⟩ := (d.partition x).mp hx
      exact ⟨j, z, rfl⟩
    · rintro ⟨j, z, rfl⟩
      exact ⟨(d.inclusion j).hom z, d.contained j (Set.mem_range_self z), rfl⟩
  rw [h]
  let tubeVolumeTargetNoetherian := Y.noetherian
  apply IsConstructible.iUnion
  intro j
  let tubeVolumePieceImmersion := d.immersion j
  have tubeVolumeCompositeImmersion : IsImmersion ((f.comp (d.inclusion j)).hom) :=
    inferInstanceAs (IsImmersion ((d.inclusion j).hom ≫ f.hom))
  exact locallyClosed_constructible_of_noetherian (f.comp (d.inclusion j)).hom.isLocallyClosed_range

private theorem tubeVolume_pairCoords {X : Object} {m e : ℕ} (q : Fin m → ℚ) (r : Fin e → ℚ)
    (f : Morphism X (rationalAffineObject q)) (g : Morphism X (rationalAffineObject r))
    (x : X.Points ℂ) :
    affinePointsEquiv (Fin.append q r) ℂ (x.map (rationalAffinePair q r f g)) =
      Fin.append (affinePointsEquiv q ℂ (x.map f)) (affinePointsEquiv r ℂ (x.map g)) := by
  let F := rationalAffinePair q r f g
  let z := affinePointsEquiv (Fin.append q r) ℂ (x.map F)
  have hL := congrArg (fun k : X.scheme ⟶ (rationalAffineObject q).scheme => k x.closedImage)
    (rationalAffinePairMap_fst q r f g)
  change (rationalAffineLeft q r).hom (x.map F).closedImage = (x.map f).closedImage at hL
  rw [tubeVolume_affineClosedImage, tubeVolume_affineClosedImage] at hL
  change (Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Fin.castAdd e)).toRingHom))
    (complexTupleSpectrumPoint z) = _ at hL
  rw [complexTupleSpectrumPoint_coordinate] at hL
  have hR := congrArg (fun k : X.scheme ⟶ (rationalAffineObject r).scheme => k x.closedImage)
    (rationalAffinePairMap_snd q r f g)
  change (rationalAffineRight q r).hom (x.map F).closedImage = (x.map g).closedImage at hR
  rw [tubeVolume_affineClosedImage, tubeVolume_affineClosedImage] at hR
  change (Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Fin.natAdd m)).toRingHom))
    (complexTupleSpectrumPoint z) = _ at hR
  rw [complexTupleSpectrumPoint_coordinate] at hR
  change z = _
  rw [← complexTupleSpectrumPoint_injective hL, ← complexTupleSpectrumPoint_injective hR]
  exact Fin.append_castAdd_natAdd.symm

private theorem tubeVolume_graphClass {W : Object} {m e : ℕ} {q : Fin m → ℚ}
    (f : Morphism W (rationalAffineObject q)) [IsImmersion f.hom]
    (k : Morphism W (labelSpace e)) (E : Set W.scheme)
    (hE : IsConstructible E) (hiE : W.Invariant E)
    (D : Set (rationalAffineObject (Fin.append q (fun _ : Fin e => 0))).scheme)
    (hD : IsConstructible D) (hiD : (rationalAffineObject (Fin.append q (fun _ : Fin e => 0))).Invariant D)
    (hp : ∀ z : Fin (m + e) → ℂ, complexTupleSpectrumPoint z ∈ D ↔
      ∃ x : W.Points ℂ, x.closedImage ∈ E ∧ z =
        Fin.append (affinePointsEquiv q ℂ (x.map f)) (labelSpaceCoords (x.map k))) :
    K0.constructibleCls ⟨_, labelMap (Fin.append q (fun _ : Fin e => 0)) (Fin.natAdd m)
        (fun l => Fin.append_right q (fun _ : Fin e => 0) l)⟩ D hD hiD =
      K0.constructibleCls ⟨W, k⟩ E hE hiE := by
  let r : Fin e → ℚ := fun _ => 0
  let F := rationalAffinePair q r f k
  let tubeVolumeGraphImmersion : IsImmersion F.hom := rationalAffinePair_immersion q r f k
  have hImg := tubeVolume_constructible_image F E hE hiE
  have hEq : D = F.hom '' E := by
    apply constructible_eq_of_complex_points _ _ hD hImg
    intro φ
    let z := fun i => φ (MvPolynomial.X i)
    rw [← complexTupleSpectrumPoint_algHom φ, hp z]
    constructor
    · rintro ⟨x, hx, he⟩
      refine ⟨x.closedImage, hx, ?_⟩
      rw [← smoothTubeVolume_closedImage_map, tubeVolume_affineClosedImage, tubeVolume_pairCoords]
      exact congrArg complexTupleSpectrumPoint he.symm
    · rintro ⟨w, hw, hF⟩
      let a := (affinePointsEquiv (Fin.append q r) ℂ).symm z
      have ha : a.closedImage = complexTupleSpectrumPoint z := by
        rw [tubeVolume_affineClosedImage, Equiv.apply_symm_apply]
      obtain ⟨x, hx⟩ := smoothTubeVolume_point_lift F a ⟨w, hF.trans ha.symm⟩
      refine ⟨x, ?_, ?_⟩
      · have he : x.closedImage = w := F.hom.isEmbedding.injective
          ((smoothTubeVolume_closedImage_map x F).symm.trans
            ((congrArg Object.Points.closedImage hx).trans (ha.trans hF.symm)))
        exact he.symm ▸ hw
      · have he := congrArg (affinePointsEquiv (Fin.append q r) ℂ) hx
        rw [tubeVolume_pairCoords] at he
        exact ((affinePointsEquiv (Fin.append q r) ℂ).apply_symm_apply z).symm.trans he.symm
  let g := rationalAffineRight q r
  change K0.constructibleCls ⟨_, g⟩ D hD hiD = _
  have hk : g.comp F = k := by
    have h : (g.comp F).hom = k.hom := rationalAffinePairMap_snd q r f k
    have morExt {a b : Morphism W (labelSpace e)} (hab : a.hom = b.hom) : a = b := by
      cases a
      cases b
      cases hab
      rfl
    exact morExt h
  rw [tubeVolume_constructibleCls_image F g E hE hiE D hD hiD hEq, hk]

private theorem tubeVolume_pullbackPoint {U P B : Object}
    (p : Morphism U B) (i : Morphism P B) [IsImmersion i.hom]
    (x : U.Points ℂ) (y : P.Points ℂ) (h : x.map p = y.map i) :
    ∃ w : (commonImmersionObject p i).Points ℂ,
      w.map (commonImmersionLeft p i) = x ∧ w.map (commonImmersionRight p i) = y := by
  let a := reducedPullbackLift p.hom i.hom x.hom y.hom (congrArg Object.Points.hom h)
  have ha : a ≫ (commonImmersionLeft p i).hom = x.hom := reducedPullbackLift_fst _ _ _ _ _
  have hb : a ≫ (commonImmersionRight p i).hom = y.hom := reducedPullbackLift_snd _ _ _ _ _
  refine ⟨⟨a, ?_⟩, Object.Points.ext ha, Object.Points.ext hb⟩
  rw [← (commonImmersionLeft p i).overC, ← Category.assoc, ha, x.overC]

private theorem tubeVolume_pullbackPairCoords {U P B : Object} {m e : ℕ} {q : Fin m → ℚ}
    (f : Morphism U (rationalAffineObject q))
    (p : Morphism U B) (i : Morphism P B) [IsImmersion i.hom] (k : Morphism P (labelSpace e))
    (C : Set U.scheme) (z : Fin (m + e) → ℂ) :
    (∃ w : (commonImmersionObject p i).Points ℂ, (w.map (commonImmersionLeft p i)).closedImage ∈ C ∧
      z = Fin.append (affinePointsEquiv q ℂ (w.map (f.comp (commonImmersionLeft p i))))
        (labelSpaceCoords (w.map (k.comp (commonImmersionRight p i))))) ↔
      ∃ (x : U.Points ℂ) (y : P.Points ℂ), x.closedImage ∈ C ∧ y.map i = x.map p ∧
        z = Fin.append (affinePointsEquiv q ℂ (x.map f)) (labelSpaceCoords (y.map k)) := by
  constructor
  · rintro ⟨w, hw, hz⟩
    refine ⟨w.map (commonImmersionLeft p i), w.map (commonImmersionRight p i), hw, ?_, ?_⟩
    · apply Object.Points.ext
      change (w.hom ≫ (commonImmersionRight p i).hom) ≫ i.hom =
        (w.hom ≫ (commonImmersionLeft p i).hom) ≫ p.hom
      rw [Category.assoc, Category.assoc]
      exact congrArg (w.hom ≫ ·) (reducedPullback_condition p.hom i.hom).symm
    · simpa only [Object.Points.map_comp] using hz
  · rintro ⟨x, y, hx, hy, hz⟩
    obtain ⟨w, hwx, hwy⟩ := tubeVolume_pullbackPoint p i x y hy.symm
    refine ⟨w, hwx.symm ▸ hx, ?_⟩
    rw [← Object.Points.map_comp, ← Object.Points.map_comp, hwx, hwy, hz]

section Centre

open DiamondIntegral.Section2 (rv)
open private keptCount keptIndex stratumKeep stratumPiece stratum_centreWitness
  from MotivicDualitySection2.SmoothTube

variable {m n : ℕ} {q : Fin m → ℚ} {U B : Object}
variable (f : Morphism U (rationalAffineObject q)) [IsClosedImmersion f.hom]
variable (p : Morphism U B) (c : ResidueChart B) (C : Set U.scheme)
variable (hC : IsConstructible C) (j : c.pres.index)
variable (N : ℕ+) (b : Fin m → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ))
variable (hB : TrivialAction B) (hCinv : U.Invariant C)
variable (β : Fin n ↪ Fin m) (Z : Finset (Fin m))
variable (hstratum : C ⊆ (embeddingCoordinates f).etaleLocus 0 β ∩
  smoothTubeZeroPattern (embeddingCoordinates f) 0 Z)

private theorem smoothTubeVolume_centre_mem_at_root {s : VFU}
    (hs : s ^ (N : ℕ) = twistUniformizer)
    (u : Fin (keptCount Z + c.dim j) → RV0U) :
    u ∈ (smoothTubeStratumCentre f p c C hC j N b hb hB hCinv β Z hstratum).domain.carrier ↔
      ∃ (x : U.Points 𝒪U) (_ : x.closedImage ∈ C)
        (hp : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom),
        u = Fin.append
          (fun i => rv 𝕌 (s ^ b (stratumKeep Z i) * (stratumCoords f x (stratumKeep Z i) : VFU)))
          (c.labelOf j (smoothTubeImageTuple p c j x hp)).val := by
  constructor
  · intro hu
    exact stratum_centreWitness f p c C hC j N b hb hB hCinv β Z hstratum hs ⟨u, hu⟩
  · rintro ⟨x, hx, hp, rfl⟩
    let z : (rawMixedSpace (M := 𝕌) m 0).Carrier :=
      (fun i => s ^ b i * (stratumCoords f x i : VFU), Fin.elim0)
    have hz (i : Fin m) : z.1 i =
        s ^ b i * affinePointsEquiv q VFU ((x.baseChange ambientIntegralInclusion).map f) i :=
      congrArg (s ^ b i * ·) (stratumCoords_field f x i)
    let y : (stratumPiece f p c C hC j N b hb hB).A.domain :=
      ⟨z, (smoothTube_piece_mem_iff_atRoot f p c C hC j N b hb hB hCinv s hs z).mpr
        ⟨x, hx, hp, hz⟩⟩
    refine ⟨y, ?_⟩
    have he := smoothTube_piece_label f p c C hC j N b hb hB s hs x hx hp y hz
    change Fin.append (fun i => rv 𝕌 (z.1 (stratumKeep Z i)))
      ((stratumPiece f p c C hC j N b hb hB).h y).val = _
    rw [he]

private theorem smoothTubeVolume_frame_residue (N : ℕ+) (b : ℤ) (d : ℂ) (x : 𝒪U)
    (hx : IsLocalRing.residue 𝒪U x ≠ 0) :
    elementaryRVMap ambient.e (rvTag (linePoint ((b : ℚ) / (N : ℕ)) d)) =
      rv 𝕌 (smoothTubeVolumeRoot N ^ b * (x : VFU)) ↔
    IsLocalRing.residue 𝒪U x = algebraMap ℂ (IsLocalRing.ResidueField 𝒪U) d := by
  let r := smoothTubeVolumeRoot N ^ b
  let u := algebraMap ℂ 𝒪U d
  have hr : r ≠ 0 := by
    apply zpow_ne_zero
    intro h
    have he := smoothTubeVolumeRoot_pow N
    rw [h, zero_pow N.ne_zero] at he
    exact twistUniformizer_ne_zero he.symm
  have hu : (u : VFU) = algebraMap ℂ VFU d := ambientIntegralInclusion.commutes d
  rw [smoothTubeVolumeFrame N b d, ← hu, smoothTube_scaled_nonzero_residue r hr x hx]
  constructor
  · rintro ⟨w, hw, he⟩
    have h : u = w := Subtype.ext (mul_left_cancel₀ hr hw)
    exact he.symm.trans (congrArg (IsLocalRing.residue 𝒪U) h.symm)
  · intro he
    exact ⟨u, rfl, he.symm⟩

set_option maxHeartbeats 1500000 in
private theorem smoothTubeVolume_complex_centre (z : Fin m → ℂ) (l : Fin (c.dim j) → ℂ)
    (hz : ∀ i ∈ Z, z i = 0) :
    elementaryRVMap ambient.e ∘
      Fin.append (rationalFrame (q ∘ stratumKeep Z) (z ∘ stratumKeep Z))
        (fun i => rvTag (residueLift (l i))) ∈
      (smoothTubeStratumCentre f p c C hC j N b hb hB hCinv β Z hstratum).domain.carrier ↔
    ∃ (y : U.Points ℂ) (v : (c.pres.piece j).Points ℂ), y.closedImage ∈ C ∧
      v.map (c.pres.inclusion j) = y.map p ∧
      affinePointsEquiv q ℂ (y.map f) = z ∧ labelSpaceCoords (v.map (c.emb j)) = l := by
  let s := smoothTubeVolumeRoot N
  let T := elementaryRVMap ambient.e ∘
    Fin.append (rationalFrame (q ∘ stratumKeep Z) (z ∘ stratumKeep Z))
      (fun i => rvTag (residueLift (l i)))
  change T ∈ _ ↔ _
  rw [smoothTubeVolume_centre_mem_at_root f p c C hC j N b hb hB hCinv β Z hstratum
    (smoothTubeVolumeRoot_pow N)]
  have hkept (x : U.Points 𝒪U) (hx : x.closedImage ∈ C) (i : Fin (keptCount Z)) :
      T (Fin.castAdd (c.dim j) i) =
        rv 𝕌 (s ^ b (stratumKeep Z i) * (stratumCoords f x (stratumKeep Z i) : VFU)) ↔
      IsLocalRing.residue 𝒪U (stratumCoords f x (stratumKeep Z i)) =
        algebraMap ℂ (IsLocalRing.ResidueField 𝒪U) (z (stratumKeep Z i)) := by
    have hzero := (smoothTube_integral_zeroPattern_iff (embeddingCoordinates f) 0
      x (embeddingCoordinates_inChart f x) Z).mp (hstratum hx).2
    dsimp only [T, Function.comp_apply]
    rw [Fin.append_left]
    change elementaryRVMap ambient.e (rvTag (linePoint (q (stratumKeep Z i)) (z (stratumKeep Z i)))) =
        rv 𝕌 (s ^ b (stratumKeep Z i) * (stratumCoords f x (stratumKeep Z i) : VFU)) ↔ _
    rw [hb (stratumKeep Z i)]
    exact smoothTubeVolume_frame_residue N _ _ _ fun h =>
      (keptIndex Z i).property ((hzero _).mpr h)
  have hlabel (y : U.Points ℂ) (v : (c.pres.piece j).Points ℂ)
      (hv : v.map (c.pres.inclusion j) = y.map p) (x : U.Points 𝒪U)
      (hx : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom)
      (hred : reduceLocalPoint (y.baseChange (Algebra.ofId ℂ 𝒪U)) = reduceLocalPoint x) :
      (∀ i, T (Fin.natAdd (keptCount Z) i) = (c.labelOf j (smoothTubeImageTuple p c j x hx)).val i) ↔
        labelSpaceCoords (v.map (c.emb j)) = l := by
    have hbase : ((y.baseChange (Algebra.ofId ℂ 𝒪U)).map p).closedImage ∈
        Set.range (c.pres.inclusion j).hom := by
      rw [smoothTubeVolume_closedImage_map, smoothTubeVolume_closedImage_baseChange,
        ← smoothTubeVolume_closedImage_map y p, ← hv]
      exact Set.mem_range_self v.closedImage
    rw [← stratum_label_eq p c j hred hbase hx, smoothTubeVolume_const_label p c j y v hv hbase]
    constructor
    · intro he
      funext i
      have hi := he i
      dsimp only [T, Function.comp_apply] at hi
      rw [Fin.append_right, rv_ambientComplex] at hi
      have hinj := (elementaryRVMap_injective ambient.e) hi.symm
      have h := congrArg (lineCoefficient ∘ taggedRVEquiv) hinj
      change lineCoefficient (linePoint 0 (labelSpaceCoords (v.map (c.emb j)) i)) =
        lineCoefficient (linePoint 0 (l i)) at h
      simpa only [lineCoefficient_point] using h
    · intro he i
      simp only [T, Function.comp_apply, Fin.append_right, he, rv_ambientComplex]
  constructor
  · rintro ⟨x, hx, hp, he⟩
    have he' (i : Fin m) : IsLocalRing.residue 𝒪U (stratumCoords f x i) =
        algebraMap ℂ (IsLocalRing.ResidueField 𝒪U) (z i) := by
      by_cases hi : i ∈ Z
      · have hzero := (smoothTube_integral_zeroPattern_iff (embeddingCoordinates f) 0
          x (embeddingCoordinates_inChart f x) Z).mp (hstratum hx).2
        rw [hz i hi, map_zero]
        exact (hzero i).mp hi
      · let k := (keptIndex Z).symm ⟨i, hi⟩
        have hk : stratumKeep Z k = i := congrArg Subtype.val ((keptIndex Z).apply_symm_apply _)
        rw [← hk]
        exact (hkept x hx k).mp ((congrFun he (Fin.castAdd _ k)).trans (Fin.append_left _ _ k))
    obtain ⟨y, hy, hred⟩ := smoothTubeVolume_embedded_reduce f x z he'
    have hxy : y.closedImage = x.closedImage := by
      simpa only [reduceLocalPoint_closedImage, smoothTubeVolume_closedImage_baseChange]
        using congrArg Object.Points.closedImage hred
    have hpy : (y.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom := by
      rwa [smoothTubeVolume_closedImage_map, hxy, ← smoothTubeVolume_closedImage_map x p]
    obtain ⟨v, hv⟩ := smoothTubeVolume_point_lift (c.pres.inclusion j) (y.map p) hpy
    exact ⟨y, v, hxy.symm ▸ hx, hv, hy, (hlabel y v hv x hp hred).mp fun i =>
      (congrFun he (Fin.natAdd _ i)).trans (Fin.append_right _ _ i)⟩
  · rintro ⟨y, v, hy, hv, he, hl⟩
    let x := y.baseChange (Algebra.ofId ℂ 𝒪U)
    have hxy : x.closedImage = y.closedImage := smoothTubeVolume_closedImage_baseChange y
    have hx : x.closedImage ∈ C := hxy.symm ▸ hy
    have hp : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom := by
      rw [smoothTubeVolume_closedImage_map, hxy, ← smoothTubeVolume_closedImage_map y p, ← hv]
      exact Set.mem_range_self v.closedImage
    have hcoords :
        (embeddingCoordinates f).coords 0 x (embeddingCoordinates_inChart f x) =
          (Algebra.ofId ℂ 𝒪U) ∘ z := by
      rw [← he, ← embeddingCoordinates_coords f y]
      exact (embeddingCoordinates f).coords_baseChange 0 y (embeddingCoordinates_inChart f y) _
    refine ⟨x, hx, hp, ?_⟩
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]
      apply (hkept x hx k).mpr
      rw [stratumCoords, hcoords]
      rfl
    · rw [Fin.append_right]
      exact (hlabel y v hv x hp rfl).mpr hl k

open private puiseuxTrace mem_puiseuxTrace puiseuxTrace_finite labelGraph labelIndex
  labelGraphBijection puiseuxTraceBijection traceIso_preserves labelGraphBijection_apply
  labelGraph_finite puiseuxTrace_label_value from MotivicDualitySection2.RelativeRealization

private abbrev smoothTubeVolumeCentre :=
  smoothTubeStratumCentre f p c C hC j N b hb hB hCinv β Z hstratum

private theorem smoothTubeVolume_centre_suffix
    (u : (smoothTubeVolumeCentre f p c C hC j N b hb hB hCinv β Z hstratum).domain)
    (i : Fin (c.dim j)) :
    (u.val (Fin.natAdd (keptCount Z) i)) =
      ((smoothTubeVolumeCentre f p c C hC j N b hb hB hCinv β Z hstratum).label u).val i :=
  rfl

private theorem smoothTubeVolume_centre_label_value
    (u : puiseuxTrace (smoothTubeVolumeCentre f p c C hC j N b hb hB hCinv β Z hstratum).domain)
    (i : Fin (c.dim j)) :
    valuePattern u.val (Fin.natAdd (keptCount Z) i) = 0 := by
  let X := smoothTubeVolumeCentre f p c C hC j N b hb hB hCinv β Z hstratum
  rw [smoothTubeVolume_centre_value f p c C hC j N b hb hB hCinv β Z hstratum
    u.val ((mem_puiseuxTrace X.domain _).mp u.property), Fin.append_right]

private theorem smoothTubeVolume_realizeFamily
    (hA : (Set.range (fun u : puiseuxTrace
      (smoothTubeVolumeCentre f p c C hC j N b hb hB hCinv β Z hstratum).domain =>
        fun i => Values.vrv (u.val i))).Finite) :
    realizeFamily (smoothTubeVolumeCentre f p c C hC j N b hb hB hCinv β Z hstratum) =
      forwardLabelValue (puiseuxTrace (smoothTubeVolumeCentre f p c C hC j N b hb hB hCinv β Z hstratum).domain)
        hA (Fin.natAdd (keptCount Z)) := by
  let X := smoothTubeVolumeCentre f p c C hC j N b hb hB hCinv β Z hstratum
  let A := puiseuxTrace X.domain
  unfold realizeFamily
  refine (forwardLabelValue_bijection A _ hA _ (Fin.natAdd (keptCount Z)) (labelIndex X)
    (smoothTubeVolume_centre_label_value f p c C hC j N b hb hB hCinv β Z hstratum)
    (puiseuxTrace_label_value X) (puiseuxTraceBijection (labelGraphBijection X)) ?_).symm
  intro u i
  refine (traceIso_preserves (labelGraphBijection X) (Fin.natAdd (keptCount Z)) (labelIndex X) ?_ u i).symm
  intro x k
  rw [labelGraphBijection_apply]
  exact (Fin.append_right _ _ k).trans
    (smoothTubeVolume_centre_suffix f p c C hC j N b hb hB hCinv β Z hstratum x k).symm

end Centre

/- The projection to the retained coordinates drops the coordinates fixed at zero. -/
section Padding

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

open private ConcreteRV from MotivicDualitySection2.RelativeRealization
open private keptCount keptIndex stratumKeep from MotivicDualitySection2.SmoothTube

private def smoothTubeVolume_keep {m : ℕ} (Z : Finset (Fin m)) (e : ℕ) :
    Fin (keptCount Z + e) → Fin (m + e) :=
  Fin.addCases (Fin.castAdd e ∘ stratumKeep Z) (Fin.natAdd m)

private theorem smoothTubeVolume_keep_left {m e : ℕ} (Z : Finset (Fin m)) (i : Fin (keptCount Z)) :
    smoothTubeVolume_keep Z e (Fin.castAdd e i) = Fin.castAdd e (stratumKeep Z i) :=
  Fin.addCases_left _

private theorem smoothTubeVolume_keep_right {m e : ℕ} (Z : Finset (Fin m)) (i : Fin e) :
    smoothTubeVolume_keep Z e (Fin.natAdd (keptCount Z) i) = Fin.natAdd m i :=
  Fin.addCases_right _

private def smoothTubeVolume_zeroCoordinates {m e : ℕ} (Z : Finset (Fin m)) :
    ConcreteRV (m + e) where
  carrier := {x | ∀ i : {i : Fin m // i ∈ Z}, (x (Fin.castAdd e i.val)).val = iRVZero}
  definable := by
    let S : Set Carrier := {c | baseCarrier c}
    have hz : S.DefinableFun LRV (fun _ : Fin (m + e) → Carrier => iRVZero) :=
      (Set.DefinableFun.of_empty
        (Set.DefinableFun.fun_symbol (M := Carrier) (L := LRV) Fn.rvZero)).comp
          (show S.DefinableMap LRV (fun _ : Fin (m + e) → Carrier => Fin.elim0) from fun i => i.elim0)
    have hp (i : {i : Fin m // i ∈ Z}) :
        S.Definable LRV {z : Fin (m + e) → Carrier | z (Fin.castAdd e i.val) = iRVZero} :=
      (Set.DefinableFun.proj LRV (A := S) (i := Fin.castAdd e i.val)).ofPred_eq hz
    have hall : S.Definable LRV
        {z : Fin (m + e) → Carrier | ∀ i : {i : Fin m // i ∈ Z}, z (Fin.castAdd e i.val) = iRVZero} := by
      rw [Set.ofPred_forall]
      exact Set.definable_iInter_of_finite hp
    have hd := ((rawRVSpace (M := Carrier) (m + e)).definable_domain S).inter hall
    change S.Definable LRV _
    convert hd using 1
    ext z
    constructor
    · rintro ⟨hz, ht⟩
      refine ⟨hz, ?_⟩
      change (∀ i : {i : Fin m // i ∈ Z}, rvValues ((rawRVSpace (m + e)).decode ⟨z, hz⟩)
        (Fin.castAdd e i.val) = iRVZero) at ht
      rwa [rvValues_decode] at ht
    · rintro ⟨hz, ht⟩
      refine ⟨hz, ?_⟩
      change ∀ i : {i : Fin m // i ∈ Z}, rvValues ((rawRVSpace (m + e)).decode ⟨z, hz⟩)
        (Fin.castAdd e i.val) = iRVZero
      rwa [rvValues_decode]

private def smoothTubeVolume_pad {m e : ℕ} (Z : Finset (Fin m))
    (A : ConcreteRV (keptCount Z + e)) : ConcreteRV (m + e) where
  carrier := {x | x ∘ smoothTubeVolume_keep Z e ∈ A.carrier ∧
    ∀ i : {i : Fin m // i ∈ Z}, (x (Fin.castAdd e i.val)).val = iRVZero}
  definable := by
    let f := rvSelectCoordinates (smoothTubeVolume_keep Z e) (smoothTubeVolume_zeroCoordinates Z)
    have he : {x | ∃ u : smoothTubeVolume_zeroCoordinates (e := e) Z, u.val = x ∧ (f u).val ∈ A.carrier} =
        {x | x ∘ smoothTubeVolume_keep Z e ∈ A.carrier ∧
          ∀ i : {i : Fin m // i ∈ Z}, (x (Fin.castAdd e i.val)).val = iRVZero} := by
      ext x
      exact ⟨fun ⟨u, he, hu⟩ => he ▸ ⟨hu, u.property⟩, fun hx => ⟨⟨x, hx.2⟩, rfl, hx.1⟩⟩
    exact he ▸ f.definable_preimage A.definable

private def smoothTubeVolume_padBijection {m e : ℕ} (Z : Finset (Fin m))
    (A : ConcreteRV (keptCount Z + e)) : DefinableBijection (smoothTubeVolume_pad Z A) A := by
  let f := (rvSelectCoordinates (smoothTubeVolume_keep Z e) (smoothTubeVolume_pad Z A)).corestrict (B' := A)
    (fun x => x.property.1)
  refine ⟨f, ?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · by_cases hk : k ∈ Z
      · exact Subtype.ext ((x.property.2 ⟨k, hk⟩).trans (y.property.2 ⟨k, hk⟩).symm)
      · let t := (keptIndex Z).symm ⟨k, hk⟩
        have ht : stratumKeep Z t = k := congrArg Subtype.val ((keptIndex Z).apply_symm_apply ⟨k, hk⟩)
        have he := congrFun (congrArg Subtype.val h) (Fin.castAdd e t)
        change x.val (smoothTubeVolume_keep Z e (Fin.castAdd e t)) =
          y.val (smoothTubeVolume_keep Z e (Fin.castAdd e t)) at he
        rwa [smoothTubeVolume_keep_left, ht] at he
    · have he := congrFun (congrArg Subtype.val h) (Fin.natAdd (keptCount Z) k)
      change x.val (smoothTubeVolume_keep Z e (Fin.natAdd (keptCount Z) k)) =
        y.val (smoothTubeVolume_keep Z e (Fin.natAdd (keptCount Z) k)) at he
      rwa [smoothTubeVolume_keep_right] at he
  · intro u
    let x := Fin.append (fun k : Fin m => if hk : k ∈ Z then rvTag none
      else u.val (Fin.castAdd e ((keptIndex Z).symm ⟨k, hk⟩))) (fun k => u.val (Fin.natAdd (keptCount Z) k))
    have he : x ∘ smoothTubeVolume_keep Z e = u.val := by
      funext i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp only [Function.comp_apply, smoothTubeVolume_keep_left, x, Fin.append_left,
          dite_eq_right (keptIndex Z k).property, stratumKeep, Subtype.coe_eta, Equiv.symm_apply_apply]
      · simp only [Function.comp_apply, smoothTubeVolume_keep_right, x, Fin.append_right]
    refine ⟨⟨x, ?_⟩, Subtype.ext he⟩
    refine ⟨he ▸ u.property, ?_⟩
    intro i
    simp only [x, Fin.append_left, dite_eq_left i.property]
    rfl

private theorem smoothTubeVolume_padPattern {m e : ℕ} (Z : Finset (Fin m))
    (A : ConcreteRV (keptCount Z + e)) (q : Fin m → ℚ)
    (hv : ∀ (u : A) i, valuePattern u.val (Fin.castAdd e i) = (q (stratumKeep Z i) : WithTop ℚ))
    (hvl : ∀ (u : A) i, valuePattern u.val (Fin.natAdd (keptCount Z) i) = 0)
    (x : smoothTubeVolume_pad Z A) :
    valuePattern x.val =
      Fin.append (fun i => if i ∈ Z then ⊤ else (q i : WithTop ℚ)) (fun _ => 0) := by
  funext i
  let u : A := ⟨x.val ∘ smoothTubeVolume_keep Z e, x.property.1⟩
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [Fin.append_left]
    by_cases hk : k ∈ Z
    · rw [ite_eq_left hk]
      exact (value_eq_top_iff _).mpr ((rv_normal_eq_none_iff _).mpr (x.property.2 ⟨k, hk⟩))
    · rw [ite_eq_right hk]
      let t := (keptIndex Z).symm ⟨k, hk⟩
      have ht : stratumKeep Z t = k := congrArg Subtype.val ((keptIndex Z).apply_symm_apply ⟨k, hk⟩)
      have he := hv u t
      simp only [u, valuePattern, Function.comp_apply, smoothTubeVolume_keep_left, ht] at he
      exact he
  · rw [Fin.append_right]
    simpa only [u, valuePattern, Function.comp_apply, smoothTubeVolume_keep_right] using hvl u k

private theorem smoothTubeVolume_pad_realize {m e r : ℕ} (Z : Finset (Fin m))
    (A : ConcreteRV (keptCount Z + e)) (q : Fin m → ℚ) (label : Fin r → Fin e)
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (hv : ∀ (u : A) i, valuePattern u.val (Fin.castAdd e i) = (q (stratumKeep Z i) : WithTop ℚ))
    (hvl : ∀ (u : A) i, valuePattern u.val (Fin.natAdd (keptCount Z) i) = 0) :
    forwardLabelValue A hA (Fin.natAdd (keptCount Z) ∘ label) =
      labelCls (framedObject (Fin.append q (fun _ : Fin e => 0)) (smoothTubeVolume_pad Z A))
        (Fin.natAdd m ∘ label) (fun i => by
          change Fin.append q (fun _ : Fin e => 0) (Fin.natAdd m (label i)) = 0
          rw [Fin.append_right]) := by
  let A' := smoothTubeVolume_pad Z A
  have hpat := smoothTubeVolume_padPattern Z A q hv hvl
  have hA' : (Set.range (fun u : A' => fun i => Values.vrv (u.val i))).Finite := by
    apply (native_finite_value_patterns_iff A').mpr
    exact (Set.finite_singleton _).subset (by rintro _ ⟨x, rfl⟩; exact Set.mem_singleton_iff.mpr (hpat x))
  have hvl' (x : A') (i : Fin r) : valuePattern x.val (Fin.natAdd m (label i)) = 0 := by
    rw [hpat x, Fin.append_right]
  have hsup : RationalFrameSupport (Fin.append q (fun _ : Fin e => 0)) A' := by
    intro x hx i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]
      have h := congrFun (hpat ⟨x, hx⟩) (Fin.castAdd e k)
      change value (taggedRVEquiv (x (Fin.castAdd e k))) = _ at h
      rw [Fin.append_left] at h
      by_cases hk : k ∈ Z
      · exact Or.inl ((value_eq_top_iff _).mp (h.trans (ite_eq_left hk)))
      · exact Or.inr (h.trans (ite_eq_right hk))
    · right
      have h := congrFun (hpat ⟨x, hx⟩) (Fin.natAdd m k)
      simpa only [valuePattern, Fin.append_right, WithTop.coe_zero] using h
  have he := forwardLabelValue_bijection A' A hA' hA (Fin.natAdd m ∘ label)
    (Fin.natAdd (keptCount Z) ∘ label) hvl' (fun u i => hvl u (label i))
    (smoothTubeVolume_padBijection Z A) (fun u i => by
      change u.val (Fin.natAdd m (label i)) =
        u.val (smoothTubeVolume_keep Z e (Fin.natAdd (keptCount Z) (label i)))
      rw [smoothTubeVolume_keep_right])
  exact he.symm.trans (forwardLabelValue_of_support A' hA' _ _ (fun _ => Fin.append_right _ _ _) hsup hvl')

private theorem smoothTubeVolume_pad_framed_mem {m e : ℕ} (Z : Finset (Fin m))
    (A : ConcreteRV (keptCount Z + e)) (q : Fin m → ℚ) (y : Fin m → ℂ) (z : Fin e → ℂ) :
    Fin.append y z ∈ (framedObject (Fin.append q (fun _ : Fin e => 0)) (smoothTubeVolume_pad Z A)).domain ↔
      rationalFrame (Fin.append (q ∘ stratumKeep Z) (fun _ : Fin e => 0))
        (Fin.append (y ∘ stratumKeep Z) z) ∈ A.carrier ∧ ∀ i ∈ Z, y i = 0 := by
  let u := rationalFrame (Fin.append q (fun _ : Fin e => 0)) (Fin.append y z)
  have h : u ∘ smoothTubeVolume_keep Z e =
      rationalFrame (Fin.append (q ∘ stratumKeep Z) (fun _ : Fin e => 0))
        (Fin.append (y ∘ stratumKeep Z) z) := by
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [u, rationalFrame, Function.comp_apply, smoothTubeVolume_keep_left, Fin.append_left]
    · simp only [u, rationalFrame, Function.comp_apply, smoothTubeVolume_keep_right, Fin.append_right]
  have hzero (i : Fin m) : (u (Fin.castAdd e i)).val = iRVZero ↔ y i = 0 := by
    rw [← rv_normal_eq_none_iff]
    simp only [u, rationalFrame, Fin.append_left]
    change linePoint (q i) (y i) = none ↔ y i = 0
    by_cases hi : y i = 0 <;> simp [linePoint, hi]
  change (u ∘ smoothTubeVolume_keep Z e ∈ A.carrier ∧
    ∀ i : {i : Fin m // i ∈ Z}, (u (Fin.castAdd e i.val)).val = iRVZero) ↔ _
  rw [h]
  exact and_congr_right (fun _ => ⟨fun h i hi => (hzero i).mp (h ⟨i, hi⟩),
    fun h i => (hzero i.val).mpr (h i.val i.property)⟩)
end Padding

open private restrictMap restrictMap_immersion restrictMap_range restrictMap_comp_right
  from MotivicDualitySection2.RelativeClasses

private theorem smoothTubeVolume_restrict_constructibleCls {A B : Object}
    (X : Rel B) (i : Morphism A B) [IsImmersion i.hom]
    (D : Set X.source.scheme) (hD : IsConstructible D) (hDinv : X.source.Invariant D)
    (hPull : IsConstructible ((commonImmersionLeft X.map i).hom ⁻¹' D))
    (hPullInv : (X.restrict i).source.Invariant ((commonImmersionLeft X.map i).hom ⁻¹' D)) :
    K0.restrict i (K0.constructibleCls X D hD hDinv) =
      K0.constructibleCls (X.restrict i) ((commonImmersionLeft X.map i).hom ⁻¹' D) hPull hPullInv := by
  let p := Classical.choice (invariant_constructible_immersed_presentation X.source D hD hDinv)
  let smoothTubeVolumePresentationFinite : Fintype p.index := p.finite
  let smoothTubeVolumePresentationImmersion (k : p.index) : IsImmersion (p.inclusion k).hom :=
    p.immersion k
  let p' : ImmersedPresentation (commonImmersionObject X.map i) ((commonImmersionLeft X.map i).hom ⁻¹' D) :=
    { index := p.index
      finite := p.finite
      piece := fun k => commonImmersionObject (X.map.comp (p.inclusion k)) i
      inclusion := fun k => restrictMap X (p.inclusion k) i
      immersion := fun k => restrictMap_immersion X (p.inclusion k) i
      contained := fun k x hx => by
        rw [restrictMap_range] at hx
        exact p.contained k hx
      partition := fun x => by
        simp only [restrictMap_range, Set.mem_preimage]
        exact p.partition ((commonImmersionLeft X.map i).hom x) }
  rw [K0.constructibleCls_eq X D hD hDinv p,
    K0.constructibleCls_eq (X.restrict i) _ hPull hPullInv p']
  change K0.restrict i (∑ k, K0.cls ⟨p.piece k, X.map.comp (p.inclusion k)⟩) =
    ∑ k, K0.cls ⟨commonImmersionObject (X.map.comp (p.inclusion k)) i,
      (commonImmersionRight X.map i).comp (restrictMap X (p.inclusion k) i)⟩
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [K0.restrict_cls, restrictMap_comp_right]
  rfl

section Volumes

open private puiseuxTrace mem_puiseuxTrace puiseuxTrace_finite
  from MotivicDualitySection2.RelativeRealization
open private keptCount stratumKeep from MotivicDualitySection2.SmoothTube

variable {m n : ℕ} {q : Fin m → ℚ} {U B : Object}
variable (f : Morphism U (rationalAffineObject q)) [IsClosedImmersion f.hom]
variable (p : Morphism U B) (c : ResidueChart B) (C : Set U.scheme)
variable (hC : IsConstructible C) (j : c.pres.index)
variable (N : ℕ+) (b : Fin m → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ))
variable (hB : TrivialAction B) (hCinv : U.Invariant C)

set_option maxHeartbeats 1500000 in
/-- Realizing the residue centre recovers the equivariant stratum class over the selected base piece. -/
theorem realize_smoothTubeStratumCentre
    (β : Fin n ↪ Fin m) (Z : Finset (Fin m))
    (hstratum : C ⊆ (embeddingCoordinates f).etaleLocus 0 β ∩
      smoothTubeZeroPattern (embeddingCoordinates f) 0 Z) :
    RelRES.realize (c.labels j) (RelRES.classOf
      (smoothTubeStratumCentre f p c C hC j N b hb hB hCinv β Z hstratum)) =
      K0.push (c.emb j) (K0.restrict (c.pres.inclusion j)
        (K0.constructibleCls ⟨U, p⟩ C hC hCinv)) := by
  classical
  let X := smoothTubeVolumeCentre f p c C hC j N b hb hB hCinv β Z hstratum
  let A := puiseuxTrace X.domain
  have hA := puiseuxTrace_finite X.domain (X.finite_value_patterns.subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩))
  have hpattern (u : A) :=
    smoothTubeVolume_centre_value f p c C hC j N b hb hB hCinv β Z hstratum
      u.val ((mem_puiseuxTrace X.domain _).mp u.property)
  have hv (u : A) (i : Fin (keptCount Z)) :
      valuePattern u.val (Fin.castAdd (c.dim j) i) = (q (stratumKeep Z i) : WithTop ℚ) := by
    rw [hpattern u, Fin.append_left]
  have hl (u : A) (i : Fin (c.dim j)) :
      valuePattern u.val (Fin.natAdd (keptCount Z) i) = 0 := by
    rw [hpattern u, Fin.append_right]
  let Y := framedObject (Fin.append q (fun _ : Fin (c.dim j) => 0)) (smoothTubeVolume_pad Z A)
  have hrealize : RelRES.realize (c.labels j) (RelRES.classOf X) =
      labelCls Y (Fin.natAdd m) (fun i => Fin.append_right q (fun _ : Fin (c.dim j) => 0) i) := by
    rw [RelRES.realize_classOf,
      smoothTubeVolume_realizeFamily f p c C hC j N b hb hB hCinv β Z hstratum hA]
    simpa only [Function.comp_id] using smoothTubeVolume_pad_realize Z A q id hA hv hl
  rw [hrealize]
  let i := c.pres.inclusion j
  let W := commonImmersionObject p i
  let a := commonImmersionLeft p i
  let e := c.emb j
  let k := e.comp (commonImmersionRight p i)
  let E : Set W.scheme := a.hom ⁻¹' C
  let smoothTubeVolumePullbackImmersion : IsImmersion a.hom := reducedPullbackFst_immersion p i
  let smoothTubeVolumeCompositeImmersion : IsImmersion (f.comp a).hom := Morphism.comp_immersion f a
  let smoothTubeVolumePullbackNoetherian := W.noetherian
  have hE : IsConstructible E :=
    hC.preimage a.hom.continuous (fun _ _ _ _ _ _ => NoetherianSpace.isCompact _)
  have hiE : W.Invariant E := by
    intro g x
    change a.hom ((W.action g).asIso.hom x) ∈ C ↔ a.hom x ∈ C
    rw [← Scheme.Hom.comp_apply, a.equivariant, Scheme.Hom.comp_apply]
    exact hCinv g _
  rw [smoothTubeVolume_restrict_constructibleCls ⟨U, p⟩ i C hC hCinv hE hiE,
    K0.push_constructibleCls]
  let D := complexSpectrumExtension Y.domain Y.definable
  have hD := complexSpectrumExtension_constructible Y.domain Y.definable
  have hiD := complexSpectrumExtension_invariant Y.weights Y.domain Y.definable Y.invariant
  have hpoint (y : Fin m → ℂ) (l : Fin (c.dim j) → ℂ) :
      complexTupleSpectrumPoint (Fin.append y l) ∈ D ↔
      ∃ (x : U.Points ℂ) (v : (c.pres.piece j).Points ℂ), x.closedImage ∈ C ∧
        v.map i = x.map p ∧ affinePointsEquiv q ℂ (x.map f) = y ∧
        labelSpaceCoords (v.map e) = l := by
    rw [complexSpectrumExtension_point, smoothTubeVolume_pad_framed_mem]
    have hframe : rationalFrame (Fin.append (q ∘ stratumKeep Z) (fun _ : Fin (c.dim j) => 0))
        (Fin.append (y ∘ stratumKeep Z) l) =
        Fin.append (rationalFrame (q ∘ stratumKeep Z) (y ∘ stratumKeep Z))
          (fun i => rvTag (residueLift (l i))) := by
      funext k
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · simp only [rationalFrame, Fin.append_left]
      · simp only [rationalFrame, Fin.append_right]
        rfl
    rw [hframe, mem_puiseuxTrace]
    constructor
    · rintro ⟨h, hz⟩
      exact (smoothTubeVolume_complex_centre f p c C hC j N b hb hB hCinv β Z hstratum y l hz).mp h
    · rintro ⟨x, v, hx, hv, he, hl⟩
      have hz (i : Fin m) (hi : i ∈ Z) : y i = 0 := by
        rw [← he, ← embeddingCoordinates_coords f x]
        exact ((smoothTube_zeroPattern_iff (embeddingCoordinates f) 0 x
          (embeddingCoordinates_inChart f x) Z).mp (hstratum hx).2 i).mp hi
      exact ⟨(smoothTubeVolume_complex_centre f p c C hC j N b hb hB hCinv β Z hstratum y l hz).mpr
        ⟨x, v, hx, hv, he, hl⟩, hz⟩
  refine tubeVolume_graphClass (f.comp a) k E hE hiE D hD hiD (fun w => ?_)
  change complexTupleSpectrumPoint w ∈ D ↔
    ∃ x : W.Points ℂ, (x.map a).closedImage ∈ C ∧ w =
      Fin.append (affinePointsEquiv q ℂ (x.map (f.comp a))) (labelSpaceCoords (x.map k))
  rw [tubeVolume_pullbackPairCoords f p i e]
  let y := w ∘ Fin.castAdd (c.dim j)
  let l := w ∘ Fin.natAdd m
  rw [← show Fin.append y l = w from Fin.append_castAdd_natAdd]
  refine (hpoint y l).trans ?_
  constructor
  · rintro ⟨x, v, hx, hv, he, hl⟩
    exact ⟨x, v, hx, hv, congrArg₂ Fin.append he.symm hl.symm⟩
  · rintro ⟨x, v, hx, hv, he⟩
    refine ⟨x, v, hx, hv, ?_, ?_⟩
    · funext l
      simpa only [Fin.append_left] using (congrFun he (Fin.castAdd (c.dim j) l)).symm
    · funext l
      simpa only [Fin.append_right] using (congrFun he (Fin.natAdd m l)).symm

end Volumes

section VolumeAssembly

variable {m n : ℕ} {q : Fin m → ℚ} {U B : Object}
variable (f : Morphism U (rationalAffineObject q)) [IsClosedImmersion f.hom]
variable (p : Morphism U B) (c : ResidueChart B) (N : ℕ+) (b : Fin m → ℤ)
variable (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) (hB : TrivialAction B)

variable (C : Set U.scheme) (hC : IsConstructible C) (hCinv : U.Invariant C)
variable [smoothTubeVolumeSmooth : SmoothOfRelativeDimension n U.toC]

private theorem smoothTubeVolume_piece (j : c.pres.index) :
    let x := K0.push (c.emb j) (K0.restrict (c.pres.inclusion j)
      (K0.constructibleCls ⟨U, p⟩ C hC hCinv))
    labelledVolB ((smoothTube f N b p c C hb hB hC).piece j) = x ∧
      labelledVolG ((smoothTube f N b p c C hb hB hC).piece j) =
        (↑(Lunit⁻¹ ^ n) : Rloc) • RS.ofK0 (labelSpace (c.dim j)) x := by
  classical
  obtain ⟨S, hS, hSinv, hsub, hpart⟩ := smoothTube_embedding_strata f C hC N b hb (n := n) hCinv
  have hSC (i : (Fin n ↪ Fin m) × Finset (Fin m)) : S i ⊆ C :=
    fun _ hx => (hsub i hx).1.1
  have hstratum (i : (Fin n ↪ Fin m) × Finset (Fin m)) :
      S i ⊆ (embeddingCoordinates f).etaleLocus 0 i.1 ∩
        smoothTubeZeroPattern (embeddingCoordinates f) 0 i.2 :=
    fun _ hx => ⟨(hsub i hx).1.2, (hsub i hx).2⟩
  have hsum := smoothTube_piece_volumes f p c C hC j N b hb hB hCinv S hS hSinv hSC hpart
    Prod.fst Prod.snd hstratum
  have hc := smoothTube_centres_class_partition p C hC hCinv S hS hSinv hSC hpart
  dsimp only at hsum ⊢
  rw [hc, map_sum, map_sum]
  simpa only [realize_smoothTubeStratumCentre] using hsum

include smoothTubeVolumeSmooth in
/-- The bounded volume of a smooth tube is the equivariant class of its centre over the base. -/
theorem smoothTube_volB :
    volB c (KVF.cls (smoothTube f N b p c C hb hB hC)) = K0.constructibleCls ⟨U, p⟩ C hC hCinv := by
  classical
  rw [volB_cls, ← smoothTube_base_scissors c (K0.constructibleCls ⟨U, p⟩ C hC hCinv)]
  apply Finset.sum_congr rfl
  intro j _
  rw [(smoothTubeVolume_piece (n := n) f p c N b hb hB C hC hCinv j).1,
    K0.restrict_push_self]

/-- The geometric volume of a smooth tube is its centre class scaled by the inverse Lefschetz power. -/
theorem smoothTube_volG :
    volG c (KVF.cls (smoothTube f N b p c C hb hB hC)) =
      (↑(Lunit⁻¹ ^ n) : Rloc) • RS.ofK0 B (K0.constructibleCls ⟨U, p⟩ C hC hCinv) := by
  classical
  rw [volG_cls, ← smoothTube_base_scissorsG c (K0.constructibleCls ⟨U, p⟩ C hC hCinv),
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [(smoothTubeVolume_piece (n := n) f p c N b hb hB C hC hCinv j).2,
    map_smul, map_smul, RS.restrict_ofK0, K0.restrict_push_self, RS.restrict_ofK0]

end VolumeAssembly

end MotivicDuality.Section2
