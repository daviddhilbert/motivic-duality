import MotivicDualitySection2.LabelledVolume
import MotivicDualitySection2.ResiduePoints
import MotivicDualitySection2.ExternalProducts
import MotivicDualitySection2.ConstructibleBases

/-! # Restriction, products, and relabelling of labelled volumes -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open private realizeLocalized_affine_pow_mul from MotivicDualitySection2.LabelledVolume

section LocalizedOperations

open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Hm

namespace RS

private abbrev denominators := Submonoid.powers modifiedAffineLineClass

local instance volumeLawsIsLocalized (S : Object) : IsLocalizedModule denominators (ofK0 S) :=
  inferInstanceAs (IsLocalizedModule denominators (LocalizedModule.mkLinearMap denominators (K0 S)))

private def extProdRight (S T : Object) :
    K0 S →ₗ[ModifiedRing] K0 T →ₗ[ModifiedRing] K0 (prodObj S T) where
  toFun x :=
    { toFun := K0.extProd S T x
      map_add' := (K0.extProd S T x).map_add
      map_smul' := fun r y => K0.extProd_smul_right r x y }
  map_add' x y := by
    ext z
    exact DFunLike.congr_fun (map_add (K0.extProd S T) x y) z
  map_smul' r x := by
    ext y
    exact K0.extProd_smul_left r x y

private def extProdRightLocalized (S T : Object) :
    K0 S →ₗ[ModifiedRing] RS T →ₗ[Rloc] RS (prodObj S T) := by
  let localize := IsLocalizedModule.map denominators (ofK0 T) (ofK0 (prodObj S T))
  let extend : (RS T →ₗ[ModifiedRing] RS (prodObj S T)) ≃ₗ[Rloc]
      (RS T →ₗ[Rloc] RS (prodObj S T)) :=
    LinearMap.extendScalarsOfIsLocalizationEquiv denominators Rloc
  exact (extend.toLinearMap.restrictScalars ModifiedRing).comp (localize.comp (extProdRight S T))

/-- The bilinear external product of localized relative classes over the product base. -/
def extProd (S T : Object) : RS S →ₗ[Rloc] RS T →ₗ[Rloc] RS (prodObj S T) :=
  (LocalizedModule.lift denominators (extProdRightLocalized S T) (by
    intro s
    rw [Module.End.isUnit_iff]
    change Function.Bijective (fun f : RS T →ₗ[Rloc] RS (prodObj S T) =>
      (s : ModifiedRing) • f)
    simp only [← _root_.algebraMap_smul Rloc (s : ModifiedRing)]
    exact (IsLocalization.map_units Rloc s).smul_bijective)).extendScalarsOfIsLocalization
      denominators Rloc

/-- The localized external product extends the external product of relative classes. -/
theorem extProd_ofK0 {S T : Object} (x : K0 S) (y : K0 T) :
    extProd S T (ofK0 S x) (ofK0 T y) = ofK0 (prodObj S T) (K0.extProd S T x y) := by
  unfold extProd
  rw [LinearMap.extendScalarsOfIsLocalization_apply']
  change (LocalizedModule.lift denominators (extProdRightLocalized S T) _
    (LocalizedModule.mk x 1)) (ofK0 T y) = _
  rw [LocalizedModule.lift_mk_one]
  exact IsLocalizedModule.map_apply denominators (ofK0 T) (ofK0 (prodObj S T))
    (extProdRight S T x) y

end RS

namespace Labelled.RelRES

open private productLeftLoc productRightLoc localizeProductFactor productLeft_affine
  productRight_affine from MotivicDualitySection2.LabelledVolume

private theorem localizedExternalProduct_affine_pow_left {e e' : ℕ}
    {Λ : ResidueLabels e} {Λ' : ResidueLabels e'} (n : ℕ) (x : Localized Λ) (y : Localized Λ') :
    localizedExternalProduct (algebraMap (RelRES Λ) (Localized Λ) (affine Λ) ^ n * x) y =
      algebraMap (RelRES (residueLabelProduct Λ Λ')) (Localized (residueLabelProduct Λ Λ'))
        (affine (residueLabelProduct Λ Λ')) ^ n * localizedExternalProduct x y := by
  have h : productLeftLoc Λ Λ' (algebraMap (RelRES Λ) (Localized Λ) (affine Λ)) =
      algebraMap (RelRES (residueLabelProduct Λ Λ')) (Localized (residueLabelProduct Λ Λ'))
        (affine (residueLabelProduct Λ Λ')) := by
    unfold productLeftLoc localizeProductFactor
    rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, productLeft_affine]
  simp only [localizedExternalProduct, map_mul, map_pow, h, mul_assoc]

private theorem localizedExternalProduct_affine_pow_right {e e' : ℕ}
    {Λ : ResidueLabels e} {Λ' : ResidueLabels e'} (n : ℕ) (x : Localized Λ) (y : Localized Λ') :
    localizedExternalProduct x (algebraMap (RelRES Λ') (Localized Λ') (affine Λ') ^ n * y) =
      algebraMap (RelRES (residueLabelProduct Λ Λ')) (Localized (residueLabelProduct Λ Λ'))
        (affine (residueLabelProduct Λ Λ')) ^ n * localizedExternalProduct x y := by
  have h : productRightLoc Λ Λ' (algebraMap (RelRES Λ') (Localized Λ') (affine Λ')) =
      algebraMap (RelRES (residueLabelProduct Λ Λ')) (Localized (residueLabelProduct Λ Λ'))
        (affine (residueLabelProduct Λ Λ')) := by
    unfold productRightLoc localizeProductFactor
    rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, productRight_affine]
  simp only [localizedExternalProduct, map_mul, map_pow, h, mul_left_comm]

end Labelled.RelRES

end LocalizedOperations

section RestrictionLaws

open Classical AlgebraicGeometry TopologicalSpace Topology FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.EquivariantVariety DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm Labelled

local instance volumeLawsCarrierStructure1 : LRV.Structure Carrier := canonicalInterpret
local instance volumeLawsCarrierACVF2 : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

namespace K0

/-- Restriction to a constructible locus is linear over the modified Grothendieck ring. -/
def restrictToL {B : Object} (C : Set B.scheme) (hC : IsConstructible C) (hiC : B.Invariant C) :
    K0 B →ₗ[ModifiedRing] K0 B := by
  let p := Classical.choice (invariant_constructible_immersed_presentation B C hC hiC)
  letI := p.finite
  letI (i : p.index) := p.immersion i
  let f := ∑ i, (pushL (p.inclusion i)).comp (restrictL (p.inclusion i))
  refine { toFun := restrictTo C hC hiC, map_add' := map_add _, map_smul' := ?_ }
  intro r x
  have hf (y : K0 B) : restrictTo C hC hiC y = f y := by
    rw [restrictTo_eq_sum C hC hiC p]
    simp only [f, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
      LinearMap.sum_apply, LinearMap.comp_apply, pushL_apply, restrictL_apply]
  change restrictTo C hC hiC (r • x) = r • restrictTo C hC hiC x
  rw [hf, hf, map_smul]

private theorem restrictTo_zero_of_supported_compl {B : Object} (C : Set B.scheme)
    (hC : IsConstructible C) (hiC : B.Invariant C) {x : K0 B} (hx : x ∈ supported B Cᶜ) :
    restrictTo C hC hiC x = 0 := by
  have hiCc : B.Invariant Cᶜ := fun g x => not_congr (hiC g x)
  have h := DFunLike.congr_fun (restrictTo_union C Cᶜ hC hC.compl hiC hiCc
    disjoint_compl_right) x
  rw [AddMonoidHom.add_apply, restrictTo_of_mem_supported Cᶜ hC.compl hiCc hx] at h
  simp only [Set.union_compl_self, restrictTo_univ, AddMonoidHom.id_apply] at h
  exact add_right_cancel (h.symm.trans (zero_add x).symm)

end K0

namespace RS

/-- Restrict a localized class to a constructible locus in its ambient base. -/
def restrictTo {B : Object} (C : Set B.scheme) (hC : IsConstructible C) (hiC : B.Invariant C) :
    RS B →ₗ[Rloc] RS B :=
  LocalizedModule.map (Submonoid.powers modifiedAffineLineClass) (K0.restrictToL C hC hiC)

/-- Localized restriction extends restriction on unlocalized classes. -/
theorem restrictTo_ofK0 {B : Object} (C : Set B.scheme) (hC : IsConstructible C)
    (hiC : B.Invariant C) (x : K0 B) :
    restrictTo C hC hiC (ofK0 B x) = ofK0 B (K0.restrictTo C hC hiC x) :=
  LocalizedModule.map_mk _ _ _ _

end RS

open private labelCls_mem_supported from MotivicDualitySection2.ResiduePoints
open private labelGraph mem_labelGraph labelIndex puiseuxTrace mem_puiseuxTrace
  labelPatternClass framedLabelValue
  from MotivicDualitySection2.RelativeRealization

private theorem realizeFamily_supported_of_label_range {e : ℕ} {Λ Θ : ResidueLabels e}
    (X : LabelledRESSet Λ) (hX : ∀ p : X.domain, (X.label p).val ∈ Θ.carrier)
    {C : Set (labelSpace e).scheme} (hC : IsConstructible C)
    (htrace : ∀ x : Fin e → ℂ,
      elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ x) ∈ Θ.carrier →
        complexTupleSpectrumPoint x ∈ C) :
    realizeFamily X ∈ K0.supported (labelSpace e) C := by
  unfold realizeFamily forwardLabelValue
  apply sum_mem
  intro p _
  unfold labelPatternClass framedLabelValue
  split_ifs with hp
  · apply labelCls_mem_supported _ _ _ hC
    intro x hx
    change Fin (X.arity + e) → ℂ at x
    apply htrace
    let A := puiseuxTrace (labelGraph X)
    let q := valuePatternWeights p
    change rationalFrame q x ∈ (patternPiece A p).carrier at hx
    have hm := (mem_puiseuxTrace (labelGraph X) _).mp ((patternPiece_mem_iff A p _).mp hx).1
    obtain ⟨u, hu⟩ := (mem_labelGraph X _).mp hm
    have he : elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ (x ∘ labelIndex X)) =
        (X.label u).val := by
      funext i
      have hi := congrFun hu (labelIndex X i)
      change elementaryRVMap ambient.e (rvTag (linePoint (q (labelIndex X i))
        (x (labelIndex X i)))) = _ at hi
      rw [show q (labelIndex X i) = 0 from hp i] at hi
      change elementaryRVMap ambient.e (rvTag (linePoint 0 (x (labelIndex X i)))) = _
      simpa only [Function.comp_apply, labelIndex, Fin.append_right] using hi
    rw [he]
    exact hX u
  · exact (K0.supported (labelSpace e) C).zero_mem

namespace Labelled.RelRES

private theorem cutObj_label_mem {e : ℕ} {Λ : ResidueLabels e} (D : Labels e)
    (X : LabelledRESSet Λ) (p : (cutObj D X).domain) : ((cutObj D X).label p).val ∈ D.carrier := by
  obtain ⟨_, h⟩ := (mem_cutObj_domain D X p.val).mp p.property
  exact h

/-- Cutting a relative residue class realizes to restriction to the constructible locus. -/
theorem realize_cut_resPoints {e : ℕ} {Λ : ResidueLabels e} (C : Set (labelSpace e).scheme)
    (hC : IsConstructible C) (hT : C ⊆ torusLocus e) (x : RelRES Λ) :
    realize Λ (cut Λ (resPoints C hC hT).toGammaGroundDefSet x) =
      K0.restrictTo C hC ((labelSpace_trivial e).invariant C) (realize Λ x) := by
  let Θ := resPoints C hC hT
  let D := Θ.toGammaGroundDefSet
  let hiC := (labelSpace_trivial e).invariant C
  have h : (realize Λ).comp (cut Λ D) = (K0.restrictTo C hC hiC).comp (realize Λ) := by
    apply addHom_ext
    intro X
    change realize Λ (cut Λ D (classOf X)) = K0.restrictTo C hC hiC (realize Λ (classOf X))
    have hs : realize Λ (cut Λ D (classOf X)) ∈ K0.supported (labelSpace e) C := by
      rw [cut_class, realize_classOf]
      exact realizeFamily_supported_of_label_range (Θ := Θ) _ (cutObj_label_mem D X) hC
        (fun u => (mem_resPoints_trace C hC hT u).mp)
    let Θc : ResidueLabels e := ⟨Λ.toGammaGroundDefSet.sdiff D, fun u hu => Λ.value_one u hu.1⟩
    have hs' : realize Λ (cut Λ D.compl (classOf X)) ∈ K0.supported (labelSpace e) Cᶜ := by
      rw [cut_class, realize_classOf]
      refine realizeFamily_supported_of_label_range (Θ := Θc) _ (fun p =>
        ⟨((cutObj D.compl X).label p).property, cutObj_label_mem D.compl X p⟩) hC.compl ?_
      intro u hu
      exact fun hc => hu.2 ((mem_resPoints_trace C hC hT u).mpr hc)
    conv_rhs => rw [cut_split_compl D (classOf X), map_add, map_add]
    rw [K0.restrictTo_of_mem_supported C hC hiC hs,
      K0.restrictTo_zero_of_supported_compl C hC hiC hs', add_zero]
  exact DFunLike.congr_fun h x

/-- Localized realization carries a residue cut to localized constructible restriction. -/
theorem realizeLocalized_cut_resPoints {e : ℕ} {Λ : ResidueLabels e}
    (C : Set (labelSpace e).scheme) (hC : IsConstructible C) (hT : C ⊆ torusLocus e)
    (x : Localized Λ) :
    realizeLocalized Λ (localizedCut Λ (resPoints C hC hT).toGammaGroundDefSet x) =
      RS.restrictTo C hC ((labelSpace_trivial e).invariant C) (realizeLocalized Λ x) := by
  let D := (resPoints C hC hT).toGammaGroundDefSet
  let a := algebraMap (RelRES Λ) (Localized Λ) (affine Λ)
  change realizeLocalized Λ (localizedCut Λ D x) =
    RS.restrictTo C hC ((labelSpace_trivial e).invariant C) (realizeLocalized Λ x)
  obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj (affine Λ) x
  rw [mul_comm x] at hy
  change a ^ n * x = algebraMap (RelRES Λ) (Localized Λ) y at hy
  have hc : a ^ n * localizedCut Λ D x = localizedCut Λ D (a ^ n * x) := by
    change a ^ n * (algebraMap (RelRES Λ) (Localized Λ) (cut Λ D 1) * x) =
      algebraMap (RelRES Λ) (Localized Λ) (cut Λ D 1) * (a ^ n * x)
    rw [mul_left_comm]
  apply RS.Lunit_pow_smul_injective n
  rw [← realizeLocalized_affine_pow_mul, ← map_smul, ← realizeLocalized_affine_pow_mul]
  change realizeLocalized Λ (a ^ n * localizedCut Λ D x) =
    RS.restrictTo C hC ((labelSpace_trivial e).invariant C) (realizeLocalized Λ (a ^ n * x))
  rw [hc, hy, localizedCut_algebraMap, realizeLocalized_algebraMap,
    realizeLocalized_algebraMap, RS.restrictTo_ofK0]
  exact congrArg (RS.ofK0 (labelSpace e)) (realize_cut_resPoints C hC hT y)

end Labelled.RelRES

namespace Labelled

/-- The bounded volume of a residue cut is the restriction of the bounded volume. -/
theorem labelledVolB_cutObject {e : ℕ} {Λ : ResidueLabels e}
    (A : LabelledVFObject Λ.toGammaGroundDefSet) (C : Set (labelSpace e).scheme)
    (hC : IsConstructible C) (hT : C ⊆ torusLocus e) :
    labelledVolB (A.cutObject (resPoints C hC hT).toGammaGroundDefSet) =
      K0.restrictTo C hC ((labelSpace_trivial e).invariant C) (labelledVolB A) := by
  rw [labelledVolB, evalBMod_integral_cutObject, RelRES.realize_cut_resPoints, labelledVolB]

/-- The geometric volume of a residue cut is the restriction of the geometric volume. -/
theorem labelledVolG_cutObject {e : ℕ} {Λ : ResidueLabels e}
    (A : LabelledVFObject Λ.toGammaGroundDefSet) (C : Set (labelSpace e).scheme)
    (hC : IsConstructible C) (hT : C ⊆ torusLocus e) :
    labelledVolG (A.cutObject (resPoints C hC hT).toGammaGroundDefSet) =
      RS.restrictTo C hC ((labelSpace_trivial e).invariant C) (labelledVolG A) := by
  rw [labelledVolG, evalGMod_integral_cutObject, RelRES.realizeLocalized_cut_resPoints, labelledVolG]

end Labelled

end RestrictionLaws

section ProductLaws

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open Labelled

private def packedLabelPresentation (e e' : ℕ) :
    ProductPresentation (labelSpace (e + e')) (labelSpace e) (labelSpace e') where
  iso := affineSpaceReducedProductIso e e'
  overC := by
    have h : (affineSpaceReducedProductIso e e').hom ≫
        reducedPullbackFst (labelSpace e).toC (labelSpace e').toC = affineSpaceLeft e e' :=
      affineSpaceReducedProductIso_fst e e'
    rw [← Category.assoc, h]
    exact (rationalAffineLeft (fun _ : Fin e => 0) (fun _ : Fin e' => 0)).overC
  fst_equivariant η := by
    rw [labelSpace_trivial _ η, labelSpace_trivial _ η]
    simp
  snd_equivariant η := by
    rw [labelSpace_trivial _ η, labelSpace_trivial _ η]
    simp

/-- The product of two label spaces is the label space on their concatenated coordinates. -/
def labelSpaceProductIso (e e' : ℕ) :
    EquivariantVariety.Iso (prodObj (labelSpace e) (labelSpace e')) (labelSpace (e + e')) :=
  (exists_product_iso (prodPres (labelSpace e) (labelSpace e'))
    (packedLabelPresentation e e')).choose

/-- The comparison morphism from the product of label spaces to the packed label space. -/
def labelSpaceProductMap (e e' : ℕ) :
    Morphism (prodObj (labelSpace e) (labelSpace e')) (labelSpace (e + e')) :=
  (labelSpaceProductIso e e').toMorphism

/-- The first projection of the packed label space selects the first block. -/
@[reassoc]
theorem labelSpaceProductMap_fst (e e' : ℕ) :
    (labelSpaceProductMap e e').hom ≫ affineSpaceLeft e e' =
      (prodPres (labelSpace e) (labelSpace e')).fst.hom := by
  have h := (exists_product_iso (prodPres (labelSpace e) (labelSpace e'))
    (packedLabelPresentation e e')).choose_spec.1
  change (labelSpaceProductMap e e').hom ≫
    ((affineSpaceReducedProductIso e e').hom ≫ _) = _ at h
  have hL : (affineSpaceReducedProductIso e e').hom ≫
      reducedPullbackFst (labelSpace e).toC (labelSpace e').toC = affineSpaceLeft e e' :=
    affineSpaceReducedProductIso_fst e e'
  rwa [hL] at h

/-- The second projection of the packed label space selects the second block. -/
@[reassoc]
theorem labelSpaceProductMap_snd (e e' : ℕ) :
    (labelSpaceProductMap e e').hom ≫ affineSpaceRight e e' =
      (prodPres (labelSpace e) (labelSpace e')).snd.hom := by
  have h := (exists_product_iso (prodPres (labelSpace e) (labelSpace e'))
    (packedLabelPresentation e e')).choose_spec.2
  change (labelSpaceProductMap e e').hom ≫
    ((affineSpaceReducedProductIso e e').hom ≫ _) = _ at h
  have hR : (affineSpaceReducedProductIso e e').hom ≫
      reducedPullbackSnd (labelSpace e).toC (labelSpace e').toC = affineSpaceRight e e' :=
    affineSpaceReducedProductIso_snd e e'
  rwa [hR] at h

/-- The diagonal action on a product of label spaces is trivial. -/
theorem labelSpaceProduct_trivial (e e' : ℕ) :
    TrivialAction (prodObj (labelSpace e) (labelSpace e')) := by
  intro η
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  change _ = 𝟙 _
  let p := prodPres (labelSpace e) (labelSpace e')
  apply p.hom_ext
  · simpa [labelSpace_trivial _ η] using p.fst.equivariant η
  · simpa [labelSpace_trivial _ η] using p.snd.equivariant η

/-- The product of two constructible label loci inside the packed label space. -/
def labelProductLocus {e e' : ℕ} (C : Set (labelSpace e).scheme)
    (D : Set (labelSpace e').scheme) : Set (labelSpace (e + e')).scheme :=
  affineSpaceLeft e e' ⁻¹' C ∩ affineSpaceRight e e' ⁻¹' D

/-- A product of constructible label loci is constructible. -/
theorem labelProductLocus_constructible {e e' : ℕ}
    {C : Set (labelSpace e).scheme} {D : Set (labelSpace e').scheme}
    (hC : IsConstructible C) (hD : IsConstructible D) :
    IsConstructible (labelProductLocus C D) :=
  affineProductLocus_constructible (fun _ => 0) (fun _ => 0) hC hD

/-- A packed complex point belongs to the product exactly when both component points belong. -/
theorem complexTupleSpectrumPoint_mem_labelProductLocus {e e' : ℕ}
    (C : Set (labelSpace e).scheme) (D : Set (labelSpace e').scheme)
    (z : Fin (e + e') → ℂ) :
    complexTupleSpectrumPoint z ∈ labelProductLocus C D ↔
      complexTupleSpectrumPoint (z ∘ Fin.castAdd e') ∈ C ∧
      complexTupleSpectrumPoint (z ∘ Fin.natAdd e) ∈ D := by
  change affineSpaceLeft e e' (complexTupleSpectrumPoint z) ∈ C ∧
    affineSpaceRight e e' (complexTupleSpectrumPoint z) ∈ D ↔ _
  rw [show affineSpaceLeft e e' (complexTupleSpectrumPoint z) =
    complexTupleSpectrumPoint (z ∘ Fin.castAdd e') from complexTupleSpectrumPoint_coordinate _ _,
    show affineSpaceRight e e' (complexTupleSpectrumPoint z) =
    complexTupleSpectrumPoint (z ∘ Fin.natAdd e) from complexTupleSpectrumPoint_coordinate _ _]

/-- The scheme point of a concatenated tuple projects to the scheme point of each input tuple. -/
theorem labelSpaceProductIso_inv_complexPoint {e e' : ℕ} (x : Fin e → ℂ) (y : Fin e' → ℂ) :
    let p := (labelSpaceProductIso e e').iso.inv (complexTupleSpectrumPoint (Fin.append x y))
    (prodPres (labelSpace e) (labelSpace e')).fst.hom p = complexTupleSpectrumPoint x ∧
      (prodPres (labelSpace e) (labelSpace e')).snd.hom p = complexTupleSpectrumPoint y := by
  let g := labelSpaceProductIso e e'
  have hL : g.iso.inv ≫ (prodPres (labelSpace e) (labelSpace e')).fst.hom = affineSpaceLeft e e' := by
    rw [← labelSpaceProductMap_fst e e', ← Category.assoc]
    change (g.iso.inv ≫ g.iso.hom) ≫ _ = _
    simp
  have hR : g.iso.inv ≫ (prodPres (labelSpace e) (labelSpace e')).snd.hom = affineSpaceRight e e' := by
    rw [← labelSpaceProductMap_snd e e', ← Category.assoc]
    change (g.iso.inv ≫ g.iso.hom) ≫ _ = _
    simp
  constructor
  · have he := congrArg (fun f => f (complexTupleSpectrumPoint (Fin.append x y))) hL
    exact he.trans ((complexTupleSpectrumPoint_coordinate (Fin.castAdd e') (Fin.append x y)).trans
      (congrArg complexTupleSpectrumPoint (funext (Fin.append_left x y))))
  · have he := congrArg (fun f => f (complexTupleSpectrumPoint (Fin.append x y))) hR
    exact he.trans ((complexTupleSpectrumPoint_coordinate (Fin.natAdd e) (Fin.append x y)).trans
      (congrArg complexTupleSpectrumPoint (funext (Fin.append_right x y))))

/-- The product of two torus loci stays in the torus of the packed label space. -/
theorem labelProductLocus_torus {e e' : ℕ}
    {C : Set (labelSpace e).scheme} {D : Set (labelSpace e').scheme}
    (hC : C ⊆ torusLocus e) (hD : D ⊆ torusLocus e') :
    labelProductLocus C D ⊆ torusLocus (e + e') := by
  intro z hz
  have hL := hC hz.1
  have hR := hD hz.2
  simp only [torusLocus, Set.mem_iInter] at hL hR ⊢
  refine Fin.addCases (fun i => ?_) (fun j => ?_)
  · have hi := hL i
    change MvPolynomial.X i ∉ (PrimeSpectrum.comap
      (MvPolynomial.rename (R := ℂ) (Fin.castAdd e')).toRingHom z).asIdeal at hi
    change MvPolynomial.X (Fin.castAdd e' i) ∉ z.asIdeal
    simpa only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.rename_X] using hi
  · have hj := hR j
    change MvPolynomial.X j ∉ (PrimeSpectrum.comap
      (MvPolynomial.rename (R := ℂ) (Fin.natAdd e)).toRingHom z).asIdeal at hj
    change MvPolynomial.X (Fin.natAdd e j) ∉ z.asIdeal
    simpa only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.rename_X] using hj

open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section8.Closed (ambient)

local instance volumeLawsCarrierStructure3 : LRV.Structure Carrier := canonicalInterpret
local instance volumeLawsCarrierACVF4 : Carrier ⊨ Axioms.ACVF := canonical_model_ACVF

private theorem residueLabels_ext {e : ℕ} {Λ Λ' : ResidueLabels e}
    (h : Λ.carrier = Λ'.carrier) : Λ = Λ' := by
  rcases Λ with ⟨⟨A, hA⟩, hΛ⟩
  rcases Λ' with ⟨⟨B, hB⟩, hΛ'⟩
  cases h
  rfl

/-- Taking residue points of a product locus gives the packed product of the residue points. -/
theorem resPoints_labelProductLocus {e e' : ℕ}
    {C : Set (labelSpace e).scheme} {D : Set (labelSpace e').scheme}
    (hC : IsConstructible C) (hD : IsConstructible D)
    (hCT : C ⊆ torusLocus e) (hDT : D ⊆ torusLocus e') :
    resPoints (labelProductLocus C D) (labelProductLocus_constructible hC hD)
        (labelProductLocus_torus hCT hDT) =
      residueLabelProduct (resPoints C hC hCT) (resPoints D hD hDT) := by
  symm
  apply residueLabels_ext
  apply resPoints_carrier_eq_of_trace
  intro z
  rw [complexTupleSpectrumPoint_mem_labelProductLocus]
  change _ ∈ (gammaGroundRVProductDomain _ _).carrier ↔ _
  rw [rv_product_mem_projections]
  exact and_congr (mem_resPoints_trace C hC hCT (z ∘ Fin.castAdd e'))
    (mem_resPoints_trace D hD hDT (z ∘ Fin.natAdd e))

private def packedCoordinates {n m e e' : ℕ} (a : Fin e → Fin n) (b : Fin e' → Fin m) :
    Fin (e + e') → Fin (n + m) :=
  Fin.addCases (Fin.castAdd m ∘ a) (Fin.natAdd n ∘ b)

private theorem packedCoordinates_weights {n m e e' : ℕ} {q : Fin n → ℚ} {r : Fin m → ℚ}
    {a : Fin e → Fin n} {b : Fin e' → Fin m} :
    (∀ i, Fin.append q r (packedCoordinates a b i) = 0) ↔
      (∀ i, q (a i) = 0) ∧ (∀ j, r (b j) = 0) := by
  constructor
  · intro h
    exact ⟨fun i => by simpa [packedCoordinates] using h (Fin.castAdd e' i),
      fun j => by simpa [packedCoordinates] using h (Fin.natAdd e j)⟩
  · rintro ⟨ha, hb⟩
    exact Fin.addCases (fun i => by simpa [packedCoordinates] using ha i)
      (fun j => by simpa [packedCoordinates] using hb j)

private def coordinateSpecMap {n m : ℕ} (a : Fin n → Fin m) :
    Spec (.of (MvPolynomial (Fin m) ℂ)) ⟶ Spec (.of (MvPolynomial (Fin n) ℂ)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) a).toRingHom)

private theorem coordinateSpecMap_comp {n m l : ℕ} (a : Fin n → Fin m) (b : Fin m → Fin l) :
    coordinateSpecMap b ≫ coordinateSpecMap a = coordinateSpecMap (b ∘ a) := by
  unfold coordinateSpecMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  change ((MvPolynomial.rename (R := ℂ) b).comp (MvPolynomial.rename a)).toRingHom =
    (MvPolynomial.rename (b ∘ a)).toRingHom
  rw [MvPolynomial.rename_comp_rename]

private theorem packedLabelMap_fst {n m e e' : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ)
    (a : Fin e → Fin n) (b : Fin e' → Fin m)
    (h : ∀ i, Fin.append q r (packedCoordinates a b i) = 0)
    (ha : ∀ i, q (a i) = 0) :
    (labelMap (Fin.append q r) (packedCoordinates a b) h).hom ≫ affineSpaceLeft e e' =
      (rationalAffineLeft q r).hom ≫ (labelMap q a ha).hom := by
  change coordinateSpecMap (packedCoordinates a b) ≫ coordinateSpecMap (Fin.castAdd e') =
    coordinateSpecMap (Fin.castAdd m) ≫ coordinateSpecMap a
  simp only [coordinateSpecMap_comp]
  congr 1
  funext i
  simp [packedCoordinates]

private theorem packedLabelMap_snd {n m e e' : ℕ} (q : Fin n → ℚ) (r : Fin m → ℚ)
    (a : Fin e → Fin n) (b : Fin e' → Fin m)
    (h : ∀ i, Fin.append q r (packedCoordinates a b i) = 0)
    (hb : ∀ i, r (b i) = 0) :
    (labelMap (Fin.append q r) (packedCoordinates a b) h).hom ≫ affineSpaceRight e e' =
      (rationalAffineRight q r).hom ≫ (labelMap r b hb).hom := by
  change coordinateSpecMap (packedCoordinates a b) ≫ coordinateSpecMap (Fin.natAdd e) =
    coordinateSpecMap (Fin.natAdd n) ≫ coordinateSpecMap b
  simp only [coordinateSpecMap_comp]
  congr 1
  funext i
  simp [packedCoordinates]

open private prodMap_hom_fst prodMap_hom_snd from MotivicDualitySection2.ExternalProducts

private theorem labelCls_externalProduct {e e' : ℕ} (X Y : DiagonalConstructible.Object)
    (a : Fin e → Fin X.arity) (b : Fin e' → Fin Y.arity)
    (ha : ∀ i, X.weights (a i) = 0) (hb : ∀ j, Y.weights (b j) = 0) :
    labelCls (DiagonalConstructible.product X Y) (packedCoordinates a b)
        (packedCoordinates_weights.mpr ⟨ha, hb⟩) =
      K0.push (labelSpaceProductMap e e')
        (K0.extProd _ _ (labelCls X a ha) (labelCls Y b hb)) := by
  let D := complexSpectrumExtension X.domain X.definable
  let E := complexSpectrumExtension Y.domain Y.definable
  let c := Classical.choice (invariant_constructible_immersed_presentation (rationalAffineObject X.weights)
    D (complexSpectrumExtension_constructible _ _) (complexSpectrumExtension_invariant _ _ _ X.invariant))
  let d := Classical.choice (invariant_constructible_immersed_presentation (rationalAffineObject Y.weights)
    E (complexSpectrumExtension_constructible _ _) (complexSpectrumExtension_invariant _ _ _ Y.invariant))
  let := c.finite
  let := d.finite
  let (i : c.index) := c.immersion i
  let (j : d.index) := d.immersion j
  have hD : complexSpectrumExtension (DiagonalConstructible.product X Y).domain
      (DiagonalConstructible.product X Y).definable =
        affineProductLocus X.weights Y.weights D E := complexSpectrumExtension_product X Y
  unfold labelCls
  simp only [hD]
  rw [K0.constructibleCls_eq _ _ _ _ (affineProductImmersedPresentation X.weights Y.weights c d),
    K0.constructibleCls_eq _ _ _ _ c, K0.constructibleCls_eq _ _ _ _ d]
  change (∑ ij : c.index × d.index, K0.cls ⟨_, _⟩) =
    K0.push (labelSpaceProductMap e e') (K0.extProd _ _
      (∑ i, K0.cls ⟨c.piece i, (labelMap X.weights a ha).comp (c.inclusion i)⟩)
      (∑ j, K0.cls ⟨d.piece j, (labelMap Y.weights b hb).comp (d.inclusion j)⟩))
  rw [Fintype.sum_prod_type, map_sum (K0.extProd _ _)]
  simp only [AddMonoidHom.coe_finsetSum, Finset.sum_apply, map_sum, K0.extProd_cls, K0.push_cls]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let p := affineImmersedProductPresentation X.weights Y.weights (c.inclusion i) (d.inclusion j)
  obtain ⟨g, hL, hR⟩ := exists_product_iso p (prodPres (c.piece i) (d.piece j))
  apply K0.cls_iso
  refine ⟨g, ?_⟩
  change g.iso.hom ≫ (prodMap ((labelMap X.weights a ha).comp (c.inclusion i))
      ((labelMap Y.weights b hb).comp (d.inclusion j))).hom ≫ (labelSpaceProductMap e e').hom =
    affineImmersedProductMap X.weights Y.weights (c.inclusion i) (d.inclusion j) ≫
      (labelMap (Fin.append X.weights Y.weights) (packedCoordinates a b)
        (packedCoordinates_weights.mpr ⟨ha, hb⟩)).hom
  apply rationalAffine_product_hom_ext (fun _ : Fin e => 0) (fun _ : Fin e' => 0)
  · change _ ≫ affineSpaceLeft e e' = _ ≫ affineSpaceLeft e e'
    simp only [Category.assoc, labelSpaceProductMap_fst, prodMap_hom_fst, reassoc_of% hL,
      packedLabelMap_fst _ _ _ _ _ ha, affineImmersedProductMap_fst_assoc]
    simp [p, ProductPresentation.fst, affineImmersedProductPresentation, Morphism.comp]
  · change _ ≫ affineSpaceRight e e' = _ ≫ affineSpaceRight e e'
    simp only [Category.assoc, labelSpaceProductMap_snd, prodMap_hom_snd, reassoc_of% hR,
      packedLabelMap_snd _ _ _ _ _ hb, affineImmersedProductMap_snd_assoc]
    simp [p, ProductPresentation.snd, affineImmersedProductPresentation, Morphism.comp]

open FirstOrder FirstOrder.Language
open SpecialTransformations.Section3.GammaParameters
open private ConcreteRV forwardLabelValue_eq_sum labelPatternClass weightedLabelClass
  from MotivicDualitySection2.RelativeRealization

private theorem forwardLabelValue_externalProduct {n m e e' : ℕ}
    (A : ConcreteRV n) (B : ConcreteRV m) (D : ConcreteRV (n + m))
    (hA : (Set.range (fun u : A => fun i => Values.vrv (u.val i))).Finite)
    (hB : (Set.range (fun u : B => fun i => Values.vrv (u.val i))).Finite)
    (hD : (Set.range (fun u : D => fun i => Values.vrv (u.val i))).Finite)
    (a : Fin e → Fin n) (b : Fin e' → Fin m)
    (hP : ∀ u, u ∈ D.carrier ↔
      (fun i => u (Fin.castAdd m i)) ∈ A.carrier ∧ (fun i => u (Fin.natAdd n i)) ∈ B.carrier) :
    forwardLabelValue D hD (packedCoordinates a b) =
      K0.push (labelSpaceProductMap e e')
        (K0.extProd _ _ (forwardLabelValue A hA a) (forwardLabelValue B hB b)) := by
  let P := resSetProduct canonicalInterpret_isCanonical A B hA hB
  have ext (E F : ConcreteRV (n + m)) (he : E.carrier = F.carrier) : E = F := by
    cases E
    cases F
    cases he
    rfl
  have h : D = P := ext D P (Set.ext fun x =>
    (hP x).trans (resSetProduct_mem canonicalInterpret_isCanonical A B hA hB x).symm)
  subst D
  let s := (actualValuePatterns_finite A hA).toFinset
  let t := (actualValuePatterns_finite B hB).toFinset
  let append : ((Fin n → WithTop ℚ) × (Fin m → WithTop ℚ)) → (Fin (n + m) → WithTop ℚ) :=
    fun pq => Fin.append pq.1 pq.2
  have hs : actualValuePatterns P ⊆ (↑((s ×ˢ t).image append) : Set _) := by
    rintro p ⟨u, rfl⟩
    have hu := (resSetProduct_mem canonicalInterpret_isCanonical A B hA hB u.val).mp u.property
    let x : A := ⟨fun i => u.val (Fin.castAdd m i), hu.1⟩
    let y : B := ⟨fun i => u.val (Fin.natAdd n i), hu.2⟩
    refine Finset.mem_image.mpr ⟨(valuePattern x.val, valuePattern y.val),
      Finset.mem_product.mpr ⟨(actualValuePatterns_finite A hA).mem_toFinset.mpr ⟨x, rfl⟩,
        (actualValuePatterns_finite B hB).mem_toFinset.mpr ⟨y, rfl⟩⟩, ?_⟩
    exact ((valuePattern_eq_append_iff u.val _ _).mpr ⟨rfl, rfl⟩).symm
  have hi : Function.Injective append := by
    intro x y he
    apply Prod.ext
    · funext i
      simpa only [append, Fin.append_left] using congrFun he (Fin.castAdd m i)
    · funext i
      simpa only [append, Fin.append_right] using congrFun he (Fin.natAdd n i)
  rw [forwardLabelValue_eq_sum P _ _ _ hs, Finset.sum_image (fun _ _ _ _ he => hi he), Finset.sum_product]
  change (∑ p ∈ s, ∑ q ∈ t, labelPatternClass P (packedCoordinates a b) (Fin.append p q)) =
    K0.push (labelSpaceProductMap e e') (K0.extProd _ _
      (∑ p ∈ s, labelPatternClass A a p) (∑ q ∈ t, labelPatternClass B b q))
  rw [map_sum (K0.extProd _ _)]
  simp only [AddMonoidHom.coe_finsetSum, Finset.sum_apply, map_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  have hp : valuePatternObject P (Fin.append p q) =
      DiagonalConstructible.product (valuePatternObject A p) (valuePatternObject B q) :=
    valuePatternObject_product A B hA hB p q
  have he := congrArg (weightedLabelClass (packedCoordinates a b))
    (Subtype.ext hp : (⟨valuePatternObject P (Fin.append p q), rfl⟩ :
      {X : DiagonalConstructible.Object // X.arity = n + m}) =
      ⟨DiagonalConstructible.product (valuePatternObject A p) (valuePatternObject B q), rfl⟩)
  rw [show labelPatternClass P (packedCoordinates a b) (Fin.append p q) =
      weightedLabelClass (packedCoordinates a b) ⟨valuePatternObject P (Fin.append p q), rfl⟩ by rfl, he]
  let X := valuePatternObject A p
  let Y := valuePatternObject B q
  change (if h : ∀ i, Fin.append X.weights Y.weights (packedCoordinates a b i) = 0 then
      labelCls (DiagonalConstructible.product X Y) (packedCoordinates a b) h else 0) =
    K0.push (labelSpaceProductMap e e') (K0.extProd _ _
      (if h : ∀ i, X.weights (a i) = 0 then labelCls X a h else 0)
      (if h : ∀ j, Y.weights (b j) = 0 then labelCls Y b h else 0))
  by_cases ha : ∀ i, X.weights (a i) = 0
  · by_cases hb : ∀ j, Y.weights (b j) = 0
    · rw [dite_eq_left (packedCoordinates_weights.mpr ⟨ha, hb⟩), dite_eq_left ha, dite_eq_left hb]
      exact labelCls_externalProduct X Y a b ha hb
    · simp only [dite_eq_right (fun h => hb (packedCoordinates_weights.mp h).2), dite_eq_right hb, map_zero]
  · simp only [dite_eq_right (fun h => ha (packedCoordinates_weights.mp h).1), dite_eq_right ha,
      map_zero, AddMonoidHom.zero_apply]

open private AmbientRV labelGraph labelGraphBijection labelGraphBijection_apply labelGraph_finite
  labelIndex puiseuxTrace puiseuxTrace_finite puiseuxTrace_label_value puiseuxTraceBijection
  mem_puiseuxTrace traceIso_preserves product_finite from MotivicDualitySection2.RelativeRealization
open private product_label_pack from MotivicDualitySection2.LabelledIntegralOps
open private resAsRV from MotivicDualitySection2.RESSpreading

variable {e e' : ℕ} {Λ : ResidueLabels e} {Λ' : ResidueLabels e'}

/-- The coordinates of packed residue labels concatenate the two input tuples. -/
theorem Labelled.packResidueLabels_val (r : Λ) (s : Λ') :
    (packResidueLabels r s).val = Fin.append r.val s.val := rfl

private theorem externalProduct_label_pair (X : LabelledRESSet Λ) (Y : LabelledRESSet Λ')
    (x : X.domain) (y : Y.domain) :
    (X.externalProduct Y).label (gammaGroundRVPackPair X.domain Y.domain x y) =
      packResidueLabels (X.label x) (Y.label y) :=
  product_label_pack (resAsRV X 0 X.arity rfl) (resAsRV Y 0 Y.arity rfl)
    ⟨(x.val, y.val), x.property, y.property⟩

private def externalProductGraphBijection (X : LabelledRESSet Λ) (Y : LabelledRESSet Λ') :
    GammaGroundBijection (gammaGroundRVProductDomain (labelGraph X) (labelGraph Y))
      (labelGraph (X.externalProduct Y)) :=
  (labelGraphBijection (X.externalProduct Y)).comp
    ((gammaGroundRVPackBijection X.domain Y.domain).comp
      (((labelGraphBijection X).symm.prodMap (labelGraphBijection Y).symm).comp
        (gammaGroundRVPackBijection (labelGraph X) (labelGraph Y)).symm))

private theorem externalProductGraphBijection_preserves
    (X : LabelledRESSet Λ) (Y : LabelledRESSet Λ')
    (z : gammaGroundRVProductDomain (labelGraph X) (labelGraph Y)) (i : Fin (e + e')) :
    ((externalProductGraphBijection X Y).map z).val (labelIndex (X.externalProduct Y) i) =
      z.val (packedCoordinates (labelIndex X) (labelIndex Y) i) := by
  obtain ⟨u, v, rfl⟩ := exists_gammaGroundRVPackPair _ _ z
  obtain ⟨x, rfl⟩ := (labelGraphBijection X).bijective.surjective u
  obtain ⟨y, rfl⟩ := (labelGraphBijection Y).bijective.surjective v
  change ((labelGraphBijection (X.externalProduct Y)).map
    ((gammaGroundRVPackBijection X.domain Y.domain).map
      (((labelGraphBijection X).symm.prodMap (labelGraphBijection Y).symm).map
        (gammaGroundRVUnpack (labelGraph X) (labelGraph Y)
          (gammaGroundRVPackPair (labelGraph X) (labelGraph Y) _ _))))).val _ = _
  rw [gammaGroundRVUnpack_pair]
  change ((labelGraphBijection (X.externalProduct Y)).map
    (gammaGroundRVPackPair X.domain Y.domain
      ((labelGraphBijection X).symm.map ((labelGraphBijection X).map x))
      ((labelGraphBijection Y).symm.map ((labelGraphBijection Y).map y)))).val _ = _
  have hx : (labelGraphBijection X).symm.map ((labelGraphBijection X).map x) = x :=
    GammaGroundMap.inverse_apply _ _ _
  have hy : (labelGraphBijection Y).symm.map ((labelGraphBijection Y).map y) = y :=
    GammaGroundMap.inverse_apply _ _ _
  rw [hx, hy, labelGraphBijection_apply, labelIndex, Fin.append_right, externalProduct_label_pair]
  change Fin.append (X.label x).val (Y.label y).val i =
    Fin.append ((labelGraphBijection X).map x).val ((labelGraphBijection Y).map y).val
      (packedCoordinates (labelIndex X) (labelIndex Y) i)
  rw [labelGraphBijection_apply, labelGraphBijection_apply]
  exact Fin.addCases (fun j => by simp [packedCoordinates, labelIndex])
    (fun j => by simp [packedCoordinates, labelIndex]) i

/-- Realization of a Cartesian product of residue families is the external product of their classes. -/
theorem Labelled.realizeFamily_externalProduct (X : LabelledRESSet Λ) (Y : LabelledRESSet Λ') :
    realizeFamily (X.externalProduct Y) =
      K0.push (labelSpaceProductMap e e')
        (K0.extProd _ _ (realizeFamily X) (realizeFamily Y)) := by
  let A := labelGraph X
  let B := labelGraph Y
  let P := gammaGroundRVProductDomain A B
  let Z := X.externalProduct Y
  let f := externalProductGraphBijection X Y
  let a := packedCoordinates (labelIndex X) (labelIndex Y)
  have hP := puiseuxTrace_finite P (product_finite A B (labelGraph_finite X) (labelGraph_finite Y))
  have he := traceIso_preserves f a (labelIndex Z) (externalProductGraphBijection_preserves X Y)
  have hv (x : puiseuxTrace P) (i : Fin (e + e')) : valuePattern x.val (a i) = 0 := by
    change value (taggedRVEquiv (x.val (a i))) = 0
    rw [← he x i]
    exact puiseuxTrace_label_value Z ((puiseuxTraceBijection f).map x) i
  change forwardLabelValue (puiseuxTrace (labelGraph Z))
    (puiseuxTrace_finite _ (labelGraph_finite Z)) (labelIndex Z) = _
  rw [← forwardLabelValue_bijection (puiseuxTrace P) (puiseuxTrace (labelGraph Z))
    hP _ a (labelIndex Z) hv (puiseuxTrace_label_value Z) (puiseuxTraceBijection f)
    (fun x i => (he x i).symm)]
  apply forwardLabelValue_externalProduct (puiseuxTrace A) (puiseuxTrace B)
  intro u
  rw [mem_puiseuxTrace, mem_puiseuxTrace, mem_puiseuxTrace]
  exact rv_product_mem_projections A B _

end ProductLaws

section RealizedProducts

namespace Labelled

variable {e e' : ℕ} {Λ : ResidueLabels e} {Λ' : ResidueLabels e'}

open SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section4 DiamondIntegral.Section5 DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Hm
open DiamondIntegral.Section8.Closed (ambient)

local instance volumeLawsCarrierStructure5 : SpecialTransformations.Milestone0.LRV.Structure Carrier := canonicalInterpret

/-- Packing residue points of complex tuples concatenates their coordinates. -/
theorem packResidueLabels_complexTuple (x : Fin e → ℂ) (y : Fin e' → ℂ)
    (hx : elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ x) ∈ Λ.carrier)
    (hy : elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ y) ∈ Λ'.carrier) :
    (packResidueLabels (Λ := Λ) (Λ' := Λ') ⟨_, hx⟩ ⟨_, hy⟩).val =
      elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ Fin.append x y) := by
  change Fin.append (elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ x))
    (elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ y)) = _
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Function.comp_apply, Fin.append_left, Fin.append_right]

open private familyDifference from MotivicDualitySection2.LabelledVolume

/-- Relative realization carries the residue product to the transported external product. -/
theorem RelRES.realize_externalProduct (x : RelRES Λ) (y : RelRES Λ') :
    realize (residueLabelProduct Λ Λ') (externalProduct x y) =
      K0.push (labelSpaceProductMap e e') (K0.extProd _ _ (realize Λ x) (realize Λ' y)) := by
  conv_rhs => rw [(familyDifference x).property, (familyDifference y).property]
  simp only [externalProduct, map_sub, realize_classOf, realizeFamily_externalProduct,
    AddMonoidHom.sub_apply, sub_sub_sub_comm]

/-- Localized realization carries the residue product to the transported localized external product. -/
theorem RelRES.realizeLocalized_externalProduct (x : RelRES.Localized Λ) (y : RelRES.Localized Λ') :
    realizeLocalized (residueLabelProduct Λ Λ') (localizedExternalProduct x y) =
      RS.push (labelSpaceProductMap e e')
        (RS.extProd _ _ (realizeLocalized Λ x) (realizeLocalized Λ' y)) := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (affine Λ) x
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj (affine Λ') y
  rw [mul_comm x] at ha
  rw [mul_comm y] at hb
  have hx : RS.ofK0 _ (realize Λ a) = (Lunit : Rloc) ^ n • realizeLocalized Λ x := by
    rw [← realizeLocalized_algebraMap, ← ha, realizeLocalized_affine_pow_mul]
  have hy : RS.ofK0 _ (realize Λ' b) = (Lunit : Rloc) ^ m • realizeLocalized Λ' y := by
    rw [← realizeLocalized_algebraMap, ← hb, realizeLocalized_affine_pow_mul]
  have hclear := congrArg (realizeLocalized (residueLabelProduct Λ Λ'))
    (congrArg₂ localizedExternalProduct ha hb)
  rw [localizedExternalProduct_affine_pow_left, localizedExternalProduct_affine_pow_right,
    realizeLocalized_affine_pow_mul, realizeLocalized_affine_pow_mul,
    localizedExternalProduct_algebraMap, realizeLocalized_algebraMap, realize_externalProduct,
    ← RS.push_ofK0, ← RS.extProd_ofK0, hx, hy] at hclear
  apply RS.Lunit_pow_smul_injective m
  apply RS.Lunit_pow_smul_injective n
  simp only [map_smul, LinearMap.smul_apply] at hclear
  rwa [smul_comm ((Lunit : Rloc) ^ m) ((Lunit : Rloc) ^ n)] at hclear

/-- The bounded volume of a labelled product is the transported external product of the volumes. -/
theorem labelledVolB_product (A : LabelledVFObject Λ.toGammaGroundDefSet)
    (B : LabelledVFObject Λ'.toGammaGroundDefSet) :
    labelledVolB (Λ := residueLabelProduct Λ Λ') (A.product B) =
      K0.push (labelSpaceProductMap e e') (K0.extProd _ _ (labelledVolB A) (labelledVolB B)) := by
  rw [labelledVolB, evalBMod_integral_product, RelRES.realize_externalProduct, labelledVolB, labelledVolB]

/-- The geometric volume of a labelled product is the transported external product of the volumes. -/
theorem labelledVolG_product (A : LabelledVFObject Λ.toGammaGroundDefSet)
    (B : LabelledVFObject Λ'.toGammaGroundDefSet) :
    labelledVolG (Λ := residueLabelProduct Λ Λ') (A.product B) =
      RS.push (labelSpaceProductMap e e') (RS.extProd _ _ (labelledVolG A) (labelledVolG B)) := by
  rw [labelledVolG, evalGMod_integral_product, RelRES.realizeLocalized_externalProduct,
    labelledVolG, labelledVolG]

end Labelled

end RealizedProducts

section RelabellingLaws

open Classical AlgebraicGeometry TopologicalSpace Topology FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.EquivariantVariety DiamondIntegral.Section8.Hm
open DiamondIntegral.Section4.Section3RVCodeBridge
open DiamondIntegral.Section8.Closed (ambient)
open RVMeasuredCharts

namespace PiecewiseMorphism

variable {B B' : Object} {C : Set B.scheme}

/-- Piecewise pushforward on the localized relative groups. -/
def pushLocalized (g : PiecewiseMorphism B B' C) : RS B →ₗ[Rloc] RS B' :=
  letI := g.finite
  letI (i : g.index) := g.immersion i
  ∑ i, (RS.push (g.map i)).comp (RS.restrict (g.inclusion i))

/-- Localized piecewise pushforward extends the unlocalized map. -/
theorem pushLocalized_ofK0 (g : PiecewiseMorphism B B' C) (x : K0 B) :
    g.pushLocalized (RS.ofK0 B x) = RS.ofK0 B' (g.push x) := by
  let := g.finite
  let (i : g.index) := g.immersion i
  simp only [pushLocalized, LinearMap.sum_apply, LinearMap.comp_apply,
    RS.restrict_ofK0, RS.push_ofK0, push_apply, map_sum]

end PiecewiseMorphism

namespace Labelled

variable {e e' k : ℕ} {Λ : ResidueLabels e} {Λ' : ResidueLabels e'}

local notation "LabelMap" => GammaGroundMap Λ.toGammaGroundDefSet Λ'.toGammaGroundDefSet

namespace RelRES

/-- Change the labels of a relative class by composing with a definable map. -/
def relabel (f : LabelMap) : RelRES Λ →+ RelRES Λ' :=
  liftAdd
    { value := fun X => classOf (X.relabel f)
      iso := fun F => class_iso ⟨F.bij, fun x => congrArg f (F.map_label x)⟩
      empty := fun X hX => class_empty (X.relabel f) hX
      scissor := fun X D hD => class_scissor (X.relabel f) D hD
      fibre := fun X γ hγ => by
        let iso {a : ℕ} (A : Labels a)
            (hA : ∀ i : Fin a, ((fun x : Fin a → RV0U => Values.vrv (x i)) '' A.carrier).Finite) :=
          X.scaleIso A hA
        have h {a : ℕ} (A : Labels a)
            (hA : ∀ i : Fin a, ((fun x : Fin a → RV0U => Values.vrv (x i)) '' A.carrier).Finite) :
            classOf ((X.scale A hA).relabel f) =
              classOf (((LabelledRESSet.constant Λ A hA).mul X).relabel f) :=
          class_iso ⟨(iso A hA).bij, fun x => congrArg f ((iso A hA).map_label x)⟩
        rw [← h, ← h]
        exact class_scale_fibre (X.relabel f) γ hγ }

/-- Relabelling takes the class of a family to that of its relabelled family. -/
@[simp] theorem relabel_classOf (f : LabelMap) (X : LabelledRESSet Λ) :
    relabel f (classOf X) = classOf (X.relabel f) :=
  liftAdd_classOf _ _

private theorem relabel_absoluteChart_mul (f : LabelMap) (x : Σ k, RESChart S_base k)
    (y : RelRES Λ) :
    relabel f (ofAbsolute Λ (RESDimensionFreeReduction.fromOrdinary S_base
      (RESOrdinaryRing.objectClass x.2)) * y) =
      ofAbsolute Λ' (RESDimensionFreeReduction.fromOrdinary S_base
        (RESOrdinaryRing.objectClass x.2)) * relabel f y := by
  induction y using add_induction with
  | hzero => simp
  | hclass X =>
    rw [ofAbsolute_chart, ofAbsolute_chart, ← class_scale, relabel_classOf, relabel_classOf,
      ← class_scale]
    rfl
  | hadd y z hy hz => rw [mul_add, map_add, map_add, mul_add, hy, hz]
  | hneg y hy => rw [mul_neg, map_neg, map_neg, mul_neg, hy]

/-- Relabelling commutes with multiplication by absolute residue classes. -/
theorem relabel_ofAbsolute_mul (f : LabelMap)
    (x : RESDimensionFreeReduction.Ring S_base) (y : RelRES Λ) :
    relabel f (ofAbsolute Λ x * y) = ofAbsolute Λ' x * relabel f y := by
  let q := (RESDimensionFreeReduction.fromOrdinary S_base).comp
    (Ideal.Quotient.mk (RESOrdinaryRing.relationIdeal S_base))
  have hq : Function.Surjective q :=
    Ideal.Quotient.mk_surjective.comp (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
  obtain ⟨x, rfl⟩ := hq x
  revert y
  induction x using FreeCommRing.induction_on with
  | neg_one =>
    intro y
    rw [q.map_neg, q.map_one, map_neg, map_one, neg_mul, one_mul, map_neg,
      map_neg, map_one, neg_mul, one_mul]
  | of x => exact relabel_absoluteChart_mul f x
  | add x z hx hz =>
    intro y
    rw [q.map_add, map_add, add_mul, map_add, hx, hz, map_add, add_mul]
  | mul x z hx hz =>
    intro y
    rw [q.map_mul, (ofAbsolute Λ).map_mul, mul_assoc, hx, hz, ← mul_assoc, ← map_mul]

private abbrev AbsRES := RESDimensionFreeReduction.Ring S_base

private abbrev absoluteLocalization (L : ResidueLabels e) :
    RelRES L →ₗ[AbsRES] Localized L :=
  (Algebra.linearMap (RelRES L) (Localized L)).restrictScalars AbsRES

private theorem absoluteLocalization_isLocalized (L : ResidueLabels e) :
    IsLocalizedModule (Submonoid.powers (RESAffineLocalization.dimensionFreeAffine S_base))
      (absoluteLocalization L) := by
  let : IsLocalizedModule
      (Submonoid.powers (algebraMap AbsRES (RelRES L) (RESAffineLocalization.dimensionFreeAffine S_base)))
      (Algebra.linearMap (RelRES L) (Localized L)) := by
    change IsLocalizedModule (Submonoid.powers (affine L))
      (Algebra.linearMap (RelRES L) (Localized L))
    infer_instance
  exact IsLocalizedModule.restrictScalars_powers _ (Algebra.linearMap (RelRES L) (Localized L))

private def relabelLinear (f : LabelMap) : RelRES Λ →ₗ[AbsRES] RelRES Λ' where
  __ := relabel f
  map_smul' x y := relabel_ofAbsolute_mul f x y

private def relabelLocalizedLinear (f : LabelMap) : Localized Λ →ₗ[AbsRES] Localized Λ' :=
  letI := absoluteLocalization_isLocalized Λ
  letI := absoluteLocalization_isLocalized Λ'
  IsLocalizedModule.map (Submonoid.powers (RESAffineLocalization.dimensionFreeAffine S_base))
    (absoluteLocalization Λ) (absoluteLocalization Λ') (relabelLinear f)

/-- Change the labels of a relative class with the affine class inverted. -/
def relabelLocalized (f : LabelMap) : Localized Λ →+ Localized Λ' :=
  (relabelLocalizedLinear f).toAddMonoidHom

/-- Relabelling localized classes extends relabelling on denominator-one classes. -/
theorem relabelLocalized_algebraMap (f : LabelMap) (x : RelRES Λ) :
    relabelLocalized f (algebraMap (RelRES Λ) (Localized Λ) x) =
      algebraMap (RelRES Λ') (Localized Λ') (relabel f x) := by
  let := absoluteLocalization_isLocalized Λ
  let := absoluteLocalization_isLocalized Λ'
  exact IsLocalizedModule.map_apply _ _ _ _ _

private theorem relabelLocalized_affine_pow_mul (f : LabelMap) (n : ℕ) (z : Localized Λ) :
    relabelLocalized f (algebraMap (RelRES Λ) (Localized Λ) (affine Λ) ^ n * z) =
      algebraMap (RelRES Λ') (Localized Λ') (affine Λ') ^ n * relabelLocalized f z := by
  have h {d : ℕ} (T : ResidueLabels d) (y : Localized T) :
      algebraMap (RelRES T) (Localized T) (affine T) ^ n * y =
        (RESAffineLocalization.dimensionFreeAffine S_base) ^ n • y := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply AbsRES (RelRES T),
      map_pow, map_pow]
    rfl
  rw [h, h]
  exact (relabelLocalizedLinear f).map_smul _ _

end RelRES

variable {L : Labels e} {L' : Labels e'}

/-- Compose the label of a VF object with a definable map of label spaces. -/
def LabelledVFObject.relabel (A : LabelledVFObject L) (f : GammaGroundMap L L') :
    LabelledVFObject L' :=
  ⟨A.A, f.comp A.h⟩

private def relabelFinite (f : GammaGroundMap L L') (X : LabelledRVObject L k)
    (hX : IsTotallyFinite X) : LabelledRVObject L' k where
  arity := X.arity
  domain := X.domain
  p := X.p
  label := f.comp X.label
  nonzero := X.nonzero
  fibre_finite _ y := (hX ⟨y, Set.mem_univ _⟩).subset fun _ h => Subtype.ext h.2

private def relabelPresentation {A : LabelledVFObject L} (P : Presentation A)
    (f : GammaGroundMap L L') : Presentation (A.relabel f) where
  N := P.N
  deg := P.deg
  obj i := relabelFinite f (P.obj i) (P.p_finite i)
  p_finite := P.p_finite
  part := P.part
  part_subset := P.part_subset
  disjoint := P.disjoint
  cover := P.cover
  bij := P.bij
  label i x := congrArg f (P.label i x)

private def relabelDecomposition (f : LabelMap) {X : LabelledRVObject Λ.toGammaGroundDefSet k}
    {hX : IsTotallyFinite X} (D : RelativeDecomposition X) :
    RelativeDecomposition (relabelFinite f X hX) where
  size := D.size
  pieces i :=
    { source := (D.pieces i).source
      source_subset := (D.pieces i).source_subset
      freeArity := (D.pieces i).freeArity
      freeArity_le := (D.pieces i).freeArity_le
      residue := (D.pieces i).residue
      gamma := (D.pieces i).gamma
      label := f.comp (D.pieces i).label
      bij := (D.pieces i).bij
      map_label u := congrArg f ((D.pieces i).map_label u) }
  disjoint := D.disjoint
  cover := D.cover

private theorem relabel_weightedSum (f : LabelMap) {X : LabelledRVObject Λ.toGammaGroundDefSet k}
    {hX : IsTotallyFinite X} (D : RelativeDecomposition X) (kind : EulerKind) :
    RelRES.relabel f (∑ i : Fin D.size,
      eulerWeight Λ kind _ (D.pieces i).gamma * RelRES.classOf (D.pieces i).residueFamily) =
      ∑ i : Fin D.size,
        eulerWeight Λ' kind _ ((relabelDecomposition f (hX := hX) D).pieces i).gamma *
          RelRES.classOf ((relabelDecomposition f (hX := hX) D).pieces i).residueFamily := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let a : RESDimensionFreeReduction.Ring S_base :=
    (gammaEuler small_S kind (D.pieces i).gamma : RESDimensionFreeReduction.Ring S_base) *
      (nativeTorusClass S_base) ^ (D.pieces i).freeArity
  have h (T : ResidueLabels e) :
      eulerWeight T kind _ (D.pieces i).gamma = RelRES.ofAbsolute T a := by
    simp only [eulerWeight, relativeTorus, a, map_mul, map_intCast, map_pow]
  rw [h, RelRES.relabel_ofAbsolute_mul, RelRES.relabel_classOf]
  simp only [a, map_mul, map_intCast, map_pow]
  rfl

private theorem evalB_relabelFinite (f : LabelMap) (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (hX : IsTotallyFinite X) :
    evalB (relabelFinite f X hX) hX = RelRES.relabel f (evalB X hX) := by
  obtain ⟨D⟩ := exists_relativeDecomposition Λ X hX
  rw [evalB_eq (X := relabelFinite f X hX) hX (relabelDecomposition f D), evalB_eq hX D]
  exact (relabel_weightedSum f (hX := hX) D .bounded).symm

private theorem evalG_relabelFinite (f : LabelMap) (X : LabelledRVObject Λ.toGammaGroundDefSet k)
    (hX : IsTotallyFinite X) :
    evalG (relabelFinite f X hX) hX = RelRES.relabelLocalized f (evalG X hX) := by
  obtain ⟨D⟩ := exists_relativeDecomposition Λ X hX
  rw [evalG_eq (X := relabelFinite f X hX) hX (relabelDecomposition f D), evalG_eq hX D]
  let p := algebraMap (RelRES Λ) (RelRES.Localized Λ) (RelRES.affine Λ)
  let q := algebraMap (RelRES Λ') (RelRES.Localized Λ') (RelRES.affine Λ')
  have hq : q * IsLocalization.Away.invSelf (RelRES.affine Λ') = 1 :=
    IsLocalization.Away.mul_invSelf _
  have hp : p * IsLocalization.Away.invSelf (RelRES.affine Λ) = 1 :=
    IsLocalization.Away.mul_invSelf _
  apply ((IsLocalization.Away.algebraMap_isUnit (RelRES.affine Λ')).pow k).mul_right_inj.mp
  rw [← RelRES.relabelLocalized_affine_pow_mul f, ← mul_assoc, ← mul_pow, hq, one_pow,
    one_mul, ← mul_assoc, ← mul_pow, hp, one_pow, one_mul,
    RelRES.relabelLocalized_algebraMap, relabel_weightedSum (hX := hX)]
  rfl

/-- The bounded evaluation of the integral commutes with relabelling. -/
theorem evalBMod_integral_relabel (A : LabelledVFObject Λ.toGammaGroundDefSet) (f : LabelMap) :
    evalBMod Λ' (integral (A.relabel f)) = RelRES.relabel f (evalBMod Λ (integral A)) := by
  obtain ⟨P⟩ := presentation_exists A
  rw [integral_eq (relabelPresentation P f), integral_eq P]
  simp only [Presentation.cls, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalBMod_labelledClass_of_totallyFinite _ ((relabelPresentation P f).p_finite i),
    evalBMod_labelledClass_of_totallyFinite _ (P.p_finite i)]
  exact evalB_relabelFinite f (P.obj i) (P.p_finite i)

/-- The geometric evaluation of the integral commutes with relabelling. -/
theorem evalGMod_integral_relabel (A : LabelledVFObject Λ.toGammaGroundDefSet) (f : LabelMap) :
    evalGMod Λ' (integral (A.relabel f)) =
      RelRES.relabelLocalized f (evalGMod Λ (integral A)) := by
  obtain ⟨P⟩ := presentation_exists A
  rw [integral_eq (relabelPresentation P f), integral_eq P]
  simp only [Presentation.cls, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalGMod_labelledClass_of_totallyFinite _ ((relabelPresentation P f).p_finite i),
    evalGMod_labelledClass_of_totallyFinite _ (P.p_finite i)]
  exact evalG_relabelFinite f (P.obj i) (P.p_finite i)

section PiecewiseRelabelling

variable {C : Set (labelSpace e).scheme} {D : Set (labelSpace e').scheme}
variable (hC : IsConstructible C) (hCT : C ⊆ torusLocus e)
variable (hD : IsConstructible D) (hDT : D ⊆ torusLocus e')
variable (g : PiecewiseMorphism (labelSpace e) (labelSpace e') C)
variable (hg : ∀ x : C, g.pointMap x ∈ D)

/-- Realization takes relabelling along a piecewise morphism to its pushforward. -/
theorem RelRES.realize_relabel_resMap (x : RelRES (resPoints C hC hCT)) :
    realize (resPoints D hD hDT) (relabel (resMap hC hCT hD hDT g hg) x) =
      g.push (realize (resPoints C hC hCT) x) := by
  have h : (realize _).comp (relabel (resMap hC hCT hD hDT g hg)) =
      g.push.comp (realize _) := by
    apply addHom_ext
    intro X
    simp only [AddMonoidHom.comp_apply, relabel_classOf]
    exact realize_resMap hC hCT hD hDT g hg X
  exact DFunLike.congr_fun h x

/-- Localized realization takes relabelling to localized piecewise pushforward. -/
theorem RelRES.realizeLocalized_relabel_resMap (z : RelRES.Localized (resPoints C hC hCT)) :
    realizeLocalized (resPoints D hD hDT) (relabelLocalized (resMap hC hCT hD hDT g hg) z) =
      g.pushLocalized (realizeLocalized (resPoints C hC hCT) z) := by
  let S := resPoints C hC hCT
  let T := resPoints D hD hDT
  let f := resMap hC hCT hD hDT g hg
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (affine S) z
  rw [mul_comm] at hx
  change realizeLocalized T (relabelLocalized f z) = g.pushLocalized (realizeLocalized S z)
  apply RS.Lunit_pow_smul_injective n
  rw [← realizeLocalized_affine_pow_mul, ← relabelLocalized_affine_pow_mul, hx,
    relabelLocalized_algebraMap, realizeLocalized_algebraMap, realize_relabel_resMap,
    ← map_smul, ← realizeLocalized_affine_pow_mul, hx, realizeLocalized_algebraMap,
    PiecewiseMorphism.pushLocalized_ofK0]

/-- The bounded volume of a relabelled object is the piecewise pushforward of its volume. -/
theorem labelledVolB_relabel_resMap (A : LabelledVFObject (resPoints C hC hCT).toGammaGroundDefSet) :
    labelledVolB (A.relabel (resMap hC hCT hD hDT g hg)) = g.push (labelledVolB A) := by
  rw [labelledVolB, evalBMod_integral_relabel, RelRES.realize_relabel_resMap, labelledVolB]

/-- The geometric volume of a relabelled object is the localized piecewise pushforward of its volume. -/
theorem labelledVolG_relabel_resMap (A : LabelledVFObject (resPoints C hC hCT).toGammaGroundDefSet) :
    labelledVolG (A.relabel (resMap hC hCT hD hDT g hg)) =
      g.pushLocalized (labelledVolG A) := by
  rw [labelledVolG, evalGMod_integral_relabel, RelRES.realizeLocalized_relabel_resMap, labelledVolG]

end PiecewiseRelabelling

end Labelled

end RelabellingLaws

end MotivicDuality.Section2
