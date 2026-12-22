import MotivicDualitySection2.LabelledIndependence
import MotivicDualitySection2.Background

/-! # Operations on the labelled VF integral -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2.Labelled

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)

open scoped BigOperators

variable {e : ℕ} {Λ : Labels e}

/-- The classes of labelled RV objects of degree at most `n` span this submodule. -/
def KLabelledRVModP.filtration (Λ : Labels e) (n : ℕ) :
    Submodule (KRVStar S_base) (KLabelledRVModP Λ) :=
  Submodule.span _ {a | ∃ (k : ℕ) (U : LabelledRVObject Λ k), k ≤ n ∧ labelledClass U = a}

/-- The VF dimension bounds the filtration of the integral. -/
theorem integral_mem_filtration {n : ℕ} (X : LabelledVFObject Λ)
    (hdim : DiamondIntegral.Section2.vfDimension X.A.domain.carrier ≤ (n : WithBot ℕ)) :
    integral X ∈ KLabelledRVModP.filtration Λ n := by
  obtain ⟨P, hP⟩ := presentation_exists_degree_le X hdim
  rw [integral_eq P, Presentation.cls]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨P.deg i, P.obj i, hP i, rfl⟩

/-- Lift a totally finite labelled RV object and retain its label on the lift. -/
def LabelledRVObject.liftObject {k : ℕ} (U : LabelledRVObject Λ k)
    (hU : IsTotallyFinite U) : LabelledVFObject Λ where
  A :=
    { vfArity := k
      rvArity := U.arity
      domain := labelledLift U
      finite := fun a => by
        let y : GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) k) :=
          ⟨DiamondIntegral.Section2.tupleRV 𝕌 a, Set.mem_univ _⟩
        refine ((hU y).image Subtype.val).subset ?_
        rintro t ⟨ht, hv⟩
        exact ⟨⟨t, ht⟩, Subtype.ext hv.symm, rfl⟩ }
  h := U.label.comp (labelledLiftProjection U)

/-- Integrating a labelled lift recovers the RV class in its given degree. -/
theorem integral_liftObject {k : ℕ} (U : LabelledRVObject Λ k) (hU : IsTotallyFinite U) :
    integral (U.liftObject hU) = labelledClass U := by
  let P : Presentation (U.liftObject hU) :=
    { N := 1
      deg := fun _ => k
      obj := fun _ => U
      p_finite := fun _ => hU
      part := fun _ => labelledLift U
      part_subset := fun _ => Set.Subset.rfl
      disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim
      cover := by
        change (⋃ _ : Fin 1, (labelledLift U).carrier) = (labelledLift U).carrier
        ext q
        constructor
        · intro hq
          obtain ⟨_, hq⟩ := Set.mem_iUnion.mp hq
          exact hq
        · intro hq
          exact Set.mem_iUnion.mpr ⟨0, hq⟩
      bij := fun _ => GammaGroundBijection.id (labelledLift U)
      label := fun _ _ => rfl }
  rw [integral_eq P]
  simp [Presentation.cls, P]

/-- Restrict a labelled VF object to the preimage of a definable set of labels. -/
def LabelledVFObject.cutObject (X : LabelledVFObject Λ) (C : Labels e) : LabelledVFObject Λ :=
  X.restrict (X.h.preimage C) (X.h.preimage_subset C)

private theorem mem_labelledLift_cutObj {k : ℕ} (C : Labels e) (U : LabelledRVObject Λ k)
    (q : (rawMixedSpace (M := 𝕌) k U.arity).Carrier) :
    q ∈ (labelledLift (cutObj C U)).carrier ↔
      ∃ hq : q ∈ (labelledLift U).carrier, (U.label (labelledLiftProjection U ⟨q, hq⟩)).val ∈ C.carrier := by
  constructor
  · rintro ⟨hq, hvol⟩
    obtain ⟨hu, hlabel⟩ := (mem_cutObj_domain C U q.2).mp hq
    exact ⟨⟨hu, hvol⟩, hlabel⟩
  · rintro ⟨hq, hlabel⟩
    exact ⟨(mem_cutObj_domain C U q.2).mpr ⟨hq.choose, hlabel⟩, hq.choose_spec⟩

private def Presentation.cutPart {X : LabelledVFObject Λ} (P : Presentation X) (C : Labels e)
    (i : Fin P.N) :=
  (P.bij i).inverseImage (labelledLift (cutObj C (P.obj i)))

private theorem Presentation.mem_cutPart {X : LabelledVFObject Λ} (P : Presentation X)
    (C : Labels e) (i : Fin P.N) (q : (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity).Carrier) :
    q ∈ (P.cutPart C i).carrier ↔
      ∃ a : P.part i, a.val = q ∧ (X.h ⟨a.val, P.part_subset i a.property⟩).val ∈ C.carrier := by
  constructor
  · rintro ⟨a, ha, hmem⟩
    obtain ⟨_, hlabel⟩ := (mem_labelledLift_cutObj C (P.obj i) ((P.bij i).map a).val).mp hmem
    exact ⟨a, ha, P.label i a ▸ hlabel⟩
  · rintro ⟨a, ha, hlabel⟩
    refine ⟨a, ha, (mem_labelledLift_cutObj C (P.obj i) ((P.bij i).map a).val).mpr ?_⟩
    exact ⟨((P.bij i).map a).property, (P.label i a).symm ▸ hlabel⟩

private def Presentation.cutLabels {X : LabelledVFObject Λ} (P : Presentation X) (C : Labels e) :
    Presentation (X.cutObject C) where
  N := P.N
  deg := P.deg
  obj i := cutObj C (P.obj i)
  p_finite i := (P.p_finite i).restrict _ _
  part i := P.cutPart C i
  part_subset i := by
    intro q hq
    obtain ⟨a, ha, hlabel⟩ := (P.mem_cutPart C i q).mp hq
    exact ⟨⟨a.val, P.part_subset i a.property⟩, ha, hlabel⟩
  disjoint i j hij := (P.disjoint i j hij).mono
    ((P.bij i).inverseImage_subset _) ((P.bij j).inverseImage_subset _)
  cover := by
    ext q
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨a, ha, hlabel⟩ := (P.mem_cutPart C i q).mp hi
      exact ⟨⟨a.val, P.part_subset i a.property⟩, ha, hlabel⟩
    · rintro ⟨a, rfl, hlabel⟩
      have ha : a.val ∈ ⋃ i, (P.part i).carrier := P.cover.symm ▸ a.property
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
      exact ⟨i, (P.mem_cutPart C i a.val).mpr ⟨⟨a.val, hi⟩, rfl, hlabel⟩⟩
  bij i := (P.bij i).restrictTarget _ fun q hq =>
    ((mem_labelledLift_cutObj C (P.obj i) q).mp hq).choose
  label i q := by
    let a : P.part i := ⟨q.val, (P.bij i).inverseImage_subset _ q.property⟩
    exact P.label i a

/-- Restricting the VF domain by its labels cuts the integral by the same label set. -/
theorem integral_cutObject (X : LabelledVFObject Λ) (C : Labels e) :
    integral (X.cutObject C) = cut Λ C (integral X) := by
  obtain ⟨P⟩ := presentation_exists X
  rw [integral_eq (P.cutLabels C), integral_eq P, Presentation.cls, Presentation.cls, map_sum]
  exact Finset.sum_congr rfl fun i _ => (cut_class C (P.obj i)).symm

/-! ## External products -/

/-- Pack the two label spaces into one tuple of RV coordinates. -/
def labelProduct {e e' : ℕ} (Λ : Labels e) (Λ' : Labels e') : Labels (e + e') :=
  gammaGroundRVProductDomain Λ Λ'

section RVProducts

variable {e' k l : ℕ} {Λ' : Labels e'}

/-- Take the external product of two labelled RV objects. -/
def LabelledRVObject.product (X : LabelledRVObject Λ k) (Y : LabelledRVObject Λ' l) :
    LabelledRVObject (labelProduct Λ Λ') (k + l) where
  arity := X.arity + Y.arity
  domain := gammaGroundRVProductDomain X.domain Y.domain
  p := gammaGroundRVAppendTargets.comp
    ((X.p.prodMap Y.p).comp (gammaGroundRVUnpack X.domain Y.domain))
  label := (gammaGroundRVPackBijection Λ Λ').map.comp
    ((X.label.prodMap Y.label).comp (gammaGroundRVUnpack X.domain Y.domain))
  nonzero a i := by
    let ab := gammaGroundRVUnpack X.domain Y.domain a
    change (rvAppend (X.p ⟨ab.val.1, ab.property.1⟩).val
      (Y.p ⟨ab.val.2, ab.property.2⟩).val i).val ≠ iRVZero
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [rvAppend, Fin.append_left] using X.nonzero ⟨ab.val.1, ab.property.1⟩ j
    · simpa only [rvAppend, Fin.append_right] using Y.nonzero ⟨ab.val.2, ab.property.2⟩ j
  fibre_finite r y := by
    let y₁ : Fin k → RV0U := y ∘ Fin.castAdd l
    let y₂ : Fin l → RV0U := y ∘ Fin.natAdd k
    let unpack := gammaGroundRVUnpack X.domain Y.domain
    let r₁ := GammaGroundMap.prodFst Λ Λ' (gammaGroundRVUnpack Λ Λ' r)
    let r₂ := GammaGroundMap.prodSnd Λ Λ' (gammaGroundRVUnpack Λ Λ' r)
    let split : gammaGroundRVProductDomain X.domain Y.domain → X.domain × Y.domain := fun a =>
      (⟨(unpack a).val.1, (unpack a).property.1⟩, ⟨(unpack a).val.2, (unpack a).property.2⟩)
    have hsplit_inj : Function.Injective split := by
      intro a b h
      apply (gammaGroundRVPackBijection X.domain Y.domain).symm.bijective.injective
      exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h))
    have hprod_fin := (X.fibre_finite r₁ y₁).prod (Y.fibre_finite r₂ y₂)
    refine (hprod_fin.preimage hsplit_inj.injOn).subset ?_
    intro a ⟨hr, hp⟩
    have hlabel : (X.label.prodMap Y.label) (unpack a) = gammaGroundRVUnpack Λ Λ' r := by
      apply (gammaGroundRVPackBijection Λ Λ').bijective.injective
      exact hr.trans ((gammaGroundRVPackBijection Λ Λ').map.apply_inverse
        (gammaGroundRVPackBijection Λ Λ').bijective r).symm
    refine ⟨⟨congrArg (GammaGroundMap.prodFst Λ Λ') hlabel, ?_⟩,
      ⟨congrArg (GammaGroundMap.prodSnd Λ Λ') hlabel, ?_⟩⟩
    · funext j
      have h := congrFun hp (Fin.castAdd l j)
      change rvAppend (X.p (split a).1).val (Y.p (split a).2).val (Fin.castAdd l j) = _ at h
      simpa only [rvAppend, Fin.append_left, y₁, Function.comp_apply] using h
    · funext j
      have h := congrFun hp (Fin.natAdd k j)
      change rvAppend (X.p (split a).1).val (Y.p (split a).2).val (Fin.natAdd k j) = _ at h
      simpa only [rvAppend, Fin.append_right, y₂, Function.comp_apply] using h

/-- The product of totally finite labelled RV objects is totally finite. -/
theorem IsTotallyFinite.product {X : LabelledRVObject Λ k} {Y : LabelledRVObject Λ' l}
    (hX : IsTotallyFinite X) (hY : IsTotallyFinite Y) : IsTotallyFinite (X.product Y) :=
  (GammaGroundMap.finiteFibres_of_injective gammaGroundRVAppendTargets_injective).comp
    ((hX.prodMap hY).comp (GammaGroundMap.finiteFibres_of_injective
      (gammaGroundRVPackBijection X.domain Y.domain).symm.bijective.injective))

open private gammaGroundRVUnpack_pack from MotivicDualitySection2.LabelledRV

private theorem product_label_pack (X : LabelledRVObject Λ k) (Y : LabelledRVObject Λ' l)
    (u : X.domain.prod Y.domain) :
    (X.product Y).label ((gammaGroundRVPackBijection X.domain Y.domain).map u) =
      (gammaGroundRVPackBijection Λ Λ').map ((X.label.prodMap Y.label) u) := by
  change (gammaGroundRVPackBijection Λ Λ').map
    ((X.label.prodMap Y.label) (gammaGroundRVUnpack X.domain Y.domain
      ((gammaGroundRVPackBijection X.domain Y.domain).map u))) = _
  rw [gammaGroundRVUnpack_pack]

private theorem scale_label_pack {m : ℕ} (V : RVObjectOver S_base m) (X : LabelledRVObject Λ k)
    (u : V.domain.prod X.domain) :
    (X.scale V).label ((gammaGroundRVPackBijection V.domain X.domain).map u) =
      X.label ⟨u.val.2, u.property.2⟩ := by
  change X.label (GammaGroundMap.prodSnd V.domain X.domain
    (gammaGroundRVUnpack V.domain X.domain ((gammaGroundRVPackBijection V.domain X.domain).map u))) = _
  rw [gammaGroundRVUnpack_pack]
  rfl

private def productScaleLeft {m : ℕ} (V : RVObjectOver S_base m)
    (X : LabelledRVObject Λ k) (Y : LabelledRVObject Λ' l) :
    LabelledRVIso ((X.scale V).product Y) ((X.product Y).scale V) where
  bij := (gammaGroundRVPackBijection V.domain (X.product Y).domain).comp
    (((GammaGroundBijection.id V.domain).prodMap (gammaGroundRVPackBijection X.domain Y.domain)).comp
      ((GammaGroundBijection.prodAssoc V.domain X.domain Y.domain).comp
        (((gammaGroundRVPackBijection V.domain X.domain).symm.prodMap
          (GammaGroundBijection.id Y.domain)).comp
          (gammaGroundRVPackBijection (X.scale V).domain Y.domain).symm)))
  map_label w := by
    let u := gammaGroundRVUnpack (X.scale V).domain Y.domain w
    let v := gammaGroundRVUnpack V.domain X.domain ⟨u.val.1, u.property.1⟩
    let xy : X.domain.prod Y.domain := ⟨(v.val.2, u.val.2), v.property.2, u.property.2⟩
    let vxy : V.domain.prod (X.product Y).domain :=
      ⟨(v.val.1, ((gammaGroundRVPackBijection X.domain Y.domain).map xy).val),
        v.property.1, ((gammaGroundRVPackBijection X.domain Y.domain).map xy).property⟩
    change ((X.product Y).scale V).label
      ((gammaGroundRVPackBijection V.domain (X.product Y).domain).map vxy) = _
    rw [scale_label_pack]
    change (X.product Y).label ((gammaGroundRVPackBijection X.domain Y.domain).map xy) = _
    rw [product_label_pack]
    rfl

private def productScaleRight {m : ℕ} (V : RVObjectOver S_base m)
    (X : LabelledRVObject Λ k) (Y : LabelledRVObject Λ' l) :
    LabelledRVIso (X.product (Y.scale V)) ((X.product Y).scale V) where
  bij := (gammaGroundRVPackBijection V.domain (X.product Y).domain).comp
    (((GammaGroundBijection.id V.domain).prodMap (gammaGroundRVPackBijection X.domain Y.domain)).comp
      (((GammaGroundBijection.id V.domain).prodMap (GammaGroundBijection.prodSwap Y.domain X.domain)).comp
        ((GammaGroundBijection.prodAssoc V.domain Y.domain X.domain).comp
          ((GammaGroundBijection.prodSwap X.domain (V.domain.prod Y.domain)).comp
            (((GammaGroundBijection.id X.domain).prodMap (gammaGroundRVPackBijection V.domain Y.domain).symm).comp
              (gammaGroundRVPackBijection X.domain (Y.scale V).domain).symm)))))
  map_label w := by
    let u := gammaGroundRVUnpack X.domain (Y.scale V).domain w
    let v := gammaGroundRVUnpack V.domain Y.domain ⟨u.val.2, u.property.2⟩
    let xy : X.domain.prod Y.domain := ⟨(u.val.1, v.val.2), u.property.1, v.property.2⟩
    let vxy : V.domain.prod (X.product Y).domain :=
      ⟨(v.val.1, ((gammaGroundRVPackBijection X.domain Y.domain).map xy).val),
        v.property.1, ((gammaGroundRVPackBijection X.domain Y.domain).map xy).property⟩
    change ((X.product Y).scale V).label
      ((gammaGroundRVPackBijection V.domain (X.product Y).domain).map vxy) = _
    rw [scale_label_pack]
    change (X.product Y).label ((gammaGroundRVPackBijection X.domain Y.domain).map xy) = _
    rw [product_label_pack]
    rfl

end RVProducts

section RVProductRelations

open private gammaGroundRVUnpack_pack gammaGroundRVUnpack_mono
  gammaGroundRVProductDomain_empty_left gammaGroundRVProductDomain_empty_right
  gammaGroundRVProductDomain_sdiff_left gammaGroundRVProductDomain_sdiff_right
  from MotivicDualitySection2.LabelledRV

variable {e e' k l k' l' : ℕ} {Λ : Labels e} {Λ' : Labels e'}

private def productIso {X : LabelledRVObject Λ k} {X' : LabelledRVObject Λ k'}
    {Y : LabelledRVObject Λ' l} {Y' : LabelledRVObject Λ' l'}
    (F : LabelledRVIso X X') (G : LabelledRVIso Y Y') :
    LabelledRVIso (X.product Y) (X'.product Y') where
  bij := (gammaGroundRVPackBijection X'.domain Y'.domain).comp
    ((F.bij.prodMap G.bij).comp (gammaGroundRVPackBijection X.domain Y.domain).symm)
  map_label w := by
    let p := gammaGroundRVUnpack X.domain Y.domain w
    change (gammaGroundRVPackBijection Λ Λ').map ((X'.label.prodMap Y'.label)
      (gammaGroundRVUnpack X'.domain Y'.domain ((gammaGroundRVPackBijection X'.domain Y'.domain).map
        ((F.bij.prodMap G.bij).map p)))) = (gammaGroundRVPackBijection Λ Λ').map
      ((X.label.prodMap Y.label) p)
    rw [gammaGroundRVUnpack_pack]
    congr 1
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (F.map_label ⟨p.val.1, p.property.1⟩))
      (congrArg Subtype.val (G.map_label ⟨p.val.2, p.property.2⟩))

private theorem productDomain_mono {n m : ℕ} {A A' : Labels n} {B B' : Labels m}
    (hA : A.carrier ⊆ A'.carrier) (hB : B.carrier ⊆ B'.carrier) :
    (gammaGroundRVProductDomain A B).carrier ⊆ (gammaGroundRVProductDomain A' B').carrier := by
  intro t ht
  obtain ⟨a, ha, b, hb, rfl⟩ := (mem_gammaGroundRVProductDomain A B t).mp ht
  exact (mem_gammaGroundRVProductDomain A' B' _).mpr ⟨a, hA ha, b, hB hb, rfl⟩

private def productRestrictIso (X : LabelledRVObject Λ k) (Y : LabelledRVObject Λ' l)
    {A : Labels X.arity} {B : Labels Y.arity} {D : Labels (X.arity + Y.arity)}
    (hA : A.carrier ⊆ X.domain.carrier) (hB : B.carrier ⊆ Y.domain.carrier)
    (hD : D.carrier ⊆ (X.product Y).domain.carrier)
    (hEq : (gammaGroundRVProductDomain A B).carrier = D.carrier) :
    LabelledRVIso ((X.restrict A hA).product (Y.restrict B hB)) ((X.product Y).restrict D hD) where
  bij := GammaGroundBijection.ofCarrierEq hEq
  map_label w := by
    let u := gammaGroundRVUnpack A B w
    let v := gammaGroundRVUnpack X.domain Y.domain ⟨w.val, hD (hEq.le w.property)⟩
    have huv : v.val = u.val := gammaGroundRVUnpack_mono hA hB w (hD (hEq.le w.property))
    apply Subtype.ext
    change rvAppend (X.label ⟨v.val.1, v.property.1⟩).val (Y.label ⟨v.val.2, v.property.2⟩).val =
      rvAppend (X.label ⟨u.val.1, hA u.property.1⟩).val (Y.label ⟨u.val.2, hB u.property.2⟩).val
    exact congrArg₂ rvAppend (congrArg (fun a : X.domain => (X.label a).val)
      (Subtype.ext (congrArg Prod.fst huv)))
      (congrArg (fun b : Y.domain => (Y.label b).val) (Subtype.ext (congrArg Prod.snd huv)))

private def restrictSelfIso {e k : ℕ} {Λ : Labels e} (X : LabelledRVObject Λ k) :
    LabelledRVIso X (X.restrict X.domain subset_rfl) where
  bij := GammaGroundBijection.id X.domain
  map_label _ := rfl

private theorem productScissorLeft (X : LabelledRVObject Λ k) (Y : LabelledRVObject Λ' l)
    (A : Labels X.arity) (hA : A.carrier ⊆ X.domain.carrier) :
    labelledClass₀ ((X.restrict A hA).product Y) +
      labelledClass₀ ((X.restrict (X.domain.sdiff A) (fun _ h => h.1)).product Y) =
      labelledClass₀ (X.product Y) := by
  let D := gammaGroundRVProductDomain A Y.domain
  have hD : D.carrier ⊆ (X.product Y).domain.carrier := productDomain_mono hA subset_rfl
  let F := restrictSelfIso Y
  have h₁ := productIso (LabelledRVIso.id (X.restrict A hA)) F
  have h₂ := productIso (LabelledRVIso.id (X.restrict (X.domain.sdiff A) (fun _ h => h.1))) F
  rw [labelledClass₀_iso rfl (productRestrictIso X Y hA subset_rfl hD rfl |>.comp h₁),
    labelledClass₀_iso rfl
      (productRestrictIso X Y (A := X.domain.sdiff A) (B := Y.domain)
        (D := (X.product Y).domain.sdiff D) (fun _ h => h.1) subset_rfl (fun _ h => h.1)
        (gammaGroundRVProductDomain_sdiff_left X.domain A Y.domain).symm |>.comp h₂)]
  exact labelledClass₀_scissor (X.product Y) D hD

private theorem productScissorRight (X : LabelledRVObject Λ k) (Y : LabelledRVObject Λ' l)
    (B : Labels Y.arity) (hB : B.carrier ⊆ Y.domain.carrier) :
    labelledClass₀ (X.product (Y.restrict B hB)) +
      labelledClass₀ (X.product (Y.restrict (Y.domain.sdiff B) (fun _ h => h.1))) =
      labelledClass₀ (X.product Y) := by
  let D := gammaGroundRVProductDomain X.domain B
  have hD : D.carrier ⊆ (X.product Y).domain.carrier := productDomain_mono subset_rfl hB
  let F := restrictSelfIso X
  have h₁ := productIso F (LabelledRVIso.id (Y.restrict B hB))
  have h₂ := productIso F (LabelledRVIso.id (Y.restrict (Y.domain.sdiff B) (fun _ h => h.1)))
  rw [labelledClass₀_iso rfl (productRestrictIso X Y subset_rfl hB hD rfl |>.comp h₁),
    labelledClass₀_iso rfl
      (productRestrictIso X Y (A := X.domain) (B := Y.domain.sdiff B)
        (D := (X.product Y).domain.sdiff D) subset_rfl (fun _ h => h.1) (fun _ h => h.1)
        (gammaGroundRVProductDomain_sdiff_right X.domain Y.domain B).symm |>.comp h₂)]
  exact labelledClass₀_scissor (X.product Y) D hD

end RVProductRelations

section RVProductDescent

open private kLabelledRV_lift kLabelledRV_lift_class kLabelledRV_addHom_ext
  gammaGroundRVProductDomain_empty_left gammaGroundRVProductDomain_empty_right
  from MotivicDualitySection2.LabelledRV
open private descendLabelledLinear' descendLabelledLinear'_class kLabelledRVModP_addHom_ext
  from MotivicDualitySection2.LabelledGerms

variable {e e' k l : ℕ} {Λ : Labels e} {Λ' : Labels e'}

private def productWithLeft (X : LabelledRVObject Λ k) :
    KLabelledRVModP Λ' →ₗ[KRVStar S_base] KLabelledRVModP (labelProduct Λ Λ') :=
  descendLabelledLinear' (fun A => ⟨k + A.1, X.product A.2⟩)
    (fun _ _ h F => ⟨congrArg (k + ·) h, ⟨productIso (LabelledRVIso.id X) F⟩⟩)
    (gammaGroundRVProductDomain_empty_right X.domain _ rfl)
    (fun _ Y B hB => productScissorRight X Y B hB)
    (fun m l' V Y => ⟨Nat.add_left_comm k m l', ⟨productScaleRight V X Y⟩⟩)

private theorem productWithLeft_class (X : LabelledRVObject Λ k) (Y : LabelledRVObject Λ' l) :
    productWithLeft X (labelledClass Y) = labelledClass (X.product Y) :=
  descendLabelledLinear'_class _ Y

private def productWithRight (Y : LabelledRVObject Λ' l) :
    KLabelledRVModP Λ →ₗ[KRVStar S_base] KLabelledRVModP (labelProduct Λ Λ') :=
  descendLabelledLinear' (fun A => ⟨A.1 + l, A.2.product Y⟩)
    (fun _ _ h F => ⟨congrArg (· + l) h, ⟨productIso F (LabelledRVIso.id Y)⟩⟩)
    (gammaGroundRVProductDomain_empty_left _ Y.domain rfl)
    (fun _ X A hA => productScissorLeft X Y A hA)
    (fun m k' V X => ⟨Nat.add_assoc m k' l, ⟨productScaleLeft V X Y⟩⟩)

private theorem productWithRight_class (X : LabelledRVObject Λ k) (Y : LabelledRVObject Λ' l) :
    productWithRight Y (labelledClass X) = labelledClass (X.product Y) :=
  descendLabelledLinear'_class _ X

private def externalProductPrequot (Λ : Labels e) (Λ' : Labels e') :
    KLabelledRV Λ →+ KLabelledRVModP Λ' →+ KLabelledRVModP (labelProduct Λ Λ') :=
  kLabelledRV_lift
    { toFun := fun A => (productWithLeft A.2).toAddMonoidHom
      iso := fun {A B} h => by
        obtain ⟨_, X⟩ := A
        obtain ⟨_, X'⟩ := B
        obtain ⟨rfl, ⟨F⟩⟩ := h
        apply kLabelledRVModP_addHom_ext
        intro l Y
        change productWithLeft X (labelledClass Y) = productWithLeft X' (labelledClass Y)
        rw [productWithLeft_class, productWithLeft_class]
        exact labelledClass_iso rfl (productIso F (LabelledRVIso.id Y))
      empty := by
        apply kLabelledRVModP_addHom_ext
        intro l Y
        change productWithLeft (LabelledRVObject.empty Λ 0) (labelledClass Y) = 0
        rw [productWithLeft_class]
        exact labelledClass_eq_zero_of_empty _
          (gammaGroundRVProductDomain_empty_left _ Y.domain rfl)
      scissor := fun {A B D E} h => by
        obtain ⟨k, X, A, hA, rfl, rfl, rfl, rfl⟩ := h
        apply kLabelledRVModP_addHom_ext
        intro l Y
        change productWithLeft (X.restrict A hA) (labelledClass Y) +
          productWithLeft (X.restrict (X.domain.sdiff A) (fun _ h => h.1)) (labelledClass Y) =
          productWithLeft X (labelledClass Y) +
          productWithLeft (LabelledRVObject.empty Λ 0) (labelledClass Y)
        simp only [productWithLeft_class]
        rw [labelledClass_eq_zero_of_empty ((LabelledRVObject.empty Λ 0).product Y)
          (gammaGroundRVProductDomain_empty_left _ Y.domain rfl), add_zero]
        change (pSubmodule (labelProduct Λ Λ')).mkQ
            (labelledClass₀ ((X.restrict A hA).product Y)) +
          (pSubmodule (labelProduct Λ Λ')).mkQ
            (labelledClass₀ ((X.restrict (X.domain.sdiff A) (fun _ h => h.1)).product Y)) =
          (pSubmodule (labelProduct Λ Λ')).mkQ (labelledClass₀ (X.product Y))
        rw [← map_add, productScissorLeft X Y A hA] }

private theorem externalProductPrequot_class (X : LabelledRVObject Λ k) :
    externalProductPrequot Λ Λ' (labelledClass₀ X) = (productWithLeft X).toAddMonoidHom :=
  kLabelledRV_lift_class _ X

private theorem eval_externalProductPrequot (Y : LabelledRVObject Λ' l) (x : KLabelledRV Λ) :
    externalProductPrequot Λ Λ' x (labelledClass Y) =
      productWithRight Y ((pSubmodule Λ).mkQ x) := by
  have h : (AddMonoidHom.eval (labelledClass Y)).comp (externalProductPrequot Λ Λ') =
      (productWithRight Y).toAddMonoidHom.comp (pSubmodule Λ).mkQ.toAddMonoidHom := by
    apply kLabelledRV_addHom_ext
    intro k X
    change externalProductPrequot Λ Λ' (labelledClass₀ X) (labelledClass Y) =
      productWithRight Y (labelledClass X)
    rw [externalProductPrequot_class]
    exact (productWithLeft_class X Y).trans (productWithRight_class X Y).symm
  exact DFunLike.congr_fun h x

/-- The external product is additive in each labelled Grothendieck class. -/
def externalProduct (Λ : Labels e) (Λ' : Labels e') :
    KLabelledRVModP Λ →+ KLabelledRVModP Λ' →+ KLabelledRVModP (labelProduct Λ Λ') :=
  QuotientAddGroup.lift (pSubmodule Λ).toAddSubgroup (externalProductPrequot Λ Λ') (by
    intro x hx
    change externalProductPrequot Λ Λ' x = 0
    apply kLabelledRVModP_addHom_ext
    intro l Y
    change externalProductPrequot Λ Λ' x (labelledClass Y) = 0
    rw [eval_externalProductPrequot]
    change productWithRight Y (Submodule.Quotient.mk x) = 0
    rw [(Submodule.Quotient.mk_eq_zero (pSubmodule Λ)).mpr hx, map_zero])

/-- The external product sends object classes to the class of the product object. -/
theorem externalProduct_class (X : LabelledRVObject Λ k) (Y : LabelledRVObject Λ' l) :
    externalProduct Λ Λ' (labelledClass X) (labelledClass Y) = labelledClass (X.product Y) := by
  change externalProductPrequot Λ Λ' (labelledClass₀ X) (labelledClass Y) = _
  rw [externalProductPrequot_class]
  exact productWithLeft_class X Y

end RVProductDescent

section VFProducts

variable {e' : ℕ} {Λ' : Labels e'}

/-- The product of two VF objects with the pair of their original labels. -/
def LabelledVFObject.product (X : LabelledVFObject Λ) (Y : LabelledVFObject Λ') :
    LabelledVFObject (labelProduct Λ Λ') where
  A := X.A.product Y.A
  h := (gammaGroundRVPack Λ Λ').toImage.comp
    ((X.h.prodMap Y.h).comp (gammaGroundMixedUnpack X.A.domain Y.A.domain))

private abbrev MixedDefSet (n r : ℕ) :=
  GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n r)

private def mixedPackBijection {n r m s : ℕ} (A : MixedDefSet n r) (B : MixedDefSet m s) :
    GammaGroundBijection (A.prod B) (gammaGroundMixedProductDomain A B) :=
  ⟨(gammaGroundMixedPack A B).toImage,
    (gammaGroundMixedPack A B).toImage_bijective (gammaGroundMixedPack_injective A B)⟩

private theorem labelledLift_product_carrier {k l : ℕ}
    (U : LabelledRVObject Λ k) (V : LabelledRVObject Λ' l) :
    (labelledLift (U.product V)).carrier =
      (gammaGroundMixedProductDomain (labelledLift U) (labelledLift V)).carrier := by
  ext q
  rw [mem_gammaGroundMixedProductDomain]
  constructor
  · rintro ⟨hq, hp⟩
    let a : (U.product V).domain := ⟨q.2, hq⟩
    let z := gammaGroundRVUnpack U.domain V.domain a
    have hz := gammaRVUnpack_value U.domain V.domain a
    change DiamondIntegral.Section2.tupleRV 𝕌 q.1 =
      rvAppend (U.p ⟨z.val.1, z.property.1⟩).val (V.p ⟨z.val.2, z.property.2⟩).val at hp
    have hzU : z.val.1 = q.2 ∘ Fin.castAdd V.arity := congrArg Prod.fst hz
    have hzV : z.val.2 = q.2 ∘ Fin.natAdd U.arity := congrArg Prod.snd hz
    have hu : q.2 ∘ Fin.castAdd V.arity ∈ U.domain.carrier := hzU ▸ z.property.1
    have hv : q.2 ∘ Fin.natAdd U.arity ∈ V.domain.carrier := hzV ▸ z.property.2
    refine ⟨⟨hu, ?_⟩, ⟨hv, ?_⟩⟩
    · have heu : (⟨q.2 ∘ Fin.castAdd V.arity, hu⟩ : U.domain) = ⟨z.val.1, z.property.1⟩ :=
        Subtype.ext hzU.symm
      rw [heu]
      funext i
      exact (congrFun hp (Fin.castAdd l i)).trans (Fin.append_left _ _ i)
    · have hev : (⟨q.2 ∘ Fin.natAdd U.arity, hv⟩ : V.domain) = ⟨z.val.2, z.property.2⟩ :=
        Subtype.ext hzV.symm
      rw [hev]
      funext i
      exact (congrFun hp (Fin.natAdd k i)).trans (Fin.append_right _ _ i)
  · rintro ⟨⟨hu, hpu⟩, ⟨hv, hpv⟩⟩
    let u : U.domain := ⟨q.2 ∘ Fin.castAdd V.arity, hu⟩
    let v : V.domain := ⟨q.2 ∘ Fin.natAdd U.arity, hv⟩
    have hq : (gammaGroundRVPackPair U.domain V.domain u v).val = q.2 := Fin.append_castAdd_natAdd
    have hmem : q.2 ∈ (U.product V).domain.carrier :=
      hq ▸ (gammaGroundRVPackPair U.domain V.domain u v).property
    refine ⟨hmem, ?_⟩
    have ha : (⟨q.2, hmem⟩ : (U.product V).domain) = gammaGroundRVPackPair U.domain V.domain u v :=
      Subtype.ext hq.symm
    rw [ha]
    change DiamondIntegral.Section2.tupleRV 𝕌 q.1 =
      rvAppend (U.p ⟨(gammaGroundRVUnpack _ _ (gammaGroundRVPackPair _ _ u v)).val.1, _⟩).val
        (V.p ⟨(gammaGroundRVUnpack _ _ (gammaGroundRVPackPair _ _ u v)).val.2, _⟩).val
    rw [gammaGroundRVUnpack_pair]
    change DiamondIntegral.Section2.tupleRV 𝕌 q.1 = rvAppend (U.p u).val (V.p v).val
    rw [← hpu, ← hpv]
    exact Fin.append_castAdd_natAdd.symm

private def labelledLiftProductBijection {k l : ℕ}
    (U : LabelledRVObject Λ k) (V : LabelledRVObject Λ' l) :
    GammaGroundBijection ((labelledLift U).prod (labelledLift V)) (labelledLift (U.product V)) :=
  (GammaGroundBijection.ofCarrierEq (labelledLift_product_carrier U V).symm).comp
    (mixedPackBijection (labelledLift U) (labelledLift V))

private theorem labelledLiftProductBijection_label {k l : ℕ}
    (U : LabelledRVObject Λ k) (V : LabelledRVObject Λ' l)
    (ab : (labelledLift U).prod (labelledLift V)) :
    (U.product V).label
        (labelledLiftProjection (U.product V) ((labelledLiftProductBijection U V).map ab)) =
      gammaGroundRVPackPair Λ Λ'
        (U.label (labelledLiftProjection U ⟨ab.val.1, ab.property.1⟩))
        (V.label (labelledLiftProjection V ⟨ab.val.2, ab.property.2⟩)) := by
  let u := labelledLiftProjection U ⟨ab.val.1, ab.property.1⟩
  let v := labelledLiftProjection V ⟨ab.val.2, ab.property.2⟩
  have h : labelledLiftProjection (U.product V) ((labelledLiftProductBijection U V).map ab) =
      gammaGroundRVPackPair U.domain V.domain u v := Subtype.ext rfl
  rw [h]
  change gammaGroundRVPackPair Λ Λ'
      (U.label ⟨(gammaGroundRVUnpack _ _ (gammaGroundRVPackPair _ _ u v)).val.1, _⟩)
      (V.label ⟨(gammaGroundRVUnpack _ _ (gammaGroundRVPackPair _ _ u v)).val.2, _⟩) = _
  rw [gammaGroundRVUnpack_pair]

private theorem mixedUnpack_congr {n r m s : ℕ}
    {A C : MixedDefSet n r} {B D : MixedDefSet m s}
    (a : gammaGroundMixedProductDomain A B) (b : gammaGroundMixedProductDomain C D)
    (h : a.val = b.val) :
    (gammaGroundMixedUnpack A B a).val = (gammaGroundMixedUnpack C D b).val := by
  rw [gammaMixedUnpack_value, gammaMixedUnpack_value, h]

private theorem mixedProduct_subset {n r m s : ℕ}
    {A C : MixedDefSet n r} {B D : MixedDefSet m s}
    (hA : A.carrier ⊆ C.carrier) (hB : B.carrier ⊆ D.carrier) :
    (gammaGroundMixedProductDomain A B).carrier ⊆ (gammaGroundMixedProductDomain C D).carrier := by
  intro q hq
  rw [mem_gammaGroundMixedProductDomain] at hq ⊢
  exact ⟨hA hq.1, hB hq.2⟩

private theorem productPresentation_label {X : LabelledVFObject Λ} {Y : LabelledVFObject Λ'}
    (P : Presentation X) (Q : Presentation Y) (i : Fin P.N) (j : Fin Q.N)
    (x : gammaGroundMixedProductDomain (P.part i) (Q.part j)) :
    ((P.obj i).product (Q.obj j)).label
      (labelledLiftProjection ((P.obj i).product (Q.obj j))
        ((labelledLiftProductBijection (P.obj i) (Q.obj j)).map
          (((P.bij i).prodMap (Q.bij j)).map (gammaGroundMixedUnpack (P.part i) (Q.part j) x)))) =
      (X.product Y).h ⟨x.val, mixedProduct_subset (P.part_subset i) (Q.part_subset j) x.property⟩ := by
  let ab := gammaGroundMixedUnpack (P.part i) (Q.part j) x
  let a : P.part i := ⟨ab.val.1, ab.property.1⟩
  let b : Q.part j := ⟨ab.val.2, ab.property.2⟩
  let ab' := gammaGroundMixedUnpack X.A.domain Y.A.domain
    ⟨x.val, mixedProduct_subset (P.part_subset i) (Q.part_subset j) x.property⟩
  have h : ab.val = ab'.val := mixedUnpack_congr x _ rfl
  rw [labelledLiftProductBijection_label]
  change gammaGroundRVPackPair Λ Λ'
      ((P.obj i).label (labelledLiftProjection (P.obj i) ((P.bij i).map a)))
      ((Q.obj j).label (labelledLiftProjection (Q.obj j) ((Q.bij j).map b))) =
    gammaGroundRVPackPair Λ Λ' (X.h ⟨ab'.val.1, ab'.property.1⟩) (Y.h ⟨ab'.val.2, ab'.property.2⟩)
  rw [P.label i a, Q.label j b]
  exact congrArg₂ (gammaGroundRVPackPair Λ Λ')
    (congrArg X.h (Subtype.ext (congrArg Prod.fst h)))
    (congrArg Y.h (Subtype.ext (congrArg Prod.snd h)))

/-- Products of two partitions give a presentation of the external product. -/
def Presentation.product {X : LabelledVFObject Λ} {Y : LabelledVFObject Λ'}
    (P : Presentation X) (Q : Presentation Y) : Presentation (X.product Y) := by
  let index : Fin (P.N * Q.N) ≃ Fin P.N × Fin Q.N := finProdFinEquiv.symm
  refine {
    N := P.N * Q.N
    deg := fun t => P.deg (index t).1 + Q.deg (index t).2
    obj := fun t => (P.obj (index t).1).product (Q.obj (index t).2)
    p_finite := fun t => IsTotallyFinite.product (P.p_finite _) (Q.p_finite _)
    part := fun t => gammaGroundMixedProductDomain (P.part (index t).1) (Q.part (index t).2)
    part_subset := fun t => mixedProduct_subset (P.part_subset (index t).1) (Q.part_subset (index t).2)
    disjoint := ?_
    cover := ?_
    bij := fun t => (labelledLiftProductBijection (P.obj (index t).1) (Q.obj (index t).2)).comp
      (((P.bij (index t).1).prodMap (Q.bij (index t).2)).comp
        (mixedPackBijection (P.part (index t).1) (Q.part (index t).2)).symm)
    label := fun t => productPresentation_label P Q (index t).1 (index t).2 }
  · intro i j hij
    refine Set.disjoint_left.mpr fun {q} hi hj => hij (index.injective (Prod.ext ?_ ?_))
    · exact by_contra fun h => Set.disjoint_left.mp (P.disjoint _ _ h)
        ((mem_gammaGroundMixedProductDomain _ _ q).mp hi).1
        ((mem_gammaGroundMixedProductDomain _ _ q).mp hj).1
    · exact by_contra fun h => Set.disjoint_left.mp (Q.disjoint _ _ h)
        ((mem_gammaGroundMixedProductDomain _ _ q).mp hi).2
        ((mem_gammaGroundMixedProductDomain _ _ q).mp hj).2
  · ext q
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      exact mixedProduct_subset (P.part_subset (index t).1) (Q.part_subset (index t).2) ht
    · intro hq
      obtain ⟨ha, hb⟩ := (mem_gammaGroundMixedProductDomain _ _ q).mp hq
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (P.cover.symm ▸ ha)
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (Q.cover.symm ▸ hb)
      refine ⟨index.symm (i, j), (mem_gammaGroundMixedProductDomain _ _ q).mpr ?_⟩
      simpa only [Equiv.apply_symm_apply] using And.intro hi hj

/-- The integral of an external product is the external product of the integrals. -/
theorem integral_product (X : LabelledVFObject Λ) (Y : LabelledVFObject Λ') :
    integral (X.product Y) = externalProduct Λ Λ' (integral X) (integral Y) := by
  obtain ⟨P⟩ := presentation_exists X
  obtain ⟨Q⟩ := presentation_exists Y
  rw [integral_eq (P.product Q), integral_eq P, integral_eq Q]
  change (∑ t : Fin (P.N * Q.N),
       labelledClass ((P.obj (finProdFinEquiv.symm t).1).product (Q.obj (finProdFinEquiv.symm t).2))) = _
  rw [(finProdFinEquiv (m := P.N) (n := Q.N)).symm.sum_comp
    (fun t => labelledClass ((P.obj t.1).product (Q.obj t.2))), Fintype.sum_prod_type]
  unfold Presentation.cls
  rw [map_sum (externalProduct Λ Λ'), AddMonoidHom.coe_finsetSum, Finset.sum_apply]
  simp only [map_sum, externalProduct_class]

end VFProducts


section AbsoluteProduct

open DiamondIntegral.Section5
open Algebra.GrothendieckAddGroup

open private gammaGroundRVUnpack_pack from MotivicDualitySection2.LabelledRV

private abbrev absoluteIdeal : Ideal (KRVStar S_base) := Ideal.span {Section2.sigma}

private abbrev absoluteRVQuotient := KRVStar S_base ⧸ absoluteIdeal

/-- The absolute quotient ring acts on the labelled quotient by external products. -/
instance labelledQuotientModule (Λ : Labels e) :
    Module absoluteRVQuotient (KLabelledRVModP Λ) := by
  change Module (KRVStar S_base ⧸ absoluteIdeal)
    (KLabelledRV Λ ⧸ absoluteIdeal • (⊤ : Submodule (KRVStar S_base) (KLabelledRV Λ)))
  infer_instance

private theorem absolute_smul_class {l k : ℕ}
    (V : RVObjectOver S_base l) (U : LabelledRVObject Λ k) :
    Ideal.Quotient.mk absoluteIdeal (rvClass V) • labelledClass U = labelledClass (U.scale V) := by
  change Submodule.Quotient.mk (rvClass V • labelledClass₀ U) = labelledClass (U.scale V)
  exact congrArg Submodule.Quotient.mk (moduleHom_class Λ V U)

private abbrev trivialLabels : Labels 0 :=
  GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) 0)

private abbrev labelTrivially (A : VFStarObject S_base) : LabelledVFObject trivialLabels where
  A := A
  h := GammaGroundMap.ofGlobal A.domain trivialLabels
    ((rvSelectCoordinates Fin.elim0 (DefSet.univ (rawRVSpace A.rvArity) S_base.real)).comp
      (universalProductSnd (rawVFSpace (M := 𝕌) A.vfArity) (rawRVSpace A.rvArity) S_base.real))
    (fun _ => Set.mem_univ _)

private def underlyingRV {k : ℕ} (U : LabelledRVObject Λ k)
    (hU : IsTotallyFinite U) : RVObjectOver S_base k where
  arity := U.arity
  domain := U.domain
  volume := U.p
  finite := hU
  nonzero := U.nonzero

private theorem labelledLift_underlyingRV {k : ℕ} (U : LabelledRVObject Λ k)
    (hU : IsTotallyFinite U) :
    (labelledLift U).carrier = (liftRV (underlyingRV U hU)).domain.carrier := by
  ext q
  change (∃ hq : q.2 ∈ U.domain.carrier,
      DiamondIntegral.Section2.tupleRV 𝕌 q.1 = (U.p ⟨q.2, hq⟩).val) ↔
    (∃ u : U.domain, u.val = q.2 ∧ (U.p u).val = DiamondIntegral.Section2.tupleRV 𝕌 q.1)
  constructor
  · rintro ⟨hq, hv⟩
    exact ⟨⟨q.2, hq⟩, rfl, hv.symm⟩
  · rintro ⟨⟨u, hu⟩, rfl, hv⟩
    exact ⟨hu, hv.symm⟩

set_option maxHeartbeats 800000 in
private theorem absoluteIntegral_eq_sum (A : VFStarObject S_base)
    (P : Presentation (labelTrivially A)) :
    Section2.eq_2_3 (vfClass A) =
      ∑ i, Ideal.Quotient.mk absoluteIdeal (rvClass (underlyingRV (P.obj i) (P.p_finite i))) := by
  have hc (q : (rawMixedSpace (M := 𝕌) A.vfArity A.rvArity).Carrier) :
      q ∈ A.domain.carrier ↔ ∃ i, q ∈ (P.part i).carrier := by
    have hcover : (⋃ i, (P.part i).carrier) = A.domain.carrier := P.cover
    rw [← hcover]
    exact Set.mem_iUnion
  have hP := nativeVFSemiringClass_finite_partition A P.part P.disjoint hc
  let ofVF : GammaGroundVFPositiveSemiring ambient.hc S_base →+* KVFStar S_base :=
    ofRingHom
  let f : GammaGroundVFPositiveSemiring ambient.hc S_base →+ absoluteRVQuotient :=
    Section2.eq_2_3.toAddMonoidHom.comp ofVF.toAddMonoidHom
  change f (gammaGroundVFSemiringClass A) = _
  rw [hP, map_sum f]
  apply Finset.sum_congr rfl
  intro i _
  let V := underlyingRV (P.obj i) (P.p_finite i)
  let e : GammaGroundBijection (P.part i) (liftRV V).domain :=
    (GammaGroundBijection.ofCarrierEq (labelledLift_underlyingRV _ _)).comp (P.bij i)
  have he : gammaGroundVFSemiringClass
      (A.restrict (P.part i) (fun q hq => (hc q).mpr ⟨i, hq⟩)) =
      gammaGroundVFSemiringClass (liftRV V) := nativePositiveVFClass_bijection e
  rw [he]
  exact Section2.eq_2_3_lift_class V

private def relabelFinite {e' k : ℕ} {Λ' : Labels e'} (f : GammaGroundMap Λ Λ')
    (U : LabelledRVObject Λ k) (hU : IsTotallyFinite U) : LabelledRVObject Λ' k where
  arity := U.arity
  domain := U.domain
  p := U.p
  label := f.comp U.label
  nonzero := U.nonzero
  fibre_finite _ y := (hU ⟨y, Set.mem_univ _⟩).subset fun _ h => Subtype.ext h.2

private def relabelVF {e' : ℕ} {Λ' : Labels e'} (f : GammaGroundMap Λ Λ')
    (X : LabelledVFObject Λ) : LabelledVFObject Λ' :=
  ⟨X.A, f.comp X.h⟩

private def Presentation.relabel {e' : ℕ} {Λ' : Labels e'} (f : GammaGroundMap Λ Λ')
    {X : LabelledVFObject Λ} (P : Presentation X) : Presentation (relabelVF f X) where
  N := P.N
  deg := P.deg
  obj i := relabelFinite f (P.obj i) (P.p_finite i)
  p_finite := P.p_finite
  part := P.part
  part_subset := P.part_subset
  disjoint := P.disjoint
  cover := P.cover
  bij i := P.bij i
  label i x := congrArg f (P.label i x)

private def discardTrivialLabel (Λ : Labels e) : GammaGroundMap (labelProduct trivialLabels Λ) Λ :=
  (GammaGroundMap.prodSnd trivialLabels Λ).comp (gammaGroundRVUnpack trivialLabels Λ)

private theorem relabel_product_class {k l : ℕ} (V : LabelledRVObject trivialLabels k)
    (U : LabelledRVObject Λ l) (hV : IsTotallyFinite V) (hU : IsTotallyFinite U) :
    labelledClass (relabelFinite (discardTrivialLabel Λ) (V.product U) (hV.product hU)) =
      labelledClass (U.scale (underlyingRV V hV)) := by
  refine labelledClass_iso rfl ⟨GammaGroundBijection.id (V.product U).domain, ?_⟩
  intro u
  change U.label (GammaGroundMap.prodSnd V.domain U.domain
    (gammaGroundRVUnpack V.domain U.domain u)) =
      GammaGroundMap.prodSnd trivialLabels Λ
        (gammaGroundRVUnpack trivialLabels Λ
          ((gammaGroundRVPackBijection trivialLabels Λ).map
            ((V.label.prodMap U.label) (gammaGroundRVUnpack V.domain U.domain u))))
  rw [gammaGroundRVUnpack_pack]
  rfl

/-- Take the product with an absolute VF object and retain the labelled factor's label. -/
def LabelledVFObject.scale (A : VFStarObject S_base) (X : LabelledVFObject Λ) :
    LabelledVFObject Λ :=
  relabelVF (discardTrivialLabel Λ) ((labelTrivially A).product X)

/-- The integral of a product with an absolute VF object is the action of its absolute integral. -/
theorem integral_scale (A : VFStarObject S_base) (X : LabelledVFObject Λ) :
    integral (X.scale A) = Section2.eq_2_3 (vfClass A) • integral X := by
  obtain ⟨P⟩ := presentation_exists (labelTrivially A)
  obtain ⟨Q⟩ := presentation_exists X
  change integral (relabelVF (discardTrivialLabel Λ) ((labelTrivially A).product X)) = _
  rw [integral_eq ((P.product Q).relabel (discardTrivialLabel Λ)), integral_eq Q,
    absoluteIntegral_eq_sum A P, Presentation.cls, Presentation.cls, Fintype.sum_smul_sum,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i => ?_
  let ij : Fin P.N × Fin Q.N := finProdFinEquiv.symm i
  exact (relabel_product_class (P.obj ij.1) (Q.obj ij.2) (P.p_finite ij.1)
    (Q.p_finite ij.2)).trans (absolute_smul_class _ _).symm

end AbsoluteProduct

end MotivicDuality.Section2.Labelled
