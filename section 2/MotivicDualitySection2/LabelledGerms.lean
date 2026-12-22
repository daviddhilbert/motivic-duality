import MotivicDualitySection2.LabelledRV
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundCompactness
import Batteries.Tactic.OpenPrivate

/-! # Restrictions and germs of labelled RV classes -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace MotivicDuality.Section2.Labelled

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)

local notation "Labels" => fun e : ℕ =>
  GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)

/-! ## Grothendieck group helpers -/

section LabelledGrothendieckHelpers

open private kLabelledRV_lift kLabelledRV_lift_class kLabelledRV_addHom_ext
  from MotivicDualitySection2.LabelledRV

variable {e : ℕ} {Λ : Labels e}

private theorem kLabelledRVModP_addHom_ext {G : Type*} [AddCommGroup G]
    {f g : KLabelledRVModP Λ →+ G}
    (h : ∀ (k : ℕ) (X : LabelledRVObject Λ k), f (labelledClass X) = g (labelledClass X)) :
    f = g := by
  ext x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (pSubmodule Λ) x
  have hcomp : f.comp (pSubmodule Λ).mkQ.toAddMonoidHom =
      g.comp (pSubmodule Λ).mkQ.toAddMonoidHom := by
    apply kLabelledRV_addHom_ext
    intro k X
    exact h k X
  exact DFunLike.congr_fun hcomp y

private theorem krvStar_subring_eq_top' (S : Subring (KRVStar S_base))
    (h : ∀ (l : ℕ) (V : RVObjectOver S_base l), rvClass V ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, rfl⟩ := Algebra.GrothendieckAddGroup.exists_eq_sub_of x
  let qHom := PositiveGrothendieck.quotientHom
    (gammaGroundRVSemiringPresentation ambient.hc S_base)
  let ofH : GammaGroundRVPositiveSemiring ambient.hc S_base →+* KRVStar S_base :=
    Algebra.GrothendieckAddGroup.ofRingHom
  have hpos : ∀ c : GammaGroundRVPositiveSemiring ambient.hc S_base, ofH c ∈ S := by
    intro c
    obtain ⟨p, rfl⟩ :=
      (PositiveGrothendieck.congruence
        (gammaGroundRVSemiringPresentation ambient.hc S_base)).mk'_surjective c
    induction p using MvPolynomial.induction_on with
    | C n =>
      change ofH (qHom (MvPolynomial.C n)) ∈ S
      induction n with
      | zero =>
        rw [MvPolynomial.C.map_zero, qHom.map_zero, ofH.map_zero]
        exact S.zero_mem
      | succ n ih =>
        rw [MvPolynomial.C.map_add, MvPolynomial.C.map_one,
          qHom.map_add, qHom.map_one, ofH.map_add, ofH.map_one]
        exact S.add_mem ih S.one_mem
    | add p q ihp ihq =>
      change ofH (qHom (p + q)) ∈ S
      rw [qHom.map_add, ofH.map_add]
      exact S.add_mem ihp ihq
    | mul_X p A ihp =>
      change ofH (qHom (p * MvPolynomial.X A)) ∈ S
      rw [qHom.map_mul, ofH.map_mul]
      exact S.mul_mem ihp (h A.1 A.2)
  exact S.sub_mem (hpos a) (hpos b)

private def descendLabelledLinear' {e₁ e₂ : ℕ} {Λ₁ : Labels e₁} {Λ₂ : Labels e₂}
    (F : (Σ k : ℕ, LabelledRVObject Λ₁ k) → (Σ k : ℕ, LabelledRVObject Λ₂ k))
    (hiso : ∀ A B, A.1 = B.1 → LabelledRVIso A.2 B.2 →
      (F A).1 = (F B).1 ∧ Nonempty (LabelledRVIso (F A).2 (F B).2))
    (hempty : (F ⟨0, LabelledRVObject.empty Λ₁ 0⟩).2.domain.carrier = ∅)
    (hscissor : ∀ (k : ℕ) (X : LabelledRVObject Λ₁ k)
      (Y : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity))
      (hY : Y.carrier ⊆ X.domain.carrier),
      labelledClass₀ (F ⟨k, X.restrict Y hY⟩).2 +
        labelledClass₀ (F ⟨k, X.restrict (X.domain.sdiff Y) (fun _ h => h.1)⟩).2 =
        labelledClass₀ (F ⟨k, X⟩).2)
    (hscale : ∀ (l k : ℕ) (V : RVObjectOver S_base l) (X : LabelledRVObject Λ₁ k),
      (F ⟨l + k, X.scale V⟩).1 = l + (F ⟨k, X⟩).1 ∧
        Nonempty (LabelledRVIso (F ⟨l + k, X.scale V⟩).2 ((F ⟨k, X⟩).2.scale V))) :
    KLabelledRVModP Λ₁ →ₗ[KRVStar S_base] KLabelledRVModP Λ₂ := by
  let f₀ : KLabelledRV Λ₁ →+ KLabelledRV Λ₂ :=
    kLabelledRV_lift
      { toFun := fun A => labelledClass₀ (F A).2
        iso := fun {A B} h => by
          obtain ⟨hdeg, ⟨iso⟩⟩ := h
          obtain ⟨hdeg', ⟨iso'⟩⟩ := hiso A B hdeg iso
          exact labelledClass₀_iso hdeg' iso'
        empty := labelledClass₀_eq_zero_of_empty _ hempty
        scissor := fun {A B D E} h => by
          obtain ⟨k, X, Y, hY, rfl, rfl, rfl, rfl⟩ := h
          rw [labelledClass₀_eq_zero_of_empty _ hempty, add_zero]
          exact hscissor k X Y hY }
  have hf₀_class : ∀ (k : ℕ) (X : LabelledRVObject Λ₁ k),
      f₀ (labelledClass₀ X) = labelledClass₀ (F ⟨k, X⟩).2 :=
    fun _ X => kLabelledRV_lift_class _ X
  have hsmul : ∀ (r : KRVStar S_base) (x : KLabelledRV Λ₁), f₀ (r • x) = r • f₀ x := by
    let S : Subring (KRVStar S_base) :=
      { carrier := {r | ∀ x, f₀ (r • x) = r • f₀ x}
        one_mem' := fun x => by rw [one_smul, one_smul]
        zero_mem' := fun x => by
          rw [zero_smul (M₀ := KRVStar S_base) x, zero_smul (M₀ := KRVStar S_base) (f₀ x),
            f₀.map_zero]
        add_mem' := fun {a b} ha hb x => by rw [add_smul, add_smul, map_add, ha x, hb x]
        neg_mem' := fun {a} ha x => by rw [neg_smul, neg_smul, map_neg, ha x]
        mul_mem' := fun {a b} ha hb x => by rw [mul_smul, mul_smul, ha (b • x), hb x] }
    have htop : S = ⊤ := by
      apply krvStar_subring_eq_top'
      intro l V
      change ∀ x, f₀ (rvClass V • x) = rvClass V • f₀ x
      have hhom : f₀.comp (moduleHom Λ₁ (rvClass V)) = (moduleHom Λ₂ (rvClass V)).comp f₀ := by
        apply kLabelledRV_addHom_ext
        intro k X
        change f₀ (moduleHom Λ₁ (rvClass V) (labelledClass₀ X)) =
          moduleHom Λ₂ (rvClass V) (f₀ (labelledClass₀ X))
        rw [moduleHom_class, hf₀_class, hf₀_class, moduleHom_class]
        obtain ⟨hdeg, ⟨iso⟩⟩ := hscale l k V X
        exact labelledClass₀_iso hdeg iso
      intro x
      exact DFunLike.congr_fun hhom x
    intro r
    exact (htop.ge (Set.mem_univ r) : r ∈ S)
  let fLin : KLabelledRV Λ₁ →ₗ[KRVStar S_base] KLabelledRV Λ₂ :=
    { __ := f₀, map_smul' := hsmul }
  have hmap : pSubmodule Λ₁ ≤ (pSubmodule Λ₂).comap fLin := by
    unfold pSubmodule
    refine Submodule.smul_le.mpr fun r hr x _ => ?_
    rw [Submodule.mem_comap, map_smul]
    exact Submodule.smul_mem_smul hr trivial
  exact Submodule.mapQ (pSubmodule Λ₁) (pSubmodule Λ₂) fLin hmap

private theorem descendLabelledLinear'_class {e₁ e₂ : ℕ} {Λ₁ : Labels e₁} {Λ₂ : Labels e₂}
    (F : (Σ k : ℕ, LabelledRVObject Λ₁ k) → (Σ k : ℕ, LabelledRVObject Λ₂ k))
    {hiso : ∀ A B, A.1 = B.1 → LabelledRVIso A.2 B.2 →
      (F A).1 = (F B).1 ∧ Nonempty (LabelledRVIso (F A).2 (F B).2)}
    {hempty : (F ⟨0, LabelledRVObject.empty Λ₁ 0⟩).2.domain.carrier = ∅}
    {hscissor : ∀ (k : ℕ) (X : LabelledRVObject Λ₁ k)
      (Y : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity))
      (hY : Y.carrier ⊆ X.domain.carrier),
      labelledClass₀ (F ⟨k, X.restrict Y hY⟩).2 +
        labelledClass₀ (F ⟨k, X.restrict (X.domain.sdiff Y) (fun _ h => h.1)⟩).2 =
        labelledClass₀ (F ⟨k, X⟩).2}
    {hscale : ∀ (l k : ℕ) (V : RVObjectOver S_base l) (X : LabelledRVObject Λ₁ k),
      (F ⟨l + k, X.scale V⟩).1 = l + (F ⟨k, X⟩).1 ∧
        Nonempty (LabelledRVIso (F ⟨l + k, X.scale V⟩).2 ((F ⟨k, X⟩).2.scale V))}
    {k : ℕ} (X : LabelledRVObject Λ₁ k) :
    descendLabelledLinear' F hiso hempty hscissor hscale (labelledClass X) =
      labelledClass (F ⟨k, X⟩).2 := by
  unfold descendLabelledLinear' labelledClass
  rw [Submodule.mapQ_apply]
  exact congrArg Submodule.Quotient.mk (kLabelledRV_lift_class _ X)

end LabelledGrothendieckHelpers

/-! ## Restriction of labelled objects and classes -/

/-- Restrict a labelled RV object to the points with labels in `D`. -/
def cutObj {e k : ℕ} {Λ : Labels e} (D : Labels e) (X : LabelledRVObject Λ k) :
    LabelledRVObject Λ k :=
  X.restrict (X.label.preimage D) (X.label.preimage_subset D)

/-- Membership in the domain of `cutObj D X`. -/
theorem mem_cutObj_domain {e k : ℕ} {Λ : Labels e} (D : Labels e) (X : LabelledRVObject Λ k)
    (x : Fin X.arity → RV0U) :
    x ∈ (cutObj D X).domain.carrier ↔
      ∃ hx : x ∈ X.domain.carrier, (X.label ⟨x, hx⟩).val ∈ D.carrier := by
  constructor
  · rintro ⟨a, rfl, ha⟩
    exact ⟨a.property, ha⟩
  · rintro ⟨hx, hD⟩
    exact ⟨⟨x, hx⟩, rfl, hD⟩

section CutHelpers

open private gammaGroundRVUnpack_pack gammaGroundRVUnpack_mono
  from MotivicDualitySection2.LabelledRV

variable {e : ℕ} {Λ : Labels e}

private def restrictCarrierEqIso {k : ℕ} (X : LabelledRVObject Λ k)
    {A B : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity)}
    (hA : A.carrier ⊆ X.domain.carrier) (hB : B.carrier ⊆ X.domain.carrier)
    (hAB : A.carrier = B.carrier) :
    LabelledRVIso (X.restrict A hA) (X.restrict B hB) where
  bij := GammaGroundBijection.ofCarrierEq hAB
  map_label _ := rfl

private def cutObjIso (D : Labels e) {k l : ℕ} {X : LabelledRVObject Λ k}
    {Y : LabelledRVObject Λ l} (F : LabelledRVIso X Y) :
    LabelledRVIso (cutObj D X) (cutObj D Y) := by
  have heq : (cutObj D X).domain.carrier = (F.bij.inverseImage (cutObj D Y).domain).carrier := by
    ext x
    rw [mem_cutObj_domain]
    constructor
    · rintro ⟨hx, hD⟩
      refine ⟨⟨x, hx⟩, rfl, ?_⟩
      rw [mem_cutObj_domain]
      refine ⟨(F.bij.map ⟨x, hx⟩).property, ?_⟩
      have hlbl := F.map_label ⟨x, hx⟩
      change (Y.label (F.bij.map ⟨x, hx⟩)).val ∈ D.carrier
      rw [hlbl]
      exact hD
    · rintro ⟨a, rfl, hmem⟩
      rw [mem_cutObj_domain] at hmem
      obtain ⟨_, hD⟩ := hmem
      refine ⟨a.property, ?_⟩
      have hlbl := F.map_label a
      rw [← hlbl]
      exact hD
  refine
    { bij := (F.bij.restrictTarget (cutObj D Y).domain (Y.label.preimage_subset D)).comp
        (GammaGroundBijection.ofCarrierEq heq)
      map_label := fun u => ?_ }
  have huX : u.val ∈ X.domain.carrier := X.label.preimage_subset D u.property
  exact F.map_label ⟨u.val, huX⟩

private theorem cutObj_empty_domain (D : Labels e) :
    (cutObj D (LabelledRVObject.empty Λ 0)).domain.carrier = ∅ :=
  Set.subset_empty_iff.mp ((LabelledRVObject.empty Λ 0).label.preimage_subset D)

private theorem cutObj_scissor (D : Labels e) {k : ℕ} (X : LabelledRVObject Λ k)
    (Y : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity))
    (hY : Y.carrier ⊆ X.domain.carrier) :
    labelledClass₀ (cutObj D (X.restrict Y hY)) +
      labelledClass₀ (cutObj D (X.restrict (X.domain.sdiff Y) (fun _ h => h.1))) =
      labelledClass₀ (cutObj D X) := by
  let Z := cutObj D X
  let W := Z.domain.inter Y
  have hW : W.carrier ⊆ Z.domain.carrier := fun _ h => h.1
  have hsc := labelledClass₀_scissor Z W hW
  have h1_carr : (cutObj D (X.restrict Y hY)).domain.carrier = W.carrier := by
    ext x
    rw [mem_cutObj_domain]
    change (∃ hx : x ∈ Y.carrier, (X.label ⟨x, hY hx⟩).val ∈ D.carrier) ↔
      x ∈ (cutObj D X).domain.carrier ∧ x ∈ Y.carrier
    rw [mem_cutObj_domain]
    exact ⟨fun ⟨hx, hD⟩ => ⟨⟨hY hx, hD⟩, hx⟩, fun ⟨⟨_, hD⟩, hx⟩ => ⟨hx, hD⟩⟩
  have h1_iso : LabelledRVIso (cutObj D (X.restrict Y hY)) (Z.restrict W hW) :=
    { bij := GammaGroundBijection.ofCarrierEq h1_carr
      map_label := fun _ => rfl }
  have h2_carr :
      (cutObj D (X.restrict (X.domain.sdiff Y) (fun _ h => h.1))).domain.carrier =
        (Z.domain.sdiff W).carrier := by
    ext x
    rw [mem_cutObj_domain]
    change (∃ hx : x ∈ X.domain.carrier ∧ x ∉ Y.carrier,
        (X.label ⟨x, hx.1⟩).val ∈ D.carrier) ↔
      x ∈ (cutObj D X).domain.carrier ∧ ¬ (x ∈ (cutObj D X).domain.carrier ∧ x ∈ Y.carrier)
    rw [mem_cutObj_domain]
    constructor
    · rintro ⟨⟨hx, hnY⟩, hD⟩
      exact ⟨⟨hx, hD⟩, fun h => hnY h.2⟩
    · rintro ⟨⟨hx, hD⟩, hnot⟩
      exact ⟨⟨hx, fun hxY => hnot ⟨⟨hx, hD⟩, hxY⟩⟩, hD⟩
  have h2_iso :
      LabelledRVIso (cutObj D (X.restrict (X.domain.sdiff Y) (fun _ h => h.1)))
        (Z.restrict (Z.domain.sdiff W) (fun _ h => h.1)) :=
    { bij := GammaGroundBijection.ofCarrierEq h2_carr
      map_label := fun _ => rfl }
  rw [labelledClass₀_iso rfl h1_iso, labelledClass₀_iso rfl h2_iso]
  exact hsc

private def cutObjScaleIso (D : Labels e) {l k : ℕ} (V : RVObjectOver S_base l)
    (X : LabelledRVObject Λ k) :
    LabelledRVIso (cutObj D (X.scale V)) ((cutObj D X).scale V) := by
  have hsub : (cutObj D X).domain.carrier ⊆ X.domain.carrier := X.label.preimage_subset D
  have heq : (cutObj D (X.scale V)).domain.carrier = ((cutObj D X).scale V).domain.carrier := by
    ext w
    rw [mem_cutObj_domain]
    change (∃ hw : w ∈ (gammaGroundRVProductDomain V.domain X.domain).carrier,
        ((X.scale V).label ⟨w, hw⟩).val ∈ D.carrier) ↔
      w ∈ (gammaGroundRVProductDomain V.domain (cutObj D X).domain).carrier
    rw [mem_gammaGroundRVProductDomain V.domain (cutObj D X).domain]
    constructor
    · rintro ⟨hw, hD⟩
      let z := gammaGroundRVUnpack V.domain X.domain ⟨w, hw⟩
      have hpack : (gammaGroundRVPackBijection V.domain X.domain).map z = ⟨w, hw⟩ :=
        (gammaGroundRVPackBijection V.domain X.domain).map.apply_inverse
          (gammaGroundRVPackBijection V.domain X.domain).bijective ⟨w, hw⟩
      have hrv : rvAppend z.val.1 z.val.2 = w := congrArg Subtype.val hpack
      refine ⟨z.val.1, z.property.1, z.val.2, ?_, hrv⟩
      rw [mem_cutObj_domain]
      exact ⟨z.property.2, hD⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [mem_cutObj_domain] at hb
      obtain ⟨hbX, hD⟩ := hb
      have hw : rvAppend a b ∈ (gammaGroundRVProductDomain V.domain X.domain).carrier :=
        (mem_gammaGroundRVProductDomain V.domain X.domain _).mpr ⟨a, ha, b, hbX, rfl⟩
      refine ⟨hw, ?_⟩
      have hpack : (⟨rvAppend a b, hw⟩ : gammaGroundRVProductDomain V.domain X.domain) =
          (gammaGroundRVPackBijection V.domain X.domain).map ⟨(a, b), ha, hbX⟩ := rfl
      change (X.label ⟨(gammaGroundRVUnpack V.domain X.domain ⟨rvAppend a b, hw⟩).val.2, _⟩).val ∈
        D.carrier
      have hunp : gammaGroundRVUnpack V.domain X.domain ⟨rvAppend a b, hw⟩ = ⟨(a, b), ha, hbX⟩ := by
        rw [hpack, gammaGroundRVUnpack_pack]
      have hb_eq :
          (⟨(gammaGroundRVUnpack V.domain X.domain ⟨rvAppend a b, hw⟩).val.2,
            (gammaGroundRVUnpack V.domain X.domain ⟨rvAppend a b, hw⟩).property.2⟩ : X.domain) =
          ⟨b, hbX⟩ := by
        apply Subtype.ext
        exact congrArg (fun p : V.domain.prod X.domain => p.val.2) hunp
      rw [hb_eq]
      exact hD
  refine
    { bij := GammaGroundBijection.ofCarrierEq heq
      map_label := fun u => ?_ }
  have hu_prod : u.val ∈ (gammaGroundRVProductDomain V.domain X.domain).carrier :=
    (X.scale V).label.preimage_subset D u.property
  have hu_cut : u.val ∈ (gammaGroundRVProductDomain V.domain (cutObj D X).domain).carrier :=
    heq.le u.property
  have hmono := gammaGroundRVUnpack_mono subset_rfl hsub ⟨u.val, hu_cut⟩ hu_prod
  change X.label ⟨(gammaGroundRVUnpack V.domain (cutObj D X).domain ⟨u.val, hu_cut⟩).val.2, _⟩ =
    X.label ⟨(gammaGroundRVUnpack V.domain X.domain ⟨u.val, hu_prod⟩).val.2, _⟩
  exact congrArg X.label (Subtype.ext (congrArg Prod.snd hmono.symm))

end CutHelpers

/-- The linear map restricting labelled classes to `D`. -/
def cut {e : ℕ} (Λ D : Labels e) :
    KLabelledRVModP Λ →ₗ[KRVStar S_base] KLabelledRVModP Λ :=
  descendLabelledLinear' (fun A => ⟨A.1, cutObj D A.2⟩)
    (fun _ _ hdeg F => ⟨hdeg, ⟨cutObjIso D F⟩⟩)
    (cutObj_empty_domain D)
    (fun _ X Y hY => cutObj_scissor D X Y hY)
    (fun _ _ V X => ⟨rfl, ⟨cutObjScaleIso D V X⟩⟩)

/-- Action of `cut Λ D` on the class of a labelled object. -/
theorem cut_class {e k : ℕ} {Λ : Labels e} (D : Labels e) (X : LabelledRVObject Λ k) :
    cut Λ D (labelledClass X) = labelledClass (cutObj D X) :=
  descendLabelledLinear'_class _ X

/-- `cut Λ D` depends only on the intersection `D ∩ Λ`. -/
theorem cut_congr {e : ℕ} {Λ : Labels e} {D E : Labels e}
    (h : D.carrier ∩ Λ.carrier = E.carrier ∩ Λ.carrier) (x : KLabelledRVModP Λ) :
    cut Λ D x = cut Λ E x := by
  have hhom : (cut Λ D).toAddMonoidHom = (cut Λ E).toAddMonoidHom := by
    apply kLabelledRVModP_addHom_ext
    intro k X
    change cut Λ D (labelledClass X) = cut Λ E (labelledClass X)
    rw [cut_class, cut_class]
    refine labelledClass_iso rfl (restrictCarrierEqIso X _ _ ?_)
    ext u
    change u ∈ (cutObj D X).domain.carrier ↔ u ∈ (cutObj E X).domain.carrier
    rw [mem_cutObj_domain, mem_cutObj_domain]
    constructor <;> rintro ⟨hu, hmem⟩ <;> refine ⟨hu, ?_⟩
    · have hmem' : (X.label ⟨u, hu⟩).val ∈ D.carrier ∩ Λ.carrier := ⟨hmem, (X.label ⟨u, hu⟩).property⟩
      rw [h] at hmem'
      exact hmem'.1
    · have hmem' : (X.label ⟨u, hu⟩).val ∈ E.carrier ∩ Λ.carrier := ⟨hmem, (X.label ⟨u, hu⟩).property⟩
      rw [← h] at hmem'
      exact hmem'.1
  exact DFunLike.congr_fun hhom x

/-- Composition of restrictions corresponds to intersection of label sets. -/
theorem cut_inter {e : ℕ} {Λ : Labels e} (D E : Labels e) (x : KLabelledRVModP Λ) :
    cut Λ D (cut Λ E x) = cut Λ (D.inter E) x := by
  have hhom : (cut Λ D).toAddMonoidHom.comp (cut Λ E).toAddMonoidHom =
      (cut Λ (D.inter E)).toAddMonoidHom := by
    apply kLabelledRVModP_addHom_ext
    intro k X
    change cut Λ D (cut Λ E (labelledClass X)) = cut Λ (D.inter E) (labelledClass X)
    rw [cut_class, cut_class, cut_class]
    have hcarr : (cutObj D (cutObj E X)).domain.carrier = (cutObj (D.inter E) X).domain.carrier := by
      ext u
      rw [mem_cutObj_domain D (cutObj E X), mem_cutObj_domain (D.inter E) X]
      constructor
      · rintro ⟨huE, hD⟩
        rw [mem_cutObj_domain] at huE
        obtain ⟨huX, hE⟩ := huE
        exact ⟨huX, hD, hE⟩
      · rintro ⟨huX, hD, hE⟩
        have huE : u ∈ (cutObj E X).domain.carrier := (mem_cutObj_domain E X u).mpr ⟨huX, hE⟩
        exact ⟨huE, hD⟩
    exact labelledClass_iso rfl
      { bij := GammaGroundBijection.ofCarrierEq hcarr
        map_label := fun _ => rfl }
  exact DFunLike.congr_fun hhom x

/-- Scissor splitting of a class along a definable subset `D` and its complement `Λ \ D`. -/
theorem cut_split {e : ℕ} {Λ : Labels e} (D : Labels e) (x : KLabelledRVModP Λ) :
    x = cut Λ D x + cut Λ (Λ.sdiff D) x := by
  have hhom : AddMonoidHom.id (KLabelledRVModP Λ) =
      (cut Λ D).toAddMonoidHom + (cut Λ (Λ.sdiff D)).toAddMonoidHom := by
    apply kLabelledRVModP_addHom_ext
    intro k X
    change labelledClass X =
      cut Λ D (labelledClass X) + cut Λ (Λ.sdiff D) (labelledClass X)
    rw [cut_class, cut_class]
    have hcarr :
        (X.domain.sdiff (X.label.preimage D)).carrier = (cutObj (Λ.sdiff D) X).domain.carrier := by
      ext u
      change (u ∈ X.domain.carrier ∧ u ∉ (cutObj D X).domain.carrier) ↔
        u ∈ (cutObj (Λ.sdiff D) X).domain.carrier
      rw [mem_cutObj_domain, mem_cutObj_domain]
      constructor
      · rintro ⟨hu, hnot⟩
        exact ⟨hu, (X.label ⟨u, hu⟩).property, fun hD => hnot ⟨hu, hD⟩⟩
      · rintro ⟨hu, _, hnD⟩
        exact ⟨hu, fun ⟨_, hD⟩ => hnD hD⟩
    have hiso :
        LabelledRVIso (X.restrict (X.domain.sdiff (X.label.preimage D)) (fun _ h => h.1))
          (cutObj (Λ.sdiff D) X) :=
      restrictCarrierEqIso X _ _ hcarr
    rw [← labelledClass_iso rfl hiso]
    exact (labelledClass_scissor X (X.label.preimage D) (X.label.preimage_subset D)).symm
  exact DFunLike.congr_fun hhom x

/-- Scissor splitting of a class along `D` and its ambient complement `Dᶜ`. -/
theorem cut_split_compl {e : ℕ} {Λ : Labels e} (D : Labels e) (x : KLabelledRVModP Λ) :
    x = cut Λ D x + cut Λ D.compl x := by
  conv_lhs => rw [cut_split D x]
  congr 1
  apply cut_congr
  ext u
  change (u ∈ Λ.carrier ∧ u ∉ D.carrier) ∧ u ∈ Λ.carrier ↔ u ∉ D.carrier ∧ u ∈ Λ.carrier
  tauto

/-- Restricting to the full label space `Λ` is the identity. -/
theorem cut_full {e : ℕ} {Λ : Labels e} (x : KLabelledRVModP Λ) :
    cut Λ Λ x = x := by
  have hhom : (cut Λ Λ).toAddMonoidHom = AddMonoidHom.id (KLabelledRVModP Λ) := by
    apply kLabelledRVModP_addHom_ext
    intro k X
    change cut Λ Λ (labelledClass X) = labelledClass X
    rw [cut_class]
    have hcarr : (cutObj Λ X).domain.carrier = X.domain.carrier := by
      ext u
      rw [mem_cutObj_domain]
      exact ⟨fun ⟨hu, _⟩ => hu, fun hu => ⟨hu, (X.label ⟨u, hu⟩).property⟩⟩
    exact labelledClass_iso rfl
      { bij := GammaGroundBijection.ofCarrierEq hcarr
        map_label := fun _ => rfl }
  exact DFunLike.congr_fun hhom x

/-- Restricting to a definable set disjoint from `Λ` yields `0`. -/
theorem cut_disjoint {e : ℕ} {Λ : Labels e} (D : Labels e)
    (h : D.carrier ∩ Λ.carrier = ∅) (x : KLabelledRVModP Λ) :
    cut Λ D x = 0 := by
  have hhom : (cut Λ D).toAddMonoidHom = 0 := by
    apply kLabelledRVModP_addHom_ext
    intro k X
    change cut Λ D (labelledClass X) = 0
    rw [cut_class]
    apply labelledClass_eq_zero_of_empty
    ext u
    rw [mem_cutObj_domain]
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hu, hD⟩
    have hmem : (X.label ⟨u, hu⟩).val ∈ D.carrier ∩ Λ.carrier := ⟨hD, (X.label ⟨u, hu⟩).property⟩
    rw [h] at hmem
    exact hmem
  exact DFunLike.congr_fun hhom x

/-- Restricting to an empty definable set yields `0`. -/
theorem cut_empty {e : ℕ} {Λ : Labels e} (D : Labels e)
    (h : D.carrier = ∅) (x : KLabelledRVModP Λ) :
    cut Λ D x = 0 :=
  cut_disjoint D (by rw [h, Set.empty_inter]) x

/-- If `x` vanishes on both `D` and `E`, then `x` vanishes on `D ∪ E`. -/
theorem cut_union_of_zero {e : ℕ} {Λ : Labels e} {D E : Labels e} {x : KLabelledRVModP Λ}
    (hD : cut Λ D x = 0) (hE : cut Λ E x = 0) :
    cut Λ (D.union E) x = 0 := by
  rw [cut_split D (cut Λ (D.union E) x), cut_inter, cut_inter]
  have h1 : cut Λ (D.inter (D.union E)) x = 0 := by
    rw [cut_congr (E := D) _ x, hD]
    ext u
    change (u ∈ D.carrier ∧ (u ∈ D.carrier ∨ u ∈ E.carrier)) ∧ u ∈ Λ.carrier ↔
      u ∈ D.carrier ∧ u ∈ Λ.carrier
    tauto
  have h2 : cut Λ ((Λ.sdiff D).inter (D.union E)) x = 0 := by
    have hEq : ((Λ.sdiff D).inter (D.union E)).carrier ∩ Λ.carrier =
        ((Λ.sdiff D).inter E).carrier ∩ Λ.carrier := by
      ext u
      change ((u ∈ Λ.carrier ∧ u ∉ D.carrier) ∧ (u ∈ D.carrier ∨ u ∈ E.carrier)) ∧
          u ∈ Λ.carrier ↔
        ((u ∈ Λ.carrier ∧ u ∉ D.carrier) ∧ u ∈ E.carrier) ∧ u ∈ Λ.carrier
      tauto
    rw [cut_congr hEq x, ← cut_inter, hE, map_zero]
  rw [h1, h2, add_zero]

/-! ## Germ quotient at a label `r ∈ Λ` -/

/-- The submodule of classes vanishing on some definable set containing `r`. -/
def vanishing {e : ℕ} {Λ : Labels e} (r : Λ) :
    Submodule (KRVStar S_base) (KLabelledRVModP Λ) where
  carrier := {x | ∃ D : Labels e, r.val ∈ D.carrier ∧ cut Λ D x = 0}
  zero_mem' := ⟨Λ, r.property, map_zero _⟩
  add_mem' := by
    rintro x y ⟨D, hrD, hx⟩ ⟨E, hrE, hy⟩
    refine ⟨D.inter E, ⟨hrD, hrE⟩, ?_⟩
    have hx' : cut Λ (D.inter E) x = 0 := by
      have hcomm : (D.inter E).carrier ∩ Λ.carrier = (E.inter D).carrier ∩ Λ.carrier := by
        ext u
        change (u ∈ D.carrier ∧ u ∈ E.carrier) ∧ u ∈ Λ.carrier ↔
          (u ∈ E.carrier ∧ u ∈ D.carrier) ∧ u ∈ Λ.carrier
        tauto
      rw [cut_congr hcomm x, ← cut_inter, hx, map_zero]
    have hy' : cut Λ (D.inter E) y = 0 := by
      rw [← cut_inter, hy, map_zero]
    rw [map_add, hx', hy', add_zero]
  smul_mem' := by
    rintro c x ⟨D, hrD, hx⟩
    exact ⟨D, hrD, by rw [map_smul, hx, smul_zero]⟩

/-- The germ module of `KLabelledRVModP Λ` at a label `r ∈ Λ`. -/
abbrev Germ {e : ℕ} {Λ : Labels e} (r : Λ) : Type :=
  KLabelledRVModP Λ ⧸ vanishing r

/-- The quotient map to the germ module at `r ∈ Λ`. -/
def germ {e : ℕ} {Λ : Labels e} (r : Λ) :
    KLabelledRVModP Λ →ₗ[KRVStar S_base] Germ r :=
  (vanishing r).mkQ

/-- A class vanishes in the germ at `r` iff it vanishes upon restriction to some definable set
containing `r`. -/
theorem germ_zero_iff {e : ℕ} {Λ : Labels e} (r : Λ) (x : KLabelledRVModP Λ) :
    germ r x = 0 ↔ ∃ D : Labels e, r.val ∈ D.carrier ∧ cut Λ D x = 0 :=
  Submodule.Quotient.mk_eq_zero (vanishing r)

/-- Restricting to a definable set `D` containing `r` does not change the germ at `r`. -/
theorem germ_cut {e : ℕ} {Λ : Labels e} (r : Λ) (D : Labels e)
    (hr : r.val ∈ D.carrier) (x : KLabelledRVModP Λ) :
    germ r (cut Λ D x) = germ r x := by
  rw [← sub_eq_zero, ← map_sub, germ_zero_iff]
  refine ⟨D, hr, ?_⟩
  have hidem : (D.inter D).carrier ∩ Λ.carrier = D.carrier ∩ Λ.carrier := by
    ext u
    change (u ∈ D.carrier ∧ u ∈ D.carrier) ∧ u ∈ Λ.carrier ↔ u ∈ D.carrier ∧ u ∈ Λ.carrier
    tauto
  rw [map_sub, cut_inter, cut_congr hidem x, sub_self]

/-! ## Joint detection of zero by saturation -/

/-- A labelled class with zero germ at every label is zero. -/
theorem germ_detects_zero {e : ℕ} {Λ : Labels e} (x : KLabelledRVModP Λ)
    (h : ∀ r : Λ, germ r x = 0) :
    x = 0 := by
  let C : Set (Set (rawRVSpace (M := 𝕌) e).Carrier) :=
    {U | ∃ D : Labels e, D.carrier = U ∧ cut Λ D x = 0}
  have hC : ∀ U ∈ C, GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) e) U := by
    rintro U ⟨D, rfl, _⟩
    exact D.definable
  have hcov : ∀ a ∈ Λ.carrier, ∃ U ∈ C, a ∈ U := by
    intro a ha
    obtain ⟨D, hDmem, hDcut⟩ := (germ_zero_iff ⟨a, ha⟩ x).mp (h ⟨a, ha⟩)
    exact ⟨D.carrier, ⟨D, rfl, hDcut⟩, hDmem⟩
  obtain ⟨hreal, hgamma⟩ := small_S
  obtain ⟨ℱ, hℱ_fin, hℱ_sub, hℱ_cov⟩ :=
    gammaGround_definable_finite_subcover ambient.G.uncountable.le ambient.G.saturated
      hreal hgamma Λ C hC hcov
  have hglue : ∀ (s : Finset (Set (rawRVSpace (M := 𝕌) e).Carrier)),
      (∀ U ∈ s, U ∈ C) →
      ∃ E : Labels e, E.carrier = (⋃ U ∈ s, U) ∧ cut Λ E x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨GammaGroundDefSet.empty ambient.hc S_base (rawRVSpace (M := 𝕌) e), ?_,
        cut_empty _ rfl x⟩
      ext u
      simp [GammaGroundDefSet.empty, GammaGroundDefSet.ofReal, DefSet.empty]
    | @insert U s _ ih =>
      intro hs
      obtain ⟨D, hD_carr, hD_cut⟩ := hs U (Finset.mem_insert_self U s)
      obtain ⟨E, hE_carr, hE_cut⟩ := ih (fun V hV => hs V (Finset.mem_insert_of_mem hV))
      refine ⟨D.union E, ?_, cut_union_of_zero hD_cut hE_cut⟩
      ext u
      change u ∈ D.carrier ∪ E.carrier ↔ u ∈ ⋃ V ∈ insert U s, V
      rw [hD_carr, hE_carr]
      simp
  obtain ⟨E, hE_carr, hE_cut⟩ :=
    hglue hℱ_fin.toFinset (fun U hU => hℱ_sub (hℱ_fin.mem_toFinset.mp hU))
  have hΛ_sub : Λ.carrier ⊆ E.carrier := by
    intro a ha
    obtain ⟨U, hUℱ, haU⟩ := hℱ_cov a ha
    rw [hE_carr]
    exact Set.mem_biUnion (hℱ_fin.mem_toFinset.mpr hUℱ) haU
  rw [← cut_full x]
  rw [cut_congr (E := E) _ x]
  · exact hE_cut
  · ext u
    constructor
    · intro hu
      exact ⟨hΛ_sub hu.1, hu.2⟩
    · intro hu
      exact ⟨hu.2, hu.2⟩

end MotivicDuality.Section2.Labelled
