import MotivicDualitySection2.LabelledGround

/-! # Labelled RV objects and their Grothendieck group -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2.Labelled

open Classical
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section8.Closed (ambient)

/-! ## Objects with labels -/

/-- An RV object with a definable label map and finite structural fibres at each label. -/
structure LabelledRVObject {e : ℕ}
    (Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)) (k : ℕ) where
  arity : ℕ
  domain : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) arity)
  p : GammaGroundMap domain (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) k))
  label : GammaGroundMap domain Λ
  nonzero : ∀ u : domain, ∀ i : Fin k, ((p u).val i).val ≠ iRVZero
  fibre_finite : ∀ (r : Λ) (y : Fin k → RV0U),
    {u : domain | label u = r ∧ (p u).val = y}.Finite

/-- A label-preserving definable bijection between objects of possibly different degrees. -/
structure LabelledRVIso {e : ℕ}
    {Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)} {k l : ℕ}
    (X : LabelledRVObject Λ k) (Y : LabelledRVObject Λ l) where
  bij : GammaGroundBijection X.domain Y.domain
  map_label : ∀ u : X.domain, Y.label (bij.map u) = X.label u

namespace LabelledRVObject

variable {e : ℕ} {Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)}

/-- Restrict a labelled object to a definable subset of its domain. -/
def restrict {k : ℕ} (X : LabelledRVObject Λ k)
    (A : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity))
    (hA : A.carrier ⊆ X.domain.carrier) : LabelledRVObject Λ k where
  arity := X.arity
  domain := A
  p := X.p.restrict hA
  label := X.label.restrict hA
  nonzero u i := X.nonzero ⟨u.val, hA u.property⟩ i
  fibre_finite r y := by
    let incl : A → X.domain := fun u => ⟨u.val, hA u.property⟩
    have hinj : Function.Injective incl := fun u v h =>
      Subtype.ext (congrArg (fun x : X.domain => x.val) h)
    exact (X.fibre_finite r y).preimage hinj.injOn

/-- The empty object of degree `k`. -/
def empty (Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)) (k : ℕ) :
    LabelledRVObject Λ k where
  arity := 0
  domain := GammaGroundDefSet.empty ambient.hc S_base (rawRVSpace (M := 𝕌) 0)
  p :=
    { toFun := fun a => absurd a.property (Set.notMem_empty a.val)
      graph_definable :=
        (GammaGroundDefSet.empty ambient.hc S_base
          ((rawRVSpace (M := 𝕌) 0).prod (rawRVSpace (M := 𝕌) k))).definable.congr fun _ =>
          ⟨False.elim, fun ⟨a, _, _⟩ => False.elim a.property⟩ }
  label :=
    { toFun := fun a => absurd a.property (Set.notMem_empty a.val)
      graph_definable :=
        (GammaGroundDefSet.empty ambient.hc S_base
          ((rawRVSpace (M := 𝕌) 0).prod (rawRVSpace (M := 𝕌) e))).definable.congr fun _ =>
          ⟨False.elim, fun ⟨a, _, _⟩ => False.elim a.property⟩ }
  nonzero a := False.elim a.property
  fibre_finite _ _ := Set.finite_empty.subset fun a _ => False.elim a.property

/-- Take the external product with an RV object and retain the label of the second factor. -/
def scale {k l : ℕ} (V : RVObjectOver S_base l) (X : LabelledRVObject Λ k) :
    LabelledRVObject Λ (l + k) where
  arity := V.arity + X.arity
  domain := gammaGroundRVProductDomain V.domain X.domain
  p := gammaGroundRVAppendTargets.comp
    ((V.volume.prodMap X.p).comp (gammaGroundRVUnpack V.domain X.domain))
  label := (X.label.comp (GammaGroundMap.prodSnd V.domain X.domain)).comp
    (gammaGroundRVUnpack V.domain X.domain)
  nonzero a i := by
    let ab := gammaGroundRVUnpack V.domain X.domain a
    change (rvAppend (V.volume ⟨ab.val.1, ab.property.1⟩).val
      (X.p ⟨ab.val.2, ab.property.2⟩).val i).val ≠ iRVZero
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [rvAppend, Fin.append_left] using V.nonzero ⟨ab.val.1, ab.property.1⟩ j
    · simpa only [rvAppend, Fin.append_right] using X.nonzero ⟨ab.val.2, ab.property.2⟩ j
  fibre_finite r y := by
    let y₁ : Fin l → RV0U := y ∘ Fin.castAdd k
    let y₂ : Fin k → RV0U := y ∘ Fin.natAdd l
    let unpack := gammaGroundRVUnpack V.domain X.domain
    have hunpack_inj : Function.Injective unpack :=
      (Equiv.ofBijective (gammaGroundRVPack V.domain X.domain).toImage
        ((gammaGroundRVPack V.domain X.domain).toImage_bijective
          (gammaGroundRVPack_injective V.domain X.domain))).symm.injective
    let split : gammaGroundRVProductDomain V.domain X.domain → V.domain × X.domain := fun a =>
      (⟨(unpack a).val.1, (unpack a).property.1⟩, ⟨(unpack a).val.2, (unpack a).property.2⟩)
    have hsplit_inj : Function.Injective split := by
      intro a b h
      apply hunpack_inj
      exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h))
    have hprod_fin : ({v : V.domain | V.volume v = ⟨y₁, Set.mem_univ _⟩} ×ˢ
        {u : X.domain | X.label u = r ∧ (X.p u).val = y₂}).Finite :=
      (V.finite ⟨y₁, Set.mem_univ _⟩).prod (X.fibre_finite r y₂)
    refine (hprod_fin.preimage hsplit_inj.injOn).subset ?_
    intro a ⟨hlbl, hp⟩
    refine ⟨?_, hlbl, ?_⟩
    · apply Subtype.ext
      funext j
      have hpe : rvAppend (V.volume (split a).1).val (X.p (split a).2).val (Fin.castAdd k j) =
          y (Fin.castAdd k j) := congrFun hp (Fin.castAdd k j)
      simpa only [rvAppend, Fin.append_left, y₁, Function.comp_apply] using hpe
    · funext j
      have hpe : rvAppend (V.volume (split a).1).val (X.p (split a).2).val (Fin.natAdd l j) =
          y (Fin.natAdd l j) := congrFun hp (Fin.natAdd l j)
      simpa only [rvAppend, Fin.append_right, y₂, Function.comp_apply] using hpe

end LabelledRVObject

section TotalFiniteness

variable {e : ℕ} {Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)}

/-- The structural map has finite fibres over its entire domain. -/
def IsTotallyFinite {k : ℕ} (X : LabelledRVObject Λ k) : Prop :=
  X.p.FiniteFibres

/-- Restriction preserves total finiteness. -/
theorem IsTotallyFinite.restrict {k : ℕ} {X : LabelledRVObject Λ k}
    (hX : IsTotallyFinite X)
    (A : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity))
    (hA : A.carrier ⊆ X.domain.carrier) : IsTotallyFinite (X.restrict A hA) := by
  exact (show X.p.FiniteFibres from hX).comp (GammaGroundMap.finiteFibres_of_injective (by
    intro a b hab
    exact Subtype.ext (congrArg (fun u : X.domain => u.val) hab)))

/-- External products with absolute RV objects preserve total finiteness. -/
theorem IsTotallyFinite.scale {k l : ℕ} {X : LabelledRVObject Λ k}
    (hX : IsTotallyFinite X) (V : RVObjectOver S_base l) : IsTotallyFinite (X.scale V) := by
  exact (GammaGroundMap.finiteFibres_of_injective gammaGroundRVAppendTargets_injective).comp
    ((V.finite.prodMap (show X.p.FiniteFibres from hX)).comp
      (GammaGroundMap.finiteFibres_of_injective
        (gammaGroundRVPackBijection V.domain X.domain).symm.bijective.injective))

end TotalFiniteness

/-! ## The Grothendieck group and its RV module structure -/

/-- The presentation by degree-preserving labelled isomorphisms and scissor relations. -/
def labelledPresentation {e : ℕ}
    (Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)) :
    PositiveAdditiveGrothendieck.Presentation (Σ k : ℕ, LabelledRVObject Λ k) where
  iso A B := A.1 = B.1 ∧ Nonempty (LabelledRVIso A.2 B.2)
  empty := ⟨0, LabelledRVObject.empty Λ 0⟩
  scissor A B D E := ∃ (k : ℕ) (X : LabelledRVObject Λ k)
    (Y : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity))
    (hY : Y.carrier ⊆ X.domain.carrier),
      A = ⟨k, X.restrict Y hY⟩ ∧ B = ⟨k, X.restrict (X.domain.sdiff Y) (fun _ h => h.1)⟩ ∧
      D = ⟨k, X⟩ ∧ E = ⟨0, LabelledRVObject.empty Λ 0⟩

/-- The graded Grothendieck group of RV objects with labels in `Λ`. -/
abbrev KLabelledRV {e : ℕ}
    (Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)) : Type :=
  Algebra.GrothendieckAddGroup (PositiveAdditiveGrothendieck.KPlus (labelledPresentation Λ))

/-- The class of a labelled object in the graded Grothendieck group. -/
def labelledClass₀ {e : ℕ}
    {Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)} {k : ℕ}
    (X : LabelledRVObject Λ k) : KLabelledRV Λ :=
  Algebra.GrothendieckAddGroup.of (PositiveAdditiveGrothendieck.of (labelledPresentation Λ) ⟨k, X⟩)

section LabelledGrothendieckHelpers

variable {e : ℕ} {Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)}

/-- The identity labelled bijection. -/
def LabelledRVIso.id {k : ℕ} (X : LabelledRVObject Λ k) : LabelledRVIso X X where
  bij := GammaGroundBijection.id X.domain
  map_label _ := rfl

/-- Compose two label-preserving bijections. -/
def LabelledRVIso.comp {k l m : ℕ} {X : LabelledRVObject Λ k}
    {Y : LabelledRVObject Λ l} {Z : LabelledRVObject Λ m}
    (G : LabelledRVIso Y Z) (F : LabelledRVIso X Y) : LabelledRVIso X Z where
  bij := G.bij.comp F.bij
  map_label u := (G.map_label (F.bij.map u)).trans (F.map_label u)

/-- The inverse of a label-preserving bijection. -/
def LabelledRVIso.symm {k l : ℕ} {X : LabelledRVObject Λ k} {Y : LabelledRVObject Λ l}
    (F : LabelledRVIso X Y) : LabelledRVIso Y X where
  bij := F.bij.symm
  map_label v := by
    have h := F.map_label (F.bij.symm.map v)
    have hinv : F.bij.map (F.bij.symm.map v) = v := F.bij.map.apply_inverse F.bij.bijective v
    rw [hinv] at h
    exact h.symm

private def LabelledRVIso.ofEmpty {k l : ℕ} {X : LabelledRVObject Λ k}
    {Y : LabelledRVObject Λ l} (hX : X.domain.carrier = ∅) (hY : Y.domain.carrier = ∅) :
    LabelledRVIso X Y where
  bij := GammaGroundBijection.ofEmpty hX hY
  map_label u := False.elim ((Set.eq_empty_iff_forall_notMem.mp hX) u.val u.property)

/-- Labelled isomorphisms of the same degree induce equal classes. -/
theorem labelledClass₀_iso {k l : ℕ} {X : LabelledRVObject Λ k} {Y : LabelledRVObject Λ l}
    (hkl : k = l) (F : LabelledRVIso X Y) :
    labelledClass₀ X = labelledClass₀ Y :=
  congrArg Algebra.GrothendieckAddGroup.of
    (PositiveAdditiveGrothendieck.of_iso (labelledPresentation Λ) ⟨hkl, ⟨F⟩⟩)

private theorem labelledClass₀_empty0 :
    labelledClass₀ (LabelledRVObject.empty Λ 0) = 0 := by
  unfold labelledClass₀
  change Algebra.GrothendieckAddGroup.of
      (PositiveAdditiveGrothendieck.of (labelledPresentation Λ) (labelledPresentation Λ).empty) = 0
  rw [PositiveAdditiveGrothendieck.of_empty, map_zero]

/-- A labelled class is the sum of its restrictions to a definable subset and its complement. -/
theorem labelledClass₀_scissor {k : ℕ} (X : LabelledRVObject Λ k)
    (Y : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity))
    (hY : Y.carrier ⊆ X.domain.carrier) :
    labelledClass₀ (X.restrict Y hY) +
      labelledClass₀ (X.restrict (X.domain.sdiff Y) (fun _ h => h.1)) =
      labelledClass₀ X := by
  have h := PositiveAdditiveGrothendieck.of_scissor (labelledPresentation Λ)
    ⟨k, X, Y, hY, rfl, rfl, rfl, rfl⟩
  have h' := congrArg Algebra.GrothendieckAddGroup.of h
  simp only [map_add] at h'
  change labelledClass₀ (X.restrict Y hY) +
      labelledClass₀ (X.restrict (X.domain.sdiff Y) (fun _ h => h.1)) =
      labelledClass₀ X + labelledClass₀ (LabelledRVObject.empty Λ 0) at h'
  rwa [labelledClass₀_empty0, add_zero] at h'

/-- A labelled object with empty domain has zero class. -/
theorem labelledClass₀_eq_zero_of_empty {k : ℕ} (X : LabelledRVObject Λ k)
    (hX : X.domain.carrier = ∅) : labelledClass₀ X = 0 := by
  have hsc := labelledClass₀_scissor X X.domain subset_rfl
  have h1 : labelledClass₀ (X.restrict X.domain subset_rfl) = labelledClass₀ X :=
    labelledClass₀_iso rfl (LabelledRVIso.ofEmpty hX hX)
  have h2 : labelledClass₀ (X.restrict (X.domain.sdiff X.domain) (fun _ h => h.1)) =
      labelledClass₀ X :=
    labelledClass₀_iso rfl (LabelledRVIso.ofEmpty (Set.sdiff_self) hX)
  rw [h1, h2] at hsc
  simpa using (add_left_cancel (hsc.trans (add_zero _).symm))

private def kLabelledRV_lift {G : Type*} [AddCommGroup G]
    (f : PositiveAdditiveGrothendieck.Invariant (labelledPresentation Λ) (A := G)) :
    KLabelledRV Λ →+ G :=
  Algebra.GrothendieckAddGroup.lift (PositiveAdditiveGrothendieck.lift (labelledPresentation Λ) f)

private theorem kLabelledRV_lift_class {G : Type*} [AddCommGroup G]
    (f : PositiveAdditiveGrothendieck.Invariant (labelledPresentation Λ) (A := G))
    {k : ℕ} (X : LabelledRVObject Λ k) :
    kLabelledRV_lift f (labelledClass₀ X) = f.toFun ⟨k, X⟩ := by
  unfold kLabelledRV_lift labelledClass₀
  rw [Algebra.GrothendieckAddGroup.lift_apply_of, PositiveAdditiveGrothendieck.lift_of]

private theorem kLabelledRV_addHom_ext {G : Type*} [AddCommGroup G]
    {f g : KLabelledRV Λ →+ G}
    (h : ∀ (k : ℕ) (X : LabelledRVObject Λ k), f (labelledClass₀ X) = g (labelledClass₀ X)) :
    f = g := by
  apply Algebra.GrothendieckAddGroup.addHom_ext
  intro z
  have h' : f.comp Algebra.GrothendieckAddGroup.of = g.comp Algebra.GrothendieckAddGroup.of := by
    apply PositiveAdditiveGrothendieck.hom_ext (labelledPresentation Λ)
    rintro ⟨k, X⟩
    exact h k X
  exact DFunLike.congr_fun h' z

private theorem gammaGroundRVUnpack_pack {n m : ℕ}
    (A : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) n))
    (B : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) m))
    (p : A.prod B) :
    gammaGroundRVUnpack A B ((gammaGroundRVPackBijection A B).map p) = p :=
  (gammaGroundRVPack A B).toImage.inverse_apply
    ((gammaGroundRVPack A B).toImage_bijective (gammaGroundRVPack_injective A B)) p

private theorem gammaGroundRVUnpack_mono {n m : ℕ}
    {A A' : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) n)}
    {B B' : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) m)}
    (hA : A.carrier ⊆ A'.carrier) (hB : B.carrier ⊆ B'.carrier)
    (w : gammaGroundRVProductDomain A B)
    (hw' : w.val ∈ (gammaGroundRVProductDomain A' B').carrier) :
    (gammaGroundRVUnpack A' B' ⟨w.val, hw'⟩).val = (gammaGroundRVUnpack A B w).val := by
  let z := gammaGroundRVUnpack A B w
  have hinv : (gammaGroundRVPackBijection A B).map z = w :=
    (gammaGroundRVPackBijection A B).map.apply_inverse
      (gammaGroundRVPackBijection A B).bijective w
  have heq : (⟨w.val, hw'⟩ : gammaGroundRVProductDomain A' B') =
      (gammaGroundRVPackBijection A' B').map ⟨z.val, hA z.property.1, hB z.property.2⟩ := by
    apply Subtype.ext
    have := congrArg Subtype.val hinv
    exact this.symm
  rw [heq, gammaGroundRVUnpack_pack]

private theorem gammaGroundRVProductDomain_empty_right {n m : ℕ}
    (A : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) n))
    (B : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) m))
    (hB : B.carrier = ∅) :
    (gammaGroundRVProductDomain A B).carrier = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ht
  obtain ⟨_, _, b, hb, _⟩ := (mem_gammaGroundRVProductDomain A B t).mp ht
  exact (Set.eq_empty_iff_forall_notMem.mp hB) b hb

private theorem gammaGroundRVProductDomain_empty_left {n m : ℕ}
    (A : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) n))
    (B : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) m))
    (hA : A.carrier = ∅) :
    (gammaGroundRVProductDomain A B).carrier = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ht
  obtain ⟨a, ha, _, _, _⟩ := (mem_gammaGroundRVProductDomain A B t).mp ht
  exact (Set.eq_empty_iff_forall_notMem.mp hA) a ha

private theorem gammaGroundRVProductDomain_sdiff_right {n m : ℕ}
    (A : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) n))
    (B C : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) m)) :
    ((gammaGroundRVProductDomain A B).sdiff (gammaGroundRVProductDomain A C)).carrier =
      (gammaGroundRVProductDomain A (B.sdiff C)).carrier := by
  ext t
  change (t ∈ (gammaGroundRVProductDomain A B).carrier ∧
      t ∉ (gammaGroundRVProductDomain A C).carrier) ↔
    t ∈ (gammaGroundRVProductDomain A (B.sdiff C)).carrier
  rw [mem_gammaGroundRVProductDomain, mem_gammaGroundRVProductDomain, mem_gammaGroundRVProductDomain]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hnot⟩
    exact ⟨a, ha, b, ⟨hb, fun hc => hnot ⟨a, ha, b, hc, rfl⟩⟩, rfl⟩
  · rintro ⟨a, ha, b, ⟨hb, hnc⟩, rfl⟩
    refine ⟨⟨a, ha, b, hb, rfl⟩, ?_⟩
    rintro ⟨a', _, b', hb', heq⟩
    have hbb' : b = b' := congrArg Prod.snd (rvAppend_injective (a₁ := (a, b)) (a₂ := (a', b')) heq.symm)
    exact hnc (hbb'.symm ▸ hb')

private theorem gammaGroundRVProductDomain_sdiff_left {n m : ℕ}
    (A C : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) n))
    (B : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) m)) :
    ((gammaGroundRVProductDomain A B).sdiff (gammaGroundRVProductDomain C B)).carrier =
      (gammaGroundRVProductDomain (A.sdiff C) B).carrier := by
  ext t
  change (t ∈ (gammaGroundRVProductDomain A B).carrier ∧
      t ∉ (gammaGroundRVProductDomain C B).carrier) ↔
    t ∈ (gammaGroundRVProductDomain (A.sdiff C) B).carrier
  rw [mem_gammaGroundRVProductDomain, mem_gammaGroundRVProductDomain, mem_gammaGroundRVProductDomain]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hnot⟩
    exact ⟨a, ⟨ha, fun hc => hnot ⟨a, hc, b, hb, rfl⟩⟩, b, hb, rfl⟩
  · rintro ⟨a, ⟨ha, hnc⟩, b, hb, rfl⟩
    refine ⟨⟨a, ha, b, hb, rfl⟩, ?_⟩
    rintro ⟨a', ha', b', _, heq⟩
    have haa' : a = a' := congrArg Prod.fst (rvAppend_injective (a₁ := (a, b)) (a₂ := (a', b')) heq.symm)
    exact hnc (haa'.symm ▸ ha')

private def scaleIsoRight {k l m : ℕ} (V : RVObjectOver S_base m)
    {X : LabelledRVObject Λ k} {Y : LabelledRVObject Λ l} (F : LabelledRVIso X Y) :
    LabelledRVIso (X.scale V) (Y.scale V) where
  bij := (gammaGroundRVPackBijection V.domain Y.domain).comp
    (((GammaGroundBijection.id V.domain).prodMap F.bij).comp
      (gammaGroundRVPackBijection V.domain X.domain).symm)
  map_label w := by
    let p := gammaGroundRVUnpack V.domain X.domain w
    change Y.label ((GammaGroundMap.prodSnd V.domain Y.domain)
      (gammaGroundRVUnpack V.domain Y.domain
        ((gammaGroundRVPackBijection V.domain Y.domain).map
          (((GammaGroundBijection.id V.domain).prodMap F.bij).map p)))) =
      X.label ((GammaGroundMap.prodSnd V.domain X.domain) p)
    rw [gammaGroundRVUnpack_pack]
    exact F.map_label ⟨p.val.2, p.property.2⟩

private def scaleIsoLeft {k l₁ l₂ : ℕ} {V₁ : RVObjectOver S_base l₁}
    {V₂ : RVObjectOver S_base l₂} (f : GammaGroundBijection V₁.domain V₂.domain)
    (X : LabelledRVObject Λ k) :
    LabelledRVIso (X.scale V₁) (X.scale V₂) where
  bij := (gammaGroundRVPackBijection V₂.domain X.domain).comp
    ((f.prodMap (GammaGroundBijection.id X.domain)).comp
      (gammaGroundRVPackBijection V₁.domain X.domain).symm)
  map_label w := by
    let p := gammaGroundRVUnpack V₁.domain X.domain w
    change X.label ((GammaGroundMap.prodSnd V₂.domain X.domain)
      (gammaGroundRVUnpack V₂.domain X.domain
        ((gammaGroundRVPackBijection V₂.domain X.domain).map
          ((f.prodMap (GammaGroundBijection.id X.domain)).map p)))) =
      X.label ((GammaGroundMap.prodSnd V₁.domain X.domain) p)
    rw [gammaGroundRVUnpack_pack]
    rfl

private def scaleUnitIso {k : ℕ} (X : LabelledRVObject Λ k) :
    LabelledRVIso (X.scale (GammaGroundRVObject.unit ambient.hc S_base)) X where
  bij :=
    let U := (GammaGroundRVObject.unit ambient.hc S_base).domain
    let proj : GammaGroundBijection (U.prod X.domain) X.domain :=
      { map := GammaGroundMap.prodSnd U X.domain
        bijective := by
          constructor
          · intro a b hab
            have h2 : a.val.2 = b.val.2 := congrArg Subtype.val hab
            exact Subtype.ext (Prod.ext (funext fun i => i.elim0) h2)
          · intro x
            exact ⟨⟨(Fin.elim0, x.val), Set.mem_univ _, x.property⟩, rfl⟩ }
    proj.comp (gammaGroundRVPackBijection U X.domain).symm
  map_label _ := rfl

private def scaleAssocIso {k l₁ l₂ : ℕ}
    (V₁ : RVObjectOver S_base l₁) (V₂ : RVObjectOver S_base l₂) (X : LabelledRVObject Λ k) :
    LabelledRVIso (X.scale (V₁.product V₂)) ((X.scale V₂).scale V₁) where
  bij := (gammaGroundRVPackBijection V₁.domain (X.scale V₂).domain).comp
    (((GammaGroundBijection.id V₁.domain).prodMap
        (gammaGroundRVPackBijection V₂.domain X.domain)).comp
      ((GammaGroundBijection.prodAssoc V₁.domain V₂.domain X.domain).comp
        (((gammaGroundRVPackBijection V₁.domain V₂.domain).symm.prodMap
            (GammaGroundBijection.id X.domain)).comp
          (gammaGroundRVPackBijection (V₁.product V₂).domain X.domain).symm)))
  map_label w := by
    let p := gammaGroundRVUnpack (V₁.product V₂).domain X.domain w
    let q := (((gammaGroundRVPackBijection V₁.domain V₂.domain).symm.prodMap
      (GammaGroundBijection.id X.domain)).map p)
    let r := (GammaGroundBijection.prodAssoc V₁.domain V₂.domain X.domain).map q
    let s := ((GammaGroundBijection.id V₁.domain).prodMap
      (gammaGroundRVPackBijection V₂.domain X.domain)).map r
    change X.label ((GammaGroundMap.prodSnd V₂.domain X.domain)
      (gammaGroundRVUnpack V₂.domain X.domain
        ((GammaGroundMap.prodSnd V₁.domain (X.scale V₂).domain)
          (gammaGroundRVUnpack V₁.domain (X.scale V₂).domain
            ((gammaGroundRVPackBijection V₁.domain (X.scale V₂).domain).map s))))) =
      X.label ((GammaGroundMap.prodSnd (V₁.product V₂).domain X.domain) p)
    rw [gammaGroundRVUnpack_pack]
    change X.label ((GammaGroundMap.prodSnd V₂.domain X.domain)
      (gammaGroundRVUnpack V₂.domain X.domain
        ((gammaGroundRVPackBijection V₂.domain X.domain).map ⟨r.val.2, r.property.2⟩))) = _
    rw [gammaGroundRVUnpack_pack]
    rfl

private def scaleEnd (Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e))
    {l : ℕ} (V : RVObjectOver S_base l) : AddMonoid.End (KLabelledRV Λ) :=
  kLabelledRV_lift
    { toFun := fun A => labelledClass₀ (A.2.scale V)
      iso := fun {A B} h => by
        obtain ⟨k₁, X⟩ := A
        obtain ⟨k₂, Y⟩ := B
        obtain ⟨rfl, ⟨F⟩⟩ := h
        exact labelledClass₀_iso rfl (scaleIsoRight V F)
      empty := labelledClass₀_eq_zero_of_empty _
        (gammaGroundRVProductDomain_empty_right V.domain _ rfl)
      scissor := fun {A B D E} h => by
        obtain ⟨k, X, Y, hY, rfl, rfl, rfl, rfl⟩ := h
        have hE : labelledClass₀ ((LabelledRVObject.empty Λ 0).scale V) = 0 :=
          labelledClass₀_eq_zero_of_empty _
            (gammaGroundRVProductDomain_empty_right V.domain _ rfl)
        rw [hE, add_zero]
        let Z := gammaGroundRVProductDomain V.domain Y
        have hZ : Z.carrier ⊆ (X.scale V).domain.carrier := by
          intro t ht
          obtain ⟨v, hv, y, hy, rfl⟩ := (mem_gammaGroundRVProductDomain V.domain Y t).mp ht
          exact (mem_gammaGroundRVProductDomain V.domain X.domain _).mpr ⟨v, hv, y, hY hy, rfl⟩
        have h1 : labelledClass₀ ((X.restrict Y hY).scale V) =
            labelledClass₀ ((X.scale V).restrict Z hZ) := by
          refine labelledClass₀_iso rfl ⟨GammaGroundBijection.ofCarrierEq rfl, fun w => ?_⟩
          have hu := gammaGroundRVUnpack_mono subset_rfl hY w (hZ w.property)
          change X.label ⟨(gammaGroundRVUnpack V.domain X.domain ⟨w.val, hZ w.property⟩).val.2, _⟩ =
            X.label ⟨(gammaGroundRVUnpack V.domain Y w).val.2, _⟩
          congr 1
          exact Subtype.ext (congrArg Prod.snd hu)
        have hdiff : ((X.scale V).domain.sdiff Z).carrier =
            (gammaGroundRVProductDomain V.domain (X.domain.sdiff Y)).carrier :=
          gammaGroundRVProductDomain_sdiff_right V.domain X.domain Y
        have h2 : labelledClass₀ ((X.restrict (X.domain.sdiff Y) (fun _ h => h.1)).scale V) =
            labelledClass₀ ((X.scale V).restrict ((X.scale V).domain.sdiff Z) (fun _ h => h.1)) := by
          refine labelledClass₀_iso rfl ⟨GammaGroundBijection.ofCarrierEq hdiff.symm, fun w => ?_⟩
          have hu := gammaGroundRVUnpack_mono (A := V.domain) (B := X.domain.sdiff Y)
            subset_rfl (fun _ h => h.1) w (hdiff.symm.le w.property).1
          change X.label ⟨(gammaGroundRVUnpack V.domain X.domain ⟨w.val, _⟩).val.2, _⟩ =
            X.label ⟨(gammaGroundRVUnpack V.domain (X.domain.sdiff Y) w).val.2, _⟩
          congr 1
          exact Subtype.ext (congrArg Prod.snd hu)
        rw [h1, h2]
        exact labelledClass₀_scissor (X.scale V) Z hZ }

private theorem scaleEnd_class {l k : ℕ} (V : RVObjectOver S_base l)
    (X : LabelledRVObject Λ k) :
    scaleEnd Λ V (labelledClass₀ X) = labelledClass₀ (X.scale V) :=
  kLabelledRV_lift_class _ X

private theorem scaleEnd_iso {l₁ l₂ : ℕ} {V₁ : RVObjectOver S_base l₁}
    {V₂ : RVObjectOver S_base l₂} (hl : l₁ = l₂)
    (f : GammaGroundBijection V₁.domain V₂.domain) :
    scaleEnd Λ V₁ = scaleEnd Λ V₂ := by
  apply kLabelledRV_addHom_ext
  intro k X
  rw [scaleEnd_class, scaleEnd_class]
  exact labelledClass₀_iso (by omega) (scaleIsoLeft f X)

private theorem scaleEnd_empty {l : ℕ} :
    scaleEnd Λ (GammaGroundRVObject.empty ambient.hc S_base l) = 0 := by
  apply kLabelledRV_addHom_ext
  intro k X
  rw [scaleEnd_class]
  exact labelledClass₀_eq_zero_of_empty _
    (gammaGroundRVProductDomain_empty_left _ X.domain rfl)

private theorem scaleEnd_unit :
    scaleEnd Λ (GammaGroundRVObject.unit ambient.hc S_base) = 1 := by
  apply kLabelledRV_addHom_ext
  intro k X
  rw [scaleEnd_class]
  exact labelledClass₀_iso (Nat.zero_add k) (scaleUnitIso X)

private theorem scaleEnd_product {l₁ l₂ : ℕ}
    (V₁ : RVObjectOver S_base l₁) (V₂ : RVObjectOver S_base l₂) :
    scaleEnd Λ (V₁.product V₂) = scaleEnd Λ V₁ * scaleEnd Λ V₂ := by
  apply kLabelledRV_addHom_ext
  intro k X
  change scaleEnd Λ (V₁.product V₂) (labelledClass₀ X) =
    scaleEnd Λ V₁ (scaleEnd Λ V₂ (labelledClass₀ X))
  rw [scaleEnd_class, scaleEnd_class, scaleEnd_class]
  exact labelledClass₀_iso (Nat.add_assoc l₁ l₂ k) (scaleAssocIso V₁ V₂ X)

private theorem scaleEnd_scissor {l : ℕ} (V : RVObjectOver S_base l)
    (Y : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) V.arity))
    (hY : Y.carrier ⊆ V.domain.carrier) :
    scaleEnd Λ (V.restrict Y hY) + scaleEnd Λ (V.restrict (V.domain.sdiff Y) (fun _ h => h.1)) =
      scaleEnd Λ V := by
  apply kLabelledRV_addHom_ext
  intro k X
  change scaleEnd Λ (V.restrict Y hY) (labelledClass₀ X) +
      scaleEnd Λ (V.restrict (V.domain.sdiff Y) (fun _ h => h.1)) (labelledClass₀ X) =
    scaleEnd Λ V (labelledClass₀ X)
  rw [scaleEnd_class, scaleEnd_class, scaleEnd_class]
  let Z := gammaGroundRVProductDomain Y X.domain
  have hZ : Z.carrier ⊆ (X.scale V).domain.carrier := by
    intro t ht
    obtain ⟨v, hv, x, hx, rfl⟩ := (mem_gammaGroundRVProductDomain Y X.domain t).mp ht
    exact (mem_gammaGroundRVProductDomain V.domain X.domain _).mpr ⟨v, hY hv, x, hx, rfl⟩
  have h1 : labelledClass₀ (X.scale (V.restrict Y hY)) =
      labelledClass₀ ((X.scale V).restrict Z hZ) := by
    refine labelledClass₀_iso rfl ⟨GammaGroundBijection.ofCarrierEq rfl, fun w => ?_⟩
    have hu := gammaGroundRVUnpack_mono hY subset_rfl w (hZ w.property)
    change X.label ⟨(gammaGroundRVUnpack V.domain X.domain ⟨w.val, hZ w.property⟩).val.2, _⟩ =
      X.label ⟨(gammaGroundRVUnpack Y X.domain w).val.2, _⟩
    congr 1
    exact Subtype.ext (congrArg Prod.snd hu)
  have hdiff : ((X.scale V).domain.sdiff Z).carrier =
      (gammaGroundRVProductDomain (V.domain.sdiff Y) X.domain).carrier :=
    gammaGroundRVProductDomain_sdiff_left V.domain Y X.domain
  have h2 : labelledClass₀ (X.scale (V.restrict (V.domain.sdiff Y) (fun _ h => h.1))) =
      labelledClass₀ ((X.scale V).restrict ((X.scale V).domain.sdiff Z) (fun _ h => h.1)) := by
    refine labelledClass₀_iso rfl ⟨GammaGroundBijection.ofCarrierEq hdiff.symm, fun w => ?_⟩
    have hu := gammaGroundRVUnpack_mono (A := V.domain.sdiff Y) (B := X.domain)
      (fun _ h => h.1) subset_rfl w (hdiff.symm.le w.property).1
    change X.label ⟨(gammaGroundRVUnpack V.domain X.domain ⟨w.val, _⟩).val.2, _⟩ =
      X.label ⟨(gammaGroundRVUnpack (V.domain.sdiff Y) X.domain w).val.2, _⟩
    congr 1
    exact Subtype.ext (congrArg Prod.snd hu)
  rw [h1, h2]
  exact labelledClass₀_scissor (X.scale V) Z hZ

private theorem scaleEnd_comm {l₁ l₂ : ℕ}
    (V₁ : RVObjectOver S_base l₁) (V₂ : RVObjectOver S_base l₂) :
    scaleEnd Λ V₁ * scaleEnd Λ V₂ = scaleEnd Λ V₂ * scaleEnd Λ V₁ := by
  rw [← scaleEnd_product, ← scaleEnd_product]
  exact scaleEnd_iso (Nat.add_comm l₁ l₂) (gammaGroundRVProductCommBijection V₁ V₂)

private def scaleSubring (Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)) :
    Subring (AddMonoid.End (KLabelledRV Λ)) :=
  Subring.closure (Set.range fun A : GradedGammaGroundRVObject ambient.hc S_base => scaleEnd Λ A.2)

private theorem scaleSubring_mul_comm (x y : scaleSubring Λ) : x * y = y * x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  apply Subtype.ext
  change x * y = y * x
  induction hx using Subring.closure_induction with
  | mem a ha =>
    obtain ⟨A, rfl⟩ := ha
    induction hy using Subring.closure_induction with
    | mem b hb =>
      obtain ⟨B, rfl⟩ := hb
      exact scaleEnd_comm A.2 B.2
    | zero => simp
    | one => simp
    | add b c _ _ ihb ihc => simp [mul_add, add_mul, ihb, ihc]
    | neg b _ ihb =>
      ext z
      have h : scaleEnd Λ A.2 (b z) = b (scaleEnd Λ A.2 z) := DFunLike.congr_fun ihb z
      change scaleEnd Λ A.2 (-b z) = -(b (scaleEnd Λ A.2 z))
      rw [map_neg, h]
    | mul b c _ _ ihb ihc =>
      calc scaleEnd Λ A.2 * (b * c) = (scaleEnd Λ A.2 * b) * c := (mul_assoc _ _ _).symm
        _ = (b * scaleEnd Λ A.2) * c := by rw [ihb]
        _ = b * (scaleEnd Λ A.2 * c) := mul_assoc _ _ _
        _ = b * (c * scaleEnd Λ A.2) := by rw [ihc]
        _ = (b * c) * scaleEnd Λ A.2 := (mul_assoc _ _ _).symm
  | zero => simp
  | one => simp
  | add a b _ _ iha ihb => simp [add_mul, mul_add, iha, ihb]
  | neg a _ iha =>
    ext z
    have h : a (y z) = y (a z) := DFunLike.congr_fun iha z
    change -(a (y z)) = y (-a z)
    rw [map_neg, h]
  | mul a b _ _ iha ihb =>
    calc (a * b) * y = a * (b * y) := mul_assoc _ _ _
      _ = a * (y * b) := by rw [ihb]
      _ = (a * y) * b := (mul_assoc _ _ _).symm
      _ = (y * a) * b := by rw [iha]
      _ = y * (a * b) := mul_assoc _ _ _

private instance scaleSubringCommRing : CommRing (scaleSubring Λ) where
  __ := (inferInstance : Ring (scaleSubring Λ))
  mul_comm := scaleSubring_mul_comm

private def scalePositiveHom (Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)) :
    GammaGroundRVPositiveSemiring ambient.hc S_base →+* AddMonoid.End (KLabelledRV Λ) :=
  (scaleSubring Λ).subtype.comp
    (PositiveGrothendieck.lift (gammaGroundRVSemiringPresentation ambient.hc S_base)
      { toFun := fun A => ⟨scaleEnd Λ A.2, Subring.subset_closure ⟨A, rfl⟩⟩
        iso := fun {A B} h => by
          obtain ⟨l₁, V₁⟩ := A
          obtain ⟨l₂, V₂⟩ := B
          obtain ⟨hl, ⟨f⟩⟩ := h
          exact Subtype.ext (scaleEnd_iso hl f)
        empty := Subtype.ext scaleEnd_empty
        unit := Subtype.ext scaleEnd_unit
        product := fun A B => Subtype.ext (scaleEnd_product A.2 B.2)
        scissor := fun {A B D E} h => by
          apply Subtype.ext
          rcases h with ⟨k, a, b, d, e, hs, rfl, rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl, rfl⟩
          · obtain ⟨U, Y, hY, ha, hb, hd, he⟩ := hs
            change scaleEnd Λ a + scaleEnd Λ b = scaleEnd Λ d + scaleEnd Λ e
            rw [ha, hb, hd, he, scaleEnd_empty, add_zero]
            exact scaleEnd_scissor U Y hY
          · change scaleEnd Λ (GammaGroundRVObject.empty ambient.hc S_base k) +
                scaleEnd Λ (GammaGroundRVObject.empty ambient.hc S_base 0) =
              scaleEnd Λ (GammaGroundRVObject.empty ambient.hc S_base 0) +
                scaleEnd Λ (GammaGroundRVObject.empty ambient.hc S_base 0)
            simp only [scaleEnd_empty, add_zero] })

end LabelledGrothendieckHelpers

/-- The action of the RV Grothendieck ring by external products. -/
def moduleHom {e : ℕ} (Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)) :
    KRVStar S_base →+* AddMonoid.End (KLabelledRV Λ) :=
  Algebra.GrothendieckAddGroup.liftRingHom (scalePositiveHom Λ)

/-- The action on object classes is induced by the external product. -/
theorem moduleHom_class {e : ℕ} (Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e))
    {k l : ℕ} (V : RVObjectOver S_base l) (X : LabelledRVObject Λ k) :
    moduleHom Λ (rvClass V) (labelledClass₀ X) = labelledClass₀ (X.scale V) := by
  unfold moduleHom rvClass
  rw [Algebra.GrothendieckAddGroup.liftRingHom_apply_of]
  change scalePositiveHom Λ (PositiveGrothendieck.of
    (gammaGroundRVSemiringPresentation ambient.hc S_base) ⟨l, V⟩) (labelledClass₀ X) = _
  unfold scalePositiveHom
  rw [RingHom.comp_apply, PositiveGrothendieck.lift_of]
  exact scaleEnd_class V X

/-- The labelled Grothendieck group is a module via external products. -/
instance labelledModule {e : ℕ}
    (Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)) :
    Module (KRVStar S_base) (KLabelledRV Λ) :=
  Module.compHom (KLabelledRV Λ) (moduleHom Λ)

/-- The submodule generated by the action of the principal relation `P − 1`. -/
def pSubmodule {e : ℕ} (Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)) :
    Submodule (KRVStar S_base) (KLabelledRV Λ) :=
  (Ideal.span ({gammaGroundRVPrincipalElement ambient.hc S_base - 1} : Set (KRVStar S_base))) •
    (⊤ : Submodule (KRVStar S_base) (KLabelledRV Λ))

/-- The labelled Grothendieck group modulo the principal relation. -/
abbrev KLabelledRVModP {e : ℕ}
    (Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)) : Type :=
  KLabelledRV Λ ⧸ pSubmodule Λ

/-- The class of a labelled object modulo the principal relation. -/
def labelledClass {e : ℕ}
    {Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)} {k : ℕ}
    (X : LabelledRVObject Λ k) : KLabelledRVModP Λ :=
  Submodule.Quotient.mk (labelledClass₀ X)

section ModPRelations

variable {e : ℕ} {Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)}

/-- Label-preserving definable bijections of the same degree induce equal classes in
`KLabelledRVModP Λ`. -/
theorem labelledClass_iso {k l : ℕ} {X : LabelledRVObject Λ k} {Y : LabelledRVObject Λ l}
    (hkl : k = l) (F : LabelledRVIso X Y) :
    labelledClass X = labelledClass Y :=
  congrArg Submodule.Quotient.mk (labelledClass₀_iso hkl F)

/-- Scissor decomposition for classes in `KLabelledRVModP Λ`. -/
theorem labelledClass_scissor {k : ℕ} (X : LabelledRVObject Λ k)
    (Y : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) X.arity))
    (hY : Y.carrier ⊆ X.domain.carrier) :
    labelledClass (X.restrict Y hY) +
      labelledClass (X.restrict (X.domain.sdiff Y) (fun _ h => h.1)) =
      labelledClass X := by
  change Submodule.Quotient.mk (labelledClass₀ (X.restrict Y hY)) +
      Submodule.Quotient.mk (labelledClass₀ (X.restrict (X.domain.sdiff Y) (fun _ h => h.1))) =
    Submodule.Quotient.mk (labelledClass₀ X)
  rw [← Submodule.Quotient.mk_add, labelledClass₀_scissor]

/-- Any labelled object with empty domain has class `0` in `KLabelledRVModP Λ`. -/
theorem labelledClass_eq_zero_of_empty {k : ℕ} (X : LabelledRVObject Λ k)
    (hX : X.domain.carrier = ∅) : labelledClass X = 0 := by
  unfold labelledClass
  rw [labelledClass₀_eq_zero_of_empty X hX]
  rfl

end ModPRelations

end MotivicDuality.Section2.Labelled
