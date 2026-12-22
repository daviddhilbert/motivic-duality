import MotivicDualitySection2.SmoothTubeGlobal

/-! # The degree-r residue points of a smooth tube -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4
open Labelled
open scoped AlgebraicGeometry BigOperators

open private smoothTubeGlobal_coprod smoothTubeGlobal_rvSum smoothTubeGlobalPoints
  smoothTubeGlobalPoint
  from MotivicDualitySection2.SmoothTubeGlobal

section Tags

variable {e r : ℕ} {Λ : Labels e}

private def tagLeft (X Y : LabelledRVObject Λ r) (hX : IsTotallyFinite X)
    (hY : IsTotallyFinite Y) (x : X.domain) : (smoothTubeGlobal_coprod X Y hX hY).domain :=
  ⟨(gammaGroundRVLeftTag X.domain Y.arity x).val, Or.inl ⟨x, rfl⟩⟩

private def tagRight (X Y : LabelledRVObject Λ r) (hX : IsTotallyFinite X)
    (hY : IsTotallyFinite Y) (y : Y.domain) : (smoothTubeGlobal_coprod X Y hX hY).domain :=
  ⟨(gammaGroundRVRightTag Y.domain X.arity y).val, Or.inr ⟨y, rfl⟩⟩

private theorem tagLeft_maps (X Y : LabelledRVObject Λ r) (hX : IsTotallyFinite X)
    (hY : IsTotallyFinite Y) (x : X.domain) :
    let W := smoothTubeGlobal_coprod X Y hX hY
    W.label (tagLeft X Y hX hY x) = X.label x ∧ W.p (tagLeft X Y hX hY x) = X.p x := by
  let t := (gammaGroundRVLeftTag X.domain Y.arity).toImage x
  have hu : gammaGroundRVUntagLeft X.domain Y.arity t = x :=
    GammaGroundMap.inverse_apply _ _ _
  constructor
  · change ((X.label.comp _).union (Y.label.comp _)) ⟨t.val, Or.inl t.property⟩ = _
    rw [GammaGroundMap.union_on_left]
    exact congrArg X.label hu
  · change ((X.p.comp _).union (Y.p.comp _)) ⟨t.val, Or.inl t.property⟩ = _
    rw [GammaGroundMap.union_on_left]
    exact congrArg X.p hu

private theorem tagRight_maps (X Y : LabelledRVObject Λ r) (hX : IsTotallyFinite X)
    (hY : IsTotallyFinite Y) (y : Y.domain) :
    let W := smoothTubeGlobal_coprod X Y hX hY
    W.label (tagRight X Y hX hY y) = Y.label y ∧ W.p (tagRight X Y hX hY y) = Y.p y := by
  let t := (gammaGroundRVRightTag Y.domain X.arity).toImage y
  have hu : gammaGroundRVUntagRight Y.domain X.arity t = y :=
    GammaGroundMap.inverse_apply _ _ _
  have hd := gammaGroundRVTaggedImages_disjoint X.domain Y.domain
  constructor
  · change ((X.label.comp _).union (Y.label.comp _)) ⟨t.val, Or.inr t.property⟩ = _
    rw [GammaGroundMap.union_on_right _ _ hd]
    exact congrArg Y.label hu
  · change ((X.p.comp _).union (Y.p.comp _)) ⟨t.val, Or.inr t.property⟩ = _
    rw [GammaGroundMap.union_on_right _ _ hd]
    exact congrArg Y.p hu

private abbrev FiniteRV (Λ : Labels e) (r : ℕ) :=
  {V : LabelledRVObject Λ r // IsTotallyFinite V}

private def sumTag : {a : ℕ} → (F : Fin a → FiniteRV Λ r) →
    (i : Fin a) → (F i).val.domain → (smoothTubeGlobal_rvSum F).val.domain
  | 0, _, i => i.elim0
  | a + 1, F, i => Fin.cases
      (tagLeft (F 0).val (smoothTubeGlobal_rvSum fun k : Fin a => F k.succ).val
        (F 0).property (smoothTubeGlobal_rvSum fun k : Fin a => F k.succ).property)
      (fun j x => tagRight (F 0).val (smoothTubeGlobal_rvSum fun k : Fin a => F k.succ).val
        (F 0).property (smoothTubeGlobal_rvSum fun k : Fin a => F k.succ).property
        (sumTag (fun k : Fin a => F k.succ) j x)) i

private theorem sumTag_maps {a : ℕ} (F : Fin a → FiniteRV Λ r)
    (i : Fin a) (x : (F i).val.domain) :
    (smoothTubeGlobal_rvSum F).val.label (sumTag F i x) = (F i).val.label x ∧
      (smoothTubeGlobal_rvSum F).val.p (sumTag F i x) = (F i).val.p x := by
  induction a with
  | zero => exact i.elim0
  | succ a ih =>
    refine Fin.cases (fun x => ?_) (fun j x => ?_) i x
    · exact tagLeft_maps _ _ _ _ x
    · let T := smoothTubeGlobal_rvSum (fun k : Fin a => F k.succ)
      have h := tagRight_maps (F 0).val T.val (F 0).property T.property
        (sumTag (fun k : Fin a => F k.succ) j x)
      have h' := ih (fun k : Fin a => F k.succ) j x
      exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩

private theorem sumTag_surjective {a : ℕ} (F : Fin a → FiniteRV Λ r)
    (z : (smoothTubeGlobal_rvSum F).val.domain) :
    ∃ (i : Fin a) (x : (F i).val.domain), sumTag F i x = z := by
  induction a with
  | zero => exact z.property.elim
  | succ a ih =>
    let T := smoothTubeGlobal_rvSum (fun k : Fin a => F k.succ)
    have hz : z.val ∈ (gammaGroundRVLeftTag (F 0).val.domain T.val.arity).image.carrier ∨
        z.val ∈ (gammaGroundRVRightTag T.val.domain (F 0).val.arity).image.carrier := z.property
    rcases hz with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact ⟨0, x, Subtype.ext hx⟩
    · obtain ⟨i, x, rfl⟩ := ih (fun k : Fin a => F k.succ) y
      exact ⟨i.succ, x, Subtype.ext hy⟩

private theorem sumTag_injective {a : ℕ} (F : Fin a → FiniteRV Λ r) :
    Function.Injective (fun x : Σ i, (F i).val.domain => sumTag F x.1 x.2) := by
  induction a with
  | zero => exact fun x => x.1.elim0
  | succ a ih =>
    let T := smoothTubeGlobal_rvSum (fun k : Fin a => F k.succ)
    let X := (F 0).val
    let Y := T.val
    let f := gammaGroundRVLeftTag X.domain Y.arity
    let g := gammaGroundRVRightTag Y.domain X.arity
    let E : X.domain ⊕ Y.domain ≃ (smoothTubeGlobal_rvSum F).val.domain :=
      (Equiv.sumCongr (Equiv.ofBijective f.toImage
        (f.toImage_bijective (gammaGroundRVLeftTag_injective X.domain Y.arity)))
        (Equiv.ofBijective g.toImage
        (g.toImage_bijective (gammaGroundRVRightTag_injective Y.domain X.arity)))).trans
        (Equiv.Set.union (gammaGroundRVTaggedImages_disjoint X.domain Y.domain)).symm
    rintro ⟨i, x⟩ ⟨j, y⟩
    refine Fin.cases (fun x => ?_) (fun i x => ?_) i x
    · refine Fin.cases (fun y h => ?_) (fun j y h => ?_) j y
      · have he := E.injective (show E (.inl x) = E (.inl y) from h)
        exact congrArg (Sigma.mk 0) (Sum.inl.inj he)
      · have he := E.injective (show E (.inl x) =
          E (.inr (sumTag (fun k : Fin a => F k.succ) j y)) from h)
        cases he
    · refine Fin.cases (fun y h => ?_) (fun j y h => ?_) j y
      · have he := E.injective (show E (.inr (sumTag (fun k : Fin a => F k.succ) i x)) =
          E (.inl y) from h)
        cases he
      · have he := E.injective (show E (.inr (sumTag (fun k : Fin a => F k.succ) i x)) =
          E (.inr (sumTag (fun k : Fin a => F k.succ) j y)) from h)
        have hh : sumTag (fun k : Fin a => F k.succ) i x =
            sumTag (fun k : Fin a => F k.succ) j y := Sum.inr.inj he
        have h' := ih (fun k : Fin a => F k.succ) (a₁ := ⟨i, x⟩) (a₂ := ⟨j, y⟩) hh
        exact congrArg (fun u : Σ k : Fin a, (F k.succ).val.domain =>
          (⟨u.1.succ, u.2⟩ : Σ i : Fin (a + 1), (F i).val.domain)) h'

end Tags

section Centres

open private embeddingCoordinates from MotivicDualitySection2.TwistedPoints
open private keptCount keptIndex stratumKeep stratumPositive stratumPositive_spec
  positiveCount zeroCount positiveIndex stratumCoords stratum_label_eq
  from MotivicDualitySection2.SmoothTube
open private smoothTubeVolumeRoot smoothTubeVolumeRoot_pow smoothTubeVolume_centre_mem_at_root
  from MotivicDualitySection2.SmoothTubeVolume
open private smoothTubeGlobal_stratumPadded smoothTubeGlobal_stratum_degree
  from MotivicDualitySection2.SmoothTubeGlobal

variable {m n : ℕ} {q : Fin m → ℚ} {U B : Object}
variable (f : Morphism U (rationalAffineObject q)) [IsClosedImmersion f.hom]
variable (p : Morphism U B) (c : ResidueChart B) (C : Set U.scheme)
variable (hC : IsConstructible C) (j : c.pres.index)
variable (N : ℕ+) (b : Fin m → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ))
variable (hB : TrivialAction B) (hCinv : U.Invariant C)
variable (β : Fin n ↪ Fin m) (Z : Finset (Fin m))
variable (hstratum : C ⊆ (embeddingCoordinates f).etaleLocus 0 β ∩
  smoothTubeZeroPattern (embeddingCoordinates f) 0 Z)

private abbrev stratumRV :=
  smoothTubeStratumRV f p c C hC j N b hb hB hCinv β Z hstratum

private def stratumPoint (hzero : ∀ i, b i = 0)
    (x : U.Points 𝒪U) (hx : x.closedImage ∈ C)
    (hp : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom) :
    (stratumRV f p c C hC j N b hb hB hCinv β Z hstratum).domain :=
  ⟨Fin.append (fun i => rv 𝕌 (stratumCoords f x (stratumKeep Z i) : VFU))
      (c.labelOf j (smoothTubeImageTuple p c j x hp)).val,
    (smoothTubeVolume_centre_mem_at_root f p c C hC j N b hb hB hCinv β Z hstratum
      (smoothTubeVolumeRoot_pow N) _).mpr ⟨x, hx, hp, by simp only [hzero, zpow_zero, one_mul]⟩⟩

private theorem stratumPoint_surjective (hzero : ∀ i, b i = 0)
    (u : (stratumRV f p c C hC j N b hb hB hCinv β Z hstratum).domain) :
    ∃ (x : U.Points 𝒪U) (hx : x.closedImage ∈ C)
      (hp : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom),
      stratumPoint f p c C hC j N b hb hB hCinv β Z hstratum hzero x hx hp = u := by
  obtain ⟨x, hx, hp, he⟩ :=
    (smoothTubeVolume_centre_mem_at_root f p c C hC j N b hb hB hCinv β Z hstratum
      (smoothTubeVolumeRoot_pow N) u.val).mp u.property
  refine ⟨x, hx, hp, Subtype.ext ?_⟩
  simpa only [stratumPoint, hzero, zpow_zero, one_mul] using he.symm

private theorem stratumPoint_eq_iff (hzero : ∀ i, b i = 0)
    (x y : U.Points 𝒪U) (hx : x.closedImage ∈ C) (hy : y.closedImage ∈ C)
    (hpx : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom)
    (hpy : (y.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom) :
    stratumPoint f p c C hC j N b hb hB hCinv β Z hstratum hzero x hx hpx =
      stratumPoint f p c C hC j N b hb hB hCinv β Z hstratum hzero y hy hpy ↔
      reduceLocalPoint x = reduceLocalPoint y := by
  have h := smoothTube_scaledCentre_eq_iff_reduce (embeddingCoordinates f) 0
    (fun _ => (1 : VFU)) (fun _ => one_ne_zero) Z x y (embeddingCoordinates_inChart f x)
    (embeddingCoordinates_inChart f y) (hstratum hx).2 (hstratum hy).2
  simp only [one_mul] at h
  constructor
  · intro he
    apply h.mp
    intro i hi
    let k := (keptIndex Z).symm ⟨i, hi⟩
    have hk : stratumKeep Z k = i :=
      congrArg Subtype.val ((keptIndex Z).apply_symm_apply ⟨i, hi⟩)
    have he' := congrFun (congrArg Subtype.val he) (Fin.castAdd (c.dim j) k)
    simpa only [stratumPoint, Fin.append_left, hk] using he'
  · intro he
    apply Subtype.ext
    change Fin.append (fun i => rv 𝕌 (stratumCoords f x (stratumKeep Z i) : VFU))
        (c.labelOf j (smoothTubeImageTuple p c j x hpx)).val =
      Fin.append (fun i => rv 𝕌 (stratumCoords f y (stratumKeep Z i) : VFU))
        (c.labelOf j (smoothTubeImageTuple p c j y hpy)).val
    rw [stratum_label_eq p c j he hpx hpy]
    exact congrArg (fun v => Fin.append v _) (funext fun i =>
      h.mpr he (stratumKeep Z i) (keptIndex Z i).property)

private theorem stratumPoint_maps (hzero : ∀ i, b i = 0)
    (x : U.Points 𝒪U) (hx : x.closedImage ∈ C)
    (hp : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom) :
    let X := stratumRV f p c C hC j N b hb hB hCinv β Z hstratum
    let u := stratumPoint f p c C hC j N b hb hB hCinv β Z hstratum hzero x hx hp
    X.label u = c.labelOf j (smoothTubeImageTuple p c j x hp) ∧
      (X.p u).val = fun i => rv 𝕌 (stratumCoords f x (β (positiveIndex β Z i).val) : VFU) := by
  constructor
  · apply Subtype.ext
    funext i
    exact Fin.append_right (fun k => rv 𝕌 (stratumCoords f x (stratumKeep Z k) : VFU))
      (c.labelOf j (smoothTubeImageTuple p c j x hp)).val i
  · funext i
    change Fin.append (fun k => rv 𝕌 (stratumCoords f x (stratumKeep Z k) : VFU))
      (c.labelOf j (smoothTubeImageTuple p c j x hp)).val
      (Fin.castAdd (c.dim j) (stratumPositive β Z i)) = _
    rw [Fin.append_left, stratumPositive_spec]

include hstratum in
private theorem stratum_exists_lift (x : U.Points (IsLocalRing.ResidueField 𝒪U))
    (hx : x.closedImage ∈ C)
    (hp : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom) :
    ∃ (y : U.Points 𝒪U) (_hy : y.closedImage ∈ C)
      (_hpy : (y.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom),
      reduceLocalPoint y = x := by
  obtain ⟨y, _, he⟩ :=
    smoothTube_exists_integralLift (embeddingCoordinates f) 0 β x (hstratum hx).1
  refine ⟨y, ?_, ?_, he⟩
  · rwa [← reduceLocalPoint_closedImage y, he]
  · rwa [← reduceLocalPoint_closedImage (y.map p), smoothTube_reduce_map, he]

end Centres

section Reindex

variable {e r : ℕ} {Λ : Labels e} {I : Type} [Fintype I]

private abbrev rvUnion (F : I → FiniteRV Λ r) :=
  smoothTubeGlobal_rvSum (F ∘ (Fintype.equivFin I).symm)

private def unionTag (F : I → FiniteRV Λ r) (i : I) (x : (F i).val.domain) :
    (rvUnion F).val.domain :=
  let a := Equiv.sigmaCongrLeft (β := fun i => (F i).val.domain)
    (Fintype.equivFin I).symm |>.symm ⟨i, x⟩
  sumTag (F ∘ (Fintype.equivFin I).symm) a.1 a.2

private theorem unionTag_maps (F : I → FiniteRV Λ r) (i : I) (x : (F i).val.domain) :
    (rvUnion F).val.label (unionTag F i x) = (F i).val.label x ∧
      (rvUnion F).val.p (unionTag F i x) = (F i).val.p x := by
  let E := Equiv.sigmaCongrLeft (β := fun i => (F i).val.domain) (Fintype.equivFin I).symm
  suffices h : ∀ u : Σ i : I, (F i).val.domain,
      (rvUnion F).val.label (unionTag F u.1 u.2) = (F u.1).val.label u.2 ∧
        (rvUnion F).val.p (unionTag F u.1 u.2) = (F u.1).val.p u.2 by
    exact h ⟨i, x⟩
  intro u
  obtain ⟨⟨k, y⟩, rfl⟩ := E.surjective u
  have he : unionTag F (E ⟨k, y⟩).1 (E ⟨k, y⟩).2 =
      sumTag (F ∘ (Fintype.equivFin I).symm) k y :=
    congrArg (fun a : Σ k, (F ((Fintype.equivFin I).symm k)).val.domain =>
      sumTag (F ∘ (Fintype.equivFin I).symm) a.1 a.2)
      (E.symm_apply_apply ⟨k, y⟩)
  rw [he]
  exact sumTag_maps (F ∘ (Fintype.equivFin I).symm) k y

private theorem unionTag_surjective (F : I → FiniteRV Λ r) (z : (rvUnion F).val.domain) :
    ∃ (i : I) (x : (F i).val.domain), unionTag F i x = z := by
  obtain ⟨k, y, rfl⟩ := sumTag_surjective (F ∘ (Fintype.equivFin I).symm) z
  let E := Equiv.sigmaCongrLeft (β := fun i => (F i).val.domain) (Fintype.equivFin I).symm
  exact ⟨(E ⟨k, y⟩).1, (E ⟨k, y⟩).2,
    congrArg (fun a : Σ k, (F ((Fintype.equivFin I).symm k)).val.domain =>
      sumTag (F ∘ (Fintype.equivFin I).symm) a.1 a.2)
      (E.symm_apply_apply ⟨k, y⟩)⟩

private theorem unionTag_injective (F : I → FiniteRV Λ r) :
    Function.Injective (fun x : Σ i, (F i).val.domain => unionTag F x.1 x.2) :=
  (sumTag_injective (F ∘ (Fintype.equivFin I).symm)).comp
    (Equiv.sigmaCongrLeft (β := fun i => (F i).val.domain) (Fintype.equivFin I).symm).symm.injective

end Reindex

section Padding

variable {e k l r : ℕ} {Λ : Labels e}

private def paddedPoint (X : LabelledRVObject Λ k) (V : RVObjectOver S_base l)
    (h : l + k = r) (a : V.domain) (x : X.domain) :
    (h ▸ X.scale V : LabelledRVObject Λ r).domain := by
  subst r
  exact gammaGroundRVPackPair V.domain X.domain a x

private theorem paddedPoint_maps (X : LabelledRVObject Λ k) (V : RVObjectOver S_base l)
    (h : l + k = r) (a : V.domain) (x : X.domain) :
    let Y : LabelledRVObject Λ r := h ▸ X.scale V
    let u := paddedPoint X V h a x
    Y.label u = X.label x ∧ (Y.p u).val =
      Fin.append (V.volume a).val (X.p x).val ∘ Fin.cast h.symm := by
  subst r
  have he := gammaGroundRVUnpack_pair V.domain X.domain a x
  constructor
  · exact congrArg (fun z : V.domain.prod X.domain =>
      X.label ⟨z.val.2, z.property.2⟩) he
  · exact congrArg (fun z : V.domain.prod X.domain =>
      Fin.append (V.volume ⟨z.val.1, z.property.1⟩).val (X.p ⟨z.val.2, z.property.2⟩).val) he

private theorem paddedPoint_surjective (X : LabelledRVObject Λ k) (V : RVObjectOver S_base l)
    (h : l + k = r) (u : (h ▸ X.scale V : LabelledRVObject Λ r).domain) :
    ∃ (a : V.domain) (x : X.domain), paddedPoint X V h a x = u := by
  subst r
  exact exists_gammaGroundRVPackPair _ _ u

private theorem paddedPoint_injective (X : LabelledRVObject Λ k) (V : RVObjectOver S_base l)
    (h : l + k = r) (a : V.domain) : Function.Injective (paddedPoint X V h a) := by
  subst r
  intro x y he
  change gammaGroundRVPackPair V.domain X.domain a x = gammaGroundRVPackPair V.domain X.domain a y at he
  have h := congrArg (gammaGroundRVUnpack V.domain X.domain) he
  simp only [gammaGroundRVUnpack_pair] at h
  exact Subtype.ext (congrArg (fun z : V.domain.prod X.domain => z.val.2) h)

private theorem residueUnitPoint_domain :
    ∃ a : smoothTubeGlobalPoint.domain, ∀ b : smoothTubeGlobalPoint.domain, b = a := by
  let z : (RVObject.unit S_base.real).domain := ⟨Fin.elim0, Set.mem_univ _⟩
  let f := rvRightTagMap (RVObject.unit S_base.real).domain 0
  refine ⟨⟨(f z).val, Set.mem_range_self z⟩, ?_⟩
  intro b
  obtain ⟨w, hw⟩ := b.property
  have hwz : w = z := Subtype.ext (funext (fun i => Fin.elim0 (show Fin 0 from i)))
  exact Subtype.ext (hw.symm.trans (congrArg (fun w => (f w).val) hwz))

private theorem residueUnitPoint_volume (a : smoothTubeGlobalPoint.domain) (i : Fin 1) :
    ((smoothTubeGlobalPoint.volume a).val i).val = iRVOne := by
  obtain ⟨u, hu⟩ := a.property
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change (a.val (0 : Fin 1)).val = iRVOne
  rw [← hu]
  rfl

private theorem residueUnitPoints_domain (d : ℕ) :
    ∃ a : (smoothTubeGlobalPoints d).domain, ∀ b : (smoothTubeGlobalPoints d).domain, b = a := by
  induction d with
  | zero =>
    exact ⟨⟨Fin.elim0, Set.mem_univ _⟩, fun _ =>
      Subtype.ext (funext (fun i => Fin.elim0 (show Fin 0 from i)))⟩
  | succ d ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := residueUnitPoint_domain
    let D := (smoothTubeGlobalPoints d).domain
    let E := smoothTubeGlobalPoint.domain
    refine ⟨gammaGroundRVPackPair D E a b, ?_⟩
    intro c
    obtain ⟨x, y, rfl⟩ := exists_gammaGroundRVPackPair D E c
    rw [ha x, hb y]

private theorem residueUnitPoints_volume (d : ℕ) (a : (smoothTubeGlobalPoints d).domain)
    (i : Fin d) :
    (((smoothTubeGlobalPoints d).volume a).val i).val = iRVOne := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    let V := smoothTubeGlobalPoints d
    let W := smoothTubeGlobalPoint
    let p := gammaGroundRVUnpack V.domain W.domain a
    change ((rvAppend (V.volume ⟨p.val.1, p.property.1⟩).val
      (W.volume ⟨p.val.2, p.property.2⟩).val) i).val = iRVOne
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [rvAppend, Fin.append_left] using ih ⟨p.val.1, p.property.1⟩ j
    · simpa only [rvAppend, Fin.append_right] using residueUnitPoint_volume ⟨p.val.2, p.property.2⟩ j

end Padding

section ResidueObject

set_option maxHeartbeats 1200000

open private zeroCount positiveCount positiveIndex stratumCoords stratumCoords_field
  from MotivicDualitySection2.SmoothTube
open private embeddingCoordinates from MotivicDualitySection2.TwistedPoints
open private smoothTubeGlobal_smooth smoothTubeGlobal_residueData
  smoothTubeGlobal_stratumPadded_finite smoothTubeGlobal_stratumPadded
  smoothTubeGlobal_stratum_degree smoothTubeGlobal_partition
  from MotivicDualitySection2.SmoothTubeGlobal
open private smoothTubeVolume_piece from MotivicDualitySection2.SmoothTubeVolume

attribute [local instance] TubePresentation.fintype

local instance smoothTubeResidueClosedImmersion {Y : Object} (P : TubePresentation Y)
    (α : P.ι) : IsClosedImmersion (P.emb α).hom := P.emb_closed α

local instance smoothTubeResidueOpenImmersion {Y : Object} (P : TubePresentation Y)
    (α : P.ι) : IsOpenImmersion (P.incl α).hom := P.incl_openImmersion α

local instance smoothTubeResiduePieceImmersion {B : Object} (c : ResidueChart B)
    (j : c.pres.index) : IsImmersion (c.pres.inclusion j).hom := c.pres.immersion j

variable {Y B : Object} (P : TubePresentation Y) (p : Morphism Y B) (c : ResidueChart B)
variable (hB : TrivialAction B) (j : c.pres.index) {n r : ℕ}
variable [smoothTubeResidueSmooth : SmoothOfRelativeDimension n Y.toC] (hr : n ≤ r)

private abbrev strata (α : P.ι) :=
  let _smoothTubeResidueAffineSmooth := smoothTubeGlobal_smooth P α (n := n)
  smoothTube_embedding_strata (P.emb α) (P.C α) (P.C_constructible α)
    (P.N α) (P.b α) (P.hb α) (n := n) (P.C_invariant α)

/-- The chosen stratum of an affine tube centre for an étale projection and a vanishing pattern. -/
def smoothTubeResidueStratum (α : P.ι) (i : (Fin n ↪ Fin (P.m α)) × Finset (Fin (P.m α))) :
    Set (P.U α).scheme :=
  (strata P (n := n) α).choose i

/-- The chosen strata partition each affine centre. -/
theorem smoothTubeResidueStratum_partition (α : P.ι) (x : (P.U α).scheme) :
    x ∈ P.C α ↔ ∃! i, x ∈ smoothTubeResidueStratum P (n := n) α i :=
  (strata P (n := n) α).choose_spec.2.2.2 x

private theorem residueStratum_etale (α : P.ι)
    (i : (Fin n ↪ Fin (P.m α)) × Finset (Fin (P.m α))) :
    smoothTubeResidueStratum P α i ⊆ (embeddingCoordinates (P.emb α)).etaleLocus 0 i.1 ∩
      smoothTubeZeroPattern (embeddingCoordinates (P.emb α)) 0 i.2 :=
  fun _ hx => ⟨((strata P α).choose_spec.2.2.1 i hx).1.2,
    ((strata P α).choose_spec.2.2.1 i hx).2⟩

/-- Residue points over a chart piece, indexed by their affine centre and étale stratum. -/
def SmoothTubeResiduePoints : Type :=
  Σ (α : P.ι) (i : (Fin n ↪ Fin (P.m α)) × Finset (Fin (P.m α))),
    {x : (P.U α).Points (IsLocalRing.ResidueField 𝒪U) //
      x.closedImage ∈ smoothTubeResidueStratum P α i ∧
        (x.map (p.comp (P.incl α))).closedImage ∈ Set.range (c.pres.inclusion j).hom}

private abbrev centreRV (α : P.ι) (i : (Fin n ↪ Fin (P.m α)) × Finset (Fin (P.m α))) :=
  stratumRV (P.emb α) (p.comp (P.incl α)) c (smoothTubeResidueStratum P α i)
    ((strata P α).choose_spec.1 i) j (P.N α) (P.b α) (P.hb α) hB
    ((strata P α).choose_spec.2.1 i) i.1 i.2 (residueStratum_etale P α i)

private abbrev paddedCentre (α : P.ι)
    (i : (Fin n ↪ Fin (P.m α)) × Finset (Fin (P.m α))) : FiniteRV (c.labels j).toGammaGroundDefSet r :=
  ⟨smoothTubeGlobal_stratumPadded (P.emb α) (p.comp (P.incl α)) c
      (smoothTubeResidueStratum P α i) ((strata P α).choose_spec.1 i) j
      (P.N α) (P.b α) (P.hb α) hB ((strata P α).choose_spec.2.1 i) i.1 i.2
      (residueStratum_etale P α i) hr,
    smoothTubeGlobal_stratumPadded_finite (P.emb α) (p.comp (P.incl α)) c j
      (P.N α) (P.b α) (P.hb α) hB (smoothTubeResidueStratum P α)
      (strata P α).choose_spec.1 (strata P α).choose_spec.2.1 Prod.fst Prod.snd
      (residueStratum_etale P α) hr i⟩

private abbrev affineResidue (α : P.ι) := rvUnion (paddedCentre P p c hB j hr α)

private def stratumPointOfIntegral (hzero : ∀ α i, P.b α i = 0)
    (α : P.ι) (i : (Fin n ↪ Fin (P.m α)) × Finset (Fin (P.m α))) (x : (P.U α).Points 𝒪U)
    (hx : x.closedImage ∈ smoothTubeResidueStratum P α i)
    (hp : (x.map (p.comp (P.incl α))).closedImage ∈ Set.range (c.pres.inclusion j).hom) :
    (centreRV P p c hB j α i).domain :=
  stratumPoint (P.emb α) (p.comp (P.incl α)) c (smoothTubeResidueStratum P α i)
    ((strata P α).choose_spec.1 i) j (P.N α) (P.b α) (P.hb α) hB
    ((strata P α).choose_spec.2.1 i) i.1 i.2 (residueStratum_etale P α i) (hzero α) x hx hp

private def tagStratumPoint (α : P.ι) (i : (Fin n ↪ Fin (P.m α)) × Finset (Fin (P.m α)))
    (u : (centreRV P p c hB j α i).domain) :
    (smoothTubeResidueObjectOfDegree P p c hB j hr).domain :=
  unionTag (affineResidue P p c hB j hr) α
    (unionTag (paddedCentre P p c hB j hr α) i
      (paddedPoint (centreRV P p c hB j α i) _ (smoothTubeGlobal_stratum_degree i.1 i.2 hr)
        (residueUnitPoints_domain ((r - n) + zeroCount i.1 i.2)).choose u))

private theorem integralLift (u : SmoothTubeResiduePoints (n := n) P p c j) :
    ∃ (y : (P.U u.1).Points 𝒪U) (_hy : y.closedImage ∈ smoothTubeResidueStratum P u.1 u.2.1)
      (_hp : (y.map (p.comp (P.incl u.1))).closedImage ∈ Set.range (c.pres.inclusion j).hom),
      reduceLocalPoint y = u.2.2.val :=
  stratum_exists_lift (P.emb u.1) (p.comp (P.incl u.1)) c (smoothTubeResidueStratum P u.1 u.2.1)
    j u.2.1.1 u.2.1.2 (residueStratum_etale P u.1 u.2.1) u.2.2.val
    u.2.2.property.1 u.2.2.property.2

variable (hzero : ∀ α i, P.b α i = 0)

/-- Encode a residue point by its labelled leading terms, degree-one padding and two tags. -/
def smoothTubeResiduePoint (u : SmoothTubeResiduePoints (n := n) P p c j) :
    (smoothTubeResidueObjectOfDegree P p c hB j hr).domain :=
  let h := integralLift P p c j u
  tagStratumPoint P p c hB j hr u.1 u.2.1
    (stratumPointOfIntegral P p c hB j hzero u.1 u.2.1 h.choose
      h.choose_spec.choose h.choose_spec.choose_spec.choose)

/-- Any integral lift of a residue point produces the same tagged tuple. -/
private theorem smoothTubeResiduePoint_of_lift (u : SmoothTubeResiduePoints (n := n) P p c j)
    (x : (P.U u.1).Points 𝒪U) (hx : x.closedImage ∈ smoothTubeResidueStratum P u.1 u.2.1)
    (hp : (x.map (p.comp (P.incl u.1))).closedImage ∈ Set.range (c.pres.inclusion j).hom)
    (he : reduceLocalPoint x = u.2.2.val) :
    smoothTubeResiduePoint P p c hB j hr hzero u =
      tagStratumPoint P p c hB j hr u.1 u.2.1
        (stratumPointOfIntegral P p c hB j hzero u.1 u.2.1 x hx hp) := by
  change tagStratumPoint P p c hB j hr u.1 u.2.1 _ = tagStratumPoint P p c hB j hr u.1 u.2.1 _
  apply congrArg (tagStratumPoint P p c hB j hr u.1 u.2.1)
  unfold stratumPointOfIntegral
  exact (stratumPoint_eq_iff (P.emb u.1) (p.comp (P.incl u.1)) c _
    ((strata P u.1).choose_spec.1 u.2.1) j (P.N u.1) (P.b u.1) (P.hb u.1) hB
    ((strata P u.1).choose_spec.2.1 u.2.1) u.2.1.1 u.2.1.2
    (residueStratum_etale P u.1 u.2.1) (hzero u.1) _ _ _ _ _ _).mpr
      ((integralLift P p c j u).choose_spec.choose_spec.choose_spec.trans he.symm)

/-- The carrier consists of the tagged, padded tuples of residue points over the selected piece. -/
theorem smoothTubeResidueObjectOfDegree_mem_iff
    (v : Fin (smoothTubeResidueObjectOfDegree P p c hB j hr).arity → RV0U) :
    v ∈ (smoothTubeResidueObjectOfDegree P p c hB j hr).domain.carrier ↔
      ∃ u : SmoothTubeResiduePoints (n := n) P p c j,
        (smoothTubeResiduePoint P p c hB j hr hzero u).val = v := by
  constructor
  · intro hv
    obtain ⟨α, a, ha⟩ := unionTag_surjective (affineResidue P p c hB j hr) ⟨v, hv⟩
    obtain ⟨i, z, rfl⟩ := unionTag_surjective (paddedCentre P p c hB j hr α) a
    obtain ⟨d, w, rfl⟩ := paddedPoint_surjective (centreRV P p c hB j α i)
      (smoothTubeGlobalPoints ((r - n) + zeroCount i.1 i.2)) (smoothTubeGlobal_stratum_degree i.1 i.2 hr) z
    obtain ⟨x, hx, hp, h⟩ := stratumPoint_surjective (P.emb α) (p.comp (P.incl α)) c _
      ((strata P α).choose_spec.1 i) j (P.N α) (P.b α) (P.hb α) hB
      ((strata P α).choose_spec.2.1 i) i.1 i.2 (residueStratum_etale P α i) (hzero α) w
    have hd := (residueUnitPoints_domain ((r - n) + zeroCount i.1 i.2)).choose_spec d
    let u : SmoothTubeResiduePoints (n := n) P p c j := ⟨α, i, reduceLocalPoint x, by
      rw [reduceLocalPoint_closedImage, ← smoothTube_reduce_map, reduceLocalPoint_closedImage]
      exact ⟨hx, hp⟩⟩
    refine ⟨u, ?_⟩
    rw [smoothTubeResiduePoint_of_lift P p c hB j hr hzero u x hx hp rfl]
    change (tagStratumPoint P p c hB j hr α i
      (stratumPointOfIntegral P p c hB j hzero α i x hx hp)).val = v
    have h' : stratumPointOfIntegral P p c hB j hzero α i x hx hp = w := h
    rw [h']
    have htag : tagStratumPoint P p c hB j hr α i w = ⟨v, hv⟩ := by
      unfold tagStratumPoint
      rw [← hd]
      exact ha
    exact congrArg Subtype.val htag
  · rintro ⟨u, rfl⟩
    exact (smoothTubeResiduePoint P p c hB j hr hzero u).property

private theorem tagStratumPoint_injective :
    Function.Injective (fun u : Σ (α : P.ι) (i : (Fin n ↪ Fin (P.m α)) × Finset (Fin (P.m α))),
      (centreRV P p c hB j α i).domain =>
      tagStratumPoint P p c hB j hr u.1 u.2.1 u.2.2) := by
  rintro ⟨α, i, u⟩ ⟨α', i', v⟩ he
  unfold tagStratumPoint at he
  have ho := unionTag_injective (affineResidue P p c hB j hr)
    (a₁ := ⟨α, _⟩) (a₂ := ⟨α', _⟩) he
  have hα : α = α' := congrArg Sigma.fst ho
  subst α'
  have hi := unionTag_injective (paddedCentre P p c hB j hr α)
    (a₁ := ⟨i, _⟩) (a₂ := ⟨i', _⟩) (eq_of_heq (Sigma.mk.inj ho).2)
  have hindex : i = i' := congrArg Sigma.fst hi
  subst i'
  have hv : u = v := paddedPoint_injective (centreRV P p c hB j α i) _
    (smoothTubeGlobal_stratum_degree i.1 i.2 hr) _ (eq_of_heq (Sigma.mk.inj hi).2)
  cases hv
  rfl

/-- The encoding is a bijection between the indexed residue points and the degree-r carrier. -/
theorem smoothTubeResiduePoint_bijective :
    Function.Bijective (smoothTubeResiduePoint P p c hB j hr hzero) := by
  constructor
  · intro u v he
    obtain ⟨x, hx, hpx, hredx⟩ := integralLift P p c j u
    obtain ⟨y, hy, hpy, hredy⟩ := integralLift P p c j v
    rw [smoothTubeResiduePoint_of_lift P p c hB j hr hzero u x hx hpx hredx,
      smoothTubeResiduePoint_of_lift P p c hB j hr hzero v y hy hpy hredy] at he
    obtain ⟨α, i, u⟩ := u
    obtain ⟨α', i', v⟩ := v
    have h := tagStratumPoint_injective P p c hB j hr
      (a₁ := ⟨α, i, stratumPointOfIntegral P p c hB j hzero α i x hx hpx⟩)
      (a₂ := ⟨α', i', stratumPointOfIntegral P p c hB j hzero α' i' y hy hpy⟩) he
    have hα : α = α' := congrArg Sigma.fst h
    subst α'
    have h' := eq_of_heq (Sigma.mk.inj h).2
    have hi : i = i' := congrArg Sigma.fst h'
    subst i'
    have hc := eq_of_heq (Sigma.mk.inj h').2
    have hred := (stratumPoint_eq_iff (P.emb α) (p.comp (P.incl α)) c _
      ((strata P α).choose_spec.1 i) j (P.N α) (P.b α) (P.hb α) hB
      ((strata P α).choose_spec.2.1 i) i.1 i.2 (residueStratum_etale P α i) (hzero α)
      x y hx hy hpx hpy).mp hc
    have huv : u = v := Subtype.ext (hredx.symm.trans (hred.trans hredy))
    cases huv
    rfl
  · intro z
    obtain ⟨u, hu⟩ :=
      (smoothTubeResidueObjectOfDegree_mem_iff P p c hB j hr hzero z.val).mp z.property
    exact ⟨u, Subtype.ext hu⟩

private theorem tagStratumPoint_maps (α : P.ι)
    (i : (Fin n ↪ Fin (P.m α)) × Finset (Fin (P.m α)))
    (u : (centreRV P p c hB j α i).domain) :
    let X := smoothTubeResidueObjectOfDegree P p c hB j hr
    let E := centreRV P p c hB j α i
    let d := (r - n) + zeroCount i.1 i.2
    let z := tagStratumPoint P p c hB j hr α i u
    X.label z = E.label u ∧
      (fun k => ((X.p z).val k).val) =
        Fin.append (fun _ : Fin d => (iRVOne : 𝕌)) (fun k => ((E.p u).val k).val) ∘
          Fin.cast (smoothTubeGlobal_stratum_degree i.1 i.2 hr).symm := by
  let V := smoothTubeGlobalPoints ((r - n) + zeroCount i.1 i.2)
  let a := (residueUnitPoints_domain ((r - n) + zeroCount i.1 i.2)).choose
  let E := centreRV P p c hB j α i
  let h := smoothTubeGlobal_stratum_degree i.1 i.2 hr
  let w := paddedPoint E V h a u
  have ho := unionTag_maps (affineResidue P p c hB j hr) α
    (unionTag (paddedCentre P p c hB j hr α) i w)
  have hi := unionTag_maps (paddedCentre P p c hB j hr α) i w
  have hw := paddedPoint_maps E V h a u
  refine ⟨ho.1.trans (hi.1.trans hw.1), ?_⟩
  change (fun k => (((rvUnion (affineResidue P p c hB j hr)).val.p
    (unionTag (affineResidue P p c hB j hr) α (unionTag (paddedCentre P p c hB j hr α) i w))).val k).val) = _
  rw [ho.2, hi.2]
  refine (congrArg (fun v : Fin r → RV0U => fun k => (v k).val) hw.2).trans ?_
  funext k
  simp only [Function.comp_apply]
  refine Fin.addCases (fun t => ?_) (fun t => ?_) (Fin.cast h.symm k)
  · simpa only [Fin.append_left] using residueUnitPoints_volume _ a t
  · rw [Fin.append_right, Fin.append_right]

/-- The label of a residue point is the chart label of its image under the base morphism. -/
theorem smoothTubeResidueObjectOfDegree_label_apply (u : SmoothTubeResiduePoints (n := n) P p c j)
    (x : (P.U u.1).Points 𝒪U) (hp : (x.map (p.comp (P.incl u.1))).closedImage ∈
      Set.range (c.pres.inclusion j).hom) (he : reduceLocalPoint x = u.2.2.val) :
    (smoothTubeResidueObjectOfDegree P p c hB j hr).label
      (smoothTubeResiduePoint P p c hB j hr hzero u) =
      c.labelOf j (smoothTubeImageTuple (p.comp (P.incl u.1)) c j x hp) := by
  have hx : x.closedImage ∈ smoothTubeResidueStratum P u.1 u.2.1 := by
    rw [← reduceLocalPoint_closedImage x, he]
    exact u.2.2.property.1
  rw [smoothTubeResiduePoint_of_lift P p c hB j hr hzero u x hx hp he]
  exact (tagStratumPoint_maps P p c hB j hr u.1 u.2.1 _).1.trans
    (stratumPoint_maps (P.emb u.1) (p.comp (P.incl u.1)) c _
      ((strata P u.1).choose_spec.1 u.2.1) j (P.N u.1) (P.b u.1) (P.hb u.1) hB
      ((strata P u.1).choose_spec.2.1 u.2.1) u.2.1.1 u.2.1.2
      (residueStratum_etale P u.1 u.2.1) (hzero u.1) x hx hp).1

/-- The structural tuple contains the degree-one RV points followed by the nonzero projected
leading terms of the residue point. -/
theorem smoothTubeResidueObjectOfDegree_p_apply (u : SmoothTubeResiduePoints (n := n) P p c j)
    (x : (P.U u.1).Points 𝒪U) (hp : (x.map (p.comp (P.incl u.1))).closedImage ∈
      Set.range (c.pres.inclusion j).hom) (he : reduceLocalPoint x = u.2.2.val) :
    let β := u.2.1.1
    let Z := u.2.1.2
    let d := (r - n) + Fintype.card {i : Fin n // β i ∈ Z}
    let projected := Fintype.equivFin {i : Fin n // β i ∉ Z}
    let X := smoothTubeResidueObjectOfDegree P p c hB j hr
    (fun k => ((X.p (smoothTubeResiduePoint P p c hB j hr hzero u)).val k).val) =
      Fin.append (fun _ : Fin d => (iRVOne : 𝕌))
        (fun k => (rv 𝕌 (affinePointsEquiv (P.q u.1) VFU
          ((x.baseChange ambientIntegralInclusion).map (P.emb u.1)) (β (projected.symm k).val))).val) ∘
        Fin.cast (smoothTubeGlobal_stratum_degree β Z hr).symm := by
  have hx : x.closedImage ∈ smoothTubeResidueStratum P u.1 u.2.1 := by
    rw [← reduceLocalPoint_closedImage x, he]
    exact u.2.2.property.1
  dsimp only
  rw [smoothTubeResiduePoint_of_lift P p c hB j hr hzero u x hx hp he]
  refine (tagStratumPoint_maps P p c hB j hr u.1 u.2.1 _).2.trans ?_
  have h := (stratumPoint_maps (P.emb u.1) (p.comp (P.incl u.1)) c _
    ((strata P u.1).choose_spec.1 u.2.1) j (P.N u.1) (P.b u.1) (P.hb u.1) hB
    ((strata P u.1).choose_spec.2.1 u.2.1) u.2.1.1 u.2.1.2
    (residueStratum_etale P u.1 u.2.1) (hzero u.1) x hx hp).2
  change ((centreRV P p c hB j u.1 u.2.1).p
    (stratumPointOfIntegral P p c hB j hzero u.1 u.2.1 x hx hp)).val = _ at h
  rw [h]
  simp only [stratumCoords_field]
  rfl

/-- The degree-r residue object has finite fibres over its structural map. -/
theorem smoothTubeResidueObjectOfDegree_finite :
    IsTotallyFinite (smoothTubeResidueObjectOfDegree P p c hB j hr) :=
  (smoothTubeGlobal_residueData P p c hB j hr).property.1

include hzero in
private theorem integral_sum_padded_tubes :
    (∑ α, integral (((smoothTube (P.emb α) (P.N α) (P.b α) (p.comp (P.incl α)) c
      (P.C α) (P.hb α) hB (P.C_constructible α)).piece j).scale (smoothTubeUnitBalls (r - n)))) =
      labelledClass (smoothTubeResidueObjectOfDegree P p c hB j hr) := by
  have h := lemma_2_4_labelled_integral P p c hB j hr hzero
  simpa only [KVF.smul_apply, smoothTubeClass, Finset.sum_apply, map_sum, KVF.cls,
    KLabelledVF.smul_cls, KLabelledVF.lift_cls] using h

include hzero in
/-- Bounded evaluation realizes the degree-r object as the source class over the chart piece. -/
theorem smoothTubeResidueObjectOfDegree_realize_evalB :
    RelRES.realize (c.labels j) (evalB (smoothTubeResidueObjectOfDegree P p c hB j hr)
      (smoothTubeResidueObjectOfDegree_finite P p c hB j hr)) =
      K0.push (c.emb j) (K0.restrict (c.pres.inclusion j) (K0.cls ⟨Y, p⟩)) := by
  classical
  have h := congrArg (fun x => RelRES.realize (c.labels j) (evalBMod (c.labels j) x))
    (integral_sum_padded_tubes P p c hB j hr hzero)
  simp only [map_sum, evalBMod_labelledClass_of_totallyFinite _
    (smoothTubeResidueObjectOfDegree_finite P p c hB j hr)] at h
  refine h.symm.trans ?_
  rw [← smoothTubeGlobal_partition P p, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro α _
  let _smoothTubeResidueCoverSmooth := smoothTubeGlobal_smooth P α (n := n)
  rw [← labelledVolB, labelledVolB_scale, smoothTubeUnitBalls, smoothTubeOpenBallProduct_vol_b, one_smul]
  exact (smoothTubeVolume_piece (n := n) (P.emb α) (p.comp (P.incl α)) c (P.N α) (P.b α)
    (P.hb α) hB (P.C α) (P.C_constructible α) (P.C_invariant α) j).1

include hzero in
/-- Geometric evaluation realizes the source class over the piece with the inverse Lefschetz
factor of degree r. -/
theorem smoothTubeResidueObjectOfDegree_realize_evalG :
    RelRES.realizeLocalized (c.labels j) (evalG (smoothTubeResidueObjectOfDegree P p c hB j hr)
      (smoothTubeResidueObjectOfDegree_finite P p c hB j hr)) =
      (↑(Lunit⁻¹ ^ r) : Rloc) • RS.ofK0 (labelSpace (c.dim j))
        (K0.push (c.emb j) (K0.restrict (c.pres.inclusion j) (K0.cls ⟨Y, p⟩))) := by
  classical
  have h := congrArg (fun x => RelRES.realizeLocalized (c.labels j) (evalGMod (c.labels j) x))
    (integral_sum_padded_tubes P p c hB j hr hzero)
  simp only [map_sum, evalGMod_labelledClass_of_totallyFinite _
    (smoothTubeResidueObjectOfDegree_finite P p c hB j hr)] at h
  refine h.symm.trans ?_
  rw [← smoothTubeGlobal_partition P p, map_sum, map_sum, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro α _
  let _smoothTubeResidueCoverSmooth := smoothTubeGlobal_smooth P α (n := n)
  rw [← labelledVolG, labelledVolG_scale, smoothTubeUnitBalls, smoothTubeOpenBallProduct_vol_g,
    (smoothTubeVolume_piece (n := n) (P.emb α) (p.comp (P.incl α)) c (P.N α) (P.b α)
      (P.hb α) hB (P.C α) (P.C_constructible α) (P.C_invariant α) j).2, smul_smul]
  simp only [Units.val_pow_eq_pow_val]
  rw [← pow_add, Nat.sub_add_cancel hr]

include hr hzero in
/-- In zero weights the padded tube integral is represented by the degree-r residue points,
whose bounded and geometric evaluations realize the source class on the selected piece. -/
theorem lemma_2_4_labelled_integral_residue :
    ∃ (X : LabelledRVObject (c.labels j).toGammaGroundDefSet r) (hX : IsTotallyFinite X)
      (encode : SmoothTubeResiduePoints (n := n) P p c j → X.domain),
      Function.Bijective encode ∧
      (KLabelledVF.lift integral (fun g => integral_iso g) integral_scissors (integral_empty _))
        (KVF.smul c (vfClass (smoothTubeUnitBalls (r - n))) (smoothTubeClass P p c hB) j) =
          labelledClass X ∧
      RelRES.realize (c.labels j) (evalB X hX) =
        K0.push (c.emb j) (K0.restrict (c.pres.inclusion j) (K0.cls ⟨Y, p⟩)) ∧
      RelRES.realizeLocalized (c.labels j) (evalG X hX) =
        (↑(Lunit⁻¹ ^ r) : Rloc) • RS.ofK0 (labelSpace (c.dim j))
          (K0.push (c.emb j) (K0.restrict (c.pres.inclusion j) (K0.cls ⟨Y, p⟩))) := by
  refine ⟨smoothTubeResidueObjectOfDegree P p c hB j hr,
    smoothTubeResidueObjectOfDegree_finite P p c hB j hr,
    smoothTubeResiduePoint P p c hB j hr hzero,
    smoothTubeResiduePoint_bijective P p c hB j hr hzero,
    lemma_2_4_labelled_integral P p c hB j hr hzero,
    smoothTubeResidueObjectOfDegree_realize_evalB P p c hB j hr hzero,
    smoothTubeResidueObjectOfDegree_realize_evalG P p c hB j hr hzero⟩

end ResidueObject

end MotivicDuality.Section2
