import MotivicDualitySection2.SmoothTubeGlobal
import MotivicDualitySection2.SmoothTubeDimension
import MotivicDualitySection2.SmoothTubeBallShift

/-! # The class of a smooth tube as a sum over strata -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Hm
open scoped AlgebraicGeometry BigOperators
open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section6
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.GammaCells (qpow)
open DiamondIntegral.Section8.PuiseuxValues (uniformizerValue)
open Labelled

attribute [local instance] TubePresentation.fintype ImmersedPresentation.finite

local instance smoothTubeStrataPieceImmersion {B : Object} (c : ResidueChart B)
    (j : c.pres.index) : IsImmersion (c.pres.inclusion j).hom := c.pres.immersion j

local instance smoothTubeStrataClosedImmersion {Y : Object} (P : TubePresentation Y)
    (α : P.ι) : IsClosedImmersion (P.emb α).hom := P.emb_closed α

local instance smoothTubeStrataOpenImmersion {Y : Object} (P : TubePresentation Y)
    (α : P.ι) : IsOpenImmersion (P.incl α).hom := P.incl_openImmersion α

open DiamondIntegral.Section2 (rv)
open private stratumZero stratum_arity zeroCount positiveCount keptCount keptIndex stratumKeep
  stratumCoords stratumCoords_field stratum_label_eq stratum_root_nonzero
  from MotivicDualitySection2.SmoothTube
open private smoothTubeVolumeRoot smoothTubeVolumeRoot_pow smoothTubeVolume_centre_mem_at_root
  from MotivicDualitySection2.SmoothTubeVolume
open private smoothTubeGlobal_smooth from MotivicDualitySection2.SmoothTubeGlobal

private theorem smoothTubeStrata_comp_assoc {W X Y Z : Object} (h : Morphism Y Z)
    (g : Morphism X Y) (f : Morphism W X) : (h.comp g).comp f = h.comp (g.comp f) := by
  cases f
  cases g
  cases h
  simp only [Morphism.comp, Category.assoc]

section Cast

variable {e k l : ℕ} {Λ : Labels e}

/-- Transport of a labelled RV object along an equality of degrees. -/
private def smoothTubeStrata_cast (h : k = l) (X : LabelledRVObject Λ k) : LabelledRVObject Λ l :=
  h ▸ X

private theorem smoothTubeStrata_cast_finite (h : k = l) (X : LabelledRVObject Λ k)
    (hX : IsTotallyFinite X) : IsTotallyFinite (smoothTubeStrata_cast h X) := by
  subst h
  exact hX

private theorem smoothTubeStrata_cast_values (h : k = l) (X : LabelledRVObject Λ k)
    (hX : ∀ i : Fin X.arity,
      ((fun x : Fin X.arity → RV0U => Values.vrv (x i)) '' X.domain.carrier).Finite)
    (i : Fin (smoothTubeStrata_cast h X).arity) :
    ((fun x : Fin (smoothTubeStrata_cast h X).arity → RV0U => Values.vrv (x i)) ''
      (smoothTubeStrata_cast h X).domain.carrier).Finite := by
  subst h
  exact hX i

private theorem smoothTubeStrata_cast_lift (h : k = l) (X : LabelledRVObject Λ k)
    (hX : IsTotallyFinite X) (hX' : IsTotallyFinite (smoothTubeStrata_cast h X)) :
    (smoothTubeStrata_cast h X).liftObject hX' = X.liftObject hX := by
  subst h
  rfl

/-- A point of a labelled RV object, viewed as a point of its transport. -/
private def smoothTubeStrata_castPoint (h : k = l) (X : LabelledRVObject Λ k) :
    X.domain → (smoothTubeStrata_cast h X).domain := by
  subst h
  exact id

private theorem smoothTubeStrata_castPoint_bijective (h : k = l) (X : LabelledRVObject Λ k) :
    Function.Bijective (smoothTubeStrata_castPoint h X) := by
  subst h
  exact Function.bijective_id

private theorem smoothTubeStrata_castPoint_label (h : k = l) (X : LabelledRVObject Λ k)
    (u : X.domain) :
    (smoothTubeStrata_cast h X).label (smoothTubeStrata_castPoint h X u) = X.label u := by
  subst h
  rfl

private theorem smoothTubeStrata_cast_arity (h : k = l) (X : LabelledRVObject Λ k) :
    (smoothTubeStrata_cast h X).arity = X.arity := by
  subst h
  rfl

private theorem smoothTubeStrata_castPoint_val (h : k = l) (X : LabelledRVObject Λ k)
    (u : X.domain) (e : X.arity = (smoothTubeStrata_cast h X).arity) :
    (smoothTubeStrata_castPoint h X u).val ∘ Fin.cast e = u.val := by
  subst h
  rfl

end Cast

private theorem smoothTubeStrata_cast_evalB {e k l : ℕ} {Λ : ResidueLabels e} (h : k = l)
    (X : LabelledRVObject Λ.toGammaGroundDefSet k) (hX : IsTotallyFinite X)
    (hX' : IsTotallyFinite (smoothTubeStrata_cast h X)) :
    evalB (smoothTubeStrata_cast h X) hX' = evalB X hX := by
  subst h
  rfl

section Stratum

variable {m n : ℕ} {q : Fin m → ℚ} {U B : Object}
variable (f : Morphism U (rationalAffineObject q))
variable [smoothTubeStrataEmbedding : IsClosedImmersion f.hom]
variable (p : Morphism U B) (c : ResidueChart B) (C : Set U.scheme)
variable (hC : IsConstructible C) (j : c.pres.index)
variable (N : ℕ+) (b : Fin m → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ))
variable (hB : TrivialAction B) (hCinv : U.Invariant C)
variable (β : Fin n ↪ Fin m) (Z : Finset (Fin m))
variable (hstratum : C ⊆ (embeddingCoordinates f).etaleLocus 0 β ∩
  smoothTubeZeroPattern (embeddingCoordinates f) 0 Z)

private theorem smoothTubeStrata_degree : positiveCount β Z = n - zeroCount β Z := by
  have h := stratum_arity β Z
  omega

/-- The residue centre of a stratum, placed in degree `n` minus the number of vanishing coordinates. -/
private def smoothTubeStrata_rv :
    LabelledRVObject (c.labels j).toGammaGroundDefSet (n - zeroCount β Z) :=
  smoothTubeStrata_cast (smoothTubeStrata_degree β Z)
    (smoothTubeStratumRV f p c C hC j N b hb hB hCinv β Z hstratum)

private theorem smoothTubeStrata_rv_finite :
    IsTotallyFinite (smoothTubeStrata_rv f p c C hC j N b hb hB hCinv β Z hstratum) :=
  smoothTubeStrata_cast_finite _ _
    (smoothTubeStratumRV_finite f p c C hC j N b hb hB hCinv β Z hstratum)

private theorem smoothTubeStrata_rv_values
    (i : Fin (smoothTubeStrata_rv f p c C hC j N b hb hB hCinv β Z hstratum).arity) :
    ((fun x : Fin (smoothTubeStrata_rv f p c C hC j N b hb hB hCinv β Z hstratum).arity → RV0U =>
      Values.vrv (x i)) ''
      (smoothTubeStrata_rv f p c C hC j N b hb hB hCinv β Z hstratum).domain.carrier).Finite :=
  smoothTubeStrata_cast_values _ _
    (smoothTubeStratumCentre f p c C hC j N b hb hB hCinv β Z hstratum).finite_values i

private theorem smoothTubeStrata_rv_realize :
    RelRES.realize (c.labels j) (evalB (smoothTubeStrata_rv f p c C hC j N b hb hB hCinv β Z hstratum)
      (smoothTubeStrata_rv_finite f p c C hC j N b hb hB hCinv β Z hstratum)) =
      K0.push (c.emb j) (K0.restrict (c.pres.inclusion j)
        (K0.constructibleCls ⟨U, p⟩ C hC hCinv)) := by
  have hX := smoothTubeStratumRV_finite f p c C hC j N b hb hB hCinv β Z hstratum
  have hvol := smoothTube_stratum_volB f p c C hC j N b hb hB hCinv β Z hstratum
  rw [labelledVolB_iso (smoothTube_stratum_product f p c C hC j N b hb hB hCinv β Z hstratum),
    labelledVolB_scale, smoothTubeStratumBalls, smoothTubeOpenBallProduct_vol_b, one_smul,
    labelledVolB, integral_liftObject, evalBMod_labelledClass_of_totallyFinite _ hX,
    realize_smoothTubeStratumCentre] at hvol
  exact (congrArg (RelRES.realize (c.labels j))
    (smoothTubeStrata_cast_evalB (smoothTubeStrata_degree β Z) _ hX _)).trans hvol

private theorem smoothTubeStrata_class :
    KLabelledVF.cls ((smoothTube f N b p c C hb hB hC).piece j) =
      KLabelledVF.cls (((smoothTubeStrata_rv f p c C hC j N b hb hB hCinv β Z hstratum).liftObject
        (smoothTubeStrata_rv_finite f p c C hC j N b hb hB hCinv β Z hstratum)).scale
        (smoothTubeOpenBallProduct
          (fun i => qpow (uniformizerValue ambient) (Int.fract (q (stratumZero β Z i))))
          (fun i => smoothTube_qpow_definable (Int.fract (q (stratumZero β Z i)))))) := by
  have hX := smoothTubeStratumRV_finite f p c C hC j N b hb hB hCinv β Z hstratum
  have hl : (smoothTubeStrata_rv f p c C hC j N b hb hB hCinv β Z hstratum).liftObject
      (smoothTubeStrata_rv_finite f p c C hC j N b hb hB hCinv β Z hstratum) =
      (smoothTubeStratumRV f p c C hC j N b hb hB hCinv β Z hstratum).liftObject hX :=
    smoothTubeStrata_cast_lift (smoothTubeStrata_degree β Z) _ hX _
  rw [hl, KLabelledVF_cls_scale_ballProduct_fract _ (fun i => q (stratumZero β Z i)),
    KLabelledVF.cls_iso (smoothTube_stratum_product f p c C hC j N b hb hB hCinv β Z hstratum)]
  rfl

end Stratum

section Residue

variable {m n : ℕ} {q : Fin m → ℚ} {U B : Object}
variable (f : Morphism U (rationalAffineObject q))
variable [smoothTubeStrataEmbedding : IsClosedImmersion f.hom]
variable (p : Morphism U B) (c : ResidueChart B) (C : Set U.scheme)
variable (hC : IsConstructible C) (j : c.pres.index)
variable (N : ℕ+) (b : Fin m → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ))
variable (hB : TrivialAction B) (hCinv : U.Invariant C)
variable (β : Fin n ↪ Fin m) (Z : Finset (Fin m))
variable (hstratum : C ⊆ (embeddingCoordinates f).etaleLocus 0 β ∩
  smoothTubeZeroPattern (embeddingCoordinates f) 0 Z)

/-- The coordinates that do not vanish on the stratum, as an embedding. -/
private def smoothTubeStrata_keep : Fin (keptCount Z) ↪ Fin m :=
  ⟨stratumKeep Z, fun _ _ h => (keptIndex Z).injective (Subtype.ext h)⟩

private theorem smoothTubeStrata_mem_range_keep (i : Fin m) :
    i ∈ Set.range (smoothTubeStrata_keep Z) ↔ i ∉ Z := by
  constructor
  · rintro ⟨k, rfl⟩
    exact (keptIndex Z k).property
  · intro hi
    exact ⟨(keptIndex Z).symm ⟨i, hi⟩,
      congrArg Subtype.val ((keptIndex Z).apply_symm_apply ⟨i, hi⟩)⟩

/-- The residue points of the source in `C` whose image lies over the piece `j` of the base chart. -/
private abbrev smoothTubeStrata_residuePoints :=
  {x : U.Points (IsLocalRing.ResidueField 𝒪U) //
    x.closedImage ∈ C ∧ (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom}

/-- The point of the stratum centre given by an integral point, at the chosen root of the uniformizer. -/
private def smoothTubeStrata_point (x : U.Points 𝒪U) (hx : x.closedImage ∈ C)
    (hp : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom) :
    (smoothTubeStratumRV f p c C hC j N b hb hB hCinv β Z hstratum).domain :=
  ⟨Fin.append (fun i => rv 𝕌 (smoothTubeVolumeRoot N ^ b (stratumKeep Z i) *
      (stratumCoords f x (stratumKeep Z i) : VFU)))
      (c.labelOf j (smoothTubeImageTuple p c j x hp)).val,
    (smoothTubeVolume_centre_mem_at_root f p c C hC j N b hb hB hCinv β Z hstratum
      (smoothTubeVolumeRoot_pow N) _).mpr ⟨x, hx, hp, rfl⟩⟩

private theorem smoothTubeStrata_point_eq_iff (x y : U.Points 𝒪U) (hx : x.closedImage ∈ C)
    (hy : y.closedImage ∈ C)
    (hpx : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom)
    (hpy : (y.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom) :
    smoothTubeStrata_point f p c C hC j N b hb hB hCinv β Z hstratum x hx hpx =
      smoothTubeStrata_point f p c C hC j N b hb hB hCinv β Z hstratum y hy hpy ↔
      reduceLocalPoint x = reduceLocalPoint y := by
  have h := smoothTube_scaledCentre_eq_iff_reduce (embeddingCoordinates f) 0
    (fun i => smoothTubeVolumeRoot N ^ b i)
    (fun _ => zpow_ne_zero _ (stratum_root_nonzero N (smoothTubeVolumeRoot_pow N))) Z x y
    (embeddingCoordinates_inChart f x) (embeddingCoordinates_inChart f y)
    (hstratum hx).2 (hstratum hy).2
  constructor
  · intro he
    apply h.mp
    intro i hi
    let k := (keptIndex Z).symm ⟨i, hi⟩
    have hk : stratumKeep Z k = i :=
      congrArg Subtype.val ((keptIndex Z).apply_symm_apply ⟨i, hi⟩)
    have he' := congrFun (congrArg Subtype.val he) (Fin.castAdd (c.dim j) k)
    simpa only [smoothTubeStrata_point, Fin.append_left, hk] using he'
  · intro he
    apply Subtype.ext
    change Fin.append (fun i => rv 𝕌 (smoothTubeVolumeRoot N ^ b (stratumKeep Z i) *
          (stratumCoords f x (stratumKeep Z i) : VFU)))
        (c.labelOf j (smoothTubeImageTuple p c j x hpx)).val =
      Fin.append (fun i => rv 𝕌 (smoothTubeVolumeRoot N ^ b (stratumKeep Z i) *
          (stratumCoords f y (stratumKeep Z i) : VFU)))
        (c.labelOf j (smoothTubeImageTuple p c j y hpy)).val
    rw [stratum_label_eq p c j he hpx hpy]
    exact congrArg (fun v => Fin.append v _) (funext fun i =>
      h.mpr he (stratumKeep Z i) (keptIndex Z i).property)

private theorem smoothTubeStrata_point_label (x : U.Points 𝒪U) (hx : x.closedImage ∈ C)
    (hp : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom) :
    (smoothTubeStratumRV f p c C hC j N b hb hB hCinv β Z hstratum).label
      (smoothTubeStrata_point f p c C hC j N b hb hB hCinv β Z hstratum x hx hp) =
      c.labelOf j (smoothTubeImageTuple p c j x hp) := by
  apply Subtype.ext
  funext i
  exact Fin.append_right (fun k => rv 𝕌 (smoothTubeVolumeRoot N ^ b (stratumKeep Z k) *
    (stratumCoords f x (stratumKeep Z k) : VFU))) (c.labelOf j (smoothTubeImageTuple p c j x hp)).val i

include hstratum in
private theorem smoothTubeStrata_exists_lift (u : smoothTubeStrata_residuePoints p c C j) :
    ∃ (y : U.Points 𝒪U) (_ : y.closedImage ∈ C)
      (_ : (y.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom),
      reduceLocalPoint y = u.val := by
  obtain ⟨y, _, he⟩ := smoothTube_exists_integralLift (embeddingCoordinates f) 0 β u.val
    (hstratum u.property.1).1
  refine ⟨y, ?_, ?_, he⟩
  · rw [← reduceLocalPoint_closedImage y, he]
    exact u.property.1
  · rw [← reduceLocalPoint_closedImage (y.map p), smoothTube_reduce_map, he]
    exact u.property.2

/-- A residue point goes to the stratum point of a chosen integral lift. -/
private def smoothTubeStrata_encode (u : smoothTubeStrata_residuePoints p c C j) :
    (smoothTubeStratumRV f p c C hC j N b hb hB hCinv β Z hstratum).domain :=
  let h := smoothTubeStrata_exists_lift f p c C j β Z hstratum u
  smoothTubeStrata_point f p c C hC j N b hb hB hCinv β Z hstratum h.choose h.choose_spec.choose
    h.choose_spec.choose_spec.choose

private theorem smoothTubeStrata_encode_spec (u : smoothTubeStrata_residuePoints p c C j) :
    ∃ (y : U.Points 𝒪U) (hy : y.closedImage ∈ C)
      (hpy : (y.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom),
      reduceLocalPoint y = u.val ∧
        smoothTubeStrata_encode f p c C hC j N b hb hB hCinv β Z hstratum u =
          smoothTubeStrata_point f p c C hC j N b hb hB hCinv β Z hstratum y hy hpy :=
  let h := smoothTubeStrata_exists_lift f p c C j β Z hstratum u
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec, rfl⟩

private theorem smoothTubeStrata_encode_bijective :
    Function.Bijective (smoothTubeStrata_encode f p c C hC j N b hb hB hCinv β Z hstratum) := by
  constructor
  · intro u v huv
    obtain ⟨x, hx, hpx, hxu, hu⟩ :=
      smoothTubeStrata_encode_spec f p c C hC j N b hb hB hCinv β Z hstratum u
    obtain ⟨y, hy, hpy, hyv, hv⟩ :=
      smoothTubeStrata_encode_spec f p c C hC j N b hb hB hCinv β Z hstratum v
    rw [hu, hv, smoothTubeStrata_point_eq_iff] at huv
    exact Subtype.ext (hxu.symm.trans (huv.trans hyv))
  · intro w
    obtain ⟨x, hx, hp, hw⟩ := (smoothTubeVolume_centre_mem_at_root f p c C hC j N b hb hB hCinv
      β Z hstratum (smoothTubeVolumeRoot_pow N) w.val).mp w.property
    have hxr : (reduceLocalPoint x).closedImage ∈ C := by
      rw [reduceLocalPoint_closedImage]
      exact hx
    have hpr : ((reduceLocalPoint x).map p).closedImage ∈ Set.range (c.pres.inclusion j).hom := by
      rw [← smoothTube_reduce_map, reduceLocalPoint_closedImage]
      exact hp
    refine ⟨⟨reduceLocalPoint x, hxr, hpr⟩, ?_⟩
    obtain ⟨y, hy, hpy, hyu, hu⟩ := smoothTubeStrata_encode_spec f p c C hC j N b hb hB hCinv
      β Z hstratum ⟨reduceLocalPoint x, hxr, hpr⟩
    have hxw : smoothTubeStrata_point f p c C hC j N b hb hB hCinv β Z hstratum x hx hp = w :=
      Subtype.ext hw.symm
    rw [hu, ← hxw]
    exact (smoothTubeStrata_point_eq_iff f p c C hC j N b hb hB hCinv β Z hstratum y x hy hx
      hpy hp).mpr hyu

private theorem smoothTubeStrata_encode_label (u : smoothTubeStrata_residuePoints p c C j)
    (x : U.Points 𝒪U) (hp : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom)
    (he : reduceLocalPoint x = u.val) :
    (smoothTubeStratumRV f p c C hC j N b hb hB hCinv β Z hstratum).label
      (smoothTubeStrata_encode f p c C hC j N b hb hB hCinv β Z hstratum u) =
      c.labelOf j (smoothTubeImageTuple p c j x hp) := by
  obtain ⟨y, hy, hpy, hyu, hu⟩ :=
    smoothTubeStrata_encode_spec f p c C hC j N b hb hB hCinv β Z hstratum u
  rw [hu, smoothTubeStrata_point_label]
  exact stratum_label_eq p c j (hyu.trans he.symm) hpy hp

private theorem smoothTubeStrata_rv_arity :
    (smoothTubeStrata_rv f p c C hC j N b hb hB hCinv β Z hstratum).arity = keptCount Z + c.dim j :=
  smoothTubeStrata_cast_arity _ _

include hstratum in
private theorem smoothTubeStrata_residue_vanish (u : smoothTubeStrata_residuePoints p c C j)
    (i : Fin m) :
    affinePointsEquiv q (IsLocalRing.ResidueField 𝒪U) (u.val.map f) i = 0 ↔
      i ∉ Set.range (smoothTubeStrata_keep Z) := by
  rw [smoothTubeStrata_mem_range_keep, not_not, ← embeddingCoordinates_coords f u.val]
  exact (((smoothTube_zeroPattern_iff (embeddingCoordinates f) 0 u.val
    (embeddingCoordinates_inChart f u.val) Z).mp (hstratum u.property.1).2) i).symm

private theorem smoothTubeStrata_rv_residue :
    ∃ encode : smoothTubeStrata_residuePoints p c C j →
        (smoothTubeStrata_rv f p c C hC j N b hb hB hCinv β Z hstratum).domain,
      Function.Bijective encode ∧
      (∀ u (x : U.Points 𝒪U) (hp : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom),
        reduceLocalPoint x = u.val →
        (smoothTubeStrata_rv f p c C hC j N b hb hB hCinv β Z hstratum).label (encode u) =
          c.labelOf j (smoothTubeImageTuple p c j x hp)) ∧
      (∀ u (x : U.Points 𝒪U) (hp : (x.map p).closedImage ∈ Set.range (c.pres.inclusion j).hom),
        reduceLocalPoint x = u.val →
        (encode u).val ∘ Fin.cast
            (smoothTubeStrata_rv_arity f p c C hC j N b hb hB hCinv β Z hstratum).symm =
          Fin.append (fun i => rv 𝕌 (smoothTubeVolumeRoot N ^ b (smoothTubeStrata_keep Z i) *
              affinePointsEquiv q VFU ((x.baseChange ambientIntegralInclusion).map f)
                (smoothTubeStrata_keep Z i)))
            (c.labelOf j (smoothTubeImageTuple p c j x hp)).val) ∧
      (∀ (u : smoothTubeStrata_residuePoints p c C j) (i : Fin m),
        affinePointsEquiv q (IsLocalRing.ResidueField 𝒪U) (u.val.map f) i = 0 ↔
          i ∉ Set.range (smoothTubeStrata_keep Z)) := by
  refine ⟨smoothTubeStrata_castPoint _ _ ∘
      smoothTubeStrata_encode f p c C hC j N b hb hB hCinv β Z hstratum,
    (smoothTubeStrata_castPoint_bijective _ _).comp
      (smoothTubeStrata_encode_bijective f p c C hC j N b hb hB hCinv β Z hstratum),
    fun u x hp he => (smoothTubeStrata_castPoint_label _ _ _).trans
      (smoothTubeStrata_encode_label f p c C hC j N b hb hB hCinv β Z hstratum u x hp he),
    fun u x hp he => ?_,
    smoothTubeStrata_residue_vanish f p c C j β Z hstratum⟩
  have hx : x.closedImage ∈ C := by
    rw [← reduceLocalPoint_closedImage x, he]
    exact u.property.1
  obtain ⟨y, hy, hpy, hyu, hu⟩ :=
    smoothTubeStrata_encode_spec f p c C hC j N b hb hB hCinv β Z hstratum u
  have hyx : smoothTubeStrata_point f p c C hC j N b hb hB hCinv β Z hstratum y hy hpy =
      smoothTubeStrata_point f p c C hC j N b hb hB hCinv β Z hstratum x hx hp :=
    (smoothTubeStrata_point_eq_iff f p c C hC j N b hb hB hCinv β Z hstratum y x hy hx hpy hp).mpr
      (hyu.trans he.symm)
  refine (smoothTubeStrata_castPoint_val _ _ _ _).trans ?_
  rw [hu, hyx]
  change Fin.append (fun i => rv 𝕌 (smoothTubeVolumeRoot N ^ b (stratumKeep Z i) *
      (stratumCoords f x (stratumKeep Z i) : VFU)))
      (c.labelOf j (smoothTubeImageTuple p c j x hp)).val = _
  congr 1
  funext i
  rw [stratumCoords_field]
  rfl

end Residue

section Family

variable {m n : ℕ} {q : Fin m → ℚ} {U B : Object}
variable (f : Morphism U (rationalAffineObject q))
variable [smoothTubeStrataEmbedding : IsClosedImmersion f.hom]
variable (p : Morphism U B) (c : ResidueChart B) (C : Set U.scheme)
variable (hC : IsConstructible C) (j : c.pres.index)
variable (N : ℕ+) (b : Fin m → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ))
variable (hB : TrivialAction B) (hCinv : U.Invariant C)

include hCinv in
private theorem smoothTubeStrata_sum {K : Type} [Fintype K] (T : K → Set U.scheme)
    (hT : ∀ i, IsConstructible (T i)) (hTinv : ∀ i, U.Invariant (T i))
    (β : K → Fin n ↪ Fin m) (Z : K → Finset (Fin m))
    (hstr : ∀ i, T i ⊆ (embeddingCoordinates f).etaleLocus 0 (β i) ∩
      smoothTubeZeroPattern (embeddingCoordinates f) 0 (Z i))
    (hTC : ∀ i, T i ⊆ C) (hpart : ∀ x, x ∈ C ↔ ∃! i, x ∈ T i) :
    KLabelledVF.cls ((smoothTube f N b p c C hb hB hC).piece j) =
      ∑ i, KLabelledVF.cls (((smoothTubeStrata_rv f p c (T i) (hT i) j N b hb hB (hTinv i)
        (β i) (Z i) (hstr i)).liftObject
        (smoothTubeStrata_rv_finite f p c (T i) (hT i) j N b hb hB (hTinv i) (β i) (Z i)
          (hstr i))).scale
        (smoothTubeOpenBallProduct
          (fun l => qpow (uniformizerValue ambient) (Int.fract (q (stratumZero (β i) (Z i) l))))
          (fun l => smoothTube_qpow_definable (Int.fract (q (stratumZero (β i) (Z i) l)))))) := by
  rw [smoothTube_class_partition f p c C hC j N b hb hB hCinv T hT hTinv hTC hpart]
  exact Finset.sum_congr rfl fun i _ =>
    smoothTubeStrata_class f p c (T i) (hT i) j N b hb hB (hTinv i) (β i) (Z i) (hstr i)

end Family

section Global

variable {Y : Object} (P : TubePresentation Y) (n : ℕ)
variable [smoothTubeStrataSmooth : SmoothOfRelativeDimension n Y.toC]

private theorem smoothTubeStrata_exists (α : P.ι) :
    ∃ S : (Fin n ↪ Fin (P.m α)) × Finset (Fin (P.m α)) → Set (P.U α).scheme,
      (∀ s, IsConstructible (S s)) ∧ (∀ s, (P.U α).Invariant (S s)) ∧
      (∀ s, S s ⊆ P.C α ∩ (embeddingCoordinates (P.emb α)).etaleLocus 0 s.1 ∩
        smoothTubeZeroPattern (embeddingCoordinates (P.emb α)) 0 s.2) ∧
      (∀ x, x ∈ P.C α ↔ ∃! s, x ∈ S s) := by
  let smoothTubeStrataPieceSmooth := smoothTubeGlobal_smooth P α (n := n)
  exact smoothTube_embedding_strata (P.emb α) (P.C α) (P.C_constructible α) (P.N α) (P.b α)
    (P.hb α) (P.C_invariant α)

/-- The chosen étale strata of the centre on a chart of the presentation. -/
private def smoothTubeStrata_sets (α : P.ι) :
    (Fin n ↪ Fin (P.m α)) × Finset (Fin (P.m α)) → Set (P.U α).scheme :=
  (smoothTubeStrata_exists P n α).choose

/-- An invariant immersed presentation of a chosen stratum. -/
private def smoothTubeStrata_pres (α : P.ι) (s : (Fin n ↪ Fin (P.m α)) × Finset (Fin (P.m α))) :
    ImmersedPresentation (P.U α) (smoothTubeStrata_sets P n α s) :=
  Classical.choice (invariant_constructible_immersed_presentation (P.U α) _
    ((smoothTubeStrata_exists P n α).choose_spec.1 s)
    ((smoothTubeStrata_exists P n α).choose_spec.2.1 s))

/-- Indices of the pieces: a chart, a stratum of its centre and a piece of its presentation. -/
private abbrev smoothTubeStrata_index : Type :=
  Σ α : P.ι, Σ s : (Fin n ↪ Fin (P.m α)) × Finset (Fin (P.m α)),
    (smoothTubeStrata_pres P n α s).index

private def smoothTubeStrata_piece (ν : smoothTubeStrata_index P n) : Object :=
  (smoothTubeStrata_pres P n ν.1 ν.2.1).piece ν.2.2

private def smoothTubeStrata_incl (ν : smoothTubeStrata_index P n) :
    Morphism (smoothTubeStrata_piece P n ν) (P.U ν.1) :=
  (smoothTubeStrata_pres P n ν.1 ν.2.1).inclusion ν.2.2

private theorem smoothTubeStrata_incl_immersion (ν : smoothTubeStrata_index P n) :
    IsImmersion (smoothTubeStrata_incl P n ν).hom :=
  (smoothTubeStrata_pres P n ν.1 ν.2.1).immersion ν.2.2

private def smoothTubeStrata_ι (ν : smoothTubeStrata_index P n) :
    Morphism (smoothTubeStrata_piece P n ν) Y :=
  (P.incl ν.1).comp (smoothTubeStrata_incl P n ν)

private def smoothTubeStrata_range (ν : smoothTubeStrata_index P n) : Set (P.U ν.1).scheme :=
  Set.range (smoothTubeStrata_incl P n ν).hom

private theorem smoothTubeStrata_range_constructible (ν : smoothTubeStrata_index P n) :
    IsConstructible (smoothTubeStrata_range P n ν) := by
  let smoothTubeStrataNoetherian := (P.U ν.1).noetherian
  let smoothTubeStrataInclImmersion := smoothTubeStrata_incl_immersion P n ν
  exact locallyClosed_constructible_of_noetherian
    (smoothTubeStrata_incl P n ν).hom.isLocallyClosed_range

private theorem smoothTubeStrata_range_invariant (ν : smoothTubeStrata_index P n) :
    (P.U ν.1).Invariant (smoothTubeStrata_range P n ν) :=
  (smoothTubeStrata_incl P n ν).range_invariant

private theorem smoothTubeStrata_range_sub (ν : smoothTubeStrata_index P n) :
    smoothTubeStrata_range P n ν ⊆ P.C ν.1 ∩
      (embeddingCoordinates (P.emb ν.1)).etaleLocus 0 ν.2.1.1 ∩
      smoothTubeZeroPattern (embeddingCoordinates (P.emb ν.1)) 0 ν.2.1.2 := fun _ hx =>
  (smoothTubeStrata_exists P n ν.1).choose_spec.2.2.1 ν.2.1
    ((smoothTubeStrata_pres P n ν.1 ν.2.1).contained ν.2.2 hx)

private theorem smoothTubeStrata_range_stratum (ν : smoothTubeStrata_index P n) :
    smoothTubeStrata_range P n ν ⊆ (embeddingCoordinates (P.emb ν.1)).etaleLocus 0 ν.2.1.1 ∩
      smoothTubeZeroPattern (embeddingCoordinates (P.emb ν.1)) 0 ν.2.1.2 := fun _ hx =>
  ⟨(smoothTubeStrata_range_sub P n ν hx).1.2, (smoothTubeStrata_range_sub P n ν hx).2⟩

private theorem smoothTubeStrata_range_partition (α : P.ι) (x : (P.U α).scheme) :
    x ∈ P.C α ↔ ∃! sl : (Σ s : (Fin n ↪ Fin (P.m α)) × Finset (Fin (P.m α)),
      (smoothTubeStrata_pres P n α s).index), x ∈ smoothTubeStrata_range P n ⟨α, sl⟩ := by
  constructor
  · intro hx
    obtain ⟨s, hs, hsu⟩ := ((smoothTubeStrata_exists P n α).choose_spec.2.2.2 x).mp hx
    obtain ⟨l, hl, hlu⟩ := ((smoothTubeStrata_pres P n α s).partition x).mp hs
    refine ⟨⟨s, l⟩, hl, ?_⟩
    rintro ⟨s', l'⟩ hx'
    have hs' : x ∈ smoothTubeStrata_sets P n α s' :=
      (smoothTubeStrata_pres P n α s').contained l' hx'
    obtain rfl : s' = s := hsu s' hs'
    obtain rfl : l' = l := hlu l' hx'
    rfl
  · rintro ⟨sl, hx, -⟩
    exact (smoothTubeStrata_range_sub P n ⟨α, sl⟩ hx).1.1

/-- The pieces cover the source, each point exactly once. -/
private theorem smoothTubeStrata_partition (y : Y.scheme) :
    ∃! ν : smoothTubeStrata_index P n, y ∈ Set.range (smoothTubeStrata_ι P n ν).hom := by
  obtain ⟨α, ⟨x, hx, rfl⟩, hαu⟩ := P.partition y
  obtain ⟨sl, ⟨w, hw⟩, hslu⟩ := (smoothTubeStrata_range_partition P n α x).mp hx
  refine ⟨⟨α, sl⟩, ⟨w, ?_⟩, ?_⟩
  · change (P.incl α).hom ((smoothTubeStrata_incl P n ⟨α, sl⟩).hom w) = _
    rw [hw]
  · rintro ⟨α', sl'⟩ ⟨w', hw'⟩
    have hz : (smoothTubeStrata_incl P n ⟨α', sl'⟩).hom w' ∈ P.C α' :=
      (smoothTubeStrata_range_sub P n ⟨α', sl'⟩ ⟨w', rfl⟩).1.1
    have hw'' : (P.incl α').hom ((smoothTubeStrata_incl P n ⟨α', sl'⟩).hom w') =
        (P.incl α).hom x := hw'
    obtain rfl : α' = α := hαu α' ⟨_, hz, hw''⟩
    have hx' : (smoothTubeStrata_incl P n ⟨α', sl'⟩).hom w' = x :=
      (P.incl α').hom.isOpenEmbedding.injective hw''
    obtain rfl : sl' = sl := hslu sl' ⟨w', hx'⟩
    rfl

/-- The number of vanishing selected coordinates on a piece. -/
private def smoothTubeStrata_j (ν : smoothTubeStrata_index P n) : ℕ :=
  zeroCount ν.2.1.1 ν.2.1.2

/-- The fractional parts of the weights of the vanishing selected coordinates on a piece. -/
private def smoothTubeStrata_q (ν : smoothTubeStrata_index P n) :
    Fin (smoothTubeStrata_j P n ν) → ℚ :=
  fun i => Int.fract (P.q ν.1 (stratumZero ν.2.1.1 ν.2.1.2 i))

private theorem smoothTubeStrata_dimension (ν : smoothTubeStrata_index P n) :
    topologicalKrullDim (smoothTubeStrata_piece P n ν).scheme ≤
      ((n - smoothTubeStrata_j P n ν : ℕ) : WithBot ℕ∞) := by
  let smoothTubeStrataInclImmersion := smoothTubeStrata_incl_immersion P n ν
  exact smoothTube_zeroPattern_dimension (embeddingCoordinates (P.emb ν.1)) 0 ν.2.1.1 ν.2.1.2
    (smoothTubeStrata_incl P n ν) (smoothTubeStrata_range_stratum P n ν)

variable {B : Object} (p : Morphism Y B) (c : ResidueChart B) (hB : TrivialAction B)

/-- The residue object of a piece over a chart piece of the base. -/
private def smoothTubeStrata_V (ν : smoothTubeStrata_index P n) (k : c.pres.index) :
    LabelledRVObject (c.labels k).toGammaGroundDefSet (n - smoothTubeStrata_j P n ν) :=
  smoothTubeStrata_rv (P.emb ν.1) (p.comp (P.incl ν.1)) c (smoothTubeStrata_range P n ν)
    (smoothTubeStrata_range_constructible P n ν) k (P.N ν.1) (P.b ν.1) (P.hb ν.1) hB
    (smoothTubeStrata_range_invariant P n ν) ν.2.1.1 ν.2.1.2 (smoothTubeStrata_range_stratum P n ν)

private theorem smoothTubeStrata_V_finite (ν : smoothTubeStrata_index P n) (k : c.pres.index) :
    IsTotallyFinite (smoothTubeStrata_V P n p c hB ν k) :=
  smoothTubeStrata_rv_finite _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem smoothTubeStrata_V_values (ν : smoothTubeStrata_index P n) (k : c.pres.index)
    (i : Fin (smoothTubeStrata_V P n p c hB ν k).arity) :
    ((fun x : Fin (smoothTubeStrata_V P n p c hB ν k).arity → RV0U => Values.vrv (x i)) ''
      (smoothTubeStrata_V P n p c hB ν k).domain.carrier).Finite :=
  smoothTubeStrata_rv_values _ _ _ _ _ _ _ _ _ _ _ _ _ _ i

private theorem smoothTubeStrata_realize (ν : smoothTubeStrata_index P n) (k : c.pres.index) :
    RelRES.realize (c.labels k) (evalB (smoothTubeStrata_V P n p c hB ν k)
      (smoothTubeStrata_V_finite P n p c hB ν k)) =
      K0.push (c.emb k) (K0.restrict (c.pres.inclusion k)
        (K0.cls ⟨smoothTubeStrata_piece P n ν, p.comp (smoothTubeStrata_ι P n ν)⟩)) := by
  let smoothTubeStrataInclImmersion := smoothTubeStrata_incl_immersion P n ν
  refine (smoothTubeStrata_rv_realize _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
  have h1 : K0.constructibleCls ⟨P.U ν.1, p.comp (P.incl ν.1)⟩ (smoothTubeStrata_range P n ν)
      (smoothTubeStrata_range_constructible P n ν) (smoothTubeStrata_range_invariant P n ν) =
      K0.cls ⟨smoothTubeStrata_piece P n ν, p.comp (smoothTubeStrata_ι P n ν)⟩ := by
    refine (K0.constructibleCls_of_immersion ⟨P.U ν.1, p.comp (P.incl ν.1)⟩
      (smoothTubeStrata_incl P n ν) (smoothTubeStrata_range_constructible P n ν)).trans ?_
    change K0.cls ⟨_, (p.comp (P.incl ν.1)).comp (smoothTubeStrata_incl P n ν)⟩ = _
    rw [smoothTubeStrata_comp_assoc]
    rfl
  rw [h1]

private theorem smoothTubeStrata_V_residue (ν : smoothTubeStrata_index P n) (k : c.pres.index) :
    ∃ (s : VFU) (a : ℕ) (T : Fin a ↪ Fin (P.m ν.1))
      (h : (smoothTubeStrata_V P n p c hB ν k).arity = a + c.dim k),
      s ^ (P.N ν.1 : ℕ) = twistUniformizer ∧
      ∃ encode : {x : (P.U ν.1).Points (IsLocalRing.ResidueField 𝒪U) //
          x.closedImage ∈ Set.range (smoothTubeStrata_incl P n ν).hom ∧
          (x.map (p.comp (P.incl ν.1))).closedImage ∈ Set.range (c.pres.inclusion k).hom} →
          (smoothTubeStrata_V P n p c hB ν k).domain,
        Function.Bijective encode ∧
        (∀ u (x : (P.U ν.1).Points 𝒪U)
          (hp : (x.map (p.comp (P.incl ν.1))).closedImage ∈ Set.range (c.pres.inclusion k).hom),
          reduceLocalPoint x = u.val →
          (smoothTubeStrata_V P n p c hB ν k).label (encode u) =
            c.labelOf k (smoothTubeImageTuple (p.comp (P.incl ν.1)) c k x hp)) ∧
        (∀ u (x : (P.U ν.1).Points 𝒪U)
          (hp : (x.map (p.comp (P.incl ν.1))).closedImage ∈ Set.range (c.pres.inclusion k).hom),
          reduceLocalPoint x = u.val →
          (encode u).val ∘ Fin.cast h.symm =
            Fin.append (fun i => rv 𝕌 (s ^ P.b ν.1 (T i) *
                affinePointsEquiv (P.q ν.1) VFU
                  ((x.baseChange ambientIntegralInclusion).map (P.emb ν.1)) (T i)))
              (c.labelOf k (smoothTubeImageTuple (p.comp (P.incl ν.1)) c k x hp)).val) ∧
        (∀ (u : {x : (P.U ν.1).Points (IsLocalRing.ResidueField 𝒪U) //
            x.closedImage ∈ Set.range (smoothTubeStrata_incl P n ν).hom ∧
            (x.map (p.comp (P.incl ν.1))).closedImage ∈ Set.range (c.pres.inclusion k).hom})
          (i : Fin (P.m ν.1)),
          affinePointsEquiv (P.q ν.1) (IsLocalRing.ResidueField 𝒪U) (u.val.map (P.emb ν.1)) i = 0 ↔
            i ∉ Set.range T) :=
  ⟨smoothTubeVolumeRoot (P.N ν.1), keptCount ν.2.1.2, smoothTubeStrata_keep ν.2.1.2,
    smoothTubeStrata_rv_arity _ _ _ _ _ _ _ _ _ _ _ _ _ _, smoothTubeVolumeRoot_pow _,
    smoothTubeStrata_rv_residue _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

private theorem smoothTubeStrata_class_eq :
    smoothTubeClass P p c hB = ∑ ν : smoothTubeStrata_index P n, fun k =>
      KLabelledVF.cls (((smoothTubeStrata_V P n p c hB ν k).liftObject
        (smoothTubeStrata_V_finite P n p c hB ν k)).scale
        (smoothTubeOpenBallProduct
          (fun i => qpow (uniformizerValue ambient) (smoothTubeStrata_q P n ν i))
          (fun i => smoothTube_qpow_definable (smoothTubeStrata_q P n ν i)))) := by
  funext k
  simp only [smoothTubeClass, Finset.sum_apply, KVF.cls]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun α _ => ?_
  exact smoothTubeStrata_sum (P.emb α) (p.comp (P.incl α)) c (P.C α) (P.C_constructible α) k
    (P.N α) (P.b α) (P.hb α) hB (P.C_invariant α)
    (fun sl => smoothTubeStrata_range P n ⟨α, sl⟩)
    (fun sl => smoothTubeStrata_range_constructible P n ⟨α, sl⟩)
    (fun sl => smoothTubeStrata_range_invariant P n ⟨α, sl⟩) (fun sl => sl.1.1) (fun sl => sl.1.2)
    (fun sl => smoothTubeStrata_range_stratum P n ⟨α, sl⟩)
    (fun sl _ hx => (smoothTubeStrata_range_sub P n ⟨α, sl⟩ hx).1.1)
    (smoothTubeStrata_range_partition P n α)

end Global

/-- Formula (2.16′): the class of the smooth tube is a sum over a partition of the source into invariant locally
closed pieces `Y_ν` of the lifts of residue objects of degree `n - j_ν` representing `Y_ν → B`, times `j_ν` open
balls with radii in `[0, 1)`; the pieces have dimension at most `n - j_ν`. -/
theorem smoothTubeClass_eq_strata {Y B : Object} (P : TubePresentation Y) (p : Morphism Y B)
    (c : ResidueChart B) (hB : TrivialAction B) {n : ℕ}
    [SmoothOfRelativeDimension n Y.toC] :
    ∃ (I : Type) (_ : Fintype I) (Yν : I → Object) (ι : ∀ ν, Morphism (Yν ν) Y)
      (jν : I → ℕ) (qν : ∀ ν, Fin (jν ν) → ℚ)
      (V : ∀ ν (k : c.pres.index), LabelledRVObject (c.labels k).toGammaGroundDefSet (n - jν ν))
      (hV : ∀ ν k, IsTotallyFinite (V ν k)),
      (∀ ν, IsImmersion (ι ν).hom) ∧
      (∀ ν, IsLocallyClosed (Set.range (ι ν).hom)) ∧
      (∀ ν, Y.Invariant (Set.range (ι ν).hom)) ∧
      (∀ y : Y.scheme, ∃! ν, y ∈ Set.range (ι ν).hom) ∧
      (∀ ν, jν ν ≤ n) ∧
      (∀ ν, topologicalKrullDim (Yν ν).scheme ≤ ((n - jν ν : ℕ) : WithBot ℕ∞)) ∧
      (∀ ν i, 0 ≤ qν ν i ∧ qν ν i < 1) ∧
      (∀ ν k (i : Fin (V ν k).arity),
        ((fun x : Fin (V ν k).arity → RV0U => Values.vrv (x i)) '' (V ν k).domain.carrier).Finite) ∧
      (∀ ν k, RelRES.realize (c.labels k) (evalB (V ν k) (hV ν k)) =
        K0.push (c.emb k) (K0.restrict (c.pres.inclusion k) (K0.cls ⟨Yν ν, p.comp (ι ν)⟩))) ∧
      smoothTubeClass P p c hB = ∑ ν, fun k =>
        KLabelledVF.cls (((V ν k).liftObject (hV ν k)).scale
          (smoothTubeOpenBallProduct (fun i => qpow (uniformizerValue ambient) (qν ν i))
            (fun i => smoothTube_qpow_definable (qν ν i)))) := by
  let smoothTubeStrataInclImmersion (ν : smoothTubeStrata_index P n) :=
    smoothTubeStrata_incl_immersion P n ν
  refine ⟨smoothTubeStrata_index P n, inferInstance, smoothTubeStrata_piece P n,
    smoothTubeStrata_ι P n, smoothTubeStrata_j P n, smoothTubeStrata_q P n,
    smoothTubeStrata_V P n p c hB, smoothTubeStrata_V_finite P n p c hB,
    fun ν => ?_, fun ν => ?_, fun ν => (smoothTubeStrata_ι P n ν).range_invariant,
    smoothTubeStrata_partition P n, fun ν => ?_, smoothTubeStrata_dimension P n,
    fun ν i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, smoothTubeStrata_V_values P n p c hB,
    smoothTubeStrata_realize P n p c hB, smoothTubeStrata_class_eq P n p c hB⟩
  · change IsImmersion ((P.incl ν.1).comp (smoothTubeStrata_incl P n ν)).hom
    infer_instance
  · change IsLocallyClosed (Set.range ((P.incl ν.1).comp (smoothTubeStrata_incl P n ν)).hom)
    exact Scheme.Hom.isLocallyClosed_range _
  · exact (Fintype.card_subtype_le _).trans (Fintype.card_fin n).le

/-- Formula (2.16′) with the residue objects pinned down. Besides the clauses of
`smoothTubeClass_eq_strata`, each piece `Y_ν` comes with a chart `α ν` of the presentation and an
immersion `g ν` into it with `ι ν = P.incl (α ν) ∘ g ν`. For every piece `k` of the base chart there
are a root `s` of the uniformizer of order `P.N (α ν)`, the `a` coordinates `T` of the chart that do
not vanish on the stratum, and a bijection `encode` from the residue points of the chart `P.U (α ν)`
(points with values in the residue field of `𝒪U`) whose closed image lies in the range of `g ν` and
whose image lies over the piece `k`, onto the points of `V ν k`, such that:
the label of the point of `u` is the label of the image of any integral lift `x` of `u`;
the point of `u` is the tuple of leading terms `rv(s^{b_i} x_i)` of the coordinates `i` in `T`,
followed by that label, for any integral lift `x` of `u`;
a coordinate of a residue point vanishes exactly when it is not in `T`.
Bijectivity and the leading terms determine the points of `V ν k` with their labels, hence its class
in `RV[n - j_ν]` over the piece; morphisms of `RV[k]` put no condition on the structural map, which is
therefore not described. -/
theorem smoothTubeClass_eq_strata_residue {Y B : Object} (P : TubePresentation Y)
    (p : Morphism Y B) (c : ResidueChart B) (hB : TrivialAction B) {n : ℕ}
    [SmoothOfRelativeDimension n Y.toC] :
    ∃ (I : Type) (_ : Fintype I) (Yν : I → Object) (ι : ∀ ν, Morphism (Yν ν) Y)
      (α : I → P.ι) (g : ∀ ν, Morphism (Yν ν) (P.U (α ν)))
      (jν : I → ℕ) (qν : ∀ ν, Fin (jν ν) → ℚ)
      (V : ∀ ν (k : c.pres.index), LabelledRVObject (c.labels k).toGammaGroundDefSet (n - jν ν))
      (hV : ∀ ν k, IsTotallyFinite (V ν k)),
      (∀ ν, ι ν = (P.incl (α ν)).comp (g ν)) ∧
      (∀ ν, IsImmersion (g ν).hom) ∧
      (∀ ν, IsImmersion (ι ν).hom) ∧
      (∀ ν, IsLocallyClosed (Set.range (ι ν).hom)) ∧
      (∀ ν, Y.Invariant (Set.range (ι ν).hom)) ∧
      (∀ y : Y.scheme, ∃! ν, y ∈ Set.range (ι ν).hom) ∧
      (∀ ν, jν ν ≤ n) ∧
      (∀ ν, topologicalKrullDim (Yν ν).scheme ≤ ((n - jν ν : ℕ) : WithBot ℕ∞)) ∧
      (∀ ν i, 0 ≤ qν ν i ∧ qν ν i < 1) ∧
      (∀ ν k (i : Fin (V ν k).arity),
        ((fun x : Fin (V ν k).arity → RV0U => Values.vrv (x i)) '' (V ν k).domain.carrier).Finite) ∧
      (∀ ν k, RelRES.realize (c.labels k) (evalB (V ν k) (hV ν k)) =
        K0.push (c.emb k) (K0.restrict (c.pres.inclusion k) (K0.cls ⟨Yν ν, p.comp (ι ν)⟩))) ∧
      (∀ ν k, ∃ (s : VFU) (a : ℕ) (T : Fin a ↪ Fin (P.m (α ν))) (h : (V ν k).arity = a + c.dim k),
        s ^ (P.N (α ν) : ℕ) = twistUniformizer ∧
        ∃ encode : {x : (P.U (α ν)).Points (IsLocalRing.ResidueField 𝒪U) //
            x.closedImage ∈ Set.range (g ν).hom ∧
            (x.map (p.comp (P.incl (α ν)))).closedImage ∈ Set.range (c.pres.inclusion k).hom} →
            (V ν k).domain,
          Function.Bijective encode ∧
          (∀ u (x : (P.U (α ν)).Points 𝒪U)
            (hp : (x.map (p.comp (P.incl (α ν)))).closedImage ∈ Set.range (c.pres.inclusion k).hom),
            reduceLocalPoint x = u.val →
            (V ν k).label (encode u) =
              c.labelOf k (smoothTubeImageTuple (p.comp (P.incl (α ν))) c k x hp)) ∧
          (∀ u (x : (P.U (α ν)).Points 𝒪U)
            (hp : (x.map (p.comp (P.incl (α ν)))).closedImage ∈ Set.range (c.pres.inclusion k).hom),
            reduceLocalPoint x = u.val →
            (encode u).val ∘ Fin.cast h.symm =
              Fin.append (fun i => rv 𝕌 (s ^ P.b (α ν) (T i) *
                  affinePointsEquiv (P.q (α ν)) VFU
                    ((x.baseChange ambientIntegralInclusion).map (P.emb (α ν))) (T i)))
                (c.labelOf k (smoothTubeImageTuple (p.comp (P.incl (α ν))) c k x hp)).val) ∧
          (∀ (u : {x : (P.U (α ν)).Points (IsLocalRing.ResidueField 𝒪U) //
              x.closedImage ∈ Set.range (g ν).hom ∧
              (x.map (p.comp (P.incl (α ν)))).closedImage ∈ Set.range (c.pres.inclusion k).hom})
            (i : Fin (P.m (α ν))),
            affinePointsEquiv (P.q (α ν)) (IsLocalRing.ResidueField 𝒪U)
              (u.val.map (P.emb (α ν))) i = 0 ↔ i ∉ Set.range T)) ∧
      smoothTubeClass P p c hB = ∑ ν, fun k =>
        KLabelledVF.cls (((V ν k).liftObject (hV ν k)).scale
          (smoothTubeOpenBallProduct (fun i => qpow (uniformizerValue ambient) (qν ν i))
            (fun i => smoothTube_qpow_definable (qν ν i)))) := by
  let smoothTubeStrataInclImmersion (ν : smoothTubeStrata_index P n) :=
    smoothTubeStrata_incl_immersion P n ν
  refine ⟨smoothTubeStrata_index P n, inferInstance, smoothTubeStrata_piece P n,
    smoothTubeStrata_ι P n, fun ν => ν.1, smoothTubeStrata_incl P n, smoothTubeStrata_j P n,
    smoothTubeStrata_q P n, smoothTubeStrata_V P n p c hB, smoothTubeStrata_V_finite P n p c hB,
    fun ν => rfl, smoothTubeStrata_incl_immersion P n, fun ν => ?_, fun ν => ?_,
    fun ν => (smoothTubeStrata_ι P n ν).range_invariant,
    smoothTubeStrata_partition P n, fun ν => ?_, smoothTubeStrata_dimension P n,
    fun ν i => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, smoothTubeStrata_V_values P n p c hB,
    smoothTubeStrata_realize P n p c hB, smoothTubeStrata_V_residue P n p c hB,
    smoothTubeStrata_class_eq P n p c hB⟩
  · change IsImmersion ((P.incl ν.1).comp (smoothTubeStrata_incl P n ν)).hom
    infer_instance
  · change IsLocallyClosed (Set.range ((P.incl ν.1).comp (smoothTubeStrata_incl P n ν)).hom)
    exact Scheme.Hom.isLocallyClosed_range _
  · exact (Fintype.card_subtype_le _).trans (Fintype.card_fin n).le

end MotivicDuality.Section2
