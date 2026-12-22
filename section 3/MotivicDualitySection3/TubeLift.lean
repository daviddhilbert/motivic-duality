import MotivicDualitySection3.ProperTube
import MotivicDualitySection3.AbsoluteTwist
import MotivicDualitySection2.SmoothTubeResidue

/-!
# The smooth tube in zero weights is the lift of its residue object

In zero weights the class of the smooth tube, with its labels, is the class of the lift of the labelled object of residue points. This is an
equality of labelled VF classes, before any quotient on the RV side; the formulas for the integral follow from it. The residue object has
finitely many values of valuations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4

open private smoothTubeGlobal_coprod smoothTubeGlobal_coprod_finite smoothTubeGlobal_rvSum smoothTubeGlobalPoints
  smoothTubeGlobalPoint smoothTubeGlobal_stratumPadded smoothTubeGlobal_stratumPadded_finite smoothTubeGlobal_stratum_degree
  smoothTubeGlobal_residuePointsOfDegree smoothTubeGlobal_residuePointsData smoothTubeGlobal_residueData smoothTubeGlobal_smooth
  smoothTubeGlobal_ballPower_integral smoothTubeGlobal_points_class
  from MotivicDualitySection2.SmoothTubeGlobal
open private tagLeft tagRight tagLeft_maps tagRight_maps residueUnitPoints_domain from MotivicDualitySection2.SmoothTubeResidue
open private FiniteValues FiniteValues.product FiniteValues.leftTag FiniteValues.rightTag from MotivicDualitySection2.RelativeRES
open private trivialLabels labelTrivially discardTrivialLabel labelledLift_underlyingRV
  from MotivicDualitySection2.LabelledIntegralOps
open private vfProductIso vfIdentityIso cls_two_parts vfPack vfScale_label vfScale_label_pack from MotivicDualitySection2.BaseClasses
open private liftProductIso from MotivicDualitySection2.BaseBounded
open private gammaGroundRVUnpack_pack from MotivicDualitySection2.LabelledRV
open private stratumPiece zeroCount stratumKeep scaleValue stratum_kept_value from MotivicDualitySection2.SmoothTube

section Lifts

variable {e r : ℕ} {Λ : Labels e}

/-- The labelled class of the lift of a totally finite labelled RV object. -/
def liftClass (V : {V : LabelledRVObject Λ r // IsTotallyFinite V}) : KLabelledVF Λ :=
  KLabelledVF.cls (V.val.liftObject V.property)

/-- A definable map of RV objects that commutes with the structural maps lifts, with the same field coordinates. -/
private def liftMap {X W : LabelledRVObject Λ r} (f : GammaGroundMap X.domain W.domain) (hp : ∀ x, W.p (f x) = X.p x) :
    GammaGroundMap (labelledLift X) (labelledLift W) :=
  ((GammaGroundMap.ofGlobal (labelledLift X) (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) r))
    (universalProductFst (rawVFSpace (M := 𝕌) r) (rawRVSpace X.arity) S_base.real) (fun _ => Set.mem_univ _)).pair
      (f.comp (labelledLiftProjection X))).corestrict (fun q =>
        ⟨(f (labelledLiftProjection X q)).property, q.property.choose_spec.trans (congrArg Subtype.val (hp _)).symm⟩)

private theorem liftMap_injective {X W : LabelledRVObject Λ r} (f : GammaGroundMap X.domain W.domain)
    (hp : ∀ x, W.p (f x) = X.p x) (hf : Function.Injective f) : Function.Injective (liftMap f hp) := by
  intro a b h
  have h1 : a.val.1 = b.val.1 := congrArg (fun q => q.val.1) h
  have h2 : labelledLiftProjection X a = labelledLiftProjection X b :=
    hf (Subtype.ext (congrArg (fun q => q.val.2) h))
  exact Subtype.ext (Prod.ext h1 (congrArg Subtype.val h2))

/-- The lift of a disjoint union of two labelled RV objects has the sum of the two classes. -/
private theorem liftClass_union (X Y W : LabelledRVObject Λ r) (hX : IsTotallyFinite X) (hY : IsTotallyFinite Y)
    (hW : IsTotallyFinite W) (f : GammaGroundMap X.domain W.domain) (g : GammaGroundMap Y.domain W.domain)
    (hf : ∀ x, W.label (f x) = X.label x ∧ W.p (f x) = X.p x) (hg : ∀ y, W.label (g y) = Y.label y ∧ W.p (g y) = Y.p y)
    (hfi : Function.Injective f) (hgi : Function.Injective g) (hd : ∀ x y, f x ≠ g y)
    (hs : ∀ w, (∃ x, f x = w) ∨ ∃ y, g y = w) :
    liftClass ⟨W, hW⟩ = liftClass ⟨X, hX⟩ + liftClass ⟨Y, hY⟩ := by
  let F := liftMap f (fun x => (hf x).2)
  let G := liftMap g (fun y => (hg y).2)
  have hF := F.toImage_bijective (liftMap_injective f _ hfi)
  have hG := G.toImage_bijective (liftMap_injective g _ hgi)
  have hFs : F.image.carrier ⊆ (labelledLift W).carrier := by
    rintro _ ⟨a, rfl⟩
    exact (F a).property
  have hGs : G.image.carrier ⊆ (labelledLift W).carrier := by
    rintro _ ⟨a, rfl⟩
    exact (G a).property
  have hdis : Disjoint F.image.carrier G.image.carrier := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact hd (labelledLiftProjection X a) (labelledLiftProjection Y b)
      (Subtype.ext (congrArg Prod.snd hb).symm)
  have hcov : (F.image.union G.image).carrier = (labelledLift W).carrier := by
    ext q
    constructor
    · rintro (h | h)
      · exact hFs h
      · exact hGs h
    · rintro ⟨hq, hv⟩
      rcases hs ⟨q.2, hq⟩ with ⟨x, hx⟩ | ⟨y, hy⟩
      · refine Or.inl ⟨⟨(q.1, x.val), x.property, ?_⟩, ?_⟩
        · exact hv.trans (congrArg Subtype.val ((congrArg W.p hx).symm.trans (hf x).2))
        · exact Prod.ext rfl (congrArg Subtype.val hx)
      · refine Or.inr ⟨⟨(q.1, y.val), y.property, ?_⟩, ?_⟩
        · exact hv.trans (congrArg Subtype.val ((congrArg W.p hy).symm.trans (hg y).2))
        · exact Prod.ext rfl (congrArg Subtype.val hy)
  have h := cls_two_parts (W.liftObject hW) F.image G.image hFs hGs hdis hcov
  refine h.trans (congrArg₂ (· + ·) (KLabelledVF.cls_iso ⟨⟨F.toImage, hF⟩, fun a => ?_⟩).symm
    (KLabelledVF.cls_iso ⟨⟨G.toImage, hG⟩, fun a => ?_⟩).symm)
  · exact (hf (labelledLiftProjection X a)).1
  · exact (hg (labelledLiftProjection Y a)).1

private theorem liftClass_coprod (X Y : LabelledRVObject Λ r) (hX : IsTotallyFinite X) (hY : IsTotallyFinite Y) :
    liftClass ⟨smoothTubeGlobal_coprod X Y hX hY, smoothTubeGlobal_coprod_finite X Y hX hY⟩ =
      liftClass ⟨X, hX⟩ + liftClass ⟨Y, hY⟩ := by
  let W := smoothTubeGlobal_coprod X Y hX hY
  let f : GammaGroundMap X.domain W.domain := (gammaGroundRVLeftTag X.domain Y.arity).corestrict fun x => Or.inl ⟨x, rfl⟩
  let g : GammaGroundMap Y.domain W.domain := (gammaGroundRVRightTag Y.domain X.arity).corestrict fun y => Or.inr ⟨y, rfl⟩
  refine liftClass_union X Y W hX hY _ f g (fun x => tagLeft_maps X Y hX hY x) (fun y => tagRight_maps X Y hX hY y) ?_ ?_ ?_ ?_
  · intro a b h
    exact gammaGroundRVLeftTag_injective X.domain Y.arity (Subtype.ext (congrArg (fun w : W.domain => w.val) h))
  · intro a b h
    exact gammaGroundRVRightTag_injective Y.domain X.arity (Subtype.ext (congrArg (fun w : W.domain => w.val) h))
  · intro x y h
    exact Set.disjoint_left.mp (gammaGroundRVTaggedImages_disjoint X.domain Y.domain) ⟨x, rfl⟩ ⟨y, (congrArg Subtype.val h).symm⟩
  · rintro ⟨w, ⟨x, hx⟩ | ⟨y, hy⟩⟩
    · exact Or.inl ⟨x, Subtype.ext hx⟩
    · exact Or.inr ⟨y, Subtype.ext hy⟩

private theorem liftClass_rvSum {a : ℕ} (F : Fin a → {V : LabelledRVObject Λ r // IsTotallyFinite V}) :
    liftClass (smoothTubeGlobal_rvSum F) = ∑ i, liftClass (F i) := by
  induction a with
  | zero =>
    rw [Fin.sum_univ_zero]
    refine KLabelledVF.cls_eq_zero_of_carrier_empty _ (Set.eq_empty_iff_forall_notMem.mpr ?_)
    rintro q ⟨hq, _⟩
    exact hq.elim
  | succ a ih =>
    rw [Fin.sum_univ_succ, ← ih]
    exact liftClass_coprod _ _ _ _

private theorem liftClass_sum_equiv {I : Type} [Fintype I] (F : I → {V : LabelledRVObject Λ r // IsTotallyFinite V}) :
    liftClass (smoothTubeGlobal_rvSum (F ∘ (Fintype.equivFin I).symm)) = ∑ i, liftClass (F i) := by
  rw [liftClass_rvSum]
  exact Fintype.sum_equiv (Fintype.equivFin I).symm _ _ fun _ => rfl

private def labelAbsoluteRV {k : ℕ} (V : RVObjectOver S_base k) : LabelledRVObject trivialLabels k where
  arity := V.arity
  domain := V.domain
  p := V.volume
  label := GammaGroundMap.ofGlobal V.domain trivialLabels
    (rvSelectCoordinates Fin.elim0 (DefSet.univ (rawRVSpace V.arity) S_base.real)) (fun _ => Set.mem_univ _)
  nonzero := V.nonzero
  fibre_finite _ y := (V.finite ⟨y, Set.mem_univ _⟩).subset fun _ h => Subtype.ext h.2

private def liftScaleIso {k : ℕ} (U : LabelledRVObject Λ r) (hU : IsTotallyFinite U) (V : RVObjectOver S_base k) :
    LabelledVFIso ((U.liftObject hU).scale (liftRV V)) ((U.scale V).liftObject (hU.scale V)) := by
  let W := labelAbsoluteRV V
  have hW : IsTotallyFinite W := V.finite
  let absIso : LabelledVFIso (labelTrivially (liftRV V)) (W.liftObject hW) :=
    ⟨GammaGroundBijection.ofCarrierEq (labelledLift_underlyingRV W hW).symm, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
  let prodIso := vfProductIso absIso (vfIdentityIso (U.liftObject hU))
  let liftIso := liftProductIso W U hW hU
  refine ⟨liftIso.bij.comp prodIso.bij, ?_⟩
  intro q
  rw [show ((U.liftObject hU).scale (liftRV V)).h q =
      discardTrivialLabel Λ (((labelTrivially (liftRV V)).product (U.liftObject hU)).h q) from rfl,
    ← prodIso.map_label q, ← liftIso.map_label (prodIso.bij.map q)]
  let a := (liftIso.bij.comp prodIso.bij).map q
  let u := labelledLiftProjection (W.product U) a
  change U.label (GammaGroundMap.prodSnd V.domain U.domain (gammaGroundRVUnpack V.domain U.domain u)) =
    GammaGroundMap.prodSnd trivialLabels Λ
      (gammaGroundRVUnpack trivialLabels Λ
        ((gammaGroundRVPackBijection trivialLabels Λ).map
          ((W.label.prodMap U.label) (gammaGroundRVUnpack V.domain U.domain u))))
  rw [gammaGroundRVUnpack_pack]
  rfl

private theorem liftClass_scale {k : ℕ} (U : LabelledRVObject Λ r) (hU : IsTotallyFinite U) (V : RVObjectOver S_base k) :
    liftClass ⟨U.scale V, hU.scale V⟩ = KLabelledVF.smul Λ (vfClass (liftRV V)) (liftClass ⟨U, hU⟩) := by
  rw [liftClass, liftClass, KLabelledVF.smul_cls]
  exact (KLabelledVF.cls_iso (liftScaleIso U hU V)).symm

private theorem liftClass_cast {k l : ℕ} (X : LabelledRVObject Λ k) (hX : IsTotallyFinite X) (h : k = l)
    (hX' : IsTotallyFinite (h ▸ X : LabelledRVObject Λ l)) : liftClass ⟨h ▸ X, hX'⟩ = liftClass ⟨X, hX⟩ := by
  subst l
  rfl

private def scaleProductIso (A B : VFStarObject S_base) (X : LabelledVFObject Λ) :
    LabelledVFIso (X.scale (A.product B)) ((X.scale B).scale A) where
  bij := (vfPack A.domain (X.scale B).A.domain).comp
    (((GammaGroundBijection.id A.domain).prodMap (vfPack B.domain X.A.domain)).comp
      ((GammaGroundBijection.prodAssoc A.domain B.domain X.A.domain).comp
        (((vfPack A.domain B.domain).symm.prodMap (GammaGroundBijection.id X.A.domain)).comp
          (vfPack (A.product B).domain X.A.domain).symm)))
  map_label w := by
    let u := gammaGroundMixedUnpack (A.product B).domain X.A.domain w
    let v := gammaGroundMixedUnpack A.domain B.domain ⟨u.val.1, u.property.1⟩
    let bx : B.domain.prod X.A.domain := ⟨(v.val.2, u.val.2), v.property.2, u.property.2⟩
    let p := (vfPack B.domain X.A.domain).map bx
    let ap : A.domain.prod (X.scale B).A.domain := ⟨(v.val.1, p.val), v.property.1, p.property⟩
    change ((X.scale B).scale A).h ((vfPack A.domain (X.scale B).A.domain).map ap) = _
    rw [vfScale_label_pack]
    change (X.scale B).h ((vfPack B.domain X.A.domain).map bx) = _
    rw [vfScale_label_pack, vfScale_label]

private theorem smul_smul_cls (A B : VFStarObject S_base) (x : KLabelledVF Λ) :
    KLabelledVF.smul Λ (vfClass A * vfClass B) x = KLabelledVF.smul Λ (vfClass A) (KLabelledVF.smul Λ (vfClass B) x) := by
  rw [← vfClass_product]
  have h : KLabelledVF.smul Λ (vfClass (A.product B)) = (KLabelledVF.smul Λ (vfClass A)).comp (KLabelledVF.smul Λ (vfClass B)) :=
    KLabelledVF.hom_ext fun X => by
      rw [AddMonoidHom.comp_apply, KLabelledVF.smul_cls, KLabelledVF.smul_cls, KLabelledVF.smul_cls]
      exact KLabelledVF.cls_iso (scaleProductIso A B X)
  exact DFunLike.congr_fun h x

private def scaleUnitIso (X : LabelledVFObject Λ) :
    LabelledVFIso (X.scale (GammaGroundFiniteVFObject.unit ambient.hc S_base)) X where
  bij := GammaGroundBijection.comp
    ⟨GammaGroundMap.prodSnd (GammaGroundFiniteVFObject.unit ambient.hc S_base).domain X.A.domain, by
      constructor
      · intro a b h
        refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (congrArg (fun x : X.A.domain => x.val) h))
        · exact funext fun i => Fin.elim0 (show Fin 0 from i)
        · exact funext fun i => Fin.elim0 (show Fin 0 from i)
      · intro x
        exact ⟨⟨((Fin.elim0, Fin.elim0), x.val), Set.mem_univ _, x.property⟩, rfl⟩⟩
    (vfPack (GammaGroundFiniteVFObject.unit ambient.hc S_base).domain X.A.domain).symm
  map_label w := (vfScale_label _ X w).symm

/-- The unit of the Grothendieck ring acts as the identity on labelled classes. -/
theorem one_smul_KLabelledVF (x : KLabelledVF Λ) : KLabelledVF.smul Λ 1 x = x := by
  have h1 : (1 : KVFStar S_base) = vfClass (GammaGroundFiniteVFObject.unit ambient.hc S_base) := by
    rw [Algebra.GrothendieckAddGroup.one_def]
    exact congrArg Algebra.GrothendieckAddGroup.of gammaGroundVFSemiringClass_unit.symm
  have h : KLabelledVF.smul Λ 1 = AddMonoidHom.id (KLabelledVF Λ) :=
    KLabelledVF.hom_ext fun X => by
      rw [h1, KLabelledVF.smul_cls]
      exact KLabelledVF.cls_iso (scaleUnitIso X)
  exact DFunLike.congr_fun h x

/-- The product of open unit balls has the class of the lift of the points of the same degree. -/
private theorem unitBalls_class (k : ℕ) : vfClass (smoothTubeUnitBalls k) = vfClass (liftRV (smoothTubeGlobalPoints k)) := by
  apply eq_2_3.injective
  rw [smoothTubeGlobal_ballPower_integral]
  refine Eq.trans ?_ (eq_2_3_lift_class (smoothTubeGlobalPoints k)).symm
  rw [← map_pow]
  exact congrArg _ (smoothTubeGlobal_points_class k).symm

/-- The leading terms of the points of a labelled RV object have finitely many valuations: the object is defined over the residue field. -/
def HasFiniteValues (X : LabelledRVObject Λ r) : Prop :=
  ∀ i : Fin X.arity, ((fun x : Fin X.arity → RV0U => Values.vrv (x i)) '' X.domain.carrier).Finite

private theorem HasFiniteValues.coprod {X Y : LabelledRVObject Λ r} (hX : IsTotallyFinite X) (hY : IsTotallyFinite Y)
    (h : HasFiniteValues X) (h' : HasFiniteValues Y) : HasFiniteValues (smoothTubeGlobal_coprod X Y hX hY) := by
  intro i
  have h1 := FiniteValues.leftTag (A := X.domain) h Y.arity i
  have h2 := FiniteValues.rightTag (B := Y.domain) h' X.arity i
  refine (h1.union h2).subset ?_
  rintro _ ⟨x, hx | hx, rfl⟩
  · exact Or.inl ⟨x, hx, rfl⟩
  · exact Or.inr ⟨x, hx, rfl⟩

private theorem HasFiniteValues.rvSum {a : ℕ} (F : Fin a → {V : LabelledRVObject Λ r // IsTotallyFinite V})
    (h : ∀ i, HasFiniteValues (F i).val) : HasFiniteValues (smoothTubeGlobal_rvSum F).val := by
  induction a with
  | zero =>
    intro i
    refine Set.finite_empty.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hx.elim
  | succ a ih => exact HasFiniteValues.coprod _ _ (h 0) (ih _ fun i => h i.succ)

private theorem HasFiniteValues.scale_points {X : LabelledRVObject Λ r} (h : HasFiniteValues X) (k : ℕ) :
    HasFiniteValues (X.scale (smoothTubeGlobalPoints k)) := by
  refine FiniteValues.product (A := (smoothTubeGlobalPoints k).domain) (B := X.domain) (fun i => ?_) h
  obtain ⟨a, ha⟩ := residueUnitPoints_domain k
  refine (Set.finite_singleton (Values.vrv (a.val i))).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact congrArg (fun d => Values.vrv (d.val i)) (ha ⟨x, hx⟩)

private theorem HasFiniteValues.cast {k l : ℕ} {X : LabelledRVObject Λ k} (h : HasFiniteValues X) (e : k = l) :
    HasFiniteValues (e ▸ X : LabelledRVObject Λ l) := by
  subst l
  exact h

end Lifts

section Stratum

variable {m n r : ℕ} {q : Fin m → ℚ} {U B : Object} (f : Morphism U (rationalAffineObject q)) [tubeLiftEmbedding : IsClosedImmersion f.hom]
  (p : Morphism U B) (c : ResidueChart B) (C : Set U.scheme) (hC : IsConstructible C) (j : c.pres.index) (N : ℕ+) (b : Fin m → ℤ)
  (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) (hB : TrivialAction B) (hCinv : U.Invariant C)

private theorem stratum_class (β : Fin n ↪ Fin m) (Z : Finset (Fin m))
    (hstratum : C ⊆ (embeddingCoordinates f).etaleLocus 0 β ∩ smoothTubeZeroPattern (embeddingCoordinates f) 0 Z) (hr : n ≤ r)
    (htriv : ∀ i, b i = 0) (hV : IsTotallyFinite (smoothTubeGlobal_stratumPadded f p c C hC j N b hb hB hCinv β Z hstratum hr)) :
    KLabelledVF.smul _ (vfClass (smoothTubeUnitBalls (r - n))) (KLabelledVF.cls (stratumPiece f p c C hC j N b hb hB)) =
      liftClass ⟨smoothTubeGlobal_stratumPadded f p c C hC j N b hb hB hCinv β Z hstratum hr, hV⟩ := by
  have hq : q = fun _ => 0 := funext fun i => by simp [hb, htriv]
  have hball : smoothTubeStratumBalls (q := q) β Z = smoothTubeUnitBalls (zeroCount β Z) := by
    subst q
    rfl
  have hfin := smoothTubeStratumRV_finite f p c C hC j N b hb hB hCinv β Z hstratum
  have hballs : vfClass (smoothTubeUnitBalls (r - n)) * vfClass (smoothTubeUnitBalls (zeroCount β Z)) =
      vfClass (liftRV (smoothTubeGlobalPoints ((r - n) + zeroCount β Z))) := by
    rw [← unitBalls_class]
    apply eq_2_3.injective
    rw [map_mul, smoothTubeGlobal_ballPower_integral, smoothTubeGlobal_ballPower_integral, smoothTubeGlobal_ballPower_integral, pow_add]
  rw [KLabelledVF.cls_iso (smoothTube_stratum_product f p c C hC j N b hb hB hCinv β Z hstratum), hball, ← KLabelledVF.smul_cls]
  refine Eq.trans ?_ ((liftClass_scale _ hfin (smoothTubeGlobalPoints ((r - n) + zeroCount β Z))).symm.trans
    (liftClass_cast _ (hfin.scale _) (smoothTubeGlobal_stratum_degree β Z hr) hV).symm)
  rw [← hballs, smul_smul_cls]
  rfl

private theorem stratumRV_finiteValues (β : Fin n ↪ Fin m) (Z : Finset (Fin m))
    (hstratum : C ⊆ (embeddingCoordinates f).etaleLocus 0 β ∩ smoothTubeZeroPattern (embeddingCoordinates f) 0 Z) :
    HasFiniteValues (smoothTubeStratumRV f p c C hC j N b hb hB hCinv β Z hstratum) :=
  (smoothTubeResidueCentre (stratumPiece f p c C hC j N b hb hB) (stratumKeep Z) (fun i => scaleValue (q := q) (stratumKeep Z i))
    (stratum_kept_value f p c C hC j N b hb hB hCinv β Z hstratum)).finite_values

include hCinv in
private theorem affine_class {I : Type} [tubeLiftIndex : Fintype I] (S : I → Set U.scheme) (hS : ∀ i, IsConstructible (S i))
    (hSinv : ∀ i, U.Invariant (S i)) (β : I → Fin n ↪ Fin m) (Z : I → Finset (Fin m))
    (hstratum : ∀ i, S i ⊆ (embeddingCoordinates f).etaleLocus 0 (β i) ∩ smoothTubeZeroPattern (embeddingCoordinates f) 0 (Z i))
    (hr : n ≤ r) (htriv : ∀ i, b i = 0) (hSC : ∀ i, S i ⊆ C) (hpart : ∀ x, x ∈ C ↔ ∃! i, x ∈ S i) :
    KLabelledVF.smul _ (vfClass (smoothTubeUnitBalls (r - n))) (KLabelledVF.cls ((smoothTube f N b p c C hb hB hC).piece j)) =
      liftClass (smoothTubeGlobal_residuePointsOfDegree f p c j N b hb hB S hS hSinv β Z hstratum hr) := by
  rw [smoothTube_class_partition f p c C hC j N b hb hB hCinv S hS hSinv hSC hpart, map_sum]
  refine Eq.trans ?_ (liftClass_sum_equiv _).symm
  exact Finset.sum_congr rfl fun i _ => stratum_class f p c (S i) (hS i) j N b hb hB (hSinv i) (β i) (Z i) (hstratum i) hr htriv _

end Stratum

section Global

attribute [local instance] TubePresentation.fintype

local instance tubeLiftClosedImmersion {Y : Object} (P : TubePresentation Y) (α : P.ι) : IsClosedImmersion (P.emb α).hom :=
  P.emb_closed α

local instance tubeLiftOpenImmersion {Y : Object} (P : TubePresentation Y) (α : P.ι) : IsOpenImmersion (P.incl α).hom :=
  P.incl_openImmersion α

variable {Y B : Object} (P : TubePresentation Y) (p : Morphism Y B) (c : ResidueChart B) (hB : TrivialAction B) (j : c.pres.index)
  {n r : ℕ} [tubeLiftSmooth : SmoothOfRelativeDimension n Y.toC] (hr : n ≤ r)

/-- In zero weights, the smooth tube times `r - n` open unit balls has the labelled VF class of the lift of its residue object of
degree `r`. -/
theorem smoothTubeClass_eq_lift (hzero : ∀ α i, P.b α i = 0) :
    KVF.smul c (vfClass (smoothTubeUnitBalls (r - n))) (smoothTubeClass P p c hB) j =
      KLabelledVF.cls ((smoothTubeResidueObjectOfDegree P p c hB j hr).liftObject
        (smoothTubeResidueObjectOfDegree_finite P p c hB j hr)) := by
  classical
  let F (α : P.ι) : {V : LabelledRVObject (c.labels j).toGammaGroundDefSet r // IsTotallyFinite V} :=
    let tubeLiftPieceSmooth := smoothTubeGlobal_smooth P α (n := n)
    let D := smoothTubeGlobal_residuePointsData (P.emb α) (p.comp (P.incl α)) c (P.C α) (P.C_constructible α) j (P.N α) (P.b α)
      (P.hb α) hB (P.C_invariant α) hr
    ⟨D.val, D.property.1⟩
  have hF : KLabelledVF.cls ((smoothTubeResidueObjectOfDegree P p c hB j hr).liftObject
      (smoothTubeResidueObjectOfDegree_finite P p c hB j hr)) = ∑ α, liftClass (F α) := liftClass_sum_equiv F
  rw [hF, KVF.smul_apply, smoothTubeClass, Finset.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro α _
  let tubeLiftPieceSmooth := smoothTubeGlobal_smooth P α (n := n)
  let hs := smoothTube_embedding_strata (P.emb α) (P.C α) (P.C_constructible α) (P.N α) (P.b α) (P.hb α) (n := n) (P.C_invariant α)
  exact affine_class (P.emb α) (p.comp (P.incl α)) c (P.C α) (P.C_constructible α) j (P.N α) (P.b α) (P.hb α) hB (P.C_invariant α)
    hs.choose hs.choose_spec.1 hs.choose_spec.2.1 Prod.fst Prod.snd
    (fun i _ hx => ⟨(hs.choose_spec.2.2.1 i hx).1.2, (hs.choose_spec.2.2.1 i hx).2⟩) hr (hzero α)
    (fun i _ hx => (hs.choose_spec.2.2.1 i hx).1.1) hs.choose_spec.2.2.2

/-- The residue object of the tube has finitely many valuations. -/
theorem smoothTubeResidueObjectOfDegree_finiteValues : HasFiniteValues (smoothTubeResidueObjectOfDegree P p c hB j hr) := by
  classical
  refine HasFiniteValues.rvSum _ fun α => ?_
  refine HasFiniteValues.rvSum _ fun i => ?_
  refine HasFiniteValues.cast (HasFiniteValues.scale_points ?_ _) _
  exact stratumRV_finiteValues _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Global

end MotivicDuality.Section3
