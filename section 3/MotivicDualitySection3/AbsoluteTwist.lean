import MotivicDualitySection3.Relabelling
import MotivicDualitySection2.ModuleStructure
import MotivicDualitySection2.Point
import MotivicDualitySection2.BaseVolumes

/-!
# The canonical twist as a ring homomorphism (Lemma 3.1)

The class of the points of the twist of a variety is computed by any finite family of equivariantly embedded affine charts that
covers each point once. It is additive and multiplicative, and compatible with the affine-bundle relation; so it defines a ring
homomorphism from the equivariant Grothendieck ring of varieties. The relative class `T_S` is semilinear over it.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4

open scoped BigOperators

attribute [local instance] ImmersedPresentation.finite

variable {S W X Y Z : Object} {e : ℕ} {Λ : Labels e}

/-- The points of the twist of an equivariantly embedded affine variety, as a definable set. -/
def chartObj (c : Chart W) : VFStarObject S_base where
  vfArity := c.n
  rvArity := 0
  domain := ⟨{z : Mix c.n 0 | z.1 ∈ Set.range (frame c.f)}, range_frame_definable c.f⟩
  finite _ := Set.Subsingleton.finite fun _ _ _ _ => funext fun i => i.elim0

/-- The class of the points of the twist of a variety with good action. -/
def twist (W : Object) : KVFStar S_base := ∑ i, vfClass (chartObj (stdChart W i))

open private vfScale_label from MotivicDualitySection2.BaseClasses
open private vfUnpack_snd from MotivicDualitySection2.BaseClasses

/-- The labelled class of a preimage in a product, for a finite family of embedded affine charts of the other factor which covers
each point once. -/
theorem TwistedSet.cls_pullback_snd_eq_sum (P : ProductPresentation Z W Y) (A : TwistedSet Y Λ) {ι : Type} [Fintype ι]
    (cW : ι → Chart W) (hW : ∀ x : W.Points VFU, ∃! p : Σ i, (cW i).U.Points VFU, p.2.map (cW p.1).u = x) :
    (A.pullback P.snd).cls = KLabelledVF.smul Λ (∑ i, vfClass (chartObj (cW i))) A.cls := by
  rw [(A.pullback P.snd).cls_eq_sum (fun p : ι × Fin (chartCount Y) => prodChart P (cW p.1) (stdChart Y p.2))
    (fun w _ _ => covers_prodChart P cW (stdChart Y) w (hW _) (stdChart_unique _)),
    Fintype.sum_prod_type]
  unfold cls
  rw [map_sum (KLabelledVF.smul Λ), AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [KLabelledVF.smul_cls]
  let c := cW i
  let d := stdChart Y k
  have hmem (z : Mix (c.n + d.n) (0 + e)) :
      z ∈ ((A.obj d).scale (chartObj c)).A.domain.carrier ↔
        z.1 ∘ Fin.castAdd d.n ∈ Set.range (frame c.f) ∧
          ((z.1 ∘ Fin.natAdd c.n, z.2 ∘ Fin.natAdd 0) : Mix d.n e) ∈ d.set A.graph :=
    mem_gammaGroundMixedProductDomain (chartObj c).domain (A.obj d).A.domain z
  have hlab (a : ((A.obj d).scale (chartObj c)).A.domain) :
      (((A.obj d).scale (chartObj c)).h a).val = (a.val : Mix (c.n + d.n) (0 + e)).2 ∘ Fin.natAdd 0 := by
    rw [vfScale_label]
    exact congrArg Prod.snd (vfUnpack_snd (chartObj c).domain (A.obj d).A.domain a)
  have hset (z : Mix (c.n + d.n) e) : z ∈ (prodChart P c d).set (pull P.snd A.graph) ↔
      z.1 ∘ Fin.castAdd d.n ∈ Set.range (frame c.f) ∧ ((z.1 ∘ Fin.natAdd c.n, z.2) : Mix d.n e) ∈ d.set A.graph := by
    constructor
    · rintro ⟨⟨x, ρ⟩, hx, rfl⟩
      have h2 : (x.map (P.map (prodPres c.U d.U) c.u d.u)).map P.snd = _ := map_snd_point P _ _ _ x
      change ((x.map (P.map (prodPres c.U d.U) c.u d.u)).map P.snd, ρ) ∈ A.graph at hx
      rw [h2] at hx
      have hf := frame_prodChart P c d x
      exact ⟨⟨_, ((congrArg (· ∘ Fin.castAdd d.n) hf).trans (append_comp_left _ _)).symm⟩,
        ⟨(_, ρ), hx, Prod.ext ((congrArg (· ∘ Fin.natAdd c.n) hf).trans (append_comp_right _ _)) rfl⟩⟩
    · rintro ⟨⟨x, hx⟩, ⟨⟨y, σ⟩, hy, hz⟩⟩
      obtain ⟨v, ⟨hv1, hv2⟩, -⟩ := existsUnique_productPoint (prodPres c.U d.U) x y
      have hσ : z.2 = σ := congrArg Prod.snd hz
      have e2 : z.1 ∘ Fin.natAdd c.n = frame d.f y := congrArg Prod.fst hz
      refine ⟨(v, z.2), ?_, Prod.ext ?_ rfl⟩
      · change ((v.map (P.map (prodPres c.U d.U) c.u d.u)).map P.snd, z.2) ∈ A.graph
        rw [map_snd_point, hv2, hσ]
        exact hy
      · refine Eq.trans ?_ (frame_prodChart P c d v).symm
        rw [hv1, hv2]
        funext l
        refine Fin.addCases (fun k => ?_) (fun k => ?_) l
        · exact (congrFun hx k).symm.trans (Fin.append_left _ _ k).symm
        · exact (congrFun e2 k).trans (Fin.append_right _ _ k).symm
  symm
  refine cls_eq_of_label_graph ((A.obj d).scale (chartObj c))
    ⟨(prodChart P c d).set (pull P.snd A.graph), (A.pullback P.snd).tame (prodChart P c d)⟩ ((A.pullback P.snd).obj (prodChart P c d)).A.finite
    (fun z => (((A.pullback P.snd).obj (prodChart P c d)).h z).property) ?_ ?_
  · intro a
    refine (hset _).mpr ?_
    rw [hlab]
    exact (hmem _).mp a.property
  · intro z hz
    obtain ⟨h1, h2⟩ := (hset z).mp hz
    have h3 : (z.2 ∘ Fin.cast (Nat.zero_add e) : Fin (0 + e) → RV0U) ∘ Fin.natAdd 0 = z.2 := by
      funext l
      exact congrArg z.2 (Fin.ext (Nat.zero_add _))
    have hz' : ((z.1, z.2 ∘ Fin.cast (Nat.zero_add e)) : Mix (c.n + d.n) (0 + e)) ∈
        ((A.obj d).scale (chartObj c)).A.domain.carrier := by
      refine (hmem _).mpr ⟨h1, ?_⟩
      change ((z.1 ∘ Fin.natAdd c.n, (z.2 ∘ Fin.cast (Nat.zero_add e)) ∘ Fin.natAdd 0) : Mix d.n e) ∈ _
      rw [h3]
      exact h2
    refine ⟨⟨_, hz'⟩, Prod.ext rfl ((hlab _).trans h3), fun a ha => ?_⟩
    have h4 : (a.val : Mix (c.n + d.n) (0 + e)).1 = z.1 := congrArg Prod.fst ha
    have h5 : (a.val : Mix (c.n + d.n) (0 + e)).2 ∘ Fin.natAdd 0 = z.2 := (hlab a).symm.trans (congrArg Prod.snd ha)
    refine Subtype.ext (Prod.ext h4 ?_)
    funext l
    refine (congrArg (a.val : Mix (c.n + d.n) (0 + e)).2 ?_).trans (congrFun h5 (Fin.cast (Nat.zero_add e) l))
    exact Fin.ext (Nat.zero_add _).symm

/-- The labelled class of a preimage in a product is the product with the absolute class of the other factor. -/
theorem TwistedSet.cls_pullback_snd_eq_smul (P : ProductPresentation Z W Y) (A : TwistedSet Y Λ) :
    (A.pullback P.snd).cls = KLabelledVF.smul Λ (twist W) A.cls :=
  A.cls_pullback_snd_eq_sum P (stdChart W) stdChart_unique

/-! ### Semilinearity and the ring homomorphism -/

/-- The relative class is semilinear over the absolute class, on classes of varieties. -/
theorem relTwist_ringClass_smul (hS : TrivialAction S) (c : ResidueChart S) (W : Object) (x : K0 S) :
    relTwist hS c (K0.ringClass W • x) = KVF.smul c (twist W) (relTwist hS c x) := by
  have h : (relTwist hS c).comp (DistribSMul.toAddMonoidHom (K0 S) (K0.ringClass W)) =
      (KVF.smul c (twist W)).comp (relTwist hS c) := by
    refine K0.hom_ext fun X => funext fun j => ?_
    change relTwist hS c (K0.ringClass W • K0.cls X) j = KLabelledVF.smul _ (twist W) (relTwist hS c (K0.cls X) j)
    rw [K0.ringClass_smul_cls, relTwist_cls, relTwist_cls, ← TwistedSet.cls_pullback_snd_eq_smul (prodPres W X.source),
      TwistedSet.pullback_pullback]
    rfl
  exact DFunLike.congr_fun h x

theorem isLabel_point (w : pt.Points 𝒪U) (ρ : Fin 0 → RV0U) : IsLabel ResidueChart.point PUnit.unit w ρ := by
  obtain ⟨j, ⟨σ, h⟩, _⟩ := existsUnique_piece ResidueChart.point w
  have : σ = ρ := Subsingleton.elim (α := Fin 0 → RV0U) _ _
  exact this ▸ h

theorem mem_basePoints_point (x : pt.Points VFU) (ρ : Fin 0 → RV0U) :
    (x, ρ) ∈ basePoints ResidueChart.point PUnit.unit := by
  let w : pt.Points 𝒪U := ⟨Spec.map (CommRingCat.ofHom (algebraMap ℂ 𝒪U)) ≫ inv pt.toC, by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  refine ⟨w, ?_, isLabel_point w ρ⟩
  apply Object.Points.ext
  apply (cancel_mono pt.toC).mp
  rw [Object.Points.overC, Object.Points.overC]

open private vfAbsolute_hom_ext from MotivicDualitySection2.BaseClasses

theorem vfClass_product (A B : VFStarObject S_base) : vfClass (A.product B) = vfClass A * vfClass B := by
  let f : GammaGroundVFPositiveSemiring ambient.hc S_base →+* KVFStar S_base := Algebra.GrothendieckAddGroup.ofRingHom
  change f (gammaGroundVFSemiringClass (A.product B)) = f _ * f _
  exact (congrArg (fun x => f x) (gammaGroundVFSemiringClass_product A B)).trans (f.map_mul _ _)

/-- Over the point, scaling by an absolute class is multiplication. -/
theorem ptEquiv_smul (r : KVFStar S_base) (x : KVF pt ResidueChart.point) :
    KVF.ptEquiv (KVF.smul ResidueChart.point r x) = r * KVF.ptEquiv x := by
  have h : (KVF.smul ResidueChart.point).compr₂ KVF.ptEquiv.toAddMonoidHom =
      (AddMonoidHom.mul (R := KVFStar S_base)).compl₂ KVF.ptEquiv.toAddMonoidHom := by
    refine vfAbsolute_hom_ext fun A => KVF.hom_ext fun X => ?_
    change KVF.ptEquiv (KVF.smul ResidueChart.point (vfClass A) (KVF.cls X)) = vfClass A * KVF.ptEquiv (KVF.cls X)
    rw [KVF.smul_cls, KVF.ptEquiv_cls, KVF.ptEquiv_cls, ← vfClass_product]
    rfl
  exact DFunLike.congr_fun (DFunLike.congr_fun h r) x

private theorem pointEmb_isIso (j : ResidueChart.point.pres.index) : IsIso (ResidueChart.point.emb j).hom := by
  have h1 : IsIso (labelSpace (ResidueChart.point.dim j)).toC := rationalAffineObject_zero_toC_isIso
  have h2 : IsIso ((ResidueChart.point.emb j).hom ≫ (labelSpace (ResidueChart.point.dim j)).toC) := by
    rw [(ResidueChart.point.emb j).overC]
    exact inferInstanceAs (IsIso pt.toC)
  exact IsIso.of_isIso_comp_right _ (labelSpace (ResidueChart.point.dim j)).toC

/-- The point as a chart of itself, without coordinates. -/
private def pointChart : Chart pt where
  U := pt
  u := Morphism.id pt
  n := 0
  q := fun _ => 0
  f := ResidueChart.point.emb PUnit.unit
  closed := by
    have h : IsIso (ResidueChart.point.emb PUnit.unit).hom := pointEmb_isIso PUnit.unit
    exact inferInstanceAs (IsClosedImmersion (ResidueChart.point.emb PUnit.unit).hom)

private theorem vfClass_eq_one (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) 0 0)) (hf)
    (hc : D.carrier = Set.univ) : vfClass (⟨0, 0, D, hf⟩ : VFStarObject S_base) = 1 := by
  have he : GammaGroundBijection D (GammaGroundFiniteVFObject.unit ambient.hc S_base).domain :=
    GammaGroundBijection.ofCarrierEq hc
  have h1 : gammaGroundVFSemiringClass (⟨0, 0, D, hf⟩ : VFStarObject S_base) = 1 :=
    (nativePositiveVFClass_bijection he).trans gammaGroundVFSemiringClass_unit
  let f : GammaGroundVFPositiveSemiring ambient.hc S_base →+* KVFStar S_base := Algebra.GrothendieckAddGroup.ofRingHom
  exact (congrArg (fun x => f x) h1).trans f.map_one

/-- The set of all points of the point, labelled over the piece `j`. -/
private def pointSet (j : ResidueChart.point.pres.index) :=
  (baseSet pt_trivial ResidueChart.point j).pullback (Rel.toPt pt).map

private theorem pointSet_cls (j : ResidueChart.point.pres.index) :
    (pointSet j).cls = KLabelledVF.cls ((pointSet j).obj pointChart) := by
  rw [(pointSet j).cls_eq_sum (ι := Unit) (fun _ => pointChart) fun x ρ _ => ?_]
  · exact Fintype.sum_unique _
  · exact ⟨⟨(), x⟩, Object.Points.map_id _, fun ⟨_, z⟩ hz => by
      have hz' : z = x := (Object.Points.map_id z).symm.trans hz
      rw [hz']⟩

private theorem nonempty_ptPoints : Nonempty (pt.Points VFU) :=
  ⟨⟨Spec.map (CommRingCat.ofHom (algebraMap ℂ VFU)) ≫ inv pt.toC, by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩⟩

private theorem mem_pointSet (x : pt.Points VFU) (ρ : Fin 0 → RV0U) :
    (x, ρ) ∈ pull pointChart.u (pointSet PUnit.unit).graph :=
  mem_basePoints_point ((x.map (Morphism.id pt)).map (Rel.toPt pt).map) ρ

private theorem framed_eq_univ {T : PointSet pt 0} (f : Morphism pt (rationalAffineObject (fun _ : Fin 0 => (0 : ℚ))))
    (hT : ∀ x ρ, (x, ρ) ∈ T) : framed f T = Set.univ := by
  obtain ⟨x⟩ := nonempty_ptPoints
  refine Set.eq_univ_of_forall fun z => ⟨(x, z.2), hT x z.2, ?_⟩
  have h : z.1 = frame f x := funext fun i => i.elim0
  exact Prod.ext h rfl

private theorem pointSet_carrier :
    framed pointChart.f (pull pointChart.u (pointSet PUnit.unit).graph) = Set.univ :=
  framed_eq_univ (ResidueChart.point.emb PUnit.unit) mem_pointSet

/-- The point has class one. -/
theorem ptEquiv_relTwist_pt : KVF.ptEquiv (relTwist pt_trivial ResidueChart.point (K0.cls (Rel.toPt pt))) = 1 := by
  have h : relTwist pt_trivial ResidueChart.point (K0.cls (Rel.toPt pt)) =
      KVF.cls ⟨fun j => (pointSet j).obj pointChart⟩ :=
    funext fun j => (relTwist_cls _ _ _ j).trans (pointSet_cls j)
  rw [h, KVF.ptEquiv_cls]
  exact vfClass_eq_one _ _ pointSet_carrier

/-- The class of the twist is computed by every finite family of embedded affine charts which covers each point once. -/
theorem twist_eq_sum (W : Object) {ι : Type} [Fintype ι] (c : ι → Chart W)
    (hc : ∀ x : W.Points VFU, ∃! p : Σ i, (c i).U.Points VFU, p.2.map (c p.1).u = x) :
    twist W = ∑ i, vfClass (chartObj (c i)) := by
  let x := relTwist pt_trivial ResidueChart.point (K0.cls (Rel.toPt pt))
  have h : KVF.smul ResidueChart.point (twist W) x = KVF.smul ResidueChart.point (∑ i, vfClass (chartObj (c i))) x := by
    funext j
    change KLabelledVF.smul _ (twist W) (x j) = KLabelledVF.smul _ (∑ i, vfClass (chartObj (c i))) (x j)
    change KLabelledVF.smul _ (twist W) (relTwist pt_trivial _ (K0.cls (Rel.toPt pt)) j) =
      KLabelledVF.smul _ (∑ i, vfClass (chartObj (c i))) (relTwist pt_trivial _ (K0.cls (Rel.toPt pt)) j)
    rw [relTwist_cls, ← TwistedSet.cls_pullback_snd_eq_smul (prodPres W pt),
      ← TwistedSet.cls_pullback_snd_eq_sum (prodPres W pt) _ c hc]
  have h1 := congrArg KVF.ptEquiv h
  rwa [ptEquiv_smul, ptEquiv_smul, ptEquiv_relTwist_pt, mul_one, mul_one] at h1

/-- The class of an object without leading-term coordinates depends only on its set of points. -/
theorem vfClass_eq_of_carrier {n : ℕ} {D D' : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)} {hf hf'}
    (h : D.carrier = D'.carrier) : vfClass (⟨n, 0, D, hf⟩ : VFStarObject S_base) = vfClass ⟨n, 0, D', hf'⟩ := by
  obtain ⟨A, hA⟩ := D
  obtain ⟨B, hB⟩ := D'
  cases h
  rfl

/-- For an equivariantly embedded affine variety the class of the twist is the class of the twisted points of the embedding. It
does not depend on the embedding, the level and the integral weights. -/
theorem twist_eq_twistedSet {n : ℕ} {q : Fin n → ℚ} (f : Morphism W (rationalAffineObject q)) [IsClosedImmersion f.hom] (N : ℕ+)
    (b : Fin n → ℤ) (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) :
    twist W = vfClass (⟨n, 0, twistedDefSet f N b,
      fun _ => Set.Subsingleton.finite fun _ _ _ _ => funext fun i => i.elim0⟩ : VFStarObject S_base) := by
  rw [twist_eq_sum W (fun _ : Unit => Chart.ofEmbedding f)
    (fun x => ⟨⟨(), x⟩, Object.Points.map_id _, fun ⟨_, z⟩ hz => by
      have hz' : z = x := (Object.Points.map_id z).symm.trans hz
      rw [hz']⟩)]
  refine (Fintype.sum_unique _).trans ?_
  refine vfClass_eq_of_carrier (hf := (chartObj (Chart.ofEmbedding f)).finite) ?_
  ext z
  exact iff_of_eq (congrArg (z.1 ∈ ·) (range_frame f N b hb))

/-- The class of the twist as an additive map on the equivariant Grothendieck ring. -/
def twistAdd : ModifiedRing →+ KVFStar S_base :=
  (KVF.ptEquiv.toAddMonoidHom.comp (relTwist pt_trivial ResidueChart.point)).comp
    K0.ptEquiv.symm.toLinearMap.toAddMonoidHom

theorem twistAdd_apply (r : ModifiedRing) :
    twistAdd r = KVF.ptEquiv (relTwist pt_trivial ResidueChart.point (r • K0.cls (Rel.toPt pt))) := rfl

theorem twistAdd_ringClass (W : Object) : twistAdd (K0.ringClass W) = twist W := by
  rw [twistAdd_apply, relTwist_ringClass_smul, ptEquiv_smul, ptEquiv_relTwist_pt, mul_one]

theorem twistAdd_mul (r s : ModifiedRing) : twistAdd (r * s) = twistAdd r * twistAdd s := by
  revert s
  induction r using K0.ring_induction with
  | hc W =>
    intro s
    rw [twistAdd_ringClass, twistAdd_apply, mul_smul, relTwist_ringClass_smul, ptEquiv_smul]
    rfl
  | h1 =>
    intro s
    rw [one_mul, twistAdd_apply 1, one_smul, ptEquiv_relTwist_pt, one_mul]
  | ha r r' h h' => intro s; rw [add_mul, map_add, h, h', map_add, add_mul]
  | hn r h => intro s; rw [neg_mul, map_neg, h, map_neg]; exact (neg_mul (twistAdd r) (twistAdd s)).symm
  | hm r r' h h' => intro s; rw [mul_assoc, h, h', h, mul_assoc]

/-- Lemma 3.1: the class of the points of the canonical twist is a ring homomorphism. -/
def twistHom : ModifiedRing →+* KVFStar S_base :=
  { twistAdd with
    map_one' := by
      change twistAdd 1 = 1
      rw [twistAdd_apply, one_smul, ptEquiv_relTwist_pt]
    map_mul' := twistAdd_mul }

@[simp] theorem twistHom_ringClass (W : Object) : twistHom (K0.ringClass W) = twist W := twistAdd_ringClass W

theorem twistHom_apply (r : ModifiedRing) :
    twistHom r = KVF.ptEquiv (relTwist pt_trivial ResidueChart.point (K0.ptEquiv.symm r)) := rfl

/-- Additive maps on the equivariant Grothendieck ring are determined by the classes of varieties. -/
theorem modifiedRing_addHom_ext {G : Type*} [AddCommGroup G] {f g : ModifiedRing →+ G}
    (h : ∀ W, f (K0.ringClass W) = g (K0.ringClass W)) : f = g := by
  have hcl (r : ModifiedRing) : r ∈ AddSubgroup.closure (Set.range K0.ringClass) := by
    induction r using K0.ring_induction with
    | hc W => exact AddSubgroup.subset_closure ⟨W, rfl⟩
    | h1 => exact AddSubgroup.subset_closure ⟨pt, (K0.ptRing_cls (Rel.toPt pt)).symm.trans K0.ptRing_pt⟩
    | ha r r' h h' => exact add_mem h h'
    | hn r h => exact neg_mem h
    | hm r r' h h' =>
      induction h using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨W, rfl⟩ := hx
        induction h' using AddSubgroup.closure_induction with
        | mem y hy =>
          obtain ⟨W', rfl⟩ := hy
          exact AddSubgroup.subset_closure ⟨prodObj W W', K0.ringClass_product (prodPres W W')⟩
        | zero => rw [mul_zero]; exact zero_mem _
        | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
        | neg a _ ha => rw [mul_neg]; exact neg_mem ha
      | zero => rw [zero_mul]; exact zero_mem _
      | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
      | neg a _ ha => rw [neg_mul]; exact neg_mem ha
  refine AddMonoidHom.ext fun r => ?_
  induction hcl r using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨W, rfl⟩ := hx; exact h W
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | neg a _ ha => rw [map_neg, map_neg, ha]

/-- `T_S` is semilinear over `T`. -/
theorem relTwist_smul (hS : TrivialAction S) (c : ResidueChart S) (r : ModifiedRing) (x : K0 S) :
    relTwist hS c (r • x) = KVF.smul c (twistHom r) (relTwist hS c x) := by
  have h : (relTwist hS c).comp ((smulAddHom ModifiedRing (K0 S)).flip x) =
      ((KVF.smul c).flip (relTwist hS c x)).comp twistHom.toAddMonoidHom :=
    modifiedRing_addHom_ext fun W => by
      change relTwist hS c (K0.ringClass W • x) = KVF.smul c (twistHom (K0.ringClass W)) (relTwist hS c x)
      rw [twistHom_ringClass, relTwist_ringClass_smul]
  exact DFunLike.congr_fun h r

end MotivicDuality.Section3
