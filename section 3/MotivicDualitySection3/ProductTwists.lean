import MotivicDualitySection3.TwistedSets
import MotivicDualitySection2.RelativeClasses
import FubiniTheorems.Decomposition.LinearAffineActions

/-!
# Products of twisted sets (Section 3.1)

The product of two embedded affine charts is a chart of the product, and its framed coordinates are the concatenation of the
framed coordinates of the factors. Hence classes of twisted sets are multiplicative, and the class of a product with a linear
representation does not depend on the representation.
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

variable {X Y W L Q : Object} {n m e e' : ℕ}

attribute [local instance] Object.reduced

/-- An affine space with concatenated weights is the product of the two affine spaces. -/
def rationalAffinePresentation (q : Fin n → ℚ) (r : Fin m → ℚ) :
    ProductPresentation (rationalAffineObject (Fin.append q r)) (rationalAffineObject q) (rationalAffineObject r) where
  iso := affineSpaceReducedProductIso n m
  overC := by
    have h : (affineSpaceReducedProductIso n m).hom ≫ reducedPullbackFst (rationalAffineObject q).toC (rationalAffineObject r).toC =
        (rationalAffineLeft q r).hom := affineSpaceReducedProductIso_fst n m
    rw [← Category.assoc, h]
    exact (rationalAffineLeft q r).overC
  fst_equivariant η := by
    have h : (affineSpaceReducedProductIso n m).hom ≫ reducedPullbackFst (rationalAffineObject q).toC (rationalAffineObject r).toC =
        (rationalAffineLeft q r).hom := affineSpaceReducedProductIso_fst n m
    rw [h]
    exact (rationalAffineLeft q r).equivariant η
  snd_equivariant η := by
    have h : (affineSpaceReducedProductIso n m).hom ≫ reducedPullbackSnd (rationalAffineObject q).toC (rationalAffineObject r).toC =
        (rationalAffineRight q r).hom := affineSpaceReducedProductIso_snd n m
    rw [h]
    exact (rationalAffineRight q r).equivariant η

theorem rationalAffinePresentation_fst (q : Fin n → ℚ) (r : Fin m → ℚ) :
    (rationalAffinePresentation q r).fst = rationalAffineLeft q r :=
  Section3.morphism_ext (affineSpaceReducedProductIso_fst n m)

theorem rationalAffinePresentation_snd (q : Fin n → ℚ) (r : Fin m → ℚ) :
    (rationalAffinePresentation q r).snd = rationalAffineRight q r :=
  Section3.morphism_ext (affineSpaceReducedProductIso_snd n m)

theorem map_closed {P X' Y' : Object} (c : ProductPresentation P X Y) (d : ProductPresentation Q X' Y')
    (f : Morphism X' X) (g : Morphism Y' Y) [IsClosedImmersion f.hom] [IsClosedImmersion g.hom] :
    IsClosedImmersion (c.map d f g).hom := by
  apply reduced_immersion_closed_of_range
  rw [ProductPresentation.map_range]
  exact (f.hom.isClosedEmbedding.isClosed_range.preimage c.fst.hom.continuous).inter
    (g.hom.isClosedEmbedding.isClosed_range.preimage c.snd.hom.continuous)

theorem frame_append (q : Fin n → ℚ) (r : Fin m → ℚ) (h : Morphism Q (rationalAffineObject (Fin.append q r)))
    (z : Q.Points VFU) :
    frame h z = Fin.append (frame ((rationalAffineLeft q r).comp h) z) (frame ((rationalAffineRight q r).comp h) z) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [Fin.append_left, frame, frame, Fin.append_left]
    congr 1
    rw [← affinePointsEquiv_coordinateMap (Fin.castAdd m) (fun i => Fin.append_left q r i), Object.Points.map_comp]
    rfl
  · rw [Fin.append_right, frame, frame, Fin.append_right]
    congr 1
    rw [← affinePointsEquiv_coordinateMap (Fin.natAdd n) (fun i => Fin.append_right q r i), Object.Points.map_comp]
    rfl

section PairPoints

variable (P : ProductPresentation W X Y)

theorem map_fst_point {X' Y' : Object} {R : Type} [CommRing R] [Algebra ℂ R] (d : ProductPresentation Q X' Y')
    (f : Morphism X' X) (g : Morphism Y' Y) (z : Q.Points R) : (z.map (P.map d f g)).map P.fst = (z.map d.fst).map f := by
  apply Object.Points.ext
  change (z.hom ≫ (P.map d f g).hom) ≫ P.fst.hom = (z.hom ≫ d.fst.hom) ≫ f.hom
  rw [Category.assoc, Category.assoc]
  exact congrArg (z.hom ≫ ·) (P.mapHom_fst d f g)

theorem map_snd_point {X' Y' : Object} {R : Type} [CommRing R] [Algebra ℂ R] (d : ProductPresentation Q X' Y')
    (f : Morphism X' X) (g : Morphism Y' Y) (z : Q.Points R) : (z.map (P.map d f g)).map P.snd = (z.map d.snd).map g := by
  apply Object.Points.ext
  change (z.hom ≫ (P.map d f g).hom) ≫ P.snd.hom = (z.hom ≫ d.snd.hom) ≫ g.hom
  rw [Category.assoc, Category.assoc]
  exact congrArg (z.hom ≫ ·) (P.mapHom_snd d f g)

/-- The product of two charts. -/
def prodChart (c : Chart X) (d : Chart Y) : Chart W where
  U := prodObj c.U d.U
  u := P.map (prodPres c.U d.U) c.u d.u
  n := c.n + d.n
  q := Fin.append c.q d.q
  f := (rationalAffinePresentation c.q d.q).map (prodPres c.U d.U) c.f d.f
  closed := map_closed _ _ _ _

theorem frame_prodChart (c : Chart X) (d : Chart Y) (z : (prodObj c.U d.U).Points VFU) :
    frame (prodChart P c d).f z =
      Fin.append (frame c.f (z.map (prodPres c.U d.U).fst)) (frame d.f (z.map (prodPres c.U d.U).snd)) := by
  have h1 : (rationalAffineLeft c.q d.q).comp ((rationalAffinePresentation c.q d.q).map (prodPres c.U d.U) c.f d.f) =
      c.f.comp (prodPres c.U d.U).fst := by
    rw [← rationalAffinePresentation_fst]
    exact Section3.morphism_ext ((rationalAffinePresentation c.q d.q).mapHom_fst _ _ _)
  have h2 : (rationalAffineRight c.q d.q).comp ((rationalAffinePresentation c.q d.q).map (prodPres c.U d.U) c.f d.f) =
      d.f.comp (prodPres c.U d.U).snd := by
    rw [← rationalAffinePresentation_snd]
    exact Section3.morphism_ext ((rationalAffinePresentation c.q d.q).mapHom_snd _ _ _)
  change frame ((rationalAffinePresentation c.q d.q).map (prodPres c.U d.U) c.f d.f) z = _
  rw [frame_append, h1, h2]
  rfl

/-- The product of two covering families covers the product once. -/
theorem covers_prodChart {ι κ : Type} (c : ι → Chart X) (d : κ → Chart Y) (w : W.Points VFU)
    (h1 : ∃! p : Σ i, (c i).U.Points VFU, p.2.map (c p.1).u = w.map P.fst)
    (h2 : ∃! p : Σ i, (d i).U.Points VFU, p.2.map (d p.1).u = w.map P.snd) :
    ∃! p : Σ i : ι × κ, (prodChart P (c i.1) (d i.2)).U.Points VFU, p.2.map (prodChart P (c p.1.1) (d p.1.2)).u = w := by
  obtain ⟨⟨i, x⟩, hx, hxu⟩ := h1
  obtain ⟨⟨k, y⟩, hy, hyu⟩ := h2
  obtain ⟨z, ⟨hz1, hz2⟩, hzu⟩ := existsUnique_productPoint (prodPres (c i).U (d k).U) x y
  have hext (w' : W.Points VFU) (h : w'.map P.fst = w.map P.fst) (h' : w'.map P.snd = w.map P.snd) : w' = w :=
    (existsUnique_productPoint P (w.map P.fst) (w.map P.snd)).unique ⟨h, h'⟩ ⟨rfl, rfl⟩
  refine ⟨⟨(i, k), z⟩, ?_, ?_⟩
  · apply hext
    · refine (map_fst_point P _ _ _ z).trans ?_
      rw [hz1]
      exact hx
    · refine (map_snd_point P _ _ _ z).trans ?_
      rw [hz2]
      exact hy
  · rintro ⟨⟨i', k'⟩, z'⟩ hz'
    have e1 : (z'.map (prodPres (c i').U (d k').U).fst).map (c i').u = w.map P.fst :=
      (map_fst_point P _ _ _ z').symm.trans (congrArg (Object.Points.map · P.fst) hz')
    have e2 : (z'.map (prodPres (c i').U (d k').U).snd).map (d k').u = w.map P.snd :=
      (map_snd_point P _ _ _ z').symm.trans (congrArg (Object.Points.map · P.snd) hz')
    cases hxu ⟨i', _⟩ e1
    cases hyu ⟨k', _⟩ e2
    rw [hzu z' ⟨rfl, rfl⟩]

/-- The product of two sets of labelled points. -/
def prodPoints (T : PointSet X e) (T' : PointSet Y e') : PointSet W (e + e') :=
  {p | (p.1.map P.fst, p.2 ∘ Fin.castAdd e') ∈ T ∧ (p.1.map P.snd, p.2 ∘ Fin.natAdd e) ∈ T'}

theorem mem_prodChart_set (c : Chart X) (d : Chart Y) (T : PointSet X e) (T' : PointSet Y e')
    (z : Mix (c.n + d.n) (e + e')) :
    z ∈ (prodChart P c d).set (prodPoints P T T') ↔
      ((z.1 ∘ Fin.castAdd d.n, z.2 ∘ Fin.castAdd e') : Mix c.n e) ∈ c.set T ∧
      ((z.1 ∘ Fin.natAdd c.n, z.2 ∘ Fin.natAdd e) : Mix d.n e') ∈ d.set T' := by
  constructor
  · rintro ⟨⟨x, ρ⟩, ⟨hx, hx'⟩, rfl⟩
    have h1 : (x.map (P.map (prodPres c.U d.U) c.u d.u)).map P.fst = _ := map_fst_point P _ _ _ x
    have h2 : (x.map (P.map (prodPres c.U d.U) c.u d.u)).map P.snd = _ := map_snd_point P _ _ _ x
    change ((x.map (P.map (prodPres c.U d.U) c.u d.u)).map P.fst, ρ ∘ Fin.castAdd e') ∈ T at hx
    change ((x.map (P.map (prodPres c.U d.U) c.u d.u)).map P.snd, ρ ∘ Fin.natAdd e) ∈ T' at hx'
    rw [h1] at hx
    rw [h2] at hx'
    have hf := frame_prodChart P c d x
    exact ⟨⟨(_, _), hx, Prod.ext ((congrArg (· ∘ Fin.castAdd d.n) hf).trans (append_comp_left _ _)) rfl⟩,
      ⟨(_, _), hx', Prod.ext ((congrArg (· ∘ Fin.natAdd c.n) hf).trans (append_comp_right _ _)) rfl⟩⟩
  · rintro ⟨⟨⟨x, ρ⟩, hx, hz⟩, ⟨⟨y, σ⟩, hy, hz'⟩⟩
    obtain ⟨v, ⟨hv1, hv2⟩, -⟩ := existsUnique_productPoint (prodPres c.U d.U) x y
    have hρ : z.2 ∘ Fin.castAdd e' = ρ := congrArg Prod.snd hz
    have hσ : z.2 ∘ Fin.natAdd e = σ := congrArg Prod.snd hz'
    refine ⟨(v, z.2), ⟨?_, ?_⟩, Prod.ext ?_ rfl⟩
    · change ((v.map (P.map (prodPres c.U d.U) c.u d.u)).map P.fst, z.2 ∘ Fin.castAdd e') ∈ T
      rw [map_fst_point, hv1, hρ]
      exact hx
    · change ((v.map (P.map (prodPres c.U d.U) c.u d.u)).map P.snd, z.2 ∘ Fin.natAdd e) ∈ T'
      rw [map_snd_point, hv2, hσ]
      exact hy
    · refine Eq.trans ?_ (frame_prodChart P c d v).symm
      rw [hv1, hv2]
      have e1 : z.1 ∘ Fin.castAdd d.n = frame c.f x := congrArg Prod.fst hz
      have e2 : z.1 ∘ Fin.natAdd c.n = frame d.f y := congrArg Prod.fst hz'
      funext i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · exact (congrFun e1 k).trans (Fin.append_left _ _ k).symm
      · exact (congrFun e2 k).trans (Fin.append_right _ _ k).symm

theorem prodPoints_tame {T : PointSet X e} {T' : PointSet Y e'} (hT : IsTame T) (hT' : IsTame T') :
    IsTame (prodPoints P T T') := by
  refine isTame_of_cover (fun p : Fin (chartCount X) × Fin (chartCount Y) =>
    prodChart P (stdChart X p.1) (stdChart Y p.2)) _ ?_ ?_
  · intro w _ _
    obtain ⟨⟨i, z⟩, hz, _⟩ := covers_prodChart P (stdChart X) (stdChart Y) w (stdChart_unique _) (stdChart_unique _)
    exact ⟨i, z, hz⟩
  · rintro ⟨i, k⟩
    refine (GammaGroundDefinable.inter
      ((hT (stdChart X i)).coordPreimage (Fin.castAdd (stdChart Y k).n) (Fin.castAdd e'))
      ((hT' (stdChart Y k)).coordPreimage (Fin.natAdd (stdChart X i).n) (Fin.natAdd e))).congr fun z => ?_
    exact (mem_prodChart_set P _ _ T T' z).symm

end PairPoints

namespace TwistedSet

variable {Λ : Labels e} {Λ' : Labels e'}

/-- The product of two twisted sets, with the pair of labels. -/
def prod (P : ProductPresentation W X Y) (T : TwistedSet X Λ) (T' : TwistedSet Y Λ') :
    TwistedSet W (labelProduct Λ Λ') where
  graph := prodPoints P T.graph T'.graph
  functional := by
    rintro x ρ σ ⟨h1, h2⟩ ⟨h1', h2'⟩
    have e1 := T.functional _ _ _ h1 h1'
    have e2 := T'.functional _ _ _ h2 h2'
    funext i
    exact Fin.addCases (fun k => congrFun e1 k) (fun k => congrFun e2 k) i
  mem_label := by
    rintro x ρ ⟨h1, h2⟩
    refine ⟨⟨(ρ ∘ Fin.castAdd e', ρ ∘ Fin.natAdd e), T.mem_label _ _ h1, T'.mem_label _ _ h2⟩, ?_⟩
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · exact Fin.append_left _ _ k
    · exact Fin.append_right _ _ k
  tame := prodPoints_tame P T.tame T'.tame

open private vfProduct_label vfUnpack_fst vfUnpack_snd from MotivicDualitySection2.BaseClasses

/-- The class of a product of twisted sets is the external product of the classes. -/
theorem cls_prod (P : ProductPresentation W X Y) (T : TwistedSet X Λ) (T' : TwistedSet Y Λ') :
    (T.prod P T').cls = KLabelledVF.prod Λ Λ' T.cls T'.cls := by
  rw [(T.prod P T').cls_eq_sum (fun p : Fin (chartCount X) × Fin (chartCount Y) =>
    prodChart P (stdChart X p.1) (stdChart Y p.2))
    (fun w _ _ => covers_prodChart P (stdChart X) (stdChart Y) w (stdChart_unique _) (stdChart_unique _)),
    Fintype.sum_prod_type]
  unfold cls
  rw [map_sum (KLabelledVF.prod Λ Λ'), AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [KLabelledVF.prod_cls]
  have hc : ((T.prod P T').obj (prodChart P (stdChart X i) (stdChart Y k))).A.domain.carrier =
      ((T.obj (stdChart X i)).product (T'.obj (stdChart Y k))).A.domain.carrier := by
    ext z
    exact (mem_prodChart_set P _ _ T.graph T'.graph z).trans 
      (mem_gammaGroundMixedProductDomain (T.obj (stdChart X i)).A.domain (T'.obj (stdChart Y k)).A.domain z).symm
  refine KLabelledVF.cls_iso ⟨GammaGroundBijection.ofCarrierEq hc, fun x => ?_⟩
  refine (vfProduct_label (T.obj (stdChart X i)) (T'.obj (stdChart Y k)) ⟨x.val, hc ▸ x.property⟩).trans (Subtype.ext ?_)
  let x' : ((T.obj (stdChart X i)).product (T'.obj (stdChart Y k))).A.domain := ⟨x.val, hc ▸ x.property⟩
  have h1 := congrArg Prod.snd (vfUnpack_fst _ _ x')
  have h2 := congrArg Prod.snd (vfUnpack_snd _ _ x')
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · exact (Fin.append_left _ _ l).trans (congrFun h1 l)
  · exact (Fin.append_right _ _ l).trans (congrFun h2 l)

/-! ### Products with an affine space -/

/-- The product of a labelled object with the affine space of dimension `n`. -/
def cylinder (n : ℕ) (A : LabelledVFObject Λ) : LabelledVFObject Λ where
  A :=
    { vfArity := n + A.A.vfArity
      rvArity := A.A.rvArity
      domain := ⟨{z : Mix (n + A.A.vfArity) A.A.rvArity |
          ((z.1 ∘ Fin.natAdd n, z.2 ∘ id) : Mix A.A.vfArity A.A.rvArity) ∈ A.A.domain.carrier},
        GDef.coordPreimage A.A.domain.definable (Fin.natAdd n) id⟩
      finite := fun a => A.A.finite (a ∘ Fin.natAdd n) }
  h := A.h.comp (GammaGroundMap.ofGlobal _ A.A.domain (universalMixedCoordinateMap S_base.real (Fin.natAdd n) id)
    (fun a => a.property))

/-- The chart of a variety isomorphic to an affine space with rational weights. -/
def isoChart {a : Fin n → ℚ} (ε : EquivariantVariety.Iso L (rationalAffineObject a)) : Chart L where
  U := L
  u := Morphism.id L
  n := n
  q := a
  f := ⟨ε.iso.hom, ε.overC, ε.equivariant⟩
  closed := inferInstanceAs (IsClosedImmersion ε.iso.hom)

theorem frame_isoChart_surjective {a : Fin n → ℚ} (ε : EquivariantVariety.Iso L (rationalAffineObject a)) (v : Fin n → VFU) :
    ∃ x : L.Points VFU, frame (isoChart ε).f x = v := by
  let y := (affinePointsEquiv a VFU).symm fun i => (tPow (a i))⁻¹ * v i
  let x : L.Points VFU := ⟨y.hom ≫ ε.iso.inv, by
    rw [← ε.overC, Category.assoc, Iso.inv_hom_id_assoc, y.overC]⟩
  refine ⟨x, ?_⟩
  have hx : x.map (isoChart ε).f = y := by
    apply Object.Points.ext
    change (y.hom ≫ ε.iso.inv) ≫ ε.iso.hom = y.hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  funext i
  change tPow (a i) * affinePointsEquiv a VFU (x.map (isoChart ε).f) i = v i
  rw [hx, Equiv.apply_symm_apply, mul_inv_cancel_left₀ (tPow_ne_zero _)]

/-- The class of the preimage in a product with an affine space, whatever the action on the affine space. -/
theorem cls_pullback_snd (P : ProductPresentation W L Y) (T : TwistedSet Y Λ) {a : Fin n → ℚ}
    (ε : EquivariantVariety.Iso L (rationalAffineObject a)) :
    (T.pullback P.snd).cls = ∑ k, KLabelledVF.cls (cylinder n (T.obj (stdChart Y k))) := by
  rw [(T.pullback P.snd).cls_eq_sum (ι := Unit × Fin (chartCount Y))
    (fun p => prodChart P ((fun _ : Unit => isoChart ε) p.1) (stdChart Y p.2)) (fun w _ _ => ?_), Fintype.sum_prod_type]
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : ((T.pullback P.snd).obj (prodChart P (isoChart ε) (stdChart Y k))).A.domain.carrier =
        (cylinder n (T.obj (stdChart Y k))).A.domain.carrier := by
      ext z
      constructor
      · rintro ⟨⟨x, ρ⟩, hx, rfl⟩
        refine ⟨(x.map (prodPres L (stdChart Y k).U).snd, ρ), ?_,
          Prod.ext ((congrArg (· ∘ Fin.natAdd n) (frame_prodChart P (isoChart ε) (stdChart Y k) x)).trans
            (append_comp_right _ _)) rfl⟩
        have h0 : ((x.map (prodChart P (isoChart ε) (stdChart Y k)).u).map P.snd, ρ) ∈ T.graph := hx
        rwa [show (x.map (prodChart P (isoChart ε) (stdChart Y k)).u).map P.snd = _ from map_snd_point P _ _ _ x] at h0
      · rintro ⟨⟨y, ρ⟩, hy, hz⟩
        obtain ⟨l, hl⟩ := frame_isoChart_surjective ε (z.1 ∘ Fin.castAdd (stdChart Y k).n)
        obtain ⟨v, ⟨hv1, hv2⟩, -⟩ := existsUnique_productPoint (prodPres (isoChart ε).U (stdChart Y k).U) l y
        have hρ : z.2 = ρ := congrArg Prod.snd hz
        have e2 : z.1 ∘ Fin.natAdd n = frame (stdChart Y k).f y := congrArg Prod.fst hz
        refine ⟨(v, ρ), ?_, Prod.ext ?_ hρ⟩
        · change ((v.map (prodChart P (isoChart ε) (stdChart Y k)).u).map P.snd, ρ) ∈ T.graph
          have h0 : (v.map (prodChart P (isoChart ε) (stdChart Y k)).u).map P.snd = y.map (stdChart Y k).u :=
            (map_snd_point P _ _ _ v).trans (congrArg (Object.Points.map · (stdChart Y k).u) hv2)
          rw [h0]
          exact hy
        · refine Eq.trans ?_ (frame_prodChart P (isoChart ε) (stdChart Y k) v).symm
          have e1 : frame (isoChart ε).f (v.map (prodPres (isoChart ε).U (stdChart Y k).U).fst) =
              z.1 ∘ Fin.castAdd (stdChart Y k).n := (congrArg _ hv1).trans hl
          have e3 : frame (stdChart Y k).f (v.map (prodPres (isoChart ε).U (stdChart Y k).U).snd) =
              frame (stdChart Y k).f y := congrArg _ hv2
          funext i
          refine Fin.addCases (fun l => ?_) (fun l => ?_) i
          · exact (congrFun e1 l).symm.trans (Fin.append_left _ _ l).symm
          · exact ((congrFun e2 l).trans (congrFun e3 l).symm).trans (Fin.append_right _ _ l).symm
    exact KLabelledVF.cls_iso ⟨GammaGroundBijection.ofCarrierEq hc, fun _ => Subtype.ext rfl⟩
  · refine covers_prodChart P (fun _ : Unit => isoChart ε) (stdChart Y) w ?_ (stdChart_unique _)
    exact ⟨⟨(), w.map P.fst⟩, Object.Points.map_id _, fun ⟨_, z⟩ hz => by
      have hz' : z = w.map P.fst := (Object.Points.map_id z).symm.trans hz
      rw [hz']⟩

/-- The class of the preimage in a product with a linear representation does not depend on the representation. -/
theorem cls_pullback_linear (T : TwistedSet Y Λ) (N : ℕ+) (r : ℕ) (ρ : LinearRep N r) {P P' : Object}
    (c : ProductPresentation P (finiteLinearAffineObject N ρ) Y)
    (c' : ProductPresentation P' (finiteLinearAffineObject N (1 : LinearRep N r)) Y) :
    (T.pullback c.snd).cls = (T.pullback c'.snd).cls := by
  obtain ⟨n, _, a, ⟨ε⟩, ⟨ε'⟩⟩ := finite_linear_affine_diagonalization N ρ
  rw [cls_pullback_snd c T ε, cls_pullback_snd c' T ε']

end TwistedSet

end MotivicDuality.Section3
