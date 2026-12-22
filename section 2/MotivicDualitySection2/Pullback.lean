import MotivicDualitySection2.RelativeClasses
import MotivicDualitySection2.ProductObjects

/-!
# Pullback of relative equivariant Grothendieck classes

A reduced fibre product inherits a good action from the product of its two factors.
This gives pullback along any equivariant morphism of bases.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

variable {B C D Y W : Object}

attribute [local instance] Object.reduced reducedPullback_isReduced
  schemeReduction_isReduced schemeReductionMap_isClosedImmersion

-- Separatedness makes the map to the absolute product a closed immersion.
private def pullbackInProduct (f : Morphism Y B) (g : Morphism C B) :
    reducedPullback f.hom g.hom ⟶ (prodObj Y C).scheme :=
  schemeReductionLift (schemeReductionMap _ ≫ Limits.pullback.mapDesc f.hom g.hom B.toC ≫
    (Limits.pullback.congrHom f.overC g.overC).hom) ≫ (prodPres Y C).iso.inv

private theorem pullbackInProduct_closed (f : Morphism Y B) (g : Morphism C B) :
    IsClosedImmersion (pullbackInProduct f g) := by
  have := B.separated
  let m := schemeReductionMap (Limits.pullback f.hom g.hom) ≫
    Limits.pullback.mapDesc f.hom g.hom B.toC ≫ (Limits.pullback.congrHom f.overC g.overC).hom
  have : IsClosedImmersion (schemeReductionLift m ≫ schemeReductionMap _) := by
    rw [schemeReductionLift_fac]
    dsimp only [m]
    infer_instance
  have := IsClosedImmersion.of_comp_isClosedImmersion
    (schemeReductionLift m) (schemeReductionMap (Limits.pullback Y.toC C.toC))
  change IsClosedImmersion (schemeReductionLift m ≫ (prodPres Y C).iso.inv)
  infer_instance

@[reassoc]
private theorem pullbackInProduct_fst (f : Morphism Y B) (g : Morphism C B) :
    pullbackInProduct f g ≫ (prodPres Y C).fst.hom = reducedPullbackFst f.hom g.hom := by
  simp [pullbackInProduct, ProductPresentation.fst, reducedPullbackFst, schemeReductionLift_fac_assoc]

@[reassoc]
private theorem pullbackInProduct_snd (f : Morphism Y B) (g : Morphism C B) :
    pullbackInProduct f g ≫ (prodPres Y C).snd.hom = reducedPullbackSnd f.hom g.hom := by
  simp [pullbackInProduct, ProductPresentation.snd, reducedPullbackSnd, schemeReductionLift_fac_assoc]

private def pullbackAction (f : Morphism Y B) (g : Morphism C B) :
    CompatibleRoots ℂ →* Aut (reducedPullback f.hom g.hom) :=
  reducedPullbackSchemeAction f.hom g.hom Y.action C.action B.action f.equivariant g.equivariant

@[reassoc]
private theorem pullbackAction_fst (f : Morphism Y B) (g : Morphism C B) (q : CompatibleRoots ℂ) :
    (pullbackAction f g q).asIso.hom ≫ reducedPullbackFst f.hom g.hom =
      reducedPullbackFst f.hom g.hom ≫ (Y.action q).asIso.hom :=
  reducedPullbackSchemeAction_fst _ _ _ _ _ _ _ _

@[reassoc]
private theorem pullbackAction_snd (f : Morphism Y B) (g : Morphism C B) (q : CompatibleRoots ℂ) :
    (pullbackAction f g q).asIso.hom ≫ reducedPullbackSnd f.hom g.hom =
      reducedPullbackSnd f.hom g.hom ≫ (C.action q).asIso.hom :=
  reducedPullbackSchemeAction_snd _ _ _ _ _ _ _ _

private theorem pullbackInProduct_equivariant (f : Morphism Y B) (g : Morphism C B)
    (q : CompatibleRoots ℂ) :
    (pullbackAction f g q).asIso.hom ≫ pullbackInProduct f g =
      pullbackInProduct f g ≫ ((prodObj Y C).action q).asIso.hom := by
  apply (prodPres Y C).hom_ext
  · simp only [Category.assoc, pullbackInProduct_fst, (prodPres Y C).fst.equivariant,
      pullbackInProduct_fst_assoc, pullbackAction_fst]
  · simp only [Category.assoc, pullbackInProduct_snd, (prodPres Y C).snd.equivariant,
      pullbackInProduct_snd_assoc, pullbackAction_snd]

private theorem pullbackInProduct_invariant (f : Morphism Y B) (g : Morphism C B) :
    (prodObj Y C).Invariant (Set.range (pullbackInProduct f g)) := by
  have forward (q : CompatibleRoots ℂ) (x : (prodObj Y C).scheme)
      (hx : x ∈ Set.range (pullbackInProduct f g)) :
      schemePointAction (prodObj Y C).action q x ∈ Set.range (pullbackInProduct f g) := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨schemePointAction (pullbackAction f g) q y,
      congrArg (fun m => m y) (pullbackInProduct_equivariant f g q)⟩
  intro q x
  constructor
  · intro hx
    have h := forward q⁻¹ (schemePointAction (prodObj Y C).action q x) hx
    rwa [← schemePointAction_mul, inv_mul_cancel, schemePointAction_one] at h
  · exact forward q x

private theorem pullbackAction_finite_level (f : Morphism Y B) (g : Morphism C B) :
    ∃ N : ℕ+, ∃ ρ : rootsOfUnity (N : ℕ) ℂ →* Aut (reducedPullback f.hom g.hom),
      pullbackAction f g = ρ.comp (finiteRootProjection N) := by
  have := pullbackInProduct_closed f g
  have hInv := pullbackInProduct_invariant f g
  have he : pullbackAction f g =
      reducedImmersionSchemeAction (pullbackInProduct f g) (prodObj Y C).action hInv := by
    apply MonoidHom.ext
    intro q
    apply Aut.ext
    apply CategoryTheory.Iso.ext
    apply (cancel_mono (pullbackInProduct f g)).mp
    rw [pullbackInProduct_equivariant, reducedImmersionSchemeAction_fac]
  rw [he]
  exact restrictedAction_finite_level (prodObj Y C) (pullbackInProduct f g) hInv

/-- The reduced fibre product over a common base, with the diagonal action. -/
def pullbackObject (f : Morphism Y B) (g : Morphism C B) : Object :=
  letI := pullbackInProduct_closed f g
  immersedObject (prodObj Y C) (pullbackInProduct f g) (pullbackAction f g)
    (pullbackAction_finite_level f g) (pullbackInProduct_equivariant f g)

/-- The first projection from the reduced fibre product. -/
def pullbackFst (f : Morphism Y B) (g : Morphism C B) : Morphism (pullbackObject f g) Y where
  hom := reducedPullbackFst f.hom g.hom
  overC := by
    change reducedPullbackFst f.hom g.hom ≫ Y.toC = pullbackInProduct f g ≫ (prodObj Y C).toC
    rw [← (prodPres Y C).fst.overC, ← pullbackInProduct_fst_assoc]
  equivariant := pullbackAction_fst f g

/-- The second projection from the reduced fibre product. -/
def pullbackSnd (f : Morphism Y B) (g : Morphism C B) : Morphism (pullbackObject f g) C where
  hom := reducedPullbackSnd f.hom g.hom
  overC := by
    change reducedPullbackSnd f.hom g.hom ≫ C.toC = pullbackInProduct f g ≫ (prodObj Y C).toC
    rw [← (prodPres Y C).snd.overC, ← pullbackInProduct_snd_assoc]
  equivariant := pullbackAction_snd f g

/-- The two projections agree after composition with the maps to the base. -/
@[reassoc]
theorem pullback_comm (f : Morphism Y B) (g : Morphism C B) :
    (pullbackFst f g).hom ≫ f.hom = (pullbackSnd f g).hom ≫ g.hom :=
  reducedPullback_condition f.hom g.hom

/-- Scheme maps into the reduced fibre product are determined by their projections. -/
theorem pullback_hom_ext (f : Morphism Y B) (g : Morphism C B) {T : Scheme.{0}}
    {a b : T ⟶ (pullbackObject f g).scheme}
    (hfst : a ≫ (pullbackFst f g).hom = b ≫ (pullbackFst f g).hom)
    (hsnd : a ≫ (pullbackSnd f g).hom = b ≫ (pullbackSnd f g).hom) : a = b :=
  reducedPullback_hom_ext f.hom g.hom a b hfst hsnd

/-- Compatible equivariant maps from a reduced source lift to the reduced fibre product. -/
def pullbackLift (f : Morphism Y B) (g : Morphism C B) (a : Morphism W Y) (b : Morphism W C)
    (h : a.hom ≫ f.hom = b.hom ≫ g.hom) : Morphism W (pullbackObject f g) where
  hom := reducedPullbackLift f.hom g.hom a.hom b.hom h
  overC := by
    rw [← (pullbackFst f g).overC, ← Category.assoc]
    change (reducedPullbackLift f.hom g.hom a.hom b.hom h ≫
      reducedPullbackFst f.hom g.hom) ≫ Y.toC = W.toC
    rw [reducedPullbackLift_fst, a.overC]
  equivariant q := by
    apply pullback_hom_ext f g
    · rw [Category.assoc, Category.assoc, (pullbackFst f g).equivariant]
      simp only [pullbackFst, reducedPullbackLift_fst, reducedPullbackLift_fst_assoc, a.equivariant]
    · rw [Category.assoc, Category.assoc, (pullbackSnd f g).equivariant]
      simp only [pullbackSnd, reducedPullbackLift_snd, reducedPullbackLift_snd_assoc, b.equivariant]

/-- The first projection of a lift is its first component. -/
@[simp, reassoc (attr := simp)]
theorem pullbackLift_fst (f : Morphism Y B) (g : Morphism C B) (a : Morphism W Y)
    (b : Morphism W C) (h : a.hom ≫ f.hom = b.hom ≫ g.hom) :
    (pullbackLift f g a b h).hom ≫ (pullbackFst f g).hom = a.hom :=
  reducedPullbackLift_fst f.hom g.hom a.hom b.hom h

/-- The second projection of a lift is its second component. -/
@[simp, reassoc (attr := simp)]
theorem pullbackLift_snd (f : Morphism Y B) (g : Morphism C B) (a : Morphism W Y)
    (b : Morphism W C) (h : a.hom ≫ f.hom = b.hom ≫ g.hom) :
    (pullbackLift f g a b h).hom ≫ (pullbackSnd f g).hom = b.hom :=
  reducedPullbackLift_snd f.hom g.hom a.hom b.hom h

private theorem pullbackMorphism_ext {X T : Object} {f g : Morphism X T}
    (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Pull back an object over the base by taking its reduced fibre product. -/
def Rel.pullback (g : Morphism C B) (X : Rel B) : Rel C :=
  ⟨pullbackObject X.map g, pullbackSnd X.map g⟩

namespace K0

private def pullbackMap {W : Object} (X : Rel B) (u : Morphism W X.source)
    (g : Morphism C B) :
    Morphism (pullbackObject (X.map.comp u) g) (pullbackObject X.map g) :=
  pullbackLift X.map g (u.comp (pullbackFst (X.map.comp u) g))
    (pullbackSnd (X.map.comp u) g) (by
      change ((pullbackFst (X.map.comp u) g).hom ≫ u.hom) ≫ X.map.hom = _
      rw [Category.assoc]
      exact pullback_comm (X.map.comp u) g)

private theorem pullbackMap_fst {W : Object} (X : Rel B) (u : Morphism W X.source)
    (g : Morphism C B) :
    (pullbackMap X u g).hom ≫ (pullbackFst X.map g).hom =
      (pullbackFst (X.map.comp u) g).hom ≫ u.hom :=
  pullbackLift_fst _ _ _ _ _

private theorem pullbackMap_snd {W : Object} (X : Rel B) (u : Morphism W X.source)
    (g : Morphism C B) :
    (pullbackMap X u g).hom ≫ (pullbackSnd X.map g).hom =
      (pullbackSnd (X.map.comp u) g).hom :=
  pullbackLift_snd _ _ _ _ _

private theorem pullbackMap_comp_snd {W : Object} (X : Rel B) (u : Morphism W X.source)
    (g : Morphism C B) :
    (pullbackSnd X.map g).comp (pullbackMap X u g) = pullbackSnd (X.map.comp u) g :=
  pullbackMorphism_ext (pullbackMap_snd X u g)

private theorem pullbackMap_eq_reducedPullbackMap {W : Object} (X : Rel B)
    (u : Morphism W X.source) (g : Morphism C B) :
    (pullbackMap X u g).hom =
      reducedPullbackMap (X.map.comp u).hom g.hom X.map.hom g.hom u.hom (𝟙 C.scheme)
        rfl (Category.id_comp _).symm := by
  apply reducedPullback_hom_ext X.map.hom g.hom
  · rw [reducedPullbackMap_fst]
    exact pullbackMap_fst X u g
  · rw [reducedPullbackMap_snd, Category.comp_id]
    exact pullbackMap_snd X u g

private theorem pullbackMap_immersion {W : Object} (X : Rel B) (u : Morphism W X.source)
    [IsImmersion u.hom] (g : Morphism C B) : IsImmersion (pullbackMap X u g).hom := by
  rw [pullbackMap_eq_reducedPullbackMap]
  exact reducedPullbackMap_immersion ..

private theorem pullbackMap_range {W : Object} (X : Rel B) (u : Morphism W X.source)
    (g : Morphism C B) :
    Set.range (pullbackMap X u g).hom = (pullbackFst X.map g).hom ⁻¹' Set.range u.hom := by
  rw [pullbackMap_eq_reducedPullbackMap]
  refine (reducedPullbackMap_range (X.map.comp u).hom g.hom X.map.hom g.hom u.hom
    (𝟙 C.scheme) rfl (Category.id_comp _).symm).trans ?_
  have h : Set.range (𝟙 C.scheme) = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨x, by simp⟩
  rw [h, Set.preimage_univ, Set.inter_univ]
  rfl

private theorem pullbackMap_closedImmersion {W : Object} (X : Rel B) (u : Morphism W X.source)
    [IsClosedImmersion u.hom] (g : Morphism C B) : IsClosedImmersion (pullbackMap X u g).hom := by
  have : IsImmersion (pullbackMap X u g).hom := pullbackMap_immersion X u g
  exact reduced_immersion_closed_of_range _ (by
    rw [pullbackMap_range]
    exact u.hom.isClosedEmbedding.isClosed_range.preimage (pullbackFst X.map g).hom.continuous)

private theorem pullbackMap_openImmersion {W : Object} (X : Rel B) (u : Morphism W X.source)
    [IsOpenImmersion u.hom] (g : Morphism C B) : IsOpenImmersion (pullbackMap X u g).hom := by
  have : IsImmersion (pullbackMap X u g).hom := pullbackMap_immersion X u g
  exact reduced_immersion_open_of_range _ (by
    rw [pullbackMap_range]
    exact u.hom.isOpenEmbedding.isOpen_range.preimage (pullbackFst X.map g).hom.continuous)

private theorem pullbackScissor (X : Rel B) {Y Z : Object} (i : Morphism Y X.source)
    (j : Morphism Z X.source) [IsClosedImmersion i.hom] [IsOpenImmersion j.hom]
    (hc : Set.range j.hom = (Set.range i.hom)ᶜ) (g : Morphism C B) :
    cls (X.pullback g) =
      cls ((⟨Y, X.map.comp i⟩ : Rel B).pullback g) +
      cls ((⟨Z, X.map.comp j⟩ : Rel B).pullback g) := by
  have hsc := cls_scissor (X.pullback g)
    (pullbackObject (X.map.comp i) g) (pullbackObject (X.map.comp j) g)
    (pullbackMap X i g) (pullbackMap X j g)
    (pullbackMap_closedImmersion X i g) (pullbackMap_openImmersion X j g)
    ((pullbackMap_range X j g).trans
      ((congrArg ((pullbackFst X.map g).hom ⁻¹' ·) hc).trans
        (congrArg compl (pullbackMap_range X i g)).symm))
  exact hsc.trans (congrArg₂ (· + ·)
    (congrArg (fun m => cls ⟨_, m⟩) (pullbackMap_comp_snd X i g))
    (congrArg (fun m => cls ⟨_, m⟩) (pullbackMap_comp_snd X j g)))

private def pullbackIsoOver {X Y : Rel B} (e : Rel.IsoOver X Y) (g : Morphism C B) :
    Rel.IsoOver (X.pullback g) (Y.pullback g) := by
  have hinv : e.iso.iso.inv ≫ X.map.hom = Y.map.hom := by
    rw [← e.comm, ← Category.assoc, e.iso.iso.inv_hom_id, Category.id_comp]
  let φ := pullbackLift Y.map g
    (e.iso.toMorphism.comp (pullbackFst X.map g)) (pullbackSnd X.map g) (by
      change ((pullbackFst X.map g).hom ≫ e.iso.iso.hom) ≫ Y.map.hom = _
      rw [Category.assoc, e.comm, pullback_comm])
  let ψ := pullbackLift X.map g
    (e.iso.symm.toMorphism.comp (pullbackFst Y.map g)) (pullbackSnd Y.map g) (by
      change ((pullbackFst Y.map g).hom ≫ e.iso.iso.inv) ≫ X.map.hom = _
      rw [Category.assoc, hinv, pullback_comm])
  have hφψ : φ.hom ≫ ψ.hom = 𝟙 _ := by
    apply pullback_hom_ext X.map g
    · rw [Category.assoc, pullbackLift_fst, Category.id_comp]
      change φ.hom ≫ ((pullbackFst Y.map g).hom ≫ e.iso.iso.inv) = _
      rw [← Category.assoc, pullbackLift_fst]
      change ((pullbackFst X.map g).hom ≫ e.iso.iso.hom) ≫ e.iso.iso.inv = _
      rw [Category.assoc, e.iso.iso.hom_inv_id, Category.comp_id]
    · rw [Category.assoc, pullbackLift_snd, pullbackLift_snd, Category.id_comp]
  have hψφ : ψ.hom ≫ φ.hom = 𝟙 _ := by
    apply pullback_hom_ext Y.map g
    · rw [Category.assoc, pullbackLift_fst, Category.id_comp]
      change ψ.hom ≫ ((pullbackFst X.map g).hom ≫ e.iso.iso.hom) = _
      rw [← Category.assoc, pullbackLift_fst]
      change ((pullbackFst Y.map g).hom ≫ e.iso.iso.inv) ≫ e.iso.iso.hom = _
      rw [Category.assoc, e.iso.iso.inv_hom_id, Category.comp_id]
    · rw [Category.assoc, pullbackLift_snd, pullbackLift_snd, Category.id_comp]
  exact {
    iso := {
      iso := ⟨φ.hom, ψ.hom, hφψ, hψφ⟩
      overC := φ.overC
      equivariant := φ.equivariant }
    comm := pullbackLift_snd .. }

private def pullbackProductPresentation {A P : Object} (Y : Rel B)
    (c : ProductPresentation P A Y.source) (g : Morphism C B) :
    {d : ProductPresentation (pullbackObject (Y.map.comp c.snd) g) A (pullbackObject Y.map g) //
      (pullbackSnd Y.map g).comp d.snd = pullbackSnd (Y.map.comp c.snd) g} := by
  let PC := pullbackObject (Y.map.comp c.snd) g
  let YC := pullbackObject Y.map g
  let pL := pullbackFst (Y.map.comp c.snd) g
  let pR := pullbackSnd (Y.map.comp c.snd) g
  let yL := pullbackFst Y.map g
  let yR := pullbackSnd Y.map g
  let Q := reducedPullback A.toC YC.toC
  let q1 := reducedPullbackFst A.toC YC.toC
  let q2 := reducedPullbackSnd A.toC YC.toC
  let a1 := c.fst.comp pL
  let a2 := pullbackMap Y c.snd g
  have a2_fst : a2.hom ≫ yL.hom = pL.hom ≫ c.snd.hom := pullbackMap_fst Y c.snd g
  have a2_snd : a2.hom ≫ yR.hom = pR.hom := pullbackMap_snd Y c.snd g
  let toQ : PC.scheme ⟶ Q :=
    reducedPullbackLift A.toC YC.toC a1.hom a2.hom (a1.overC.trans a2.overC.symm)
  have toQ_fst : toQ ≫ q1 = a1.hom := reducedPullbackLift_fst ..
  have toQ_snd : toQ ≫ q2 = a2.hom := reducedPullbackLift_snd ..
  let toP : Q ⟶ P.scheme :=
    reducedPullbackLift A.toC Y.source.toC q1 (q2 ≫ yL.hom) (by
      rw [Category.assoc, yL.overC]
      exact reducedPullback_condition A.toC YC.toC) ≫ c.iso.inv
  have toP_fst : toP ≫ c.fst.hom = q1 := by
    dsimp only [toP, ProductPresentation.fst]
    simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_fst]
  have toP_snd : toP ≫ c.snd.hom = q2 ≫ yL.hom := by
    dsimp only [toP, ProductPresentation.snd]
    simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_snd]
  have hfrom : toP ≫ (Y.map.comp c.snd).hom = (q2 ≫ yR.hom) ≫ g.hom := by
    change toP ≫ (c.snd.hom ≫ Y.map.hom) = (q2 ≫ yR.hom) ≫ g.hom
    rw [← Category.assoc, toP_snd, Category.assoc, Category.assoc, pullback_comm Y.map g]
  let fromQ : Q ⟶ PC.scheme :=
    reducedPullbackLift (Y.map.comp c.snd).hom g.hom toP (q2 ≫ yR.hom) hfrom
  have fromQ_fst : fromQ ≫ pL.hom = toP := reducedPullbackLift_fst ..
  have fromQ_snd : fromQ ≫ pR.hom = q2 ≫ yR.hom := reducedPullbackLift_snd ..
  have hto_from : toQ ≫ fromQ = 𝟙 PC.scheme := by
    apply pullback_hom_ext (Y.map.comp c.snd) g
    · change (toQ ≫ fromQ) ≫ pL.hom = 𝟙 PC.scheme ≫ pL.hom
      rw [Category.id_comp, Category.assoc, fromQ_fst]
      apply c.hom_ext
      · rw [Category.assoc, toP_fst, toQ_fst]
        rfl
      · rw [Category.assoc, toP_snd, ← Category.assoc, toQ_snd, a2_fst]
    · change (toQ ≫ fromQ) ≫ pR.hom = 𝟙 PC.scheme ≫ pR.hom
      rw [Category.id_comp, Category.assoc, fromQ_snd, ← Category.assoc, toQ_snd, a2_snd]
  have hfrom_to : fromQ ≫ toQ = 𝟙 Q := by
    apply reducedPullback_hom_ext A.toC YC.toC
    · change (fromQ ≫ toQ) ≫ q1 = 𝟙 Q ≫ q1
      rw [Category.id_comp, Category.assoc, toQ_fst]
      change fromQ ≫ pL.hom ≫ c.fst.hom = q1
      rw [← Category.assoc, fromQ_fst, toP_fst]
    · change (fromQ ≫ toQ) ≫ q2 = 𝟙 Q ≫ q2
      rw [Category.id_comp, Category.assoc, toQ_snd]
      apply pullback_hom_ext Y.map g
      · change (fromQ ≫ a2.hom) ≫ yL.hom = q2 ≫ yL.hom
        rw [Category.assoc, a2_fst, ← Category.assoc, fromQ_fst, toP_snd]
      · change (fromQ ≫ a2.hom) ≫ yR.hom = q2 ≫ yR.hom
        rw [Category.assoc, a2_snd, fromQ_snd]
  let d : ProductPresentation PC A YC :=
    { iso := ⟨toQ, fromQ, hto_from, hfrom_to⟩
      overC := by
        change toQ ≫ q1 ≫ A.toC = PC.toC
        rw [← Category.assoc, toQ_fst, a1.overC]
      fst_equivariant := fun h => by
        change (PC.action h).asIso.hom ≫ (toQ ≫ q1) = (toQ ≫ q1) ≫ (A.action h).asIso.hom
        rw [toQ_fst]
        exact a1.equivariant h
      snd_equivariant := fun h => by
        change (PC.action h).asIso.hom ≫ (toQ ≫ q2) = (toQ ≫ q2) ≫ (YC.action h).asIso.hom
        rw [toQ_snd]
        exact a2.equivariant h }
  refine ⟨d, pullbackMorphism_ext ?_⟩
  change (toQ ≫ q2) ≫ yR.hom = pR.hom
  rw [toQ_snd, a2_snd]

/-- Pullback on relative Grothendieck groups along an equivariant morphism. -/
def pullback (g : Morphism C B) : K0 B →+ K0 C :=
  lift (fun X => cls (X.pullback g)) (by
    intro x hx
    cases hx with
    | iso X Y e =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact cls_iso (pullbackIsoOver e g)
    | scissor X Y Z f j hf hj hc =>
      have := hf
      have := hj
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
      exact pullbackScissor X f j hc g
    | linear Y N r ρ P P' c c' =>
      simp only [map_sub, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      let d := pullbackProductPresentation Y c g
      let d' := pullbackProductPresentation Y c' g
      have hlin := cls_linear (Y.pullback g) N r ρ _ _ d.val d'.val
      simpa only [Rel.pullback, d.property, d'.property] using hlin)

/-- On classes of objects, pullback takes the reduced fibre product over the base. -/
theorem pullback_cls (g : Morphism C B) (X : Rel B) :
    pullback g (cls X) = cls (X.pullback g) :=
  lift_cls _ _ X

/-- Pullback along an immersion agrees with restriction. -/
theorem pullback_eq_restrict (i : Morphism C B) [IsImmersion i.hom] :
    pullback i = restrict i := by
  apply hom_ext
  intro X
  rw [pullback_cls, restrict_cls]
  apply cls_iso
  refine ⟨⟨CategoryTheory.Iso.refl _, ?_, ?_⟩, ?_⟩
  · change 𝟙 _ ≫ (commonImmersionObject X.map i).toC = (pullbackObject X.map i).toC
    simpa only [Category.id_comp] using
      (commonImmersionLeft X.map i).overC.symm.trans (pullbackFst X.map i).overC
  · intro h
    change ((pullbackObject X.map i).action h).asIso.hom ≫ 𝟙 _ =
      𝟙 _ ≫ ((commonImmersionObject X.map i).action h).asIso.hom
    rw [Category.comp_id, Category.id_comp]
    apply reducedPullback_hom_ext X.map.hom i.hom
    · exact ((pullbackFst X.map i).equivariant h).trans
        ((commonImmersionLeft X.map i).equivariant h).symm
    · exact ((pullbackSnd X.map i).equivariant h).trans
        ((commonImmersionRight X.map i).equivariant h).symm
  · change 𝟙 _ ≫ (commonImmersionRight X.map i).hom = (pullbackSnd X.map i).hom
    exact Category.id_comp _

private def pullbackCompIso {B C D : Object} (X : Rel B)
    (g : Morphism C B) (h : Morphism D C) :
    Rel.IsoOver (Rel.pullback (g.comp h) X) (Rel.pullback h (Rel.pullback g X)) := by
  let p := pullbackFst X.map (g.comp h)
  let q := pullbackSnd X.map (g.comp h)
  let a := pullbackFst X.map g
  let b := pullbackSnd X.map g
  let r := pullbackFst b h
  let s := pullbackSnd b h
  let u := pullbackLift X.map g p (h.comp q) (by
    change p.hom ≫ X.map.hom = (q.hom ≫ h.hom) ≫ g.hom
    rw [Category.assoc]
    exact pullback_comm X.map (g.comp h))
  have hua : u.hom ≫ a.hom = p.hom := pullbackLift_fst ..
  have hub : u.hom ≫ b.hom = q.hom ≫ h.hom := pullbackLift_snd ..
  let v := pullbackLift b h u q hub
  have hvr : v.hom ≫ r.hom = u.hom := pullbackLift_fst ..
  have hvs : v.hom ≫ s.hom = q.hom := pullbackLift_snd ..
  let w := pullbackLift X.map (g.comp h) (a.comp r) s (by
    change (r.hom ≫ a.hom) ≫ X.map.hom = s.hom ≫ h.hom ≫ g.hom
    rw [Category.assoc, pullback_comm X.map g, ← Category.assoc,
      pullback_comm b h, Category.assoc])
  have hwp : w.hom ≫ p.hom = r.hom ≫ a.hom := pullbackLift_fst ..
  have hwq : w.hom ≫ q.hom = s.hom := pullbackLift_snd ..
  refine ⟨⟨⟨v.hom, w.hom, ?_, ?_⟩, v.overC, v.equivariant⟩, hvs⟩
  · apply pullback_hom_ext X.map (g.comp h)
    · change (v.hom ≫ w.hom) ≫ p.hom = 𝟙 _ ≫ p.hom
      rw [Category.assoc, hwp, ← Category.assoc, hvr, hua, Category.id_comp]
    · change (v.hom ≫ w.hom) ≫ q.hom = 𝟙 _ ≫ q.hom
      rw [Category.assoc, hwq, hvs, Category.id_comp]
  · apply pullback_hom_ext b h
    · change (w.hom ≫ v.hom) ≫ r.hom = 𝟙 _ ≫ r.hom
      rw [Category.assoc, hvr, Category.id_comp]
      apply pullback_hom_ext X.map g
      · change (w.hom ≫ u.hom) ≫ a.hom = r.hom ≫ a.hom
        rw [Category.assoc, hua, hwp]
      · change (w.hom ≫ u.hom) ≫ b.hom = r.hom ≫ b.hom
        rw [Category.assoc, hub, ← Category.assoc, hwq, pullback_comm b h]
    · change (w.hom ≫ v.hom) ≫ s.hom = 𝟙 _ ≫ s.hom
      rw [Category.assoc, hvs, hwq, Category.id_comp]

private def pullbackIdIso {B : Object} (X : Rel B) :
    Rel.IsoOver (Rel.pullback (Morphism.id B) X) X := by
  let p := pullbackFst X.map (Morphism.id B)
  let q := pullbackSnd X.map (Morphism.id B)
  let i := pullbackLift X.map (Morphism.id B) (Morphism.id X.source) X.map (by
    simp only [Morphism.id, Category.id_comp, Category.comp_id])
  have hi₁ : i.hom ≫ p.hom = 𝟙 X.source.scheme := pullbackLift_fst ..
  have hi₂ : i.hom ≫ q.hom = X.map.hom := pullbackLift_snd ..
  have hp : p.hom ≫ X.map.hom = q.hom := by
    have h := pullback_comm X.map (Morphism.id B)
    change p.hom ≫ X.map.hom = q.hom ≫ 𝟙 B.scheme at h
    rwa [Category.comp_id] at h
  refine ⟨⟨⟨p.hom, i.hom, ?_, hi₁⟩, p.overC, p.equivariant⟩, hp⟩
  apply pullback_hom_ext X.map (Morphism.id B)
  · change (p.hom ≫ i.hom) ≫ p.hom = 𝟙 _ ≫ p.hom
    rw [Category.assoc, hi₁, Category.comp_id, Category.id_comp]
  · change (p.hom ≫ i.hom) ≫ q.hom = 𝟙 _ ≫ q.hom
    rw [Category.assoc, hi₂, hp, Category.id_comp]

private def pullbackPushIso {B B' C : Object} (f : Morphism B' B) (g : Morphism C B)
    (X : Rel B') : Rel.IsoOver (Rel.pullback g (X.push f))
      ((Rel.pullback (pullbackFst f g) X).push (pullbackSnd f g)) := by
  let p := pullbackFst (f.comp X.map) g
  let q := pullbackSnd (f.comp X.map) g
  let a := pullbackFst f g
  let b := pullbackSnd f g
  let r := pullbackFst X.map a
  let s := pullbackSnd X.map a
  let u := pullbackLift f g (X.map.comp p) q (by
    change (p.hom ≫ X.map.hom) ≫ f.hom = q.hom ≫ g.hom
    rw [Category.assoc]
    exact pullback_comm (f.comp X.map) g)
  have hua : u.hom ≫ a.hom = p.hom ≫ X.map.hom := pullbackLift_fst ..
  have hub : u.hom ≫ b.hom = q.hom := pullbackLift_snd ..
  let v := pullbackLift X.map a p u hua.symm
  have hvr : v.hom ≫ r.hom = p.hom := pullbackLift_fst ..
  have hvs : v.hom ≫ s.hom = u.hom := pullbackLift_snd ..
  let w := pullbackLift (f.comp X.map) g r (b.comp s) (by
    change r.hom ≫ X.map.hom ≫ f.hom = (s.hom ≫ b.hom) ≫ g.hom
    rw [← Category.assoc, pullback_comm X.map a, Category.assoc, pullback_comm f g,
      Category.assoc])
  have hwp : w.hom ≫ p.hom = r.hom := pullbackLift_fst ..
  have hwq : w.hom ≫ q.hom = s.hom ≫ b.hom := pullbackLift_snd ..
  refine ⟨⟨⟨v.hom, w.hom, ?_, ?_⟩, v.overC, v.equivariant⟩, ?_⟩
  · apply pullback_hom_ext (f.comp X.map) g
    · change (v.hom ≫ w.hom) ≫ p.hom = 𝟙 _ ≫ p.hom
      rw [Category.assoc, hwp, hvr, Category.id_comp]
    · change (v.hom ≫ w.hom) ≫ q.hom = 𝟙 _ ≫ q.hom
      rw [Category.assoc, hwq, ← Category.assoc, hvs, hub, Category.id_comp]
  · apply pullback_hom_ext X.map a
    · change (w.hom ≫ v.hom) ≫ r.hom = 𝟙 _ ≫ r.hom
      rw [Category.assoc, hvr, hwp, Category.id_comp]
    · change (w.hom ≫ v.hom) ≫ s.hom = 𝟙 _ ≫ s.hom
      rw [Category.assoc, hvs, Category.id_comp]
      apply pullback_hom_ext f g
      · change (w.hom ≫ u.hom) ≫ a.hom = s.hom ≫ a.hom
        rw [Category.assoc, hua, ← Category.assoc, hwp, pullback_comm X.map a]
      · change (w.hom ≫ u.hom) ≫ b.hom = s.hom ≫ b.hom
        rw [Category.assoc, hub, hwq]
  · change v.hom ≫ s.hom ≫ b.hom = q.hom
    rw [← Category.assoc, hvs, hub]

/-- Pullback along a composite is the composite of the pullback maps in reverse order. -/
theorem pullback_comp {B C D : Object} (g : Morphism C B) (h : Morphism D C) :
    pullback (g.comp h) = (pullback h).comp (pullback g) := by
  apply hom_ext
  intro X
  simp only [AddMonoidHom.comp_apply, pullback_cls]
  exact cls_iso (pullbackCompIso X g h)

/-- Pullback along the identity is the identity on relative classes. -/
theorem pullback_id (B : Object) : pullback (Morphism.id B) = AddMonoidHom.id (K0 B) := by
  apply hom_ext
  intro X
  rw [pullback_cls, AddMonoidHom.id_apply]
  exact cls_iso (pullbackIdIso X)

/-- Pullback commutes with pushforward around a reduced fibre product square. -/
theorem pullback_push {B B' C : Object} (f : Morphism B' B) (g : Morphism C B) (x : K0 B') :
    pullback g (push f x) = push (pullbackSnd f g) (pullback (pullbackFst f g) x) := by
  have h : (pullback g).comp (push f) =
      (push (pullbackSnd f g)).comp (pullback (pullbackFst f g)) := by
    apply hom_ext
    intro X
    simp only [AddMonoidHom.comp_apply, push_cls, pullback_cls]
    exact cls_iso (pullbackPushIso f g X)
  exact DFunLike.congr_fun h x

end K0

end MotivicDuality.Section2
