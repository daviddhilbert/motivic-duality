import MotivicDualitySection8.LabelledTubes

/-!
# The tubes of a polynomial as labelled tubes

The nearby tube `rv f(x) = rv t` and the thickened cyclic tubes `rv f(x) = rv (t w ^ m)`, `w ≠ 0`, of a polynomial `f` on affine space are the
labelled tubes of the corresponding explicit sets of tuples.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section7
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm (Rloc Lunit)
open DiamondIntegral.Section8.Milnor (fN tN tN_mem)
open DiamondIntegral.Section5.PuiseuxOriginal (ambientComplexFieldHom)
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4

attribute [local instance] Object.reduced

section NearbyTubes

open private nearbyOrigin_functionValue nearbyOrigin_integralCoords from MotivicDualitySection2.NearbyOriginCheck

variable {d n : ℕ} (f : MvPolynomial (Fin d) ℂ) (c : ResidueChart (locus f))
  (hc : c.cover = nearbyZeroCoordinates (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d))

/-- The polynomial `f` in the coordinates `π`. -/
def pullPoly (π : Fin d → Fin n) : MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.rename (fun i => (π i).succ) f

theorem tval_pullPoly (π : Fin d → Fin n) (x : Fin n → VFU) : tval (pullPoly f π) x = MvPolynomial.aeval (x ∘ π) f := by
  rw [tval, pullPoly, MvPolynomial.aeval_rename]
  rfl

theorem tval_uniformizer (x : Fin n → VFU) : tval (MvPolynomial.X 0) x = twistUniformizer := by simp [tval]

theorem tval_coord (x : Fin n → VFU) (i : Fin n) : tval (MvPolynomial.X i.succ) x = x i := by simp [tval]

theorem functionValue_eq (i : Fin (spaceCoordinates d).m) (x : (labelSpace d).Points 𝒪U) (hx : (spaceCoordinates d).InChart i x) :
    (nearbyFunctionValue (originCheckFunction f) (spaceCoordinates d) i x hx : VFU) =
      MvPolynomial.aeval (fun k => ((labelSpaceCoords x k : 𝒪U) : VFU)) f := by
  rw [nearbyOrigin_functionValue, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  rfl

/-- The condition `rv f(x) = rv t`. -/
def nearSet : Set (Fin d → VFU) := {x | rv 𝕌 (MvPolynomial.aeval x f : VFU) = rv 𝕌 twistUniformizer}

theorem nearSet_def : Def (nearSet f) :=
  (def_rv (pullPoly f id) (MvPolynomial.X 0)).congr fun z => by
    change rv 𝕌 (tval _ z.1) = rv 𝕌 (tval _ z.1) ↔ _
    rw [tval_pullPoly, tval_uniformizer]
    rfl

/-- The condition `w ≠ 0`, `rv f(x) = rv (t w ^ m)` on pairs `(x, w)`. -/
def thickSet (m : ℕ+) : Set (Fin (d + 1) → VFU) :=
  {x | x (Fin.last d) ≠ 0 ∧ rv 𝕌 (MvPolynomial.aeval (x ∘ Fin.castSucc) f : VFU) = rv 𝕌 (twistUniformizer * x (Fin.last d) ^ (m : ℕ))}

theorem thickSet_def (m : ℕ+) : Def (thickSet f m) := by
  refine ((def_eq (MvPolynomial.X (Fin.last d).succ) 0).not.inter
    (def_rv (pullPoly f Fin.castSucc) (MvPolynomial.X 0 * MvPolynomial.X (Fin.last d).succ ^ (m : ℕ)))).congr fun z => ?_
  change (¬ tval _ z.1 = tval _ z.1) ∧ rv 𝕌 (tval _ z.1) = rv 𝕌 (tval _ z.1) ↔ _
  rw [tval_pullPoly, tval_coord, show tval (0 : MvPolynomial (Fin (d + 1 + 1)) ℂ) z.1 = 0 from map_zero _,
    show tval (MvPolynomial.X 0 * MvPolynomial.X (Fin.last d).succ ^ (m : ℕ)) z.1 = twistUniformizer * z.1 (Fin.last d) ^ (m : ℕ) by
      simp [tval]]
  rfl

private theorem nearbyTube_carrier (j : c.pres.index) (z : Tup d) :
    z ∈ ((nearbyTube (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc).piece j).A.domain.carrier ↔
      z.1 ∈ nearSet f ∧ ∃ x : (labelSpace d).Points 𝒪U, x.closedImage ∈ centres f c j ∧ ∀ k, z.1 (id k) = ((labelSpaceCoords x k : 𝒪U) : VFU) := by
  refine (nearbyTube_mem_iff (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc j z).trans ?_
  constructor
  · rintro ⟨x, hx, hcentre, hf, hz⟩
    have hz1 : z.1 = fun k => ((labelSpaceCoords x k : 𝒪U) : VFU) := by
      rw [← hz]; exact nearbyOrigin_integralCoords _ x hx
    refine ⟨?_, x, hcentre, fun k => congrFun hz1 k⟩
    rw [functionValue_eq, ← hz1] at hf
    exact hf
  · rintro ⟨hf, x, hcentre, hz⟩
    have hz1 : z.1 = fun k => ((labelSpaceCoords x k : 𝒪U) : VFU) := funext hz
    refine ⟨x, spaceCoordinates_inChart _ x, hcentre, ?_, Prod.ext ?_ (Subsingleton.elim _ _)⟩
    · rw [functionValue_eq, ← hz1]
      exact hf
    · exact (nearbyOrigin_integralCoords _ x _).trans hz1.symm

/-- Two labelled objects without `RV` coordinates and with the same elements and labels have the same class. -/
theorem labelledCls_eq {e n : ℕ} {Λ : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e)} (X Y : LabelledVFObject Λ)
    (hX : X.A.rvArity = 0) (hY : Y.A.rvArity = 0) (hn : X.A.vfArity = n) (hm : Y.A.vfArity = n) (L : (Fin n → VFU) → Fin e → RV0U)
    (B : Set (Fin n → VFU)) (hXB : ∀ z, z ∈ X.A.domain.carrier ↔ z.1 ∘ Fin.cast hn.symm ∈ B)
    (hYB : ∀ z, z ∈ Y.A.domain.carrier ↔ z.1 ∘ Fin.cast hm.symm ∈ B)
    (hXL : ∀ z, (X.h z).val = L (z.val.1 ∘ Fin.cast hn.symm)) (hYL : ∀ z, (Y.h z).val = L (z.val.1 ∘ Fin.cast hm.symm)) :
    KLabelledVF.cls X = KLabelledVF.cls Y := by
  obtain ⟨⟨n₁, r₁, D₁, h₁⟩, l₁⟩ := X
  obtain ⟨⟨n₂, r₂, D₂, h₂⟩, l₂⟩ := Y
  obtain rfl : r₁ = 0 := hX
  obtain rfl : r₂ = 0 := hY
  obtain rfl : n₁ = n := hn
  obtain rfl : n₂ = n₁ := hm
  refine KLabelledVF.cls_iso ⟨GammaGroundBijection.ofCarrierEq (Set.ext fun z => (hXB z).trans (hYB z).symm), fun z => Subtype.ext ?_⟩
  exact (hYL _).trans (hXL z).symm

private theorem nearbyTube_labels (j : c.pres.index) (z : ((nearbyTube (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc).piece j).A.domain) :
    (((nearbyTube (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc).piece j).h z).val = fun l => rv 𝕌 (MvPolynomial.aeval z.val.1 (labelPolynomials f c hc j l)) :=
  nearbyTube_label (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc j z

private theorem nearbyTube_piece (j : c.pres.index) : KLabelledVF.cls ((nearbyTube (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc).piece j) =
    KLabelledVF.cls ((tubeOver f c hc id (nearSet f) (nearSet_def f)).piece j) :=
  labelledCls_eq (n := d) _ _ rfl rfl rfl rfl (fun x l => rv 𝕌 (MvPolynomial.aeval x (labelPolynomials f c hc j l)))
    {x | x ∈ nearSet f ∧ ∃ y : (labelSpace d).Points 𝒪U, y.closedImage ∈ centres f c j ∧ ∀ k, x (id k) = ((labelSpaceCoords y k : 𝒪U) : VFU)}
    (nearbyTube_carrier f c hc j) (tubeOver_mem f c hc id (nearSet f) (nearSet_def f) j)
    (nearbyTube_labels f c hc j) (tubeOver_label f c hc id (nearSet f) (nearSet_def f) j)

/-- The nearby tube of `f` is the labelled tube of the condition `rv f(x) = rv t`. -/
theorem cls_nearbyTube : KVF.cls (nearbyTube (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc) =
    KVF.cls (tubeOver f c hc id (nearSet f) (nearSet_def f)) :=
  funext fun j => nearbyTube_piece f c hc j

private theorem thickTube_carrier (m : ℕ+) (j : c.pres.index) (z : Tup (d + 1)) :
    z ∈ ((thickTubeSet (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc m).piece j).A.domain.carrier ↔
      z.1 ∈ thickSet f m ∧ ∃ x : (labelSpace d).Points 𝒪U, x.closedImage ∈ centres f c j ∧
        ∀ k, z.1 (Fin.castSucc k) = ((labelSpaceCoords x k : 𝒪U) : VFU) := by
  refine (thickTubeSet_mem_iff (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc m j z).trans ?_
  constructor
  · rintro ⟨x, hx, hcentre, hw, hf, hz⟩
    have hz1 : z.1 ∘ Fin.castSucc = fun k => ((labelSpaceCoords x k : 𝒪U) : VFU) :=
      (congrArg Prod.fst hz).symm.trans (nearbyOrigin_integralCoords _ x hx)
    refine ⟨⟨hw, ?_⟩, x, hcentre, fun k => congrFun hz1 k⟩
    rw [functionValue_eq, ← hz1] at hf
    exact hf
  · rintro ⟨⟨hw, hf⟩, x, hcentre, hz⟩
    have hz1 : z.1 ∘ Fin.castSucc = fun k => ((labelSpaceCoords x k : 𝒪U) : VFU) := funext hz
    refine ⟨x, spaceCoordinates_inChart _ x, hcentre, hw, ?_, Prod.ext ?_ (Subsingleton.elim _ _)⟩
    · rw [functionValue_eq, ← hz1]
      exact hf
    · exact (nearbyOrigin_integralCoords _ x _).trans hz1.symm

private theorem thickTube_labels (m : ℕ+) (j : c.pres.index) (z : ((thickTubeSet (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc m).piece j).A.domain) :
    (((thickTubeSet (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc m).piece j).h z).val = fun l => rv 𝕌 (MvPolynomial.aeval (z.val.1 ∘ Fin.castSucc) (labelPolynomials f c hc j l)) :=
  thickTubeSet_label (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc m j z

private theorem thickTube_piece (m : ℕ+) (j : c.pres.index) : KLabelledVF.cls ((thickTubeSet (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc m).piece j) =
    KLabelledVF.cls ((tubeOver f c hc Fin.castSucc (thickSet f m) (thickSet_def f m)).piece j) :=
  labelledCls_eq (n := d + 1) _ _ rfl rfl rfl rfl (fun x l => rv 𝕌 (MvPolynomial.aeval (x ∘ Fin.castSucc) (labelPolynomials f c hc j l)))
    {x | x ∈ thickSet f m ∧ ∃ y : (labelSpace d).Points 𝒪U, y.closedImage ∈ centres f c j ∧
      ∀ k, x (Fin.castSucc k) = ((labelSpaceCoords y k : 𝒪U) : VFU)}
    (thickTube_carrier f c hc m j) (tubeOver_mem f c hc Fin.castSucc (thickSet f m) (thickSet_def f m) j)
    (thickTube_labels f c hc m j) (tubeOver_label f c hc Fin.castSucc (thickSet f m) (thickSet_def f m) j)

/-- The thickened cyclic tube of `f` is the labelled tube of the condition `rv f(x) = rv (t w ^ m)`, `w ≠ 0`. -/
theorem cls_thickTube (m : ℕ+) : KVF.cls (thickTubeSet (labelSpace_trivial d) (originCheckFunction f) (spaceCoordinates d) c hc m) =
    KVF.cls (tubeOver f c hc Fin.castSucc (thickSet f m) (thickSet_def f m)) :=
  funext fun j => thickTube_piece f c hc m j

/-- The refined volume of the labelled integral points of an affine space. -/
theorem volLog_flatTube {k : ℕ} (p : Morphism (labelSpace k) (locus f)) (C : Set (labelSpace k).scheme) (hC : Topology.IsConstructible C) :
    Section4.volLog c (KVF.cls (flatTube f c p C hC)) = Section4.CoeffAlg.a Lunit ^ k •
      Section4.RefinedModule.of Lunit (RS.ofK0 _ (K0.constructibleCls ⟨labelSpace k, p⟩ C hC ((labelSpace_trivial k).invariant C))) := by
  rw [flatTube, Section4.volLog_of_boundedOfDegree (n := k)
    (smoothTube_bounded (flatEmbedding k) 1 (fun _ => 0) p c C _ _ hC ((labelSpace_trivial k).invariant C)),
    smoothTube_volB (n := k) (f := flatEmbedding k) (hCinv := (labelSpace_trivial k).invariant C)]

end NearbyTubes

end MotivicDuality.Section8
