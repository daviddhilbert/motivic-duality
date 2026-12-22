import MotivicDualitySection3.AbsoluteTwist
import MotivicDualitySection2.ExternalProducts

/-!
# External products of relative twisted classes (Section 3.1)

An integral point of a product of bases is a pair of integral points, and its residue label is the pair of the residue labels.
Hence `T_S` is compatible with external products.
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

variable {S T W X Y Z : Object} {e e' : ℕ}

theorem trivialAction_prodObj (hS : TrivialAction S) (hT : TrivialAction T) : TrivialAction (prodObj S T) := by
  intro η
  apply Aut.ext
  apply CategoryTheory.Iso.ext
  apply (prodPres S T).hom_ext
  · refine ((prodPres S T).fst.equivariant η).trans ?_
    rw [hS η]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine ((prodPres S T).snd.equivariant η).trans ?_
    rw [hT η]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The coordinates of a point of a label space with given projections. -/
theorem labelSpaceCoords_of_projections {R : Type} [CommRing R] [Algebra ℂ R] (x : (labelSpace (e + e')).Points R)
    (a : (labelSpace e).Points R) (b : (labelSpace e').Points R)
    (ha : x.hom ≫ affineSpaceLeft e e' = a.hom) (hb : x.hom ≫ affineSpaceRight e e' = b.hom) :
    labelSpaceCoords x = Fin.append (labelSpaceCoords a) (labelSpaceCoords b) := by
  let u := labelSpaceCoords x ∘ Fin.castAdd e'
  let v := labelSpaceCoords x ∘ Fin.natAdd e
  have hx : labelSpacePoint (Fin.append u v) = x := by
    rw [← labelSpacePoint_coords x]
    refine congrArg labelSpacePoint (funext fun i => Fin.addCases (fun l => ?_) (fun l => ?_) i)
    · exact Fin.append_left _ _ l
    · exact Fin.append_right _ _ l
  have h1 : labelSpacePoint u = a := Object.Points.ext ((labelSpacePoint_append_left u v).symm.trans
    ((congrArg (fun z : (labelSpace (e + e')).Points R => z.hom ≫ affineSpaceLeft e e') hx).trans ha))
  have h2 : labelSpacePoint v = b := Object.Points.ext ((labelSpacePoint_append_right u v).symm.trans
    ((congrArg (fun z : (labelSpace (e + e')).Points R => z.hom ≫ affineSpaceRight e e') hx).trans hb))
  rw [← h1, ← h2, labelSpaceCoords_point, labelSpaceCoords_point, ← labelSpaceCoords_point (Fin.append u v), hx]

open private prodEmbedding_fst prodEmbedding_snd from MotivicDualitySection2.ResidueChartOps

theorem coords_prodEmbedding (c : ResidueChart S) (d : ResidueChart T) (p : c.pres.index × d.pres.index)
    {R : Type} [CommRing R] [Algebra ℂ R] (y : (prodObj (c.pres.piece p.1) (d.pres.piece p.2)).Points R) :
    labelSpaceCoords (y.map ((c.prod d).emb p)) =
      Fin.append (labelSpaceCoords ((y.map (prodPres _ _).fst).map (c.emb p.1)))
        (labelSpaceCoords ((y.map (prodPres _ _).snd).map (d.emb p.2))) := by
  apply labelSpaceCoords_of_projections
  · exact (Category.assoc _ _ _).trans ((congrArg (y.hom ≫ ·) (prodEmbedding_fst c d p)).trans
      (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (y.hom ≫ ·) (prodEmbedding_snd c d p)).trans
      (Category.assoc _ _ _).symm)

/-- The label of a point of a product of bases is the pair of the labels of its projections. -/
theorem isLabel_prod_iff (c : ResidueChart S) (d : ResidueChart T) (p : c.pres.index × d.pres.index)
    (w : (prodObj S T).Points 𝒪U) (τ : Fin (c.dim p.1 + d.dim p.2) → RV0U) :
    IsLabel (c.prod d) p w τ ↔ IsLabel c p.1 (w.map (prodPres S T).fst) (τ ∘ Fin.castAdd (d.dim p.2)) ∧
      IsLabel d p.2 (w.map (prodPres S T).snd) (τ ∘ Fin.natAdd (c.dim p.1)) := by
  constructor
  · rintro ⟨y, hy, hτ⟩
    replace hτ : τ = Fin.append (resRV _) (resRV _) :=
      hτ.trans ((congrArg resRV (coords_prodEmbedding c d p y)).trans (resRV_append _ _))
    refine ⟨⟨y.map (prodPres _ _).fst, ?_, ?_⟩, ⟨y.map (prodPres _ _).snd, ?_, ?_⟩⟩
    · rw [reduceLocalPoint_map, ← hy]
      exact (map_fst_point (prodPres S T) (prodPres _ _) _ _ y).symm
    · rw [hτ]
      exact funext (Fin.append_left _ _)
    · rw [reduceLocalPoint_map, ← hy]
      exact (map_snd_point (prodPres S T) (prodPres _ _) _ _ y).symm
    · rw [hτ]
      exact funext (Fin.append_right _ _)
  · rintro ⟨⟨y₁, hy₁, h₁⟩, ⟨y₂, hy₂, h₂⟩⟩
    obtain ⟨y, ⟨rfl, rfl⟩, -⟩ := existsUnique_productPoint (prodPres (c.pres.piece p.1) (d.pres.piece p.2)) y₁ y₂
    have hy : y.map (prodMap (c.pres.inclusion p.1) (d.pres.inclusion p.2)) = reduceLocalPoint w :=
      (existsUnique_productPoint (prodPres S T) ((reduceLocalPoint w).map (prodPres S T).fst)
        ((reduceLocalPoint w).map (prodPres S T).snd)).unique
        ⟨(map_fst_point (prodPres S T) (prodPres _ _) _ _ y).trans (hy₁.trans (reduceLocalPoint_map _ _)),
          (map_snd_point (prodPres S T) (prodPres _ _) _ _ y).trans (hy₂.trans (reduceLocalPoint_map _ _))⟩ ⟨rfl, rfl⟩
    refine ⟨y, hy, ?_⟩
    · refine Eq.trans ?_ ((congrArg resRV (coords_prodEmbedding c d p y)).trans (resRV_append _ _)).symm
      funext i
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · exact (congrFun h₁ l).trans (Fin.append_left _ _ l).symm
      · exact (congrFun h₂ l).trans (Fin.append_right _ _ l).symm

theorem mem_basePoints_prod_iff (c : ResidueChart S) (d : ResidueChart T) (p : c.pres.index × d.pres.index)
    (x : (prodObj S T).Points VFU) (τ : Fin (c.dim p.1 + d.dim p.2) → RV0U) :
    (x, τ) ∈ basePoints (c.prod d) p ↔
      (x.map (prodPres S T).fst, τ ∘ Fin.castAdd (d.dim p.2)) ∈ basePoints c p.1 ∧
      (x.map (prodPres S T).snd, τ ∘ Fin.natAdd (c.dim p.1)) ∈ basePoints d p.2 := by
  constructor
  · rintro ⟨w, hw, h⟩
    replace hw : w.baseChange ambientIntegralInclusion = x := hw
    obtain ⟨h1, h2⟩ := (isLabel_prod_iff c d p w τ).mp h
    refine ⟨⟨_, ?_, h1⟩, ⟨_, ?_, h2⟩⟩ <;> rw [Object.Points.map_baseChange, hw]
  · rintro ⟨⟨w₁, hw₁, h1⟩, ⟨w₂, hw₂, h2⟩⟩
    replace hw₁ : w₁.baseChange ambientIntegralInclusion = x.map (prodPres S T).fst := hw₁
    replace hw₂ : w₂.baseChange ambientIntegralInclusion = x.map (prodPres S T).snd := hw₂
    obtain ⟨w, ⟨rfl, rfl⟩, -⟩ := existsUnique_productPoint (prodPres S T) w₁ w₂
    refine ⟨w, ?_, (isLabel_prod_iff c d p w τ).mpr ⟨h1, h2⟩⟩
    refine (existsUnique_productPoint (prodPres S T) (x.map (prodPres S T).fst) (x.map (prodPres S T).snd)).unique
      ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · rw [← hw₁, Object.Points.map_baseChange]
    · rw [← hw₂, Object.Points.map_baseChange]

open private vfCastHom chartProductLabels chartProduct_apply from MotivicDualitySection2.BaseClasses

private theorem vfCastHom_twisted {Λ Λ' : Labels e} (h : Λ = Λ') (A : TwistedSet Y Λ) (B : TwistedSet Y Λ')
    (hg : A.graph = B.graph) : vfCastHom h A.cls = B.cls := by
  subst h
  rw [TwistedSet.ext hg]
  rfl

/-- `T_S` is compatible with external products, labels included. -/
theorem relTwist_extProd (hS : TrivialAction S) (hT : TrivialAction T) (hST : TrivialAction (prodObj S T))
    (c : ResidueChart S) (d : ResidueChart T) (x : K0 S) (y : K0 T) :
    relTwist hST (c.prod d) (K0.extProd S T x y) = KVF.prod c d (relTwist hS c x) (relTwist hT d y) := by
  have h : (K0.extProd S T).compr₂ (relTwist hST (c.prod d)) =
      ((KVF.prod c d).compl₂ (relTwist hT d)).comp (relTwist hS c) := by
    refine K0.hom_ext fun X => K0.hom_ext fun Y => funext fun p => ?_
    change relTwist hST (c.prod d) (K0.extProd S T (K0.cls X) (K0.cls Y)) p =
      KVF.prod c d (relTwist hS c (K0.cls X)) (relTwist hT d (K0.cls Y)) p
    rw [chartProduct_apply, K0.extProd_cls, relTwist_cls, relTwist_cls, relTwist_cls,
      ← TwistedSet.cls_prod (prodPres X.source Y.source)]
    symm
    apply vfCastHom_twisted
    ext ⟨z, τ⟩
    refine Iff.trans ?_ (mem_basePoints_prod_iff c d p (z.map (prodMap X.map Y.map)) τ).symm
    rw [show (z.map (prodMap X.map Y.map)).map (prodPres S T).fst = _ from
        map_fst_point (prodPres S T) (prodPres X.source Y.source) X.map Y.map z,
      show (z.map (prodMap X.map Y.map)).map (prodPres S T).snd = _ from
        map_snd_point (prodPres S T) (prodPres X.source Y.source) X.map Y.map z]
    rfl
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

end MotivicDuality.Section3
