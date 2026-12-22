import MotivicDualitySection3.Frames
import MotivicDualitySection2.BaseClasses
import FubiniTheorems.Decomposition.AffineVarietyEmbeddings
import FubiniTheorems.Decomposition.FiniteAffineVarietyPresentations

/-!
# Twisted sets and their labelled classes (Section 3.1)

A twisted set over a variety `Y` is a set of points of `Y` with labels in the leading-term sort which is definable in the
framed coordinates of every affine chart. Its class in the Grothendieck group of labelled valued field objects is the sum of
the classes over a finite family of affine charts covering each point once. The class does not depend on the family, on the
embeddings of the charts, or on their weights.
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

variable {X Y Z U V : Object} {n m e : ℕ} {q : Fin n → ℚ} {r : Fin m → ℚ}

/-- Sets of points of `Y` with values in the ambient field, together with leading-term coordinates. -/
abbrev PointSet (Y : Object) (e : ℕ) : Type := Set (Y.Points VFU × (Fin e → RV0U))

/-- The preimage of a set of labelled points under a morphism. -/
def pull (u : Morphism X Y) (T : PointSet Y e) : PointSet X e := {p | (p.1.map u, p.2) ∈ T}

@[simp] theorem mem_pull (u : Morphism X Y) (T : PointSet Y e) (x : X.Points VFU) (ρ : Fin e → RV0U) :
    (x, ρ) ∈ pull u T ↔ (x.map u, ρ) ∈ T := Iff.rfl

theorem pull_pull (u : Morphism X Y) (v : Morphism Y Z) (T : PointSet Z e) :
    pull u (pull v T) = pull (v.comp u) T := by
  ext ⟨x, ρ⟩
  simp only [mem_pull, Object.Points.map_comp]

/-- An affine variety over `Y`, equivariantly embedded in an affine space with rational weights. -/
structure Chart (Y : Object) where
  /-- The affine variety. -/
  U : Object
  /-- Its map to `Y`. -/
  u : Morphism U Y
  /-- The number of coordinates. -/
  n : ℕ
  /-- The weights. -/
  q : Fin n → ℚ
  /-- The embedding. -/
  f : Morphism U (rationalAffineObject q)
  closed : IsClosedImmersion f.hom

attribute [instance] Chart.closed

namespace Chart

/-- The framed coordinates of the points of a set in a chart. -/
def set (c : Chart Y) (T : PointSet Y e) : Set (Mix c.n e) := framed c.f (pull c.u T)

/-- Composition of a chart with a morphism. -/
def map (c : Chart X) (φ : Morphism X Y) : Chart Y := ⟨c.U, φ.comp c.u, c.n, c.q, c.f, c.closed⟩

theorem set_map (c : Chart X) (φ : Morphism X Y) (T : PointSet Y e) :
    (c.map φ).set T = c.set (pull φ T) := by
  unfold set
  rw [pull_pull]
  rfl

/-- A closed embedding of an affine variety is a chart of the variety itself. -/
def ofEmbedding (f : Morphism U (rationalAffineObject q)) [h : IsClosedImmersion f.hom] : Chart U :=
  ⟨U, Morphism.id U, n, q, f, h⟩

theorem isAffine (c : Chart Y) : IsAffine c.U.scheme := by
  have : IsAffine (rationalAffineObject c.q).scheme := by
    change IsAffine (Spec _)
    infer_instance
  exact isAffine_of_isAffineHom c.f.hom

end Chart

/-- A chart over the fibre product of two charts. -/
structure IsCommon (c d w : Chart Y) (a : Morphism w.U c.U) (b : Morphism w.U d.U) : Prop where
  left : ∀ x : w.U.Points VFU, (x.map a).map c.u = x.map w.u
  right : ∀ x : w.U.Points VFU, (x.map b).map d.u = x.map w.u
  unique : ∀ (x : c.U.Points VFU) (y : d.U.Points VFU), x.map c.u = y.map d.u →
    ∃! z : w.U.Points VFU, z.map a = x ∧ z.map b = y

theorem IsCommon.symm {c d w : Chart Y} {a : Morphism w.U c.U} {b : Morphism w.U d.U}
    (h : IsCommon c d w a b) : IsCommon d c w b a :=
  ⟨h.right, h.left, fun y x hyx => by
    obtain ⟨z, hz, hu⟩ := h.unique x y hyx.symm
    exact ⟨z, hz.symm, fun z' hz' => hu z' hz'.symm⟩⟩

theorem exists_isCommon (c d : Chart Y) :
    ∃ (w : Chart Y) (a : Morphism w.U c.U) (b : Morphism w.U d.U), IsCommon c d w a b := by
  have := c.isAffine
  have := d.isAffine
  have := isAffine_pullbackObject c.u d.u
  obtain ⟨n, q, f, hf⟩ := affine_variety_diagonal_closed_embedding (pullbackObject c.u d.u)
  refine ⟨⟨pullbackObject c.u d.u, c.u.comp (pullbackFst c.u d.u), n, q, f, hf⟩, pullbackFst c.u d.u,
    pullbackSnd c.u d.u, fun x => Object.Points.map_comp _ _ _, fun x => ?_,
    fun x y h => existsUnique_pullbackPoint c.u d.u x y h⟩
  rw [Object.Points.map_comp]
  exact congrArg x.map (morphism_ext (pullback_comm c.u d.u).symm)

/-- A set of labelled points is tame when it is definable in the framed coordinates of every affine chart. -/
def IsTame (T : PointSet Y e) : Prop := ∀ c : Chart Y, GDef (c.set T)

theorem IsTame.pull {T : PointSet Y e} (hT : IsTame T) (φ : Morphism X Y) : IsTame (pull φ T) :=
  fun c => (c.set_map φ T) ▸ hT (c.map φ)

theorem framed_iUnion {ι : Type} (f : Morphism U (rationalAffineObject q)) (T : ι → PointSet U e) :
    framed f (⋃ i, T i) = ⋃ i, framed f (T i) := by
  ext z
  simp only [framed, Set.mem_iUnion]
  constructor
  · rintro ⟨p, hp, hz⟩
    obtain ⟨i, hi⟩ := hp
    exact ⟨i, p, hi, hz⟩
  · rintro ⟨i, p, hp, hz⟩
    exact ⟨p, ⟨i, hp⟩, hz⟩

theorem isTame_univ : IsTame (Set.univ : PointSet Y e) := fun c => framed_univ_definable c.f

/-- Tameness can be checked on finitely many affine charts whose images contain the set. -/
theorem isTame_of_cover {ι : Type} [Finite ι] (c : ι → Chart Y) (T : PointSet Y e)
    (hc : ∀ x ρ, (x, ρ) ∈ T → ∃ i, ∃ y : (c i).U.Points VFU, y.map (c i).u = x)
    (h : ∀ i, GDef ((c i).set T)) : IsTame T := by
  intro d
  choose w a b hw using fun i => exists_isCommon (c i) d
  have h1 (i : ι) : GDef (framed d.f
      {p : d.U.Points VFU × (Fin e → RV0U) | ∃ x, (x, p.2) ∈ pull (a i) (pull (c i).u T) ∧ x.map (b i) = p.1}) :=
    framed_image (w i).f d.f (b i) (framed_pullback (w i).f (c i).f (a i) (h i))
  refine (GammaGroundDefinable.iUnion h1).congr fun z => ?_
  rw [← framed_iUnion]
  have he : (⋃ i, {p : d.U.Points VFU × (Fin e → RV0U) |
      ∃ x, (x, p.2) ∈ pull (a i) (pull (c i).u T) ∧ x.map (b i) = p.1}) = pull d.u T := by
    ext ⟨x, ρ⟩
    constructor
    · intro hx
      obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      change ((y.map (b i)).map d.u, ρ) ∈ T
      rw [(hw i).right y, ← (hw i).left y]
      exact hy
    · intro hx
      obtain ⟨i, y, hy⟩ := hc _ _ hx
      obtain ⟨v, ⟨hv1, hv2⟩, _⟩ := (hw i).unique y x hy
      refine Set.mem_iUnion.mpr ⟨i, v, ?_, hv2⟩
      change ((v.map (a i)).map (c i).u, ρ) ∈ T
      rw [hv1, hy]
      exact hx
  rw [he]
  exact Iff.rfl

section Objects

variable {Λ : Labels e}

/-- The labelled object of a definable set of labelled points of an embedded affine variety. -/
def graphObj (Λ : Labels e) (f : Morphism U (rationalAffineObject q)) [IsClosedImmersion f.hom] (T : PointSet U e)
    (hd : GDef (framed f T)) (hf : ∀ x ρ σ, (x, ρ) ∈ T → (x, σ) ∈ T → ρ = σ)
    (hl : ∀ x ρ, (x, ρ) ∈ T → ρ ∈ Λ.carrier) : LabelledVFObject Λ where
  A :=
    { vfArity := n
      rvArity := e
      domain := ⟨framed f T, hd⟩
      finite := fun a => Set.Subsingleton.finite (by
        rintro ρ ⟨⟨x, ρ'⟩, hx, hρ⟩ σ ⟨⟨y, σ'⟩, hy, hσ⟩
        obtain rfl : ρ = ρ' := congrArg Prod.snd hρ
        obtain rfl : σ = σ' := congrArg Prod.snd hσ
        obtain rfl : x = y := frame_injective f ((congrArg Prod.fst hρ).symm.trans (congrArg Prod.fst hσ))
        exact hf x ρ σ hx hy) }
  h := GammaGroundMap.ofGlobal _ Λ (universalProductSnd (rawVFSpace (M := 𝕌) n) (rawRVSpace e) S_base.real)
    (by
      rintro ⟨_, ⟨x, ρ⟩, hx, rfl⟩
      exact hl x ρ hx)

/-- Projection to some of the valued field coordinates, as an isomorphism of labelled objects. -/
private theorem cls_eq_of_projection {A B : LabelledVFObject Λ} {n m : ℕ}
    (DA : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n e))
    (DB : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) m e))
    (hfa hfb) (hla : ∀ z : DA, (z.val : Mix n e).2 ∈ Λ.carrier) (hlb : ∀ z : DB, (z.val : Mix m e).2 ∈ Λ.carrier)
    (hA : A = ⟨⟨n, e, DA, hfa⟩, GammaGroundMap.ofGlobal _ Λ
      (universalProductSnd (rawVFSpace (M := 𝕌) n) (rawRVSpace e) S_base.real) hla⟩)
    (hB : B = ⟨⟨m, e, DB, hfb⟩, GammaGroundMap.ofGlobal _ Λ
      (universalProductSnd (rawVFSpace (M := 𝕌) m) (rawRVSpace e) S_base.real) hlb⟩)
    (j : Fin m → Fin n) (h : ∀ z ∈ DA.carrier, (((z : Mix n e).1 ∘ j, z.2) : Mix m e) ∈ DB.carrier)
    (hb : ∀ w ∈ DB.carrier, ∃! z, z ∈ DA.carrier ∧ (((z : Mix n e).1 ∘ j, z.2) : Mix m e) = w) :
    KLabelledVF.cls A = KLabelledVF.cls B := by
  subst hA hB
  let g : GammaGroundMap DA DB := GammaGroundMap.ofGlobal DA DB (universalMixedCoordinateMap S_base.real j id)
    (fun a => h a.val a.property)
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      obtain ⟨z, _, hz⟩ := hb _ (g b).property
      apply Subtype.ext
      exact (hz a.val ⟨a.property, congrArg Subtype.val hab⟩).trans (hz b.val ⟨b.property, rfl⟩).symm
    · intro w
      obtain ⟨z, ⟨hz, he⟩, _⟩ := hb w.val w.property
      exact ⟨⟨z, hz⟩, Subtype.ext he⟩
  exact KLabelledVF.cls_iso ⟨⟨g, hg⟩, fun x => Subtype.ext rfl⟩

/-- A morphism that is bijective on two sets of labelled points identifies their classes. -/
theorem cls_graphObj_congr (f : Morphism U (rationalAffineObject q)) (g : Morphism V (rationalAffineObject r))
    [IsClosedImmersion f.hom] [IsClosedImmersion g.hom] (h : Morphism U V)
    {T : PointSet U e} {T' : PointSet V e} (hd hf hl hd' hf' hl')
    (hT : ∀ x ρ, (x, ρ) ∈ T → (x.map h, ρ) ∈ T')
    (hb : ∀ y ρ, (y, ρ) ∈ T' → ∃! x, (x, ρ) ∈ T ∧ x.map h = y) :
    KLabelledVF.cls (graphObj Λ f T hd hf hl) = KLabelledVF.cls (graphObj Λ g T' hd' hf' hl') := by
  have := pair_closedImmersion f (g.comp h)
  have hd'' : GDef (framed (rationalAffinePair q r f (g.comp h)) T) := by
    have h0 := framed_pullback (rationalAffinePair q r f (g.comp h)) f (Morphism.id U) hd
    have he : {p : U.Points VFU × (Fin e → RV0U) | (p.1.map (Morphism.id U), p.2) ∈ T} = T := by
      ext p
      change (p.1.map (Morphism.id U), p.2) ∈ T ↔ p ∈ T
      rw [Object.Points.map_id]
    rwa [he] at h0
  trans KLabelledVF.cls (graphObj Λ (rationalAffinePair q r f (g.comp h)) T hd'' hf hl)
  · symm
    refine cls_eq_of_projection _ _ _ _ _ _ rfl rfl (Fin.castAdd m) ?_ ?_
    · rintro _ ⟨⟨x, ρ⟩, hx, rfl⟩
      exact ⟨(x, ρ), hx, Prod.ext (by rw [frame_pair]; exact append_comp_left _ _) rfl⟩
    · rintro _ ⟨⟨x, ρ⟩, hx, rfl⟩
      refine ⟨(frame (rationalAffinePair q r f (g.comp h)) x, ρ), ⟨⟨(x, ρ), hx, rfl⟩,
        Prod.ext (by rw [frame_pair]; exact append_comp_left _ _) rfl⟩, ?_⟩
      rintro _ ⟨⟨⟨y, σ⟩, hy, rfl⟩, he⟩
      have h1 : frame (rationalAffinePair q r f (g.comp h)) y ∘ Fin.castAdd m = frame f x := congrArg Prod.fst he
      rw [frame_pair, append_comp_left] at h1
      obtain rfl : y = x := frame_injective f h1
      obtain rfl : σ = ρ := congrArg Prod.snd he
      rfl
  · refine cls_eq_of_projection _ _ _ _ _ _ rfl rfl (Fin.natAdd n) ?_ ?_
    · rintro _ ⟨⟨x, ρ⟩, hx, rfl⟩
      exact ⟨(x.map h, ρ), hT x ρ hx, Prod.ext (by rw [frame_pair]; exact append_comp_right _ _) rfl⟩
    · rintro _ ⟨⟨y, ρ⟩, hy, rfl⟩
      obtain ⟨x, ⟨hx, rfl⟩, hu⟩ := hb y ρ hy
      refine ⟨(frame (rationalAffinePair q r f (g.comp h)) x, ρ), ⟨⟨(x, ρ), hx, rfl⟩,
        Prod.ext (by rw [frame_pair]; exact append_comp_right _ _) rfl⟩, ?_⟩
      rintro _ ⟨⟨⟨z, σ⟩, hz, rfl⟩, he⟩
      have h1 : frame (rationalAffinePair q r f (g.comp h)) z ∘ Fin.natAdd n = frame g (x.map h) :=
        congrArg Prod.fst he
      rw [frame_pair, append_comp_right] at h1
      have h2 : z.map h = x.map h := frame_injective g h1
      obtain rfl : σ = ρ := congrArg Prod.snd he
      obtain rfl := hu z ⟨hz, h2⟩
      rfl

/-- Finite additivity of the class of a set of labelled points. -/
theorem cls_graphObj_partition {ι : Type} [Fintype ι] (f : Morphism U (rationalAffineObject q)) [IsClosedImmersion f.hom]
    {T : PointSet U e} {P : ι → PointSet U e} (hd hf hl) (hd' : ∀ i, GDef (framed f (P i)))
    (hf' : ∀ i, ∀ x ρ σ, (x, ρ) ∈ P i → (x, σ) ∈ P i → ρ = σ) (hl' : ∀ i, ∀ x ρ, (x, ρ) ∈ P i → ρ ∈ Λ.carrier)
    (hsub : ∀ i, P i ⊆ T) (hP : ∀ p ∈ T, ∃! i, p ∈ P i) :
    KLabelledVF.cls (graphObj Λ f T hd hf hl) = ∑ i, KLabelledVF.cls (graphObj Λ f (P i) (hd' i) (hf' i) (hl' i)) := by
  have hs (i : ι) : framed f (P i) ⊆ framed f T := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hsub i hp, rfl⟩
  rw [KLabelledVF.cls_partition (graphObj Λ f T hd hf hl) (fun i => ⟨framed f (P i), hd' i⟩) hs]
  · exact Finset.sum_congr rfl fun i _ => KLabelledVF.cls_iso ⟨GammaGroundBijection.id _, fun _ => rfl⟩
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨x, ρ⟩, hx, rfl⟩ hz
    have hz' : (x, ρ) ∈ P j := (mem_framed_iff f (P j) x ρ).mp hz
    exact hij ((hP _ (hsub i hx)).unique hx hz')
  · ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      exact hs i hi
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, hi, _⟩ := hP p hp
      exact Set.mem_iUnion.mpr ⟨i, p, hi, rfl⟩

theorem cls_graphObj_eq (f : Morphism U (rationalAffineObject q)) [IsClosedImmersion f.hom]
    {T T' : PointSet U e} (hd hf hl hd' hf' hl') (h : T = T') :
    KLabelledVF.cls (graphObj Λ f T hd hf hl) = KLabelledVF.cls (graphObj Λ f T' hd' hf' hl') := by
  subst h
  rfl

end Objects

/-- A set of points of `Y` with labels in `Λ`, definable in framed coordinates. -/
structure TwistedSet (Y : Object) {e : ℕ} (Λ : Labels e) where
  /-- The graph of the label map. -/
  graph : PointSet Y e
  functional : ∀ x ρ σ, (x, ρ) ∈ graph → (x, σ) ∈ graph → ρ = σ
  mem_label : ∀ x ρ, (x, ρ) ∈ graph → ρ ∈ Λ.carrier
  tame : IsTame graph

namespace TwistedSet

variable {Λ : Labels e}

@[ext] theorem ext {T T' : TwistedSet Y Λ} (h : T.graph = T'.graph) : T = T' := by
  cases T; cases T'; cases h; rfl

/-- The preimage of a twisted set under a morphism. -/
def pullback (T : TwistedSet Y Λ) (φ : Morphism X Y) : TwistedSet X Λ where
  graph := pull φ T.graph
  functional _ ρ σ := T.functional _ ρ σ
  mem_label _ ρ := T.mem_label _ ρ
  tame := T.tame.pull φ

@[simp] theorem mem_pullback (T : TwistedSet Y Λ) (φ : Morphism X Y) (x ρ) :
    (x, ρ) ∈ (T.pullback φ).graph ↔ (x.map φ, ρ) ∈ T.graph := Iff.rfl

/-- The labelled object of a twisted set in a chart. -/
def obj (T : TwistedSet Y Λ) (c : Chart Y) : LabelledVFObject Λ :=
  graphObj Λ c.f (pull c.u T.graph) (T.tame c) (T.pullback c.u).functional (T.pullback c.u).mem_label

/-- A family of charts covers a twisted set when every point of the set comes from exactly one point of one chart. -/
def Covers {ι : Type} (c : ι → Chart Y) (T : TwistedSet Y Λ) : Prop :=
  ∀ x ρ, (x, ρ) ∈ T.graph → ∃! p : Σ i, (c i).U.Points VFU, p.2.map (c p.1).u = x

private theorem cls_obj_refine (T : TwistedSet Y Λ) {κ : Type} [Fintype κ] (c : Chart Y) (d : κ → Chart Y)
    (hd : Covers d T) (w : κ → Chart Y) (a : ∀ k, Morphism (w k).U c.U) (b : ∀ k, Morphism (w k).U (d k).U)
    (hw : ∀ k, IsCommon c (d k) (w k) (a k) (b k)) :
    KLabelledVF.cls (T.obj c) = ∑ k, KLabelledVF.cls (T.obj (w k)) := by
  let P (k : κ) : PointSet c.U e := {p | ∃ x, (x, p.2) ∈ pull (w k).u T.graph ∧ x.map (a k) = p.1}
  have hsub (k : κ) : P k ⊆ pull c.u T.graph := by
    rintro ⟨_, ρ⟩ ⟨x, hx, rfl⟩
    change ((x.map (a k)).map c.u, ρ) ∈ T.graph
    rw [(hw k).left]
    exact hx
  have hP (k : κ) : GDef (framed c.f (P k)) := framed_image (w k).f c.f (a k) (T.tame (w k))
  refine (cls_graphObj_partition c.f (P := P) _ _ _ hP
    (fun k x ρ σ h h' => (T.pullback c.u).functional x ρ σ (hsub k h) (hsub k h'))
    (fun k x ρ h => (T.pullback c.u).mem_label x ρ (hsub k h)) hsub ?_).trans ?_
  · rintro ⟨x, ρ⟩ hx
    obtain ⟨⟨k, y⟩, hy, hu⟩ := hd _ _ hx
    obtain ⟨z, ⟨hz1, hz2⟩, _⟩ := (hw k).unique x y hy.symm
    refine ⟨k, ⟨z, ?_, hz1⟩, ?_⟩
    · change (z.map (w k).u, ρ) ∈ T.graph
      rw [← (hw k).left, hz1]
      exact hx
    · rintro k' ⟨z', _, hz'⟩
      have := hu ⟨k', z'.map (b k')⟩ (by
        change (z'.map (b k')).map (d k').u = x.map c.u
        rw [(hw k').right, ← (hw k').left, hz'])
      exact congrArg Sigma.fst this
  · refine Finset.sum_congr rfl fun k _ => (cls_graphObj_congr (w k).f c.f (a k) _ _ _ _ _ _ ?_ ?_).symm
    · exact fun x ρ hx => ⟨x, hx, rfl⟩
    · rintro y ρ ⟨x, hx, rfl⟩
      refine ⟨x, ⟨hx, rfl⟩, ?_⟩
      rintro z ⟨hz, hzx⟩
      have hc := hd _ _ hx
      have h1 : (z.map (b k)).map (d k).u = x.map (w k).u := by
        rw [(hw k).right, ← (hw k).left, hzx, (hw k).left]
      have h2 : z.map (b k) = x.map (b k) := by
        have := hc.unique (y₁ := ⟨k, z.map (b k)⟩) (y₂ := ⟨k, x.map (b k)⟩) h1 ((hw k).right x)
        exact eq_of_heq (Sigma.mk.inj this).2
      exact ((hw k).unique (x.map (a k)) (x.map (b k)) (((hw k).left x).trans ((hw k).right x).symm)).unique
        ⟨hzx, h2⟩ ⟨rfl, rfl⟩

/-- The sum of the classes over a covering family of charts does not depend on the family. -/
theorem sum_cls_obj_eq (T : TwistedSet Y Λ) {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → Chart Y) (d : κ → Chart Y)
    (hc : Covers c T) (hd : Covers d T) :
    ∑ i, KLabelledVF.cls (T.obj (c i)) = ∑ k, KLabelledVF.cls (T.obj (d k)) := by
  choose w a b hw using fun i k => exists_isCommon (c i) (d k)
  rw [Finset.sum_congr rfl fun i _ => cls_obj_refine T (c i) d hd (w i) (a i) (b i) (hw i), Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ =>
    (cls_obj_refine T (d k) c hc (fun i => w i k) (fun i => b i k) (fun i => a i k) (fun i => (hw i k).symm)).symm

end TwistedSet

/-- A variety is covered by finitely many affine charts, each point lying in exactly one. -/
theorem exists_charts (Y : Object) : ∃ (N : ℕ) (c : Fin N → Chart Y),
    (∀ i, IsImmersion (c i).u.hom) ∧ ∀ x : Y.Points VFU, ∃! p : Σ i, (c i).U.Points VFU, p.2.map (c p.1).u = x := by
  obtain ⟨P⟩ := finite_affine_variety_presentation Y
  have := P.presentation.finite
  have := P.affine
  have := P.presentation.immersion
  choose n q f hf using fun i => affine_variety_diagonal_closed_embedding (P.presentation.piece i)
  let ε := Fintype.equivFin P.presentation.index
  refine ⟨Fintype.card P.presentation.index, fun k => ⟨_, P.presentation.inclusion (ε.symm k), _, _, f _, hf _⟩,
    fun k => P.presentation.immersion _, fun x => ?_⟩
  obtain ⟨i, hi, hu⟩ := (P.presentation.partition x.closedImage).mp trivial
  obtain ⟨i, rfl⟩ := ε.symm.surjective i
  obtain ⟨y, hy, hyu⟩ := existsUnique_lift_immersion (P.presentation.inclusion (ε.symm i)) x hi
  refine ⟨⟨i, y⟩, hy, ?_⟩
  rintro ⟨j, z⟩ hz
  have hj : ε.symm j = ε.symm i := hu _ (by
    rw [← (hz : z.map _ = x)]
    exact ⟨_, rfl⟩)
  obtain rfl := ε.symm.injective hj
  obtain rfl := hyu z hz
  rfl

/-- The number of charts of a chosen affine presentation. -/
def chartCount (Y : Object) : ℕ := (exists_charts Y).choose

/-- The charts of a chosen affine presentation. -/
def stdChart (Y : Object) : Fin (chartCount Y) → Chart Y := (exists_charts Y).choose_spec.choose

theorem stdChart_unique (x : Y.Points VFU) :
    ∃! p : Σ i, (stdChart Y i).U.Points VFU, p.2.map (stdChart Y p.1).u = x :=
  (exists_charts Y).choose_spec.choose_spec.2 x

namespace TwistedSet

variable {Λ : Labels e}

theorem covers_stdChart (T : TwistedSet Y Λ) : Covers (stdChart Y) T := fun x _ _ => stdChart_unique x

/-- The class of a twisted set. -/
def cls (T : TwistedSet Y Λ) : KLabelledVF Λ := ∑ i, KLabelledVF.cls (T.obj (stdChart Y i))

/-- The class is computed by every covering family of embedded affine charts. -/
theorem cls_eq_sum (T : TwistedSet Y Λ) {ι : Type} [Fintype ι] (c : ι → Chart Y) (hc : Covers c T) :
    T.cls = ∑ i, KLabelledVF.cls (T.obj (c i)) :=
  T.sum_cls_obj_eq _ c T.covers_stdChart hc

/-- A finite family of morphisms covering each point of a twisted set once gives an additive decomposition. -/
theorem cls_eq_sum_pullback (T : TwistedSet Y Λ) {ι : Type} [Fintype ι] {X : ι → Object}
    (φ : ∀ i, Morphism (X i) Y)
    (h : ∀ x ρ, (x, ρ) ∈ T.graph → ∃! p : Σ i, (X i).Points VFU, p.2.map (φ p.1) = x) :
    T.cls = ∑ i, (T.pullback (φ i)).cls := by
  rw [T.cls_eq_sum (ι := Σ i, Fin (chartCount (X i))) (fun p => (stdChart (X p.1) p.2).map (φ p.1)), Fintype.sum_sigma]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    exact cls_graphObj_eq _ _ _ _ _ _ _ (pull_pull _ _ _).symm
  · intro x ρ hx
    obtain ⟨⟨i, y⟩, hy, hu⟩ := h x ρ hx
    obtain ⟨⟨k, z⟩, hz, hv⟩ := stdChart_unique y
    refine ⟨⟨⟨i, k⟩, z⟩, ?_, ?_⟩
    · change z.map ((φ i).comp (stdChart (X i) k).u) = x
      rw [← Object.Points.map_comp]
      exact (congrArg (Object.Points.map · (φ i)) hz).trans hy
    · rintro ⟨⟨j, l⟩, w⟩ hw
      have hw' : (w.map (stdChart (X j) l).u).map (φ j) = x := (Object.Points.map_comp _ _ _).trans hw
      cases hu ⟨j, w.map (stdChart (X j) l).u⟩ hw'
      cases hv ⟨l, w⟩ rfl
      rfl

/-- The class of a preimage under a morphism that is bijective over a twisted set. -/
theorem cls_pullback_of_bijective (T : TwistedSet Y Λ) (φ : Morphism X Y)
    (h : ∀ x ρ, (x, ρ) ∈ T.graph → ∃! y : X.Points VFU, y.map φ = x) : (T.pullback φ).cls = T.cls := by
  refine (((T.cls_eq_sum_pullback (ι := Unit) (fun _ => φ)) fun x ρ hx => ?_).trans (by simp)).symm
  obtain ⟨y, hy, hu⟩ := h x ρ hx
  exact ⟨⟨(), y⟩, hy, fun ⟨_, z⟩ hz => by rw [hu z hz]⟩

/-- Finite additivity. -/
theorem cls_partition (T : TwistedSet Y Λ) {ι : Type} [Fintype ι] (P : ι → TwistedSet Y Λ)
    (hsub : ∀ i, (P i).graph ⊆ T.graph) (hP : ∀ p ∈ T.graph, ∃! i, p ∈ (P i).graph) :
    T.cls = ∑ i, (P i).cls := by
  unfold cls
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => cls_graphObj_partition _ _ _ _ (fun i => (P i).tame _)
    (fun i => ((P i).pullback _).functional) (fun i => ((P i).pullback _).mem_label)
    (fun i p hp => hsub i hp) (fun p hp => hP _ hp)

theorem cls_eq_zero (T : TwistedSet Y Λ) (h : T.graph = ∅) : T.cls = 0 := by
  refine Finset.sum_eq_zero fun i _ => KLabelledVF.cls_eq_zero_of_carrier_empty _ ?_
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro _ ⟨p, hp, _⟩
  have : (p.1.map (stdChart Y i).u, p.2) ∈ T.graph := hp
  rw [h] at this
  exact this

end TwistedSet

end MotivicDuality.Section3
