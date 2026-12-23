import MotivicDualitySection3.UniformizerPowers
import MotivicDualitySection3.FieldPoints
import FubiniTheorems.Decomposition.RationalAffinePairMaps
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundFiniteUnions

/-!
# Framed coordinates of twisted points (Section 3.1)

For an equivariant closed embedding of `Y` in an affine space with rational weights, the twisted points are the
points of `Y` whose coordinates are multiplied by the corresponding powers of `t`. The set of framed coordinates does
not depend on the level and the integral weights that represent the given rational weights. Equivariant morphisms are
definable in framed coordinates.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal (rational_tuple_common_level)
open DiamondIntegral.Section8.Closed (ambient)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4

variable {X Y U V : Object} {n m e : ℕ} {q : Fin n → ℚ} {r : Fin m → ℚ}

/-- Points of the mixed space with `n` valued field coordinates and `e` leading-term coordinates. -/
abbrev Mix (n e : ℕ) : Type := (rawMixedSpace (M := 𝕌) n e).Carrier

/-- Definability over the ground in the mixed space. -/
abbrev GDef {n e : ℕ} (A : Set (Mix n e)) : Prop :=
  GammaGroundDefinable ambient.hc S_base (rawMixedSpace (M := 𝕌) n e) A

/-- The coordinates of a point, multiplied by the powers of `t` given by the weights. -/
def frame (f : Morphism Y (rationalAffineObject q)) (x : Y.Points VFU) : Fin n → VFU :=
  fun i => tPow (q i) * affinePointsEquiv q VFU (x.map f) i

theorem frame_injective (f : Morphism Y (rationalAffineObject q)) [IsClosedImmersion f.hom] :
    Function.Injective (frame f) := by
  intro x y h
  apply points_map_injective f
  apply (affinePointsEquiv q VFU).injective
  funext i
  exact mul_left_cancel₀ (tPow_ne_zero (q i)) (congrFun h i)

theorem frame_comp (f : Morphism Y (rationalAffineObject q)) (g : Morphism X Y) (x : X.Points VFU) :
    frame (f.comp g) x = frame f (x.map g) := rfl

/-- The framed points are the twisted points of Section 2, for every level and every choice of integral weights. -/
theorem range_frame (f : Morphism Y (rationalAffineObject q)) (N : ℕ+) (b : Fin n → ℤ)
    (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) : Set.range (frame f) = twistedSet f N b := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨tRoot N, affinePointsEquiv q VFU (x.map f), tRoot_pow N, ⟨x, rfl⟩, fun i => ?_⟩
    rw [frame, tPow_eq_zpow N (b i) (hb i)]
  · rintro ⟨s, y, hs, hy, hz⟩
    have h0 : tRoot N ≠ 0 := tPow_ne_zero _
    have hζ : (s / tRoot N) ^ (N : ℕ) = 1 := by
      rw [div_pow, hs, tRoot_pow, div_self twistUniformizer_ne_zero]
    obtain ⟨x, hx⟩ := embeddedPoints_action f N b hb hζ hy
    refine ⟨x, funext fun i => ?_⟩
    have hi : affinePointsEquiv q VFU (x.map f) i = (s / tRoot N) ^ b i * y i := congrFun hx i
    rw [frame, tPow_eq_zpow N (b i) (hb i), hi, hz i, div_zpow, ← mul_assoc,
      mul_div_cancel₀ _ (zpow_ne_zero _ h0)]

/-- The set of twisted points does not depend on the level and the integral weights that represent the given rational weights `q`. Changing
`q` itself by integers multiplies the coordinates by integral powers of `t`, and does not change the class (`twist_eq_twistedSet`). -/
theorem twistedSet_level (f : Morphism Y (rationalAffineObject q)) (N N' : ℕ+) (b b' : Fin n → ℤ)
    (hb : ∀ i, q i = (b i : ℚ) / (N : ℕ)) (hb' : ∀ i, q i = (b' i : ℚ) / (N' : ℕ)) :
    twistedSet f N b = twistedSet f N' b' :=
  (range_frame f N b hb).symm.trans (range_frame f N' b' hb')

/-- The set of framed points is definable over the ground. -/
theorem range_frame_definable (f : Morphism Y (rationalAffineObject q)) [IsClosedImmersion f.hom] :
    GDef {z : Mix n 0 | z.1 ∈ Set.range (frame f)} := by
  obtain ⟨N, b, hb⟩ := rational_tuple_common_level n q
  rw [range_frame f N b hb]
  exact (twistedDefSet f N b).definable

/-! ### Pairs -/

theorem affinePointsEquiv_coordinateMap (h : Fin n → Fin m) (hh : ∀ i, r (h i) = q i)
    {R : Type} [CommRing R] [Algebra ℂ R] (x : (rationalAffineObject r).Points R) (i : Fin n) :
    affinePointsEquiv q R (x.map (rationalAffineCoordinateMap q r h hh)) i =
      affinePointsEquiv r R x (h i) := by
  obtain ⟨a, rfl⟩ := (affinePointsEquiv r R).symm.surjective x
  rw [Equiv.apply_symm_apply]
  have : (((affinePointsEquiv r R).symm a).map (rationalAffineCoordinateMap q r h hh)) =
      (affinePointsEquiv q R).symm (a ∘ h) := by
    apply Object.Points.ext
    change Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) a).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) h).toRingHom) =
        Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) (a ∘ h)).toRingHom)
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply congrArg AlgHom.toRingHom (a₁ := (MvPolynomial.aeval a).comp (MvPolynomial.rename h))
    ext j
    simp
  rw [this, Equiv.apply_symm_apply]
  rfl

theorem pair_closedImmersion (f : Morphism Y (rationalAffineObject q))
    (g : Morphism Y (rationalAffineObject r)) [IsClosedImmersion f.hom] :
    IsClosedImmersion (rationalAffinePair q r f g).hom := by
  have h : IsClosedImmersion ((rationalAffinePair q r f g).hom ≫ (rationalAffineLeft q r).hom) := by
    change IsClosedImmersion (rationalAffinePairMap q r f g ≫ (rationalAffineLeft q r).hom)
    rw [rationalAffinePairMap_fst]
    infer_instance
  have hs : IsSeparated (rationalAffineLeft q r).hom := by
    have : IsSeparated ((rationalAffineLeft q r).hom ≫ (rationalAffineObject q).toC) := by
      rw [(rationalAffineLeft q r).overC]
      exact (rationalAffineObject (Fin.append q r)).separated
    exact IsSeparated.of_comp _ (rationalAffineObject q).toC
  exact MorphismProperty.of_postcomp (W := @IsClosedImmersion) (W' := @IsSeparated) _
    (rationalAffineLeft q r).hom hs h

theorem frame_pair (f : Morphism Y (rationalAffineObject q)) (g : Morphism Y (rationalAffineObject r))
    (x : Y.Points VFU) :
    frame (rationalAffinePair q r f g) x = Fin.append (frame f x) (frame g x) := by
  have hl : (rationalAffineLeft q r).comp (rationalAffinePair q r f g) = f :=
    morphism_ext (rationalAffinePairMap_fst q r f g)
  have hr : (rationalAffineRight q r).comp (rationalAffinePair q r f g) = g :=
    morphism_ext (rationalAffinePairMap_snd q r f g)
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [Fin.append_left, frame, frame, Fin.append_left]
    congr 1
    rw [← affinePointsEquiv_coordinateMap (Fin.castAdd m) (fun i => Fin.append_left q r i),
      Object.Points.map_comp]
    exact congrArg (fun k' => affinePointsEquiv q VFU (x.map k') k) hl
  · rw [Fin.append_right, frame, frame, Fin.append_right]
    congr 1
    rw [← affinePointsEquiv_coordinateMap (Fin.natAdd n) (fun i => Fin.append_right q r i),
      Object.Points.map_comp]
    exact congrArg (fun k' => affinePointsEquiv r VFU (x.map k') k) hr

/-! ### Framed graphs with leading-term coordinates -/

/-- A set of points with leading-term coordinates, written in framed coordinates. -/
def framed (f : Morphism Y (rationalAffineObject q)) (T : Set (Y.Points VFU × (Fin e → RV0U))) :
    Set (Mix n e) :=
  {z | ∃ p ∈ T, z = (frame f p.1, p.2)}

theorem mem_framed_iff (f : Morphism Y (rationalAffineObject q)) [IsClosedImmersion f.hom]
    (T : Set (Y.Points VFU × (Fin e → RV0U))) (x : Y.Points VFU) (ρ : Fin e → RV0U) :
    ((frame f x, ρ) : Mix n e) ∈ framed f T ↔ (x, ρ) ∈ T := by
  constructor
  · rintro ⟨⟨y, σ⟩, hy, h⟩
    obtain rfl : x = y := frame_injective f (congrArg Prod.fst h)
    obtain rfl : ρ = σ := congrArg Prod.snd h
    exact hy
  · exact fun h => ⟨(x, ρ), h, rfl⟩

/-- Restrict or reorder the coordinates of a definable set. -/
theorem GDef.coordPreimage {n' e' : ℕ} {A : Set (Mix n e)} (hA : GDef A) (a : Fin n → Fin n')
    (b : Fin e → Fin e') : GDef {z : Mix n' e' | ((z.1 ∘ a, z.2 ∘ b) : Mix n e) ∈ A} :=
  GammaGroundDefinable.preimage hA (universalMixedCoordinateMap S_base.real a b)

theorem GDef.coordImage {n' e' : ℕ} {A : Set (Mix n' e')} (hA : GDef A) (a : Fin n → Fin n')
    (b : Fin e → Fin e') :
    GDef {y : Mix n e | ∃ z ∈ A, ((z.1 ∘ a, z.2 ∘ b) : Mix n e) = y} :=
  GammaGroundDefinable.image hA (universalMixedCoordinateMap S_base.real a b)

theorem framed_univ_definable (f : Morphism Y (rationalAffineObject q)) [IsClosedImmersion f.hom] :
    GDef (framed (e := e) f Set.univ) := by
  refine ((range_frame_definable f).coordPreimage (n' := n) (e' := e) id Fin.elim0).congr ?_
  intro z
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(x, z.2), trivial, Prod.ext hx.symm rfl⟩
  · rintro ⟨p, _, rfl⟩
    exact ⟨p.1, rfl⟩

theorem append_comp_left (a : Fin n → VFU) (b : Fin m → VFU) :
    Fin.append a b ∘ Fin.castAdd m = a := funext (Fin.append_left a b)

theorem append_comp_right (a : Fin n → VFU) (b : Fin m → VFU) :
    Fin.append a b ∘ Fin.natAdd n = b := funext (Fin.append_right a b)

private theorem pair_left (f : Morphism U (rationalAffineObject q)) (g : Morphism U (rationalAffineObject r))
    (x : U.Points VFU) (ρ : Fin e → RV0U) :
    ((frame (rationalAffinePair q r f g) x ∘ Fin.castAdd m, ρ ∘ id) : Mix n e) = (frame f x, ρ) :=
  Prod.ext ((congrArg (fun a : Fin (n + m) → VFU => a ∘ Fin.castAdd m) (frame_pair f g x)).trans
    (append_comp_left _ _)) rfl

private theorem pair_right (f : Morphism U (rationalAffineObject q)) (g : Morphism U (rationalAffineObject r))
    (x : U.Points VFU) (ρ : Fin e → RV0U) :
    ((frame (rationalAffinePair q r f g) x ∘ Fin.natAdd n, ρ ∘ id) : Mix m e) = (frame g x, ρ) :=
  Prod.ext ((congrArg (fun a : Fin (n + m) → VFU => a ∘ Fin.natAdd n) (frame_pair f g x)).trans
    (append_comp_right _ _)) rfl

/-- Definability in framed coordinates pulls back along equivariant morphisms. -/
theorem framed_pullback (f : Morphism U (rationalAffineObject q)) (g : Morphism V (rationalAffineObject r))
    [IsClosedImmersion f.hom] [IsClosedImmersion g.hom] (h : Morphism U V)
    {T : Set (V.Points VFU × (Fin e → RV0U))} (hT : GDef (framed g T)) :
    GDef (framed f {p | (p.1.map h, p.2) ∈ T}) := by
  have := pair_closedImmersion f (g.comp h)
  have h1 := framed_univ_definable (e := e) (rationalAffinePair q r f (g.comp h))
  have h2 := hT.coordPreimage (n' := n + m) (e' := e) (Fin.natAdd n) id
  have hr (x : U.Points VFU) (ρ : Fin e → RV0U) :
      ((frame (rationalAffinePair q r f (g.comp h)) x, ρ) : Mix (n + m) e) ∈
        {z : Mix (n + m) e | ((z.1 ∘ Fin.natAdd n, z.2 ∘ id) : Mix m e) ∈ framed g T} ↔
        (x.map h, ρ) ∈ T :=
    (iff_of_eq (congrArg (· ∈ framed g T) (pair_right f (g.comp h) x ρ))).trans
      (mem_framed_iff g T (x.map h) ρ)
  refine (GDef.coordImage (GammaGroundDefinable.inter h1 h2) (Fin.castAdd m) id).congr ?_
  intro z
  constructor
  · rintro ⟨_, ⟨⟨⟨x, ρ⟩, _, rfl⟩, hw⟩, hz⟩
    exact ⟨(x, ρ), (hr x ρ).mp hw, hz.symm.trans (pair_left f (g.comp h) x ρ)⟩
  · rintro ⟨⟨x, ρ⟩, hx, hz⟩
    exact ⟨_, ⟨⟨(x, ρ), trivial, rfl⟩, (hr x ρ).mpr hx⟩, (pair_left f (g.comp h) x ρ).trans hz.symm⟩

/-- Definability in framed coordinates pushes forward along equivariant morphisms. -/
theorem framed_image (f : Morphism U (rationalAffineObject q)) (g : Morphism V (rationalAffineObject r))
    [IsClosedImmersion f.hom] (h : Morphism U V)
    {T : Set (U.Points VFU × (Fin e → RV0U))} (hT : GDef (framed f T)) :
    GDef (framed g {p | ∃ x, (x, p.2) ∈ T ∧ x.map h = p.1}) := by
  have := pair_closedImmersion f (g.comp h)
  have h1 := framed_univ_definable (e := e) (rationalAffinePair q r f (g.comp h))
  have h2 := hT.coordPreimage (n' := n + m) (e' := e) (Fin.castAdd m) id
  have hl (x : U.Points VFU) (ρ : Fin e → RV0U) :
      ((frame (rationalAffinePair q r f (g.comp h)) x, ρ) : Mix (n + m) e) ∈
        {z : Mix (n + m) e | ((z.1 ∘ Fin.castAdd m, z.2 ∘ id) : Mix n e) ∈ framed f T} ↔
        (x, ρ) ∈ T :=
    (iff_of_eq (congrArg (· ∈ framed f T) (pair_left f (g.comp h) x ρ))).trans
      (mem_framed_iff f T x ρ)
  refine (GDef.coordImage (GammaGroundDefinable.inter h1 h2) (Fin.natAdd n) id).congr ?_
  intro z
  constructor
  · rintro ⟨_, ⟨⟨⟨x, ρ⟩, _, rfl⟩, hw⟩, hz⟩
    exact ⟨(x.map h, ρ), ⟨x, (hl x ρ).mp hw, rfl⟩, hz.symm.trans (pair_right f (g.comp h) x ρ)⟩
  · rintro ⟨⟨y, ρ⟩, ⟨x, hx, hy⟩, hz⟩
    have he : frame (g.comp h) x = frame g y := (frame_comp g h x).trans (congrArg (frame g) hy)
    have he' : ((frame (g.comp h) x, ρ) : Mix m e) = (frame g y, ρ) :=
      congrArg (fun a : Fin m → VFU => ((a, ρ) : Mix m e)) he
    exact ⟨_, ⟨⟨(x, ρ), trivial, rfl⟩, (hl x ρ).mpr hx⟩,
      (pair_right f (g.comp h) x ρ).trans (he'.trans hz.symm)⟩

end MotivicDuality.Section3
