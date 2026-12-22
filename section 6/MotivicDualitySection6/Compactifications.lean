import MotivicDualitySection3.Generation
import MotivicDualitySection5.OpenClosedPairs

/-!
# The boundary of a compactified source (the geometric part of Theorem 6.1)

Let `(X, U, S)` be an open-closed pair and `Y → U` a proper morphism with smooth source of pure dimension `n`. Let `W → X` be a compactification of `Y → X`:
proper over `X`, smooth of pure dimension `n`, with `Y` as a dense open subvariety. Then `Y` is the whole inverse image of `U` in `W`, because `Y` is closed in it. So `[Y → U]` is
the restriction of `[W → X]` to `U`, and the restriction to `S` is the class of the reduced boundary `W ∖ Y`, which has dimension less than `n`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section6

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section5
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

attribute [local instance] Object.reduced Object.noetherian

variable {X U S : Object}

/-- If `Y → U` is proper and `Y` is a dense open subvariety of `W`, over `X`, then `Y` is the whole inverse image of `U` in `W`. -/
theorem range_eq_preimage_of_dense (T : OpenClosedPair X U S) {Y W : Object} (p : Morphism Y U) [IsProper p.hom] (q : Morphism W X)
    (k : Morphism Y W) (hk : Dense (Set.range k.hom)) (h : k.hom ≫ q.hom = p.hom ≫ T.j.hom) :
    Set.range k.hom = q.hom ⁻¹' Set.range T.j.hom := by
  -- the inverse image of `U`, as an open subscheme of `W`
  let V : W.scheme.Opens := q.hom ⁻¹ᵁ T.j.hom.opensRange
  have hkV : Set.range k.hom ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact ⟨p.hom y, (congrArg (fun f : Y.scheme ⟶ X.scheme => f y) h).symm⟩
  let k' : Y.scheme ⟶ V.toScheme := IsOpenImmersion.lift V.ι k.hom hkV
  have hk' : k' ≫ V.ι = k.hom := IsOpenImmersion.lift_fac _ _ _
  have hqV : Set.range (V.ι ≫ q.hom) ⊆ Set.range T.j.hom := by
    rintro _ ⟨x, rfl⟩
    exact x.2
  let q' : V.toScheme ⟶ U.scheme := IsOpenImmersion.lift T.j.hom (V.ι ≫ q.hom) hqV
  have hq' : q' ≫ T.j.hom = V.ι ≫ q.hom := IsOpenImmersion.lift_fac _ _ _
  have hfac : k' ≫ q' = p.hom := by
    rw [← cancel_mono T.j.hom, Category.assoc, hq', ← Category.assoc, hk', h]
  have hsep : IsSeparated q' := by
    have h1 : IsSeparated (q' ≫ U.toC) := by
      have : q' ≫ U.toC = V.ι ≫ W.toC := by
        rw [← T.j.overC, ← Category.assoc, hq', Category.assoc, q.overC]
      rw [this]
      have := W.separated
      infer_instance
    exact IsSeparated.of_comp q' U.toC
  have hprop : IsProper k' := by
    have : IsProper (k' ≫ q') := by rw [hfac]; infer_instance
    exact IsProper.of_comp k' q'
  have hcl : IsClosed (Set.range k') := k'.isClosedMap.isClosed_range
  have hrange : Set.range k.hom = V.ι '' Set.range k' := by
    rw [← Set.range_comp]
    exact congrArg (fun f : Y.scheme ⟶ W.scheme => Set.range f) hk'.symm
  have hdense : Dense (Set.range k') := by
    have h1 : Set.range k' = V.ι ⁻¹' Set.range k.hom := by
      rw [hrange, Set.preimage_image_eq _ V.ι.isOpenEmbedding.injective]
    rw [h1]
    exact hk.preimage V.ι.isOpenEmbedding.isOpenMap
  have huniv : Set.range k' = Set.univ := hcl.closure_eq ▸ hdense.closure_eq
  rw [hrange, huniv, Set.image_univ, Scheme.Opens.range_ι]
  rfl

/-- The restriction of a source `W → B` to a locally closed subvariety `C` is the inverse image `Y` of `C` in `W`. -/
noncomputable def restrictIso {B C : Object} (i : Morphism C B) [IsImmersion i.hom] {Y W : Object} (p : Morphism Y C) (q : Morphism W B)
    (k : Morphism Y W) [IsImmersion k.hom] (h : k.hom ≫ q.hom = p.hom ≫ i.hom) (hr : Set.range k.hom = q.hom ⁻¹' Set.range i.hom) :
    Rel.IsoOver ((⟨W, q⟩ : Rel B).restrict i) ⟨Y, p⟩ :=
  have himm : IsImmersion (commonImmersionLeft q i).hom := reducedPullbackFst_immersion q i
  have hr' : Set.range (commonImmersionLeft q i).hom = Set.range k.hom := by
    rw [hr]
    exact reducedPullbackFst_range q.hom i.hom
  { iso := immersedPresentationIso (commonImmersionLeft q i) k hr'
    comm := by
      have hfac : (immersedPresentationIso (commonImmersionLeft q i) k hr').iso.hom ≫ k.hom = (commonImmersionLeft q i).hom :=
        reducedImmersionIso_fac _ _ hr'
      apply (cancel_mono i.hom).mp
      change (_ ≫ p.hom) ≫ i.hom = (commonImmersionRight q i).hom ≫ i.hom
      rw [Category.assoc, ← h, ← Category.assoc, hfac]
      exact reducedPullback_condition q.hom i.hom }

/-- The class of the restriction of a source `W → B` to a locally closed subvariety with inverse image `Y`. -/
theorem restrict_cls_eq {B C : Object} (i : Morphism C B) [IsImmersion i.hom] {Y W : Object} (p : Morphism Y C) (q : Morphism W B)
    (k : Morphism Y W) [IsImmersion k.hom] (h : k.hom ≫ q.hom = p.hom ≫ i.hom) (hr : Set.range k.hom = q.hom ⁻¹' Set.range i.hom) :
    K0.restrict i (K0.cls ⟨W, q⟩) = K0.cls ⟨Y, p⟩ := by
  rw [K0.restrict_cls]
  exact K0.cls_iso (restrictIso i p q k h hr)

/-- The dimension of the part of a smooth source `W → X` over `S`, when the part over `U` is dense. -/
theorem dimension_restrict_lt (T : OpenClosedPair X U S) {n : ℕ} (W : Rel X) (hW : SmoothOfRelativeDimension n W.source.toC)
    (hd : Dense (W.map.hom ⁻¹' Set.range T.j.hom)) : topologicalKrullDim (W.restrict T.i).source.scheme < n := by
  let k := commonImmersionLeft W.map T.i
  have himm : IsImmersion k.hom := reducedPullbackFst_immersion W.map T.i
  have hr : Set.range k.hom = W.map.hom ⁻¹' Set.range T.i.hom := reducedPullbackFst_range W.map.hom T.i.hom
  let Z : Set W.source.scheme := W.map.hom ⁻¹' Set.range T.i.hom
  have hZ : IsClosed Z := T.i.hom.isClosedEmbedding.isClosed_range.preimage W.map.hom.continuous
  have hZc : Zᶜ = W.map.hom ⁻¹' Set.range T.j.hom := by rw [T.range_j, Set.preimage_compl]
  have hdim : topologicalKrullDim W.source.scheme ≤ n := by
    rcases isEmpty_or_nonempty W.source.scheme with h | h
    · exact topologicalKrullDim_le_of_open_neighborhood fun x => isEmptyElim x
    · exact (topologicalKrullDim_of_smooth W.source.toC n).le
  have hlt := topologicalKrullDim_lt_of_dense_compl Z hZ (hZc ▸ hd) hdim
  have hk : ∀ x, k.hom x ∈ Z := fun x => hr.le ⟨x, rfl⟩
  exact ((k.hom.isEmbedding.isInducing.codRestrict hk).topologicalKrullDim_le).trans_lt hlt

/-- `W`, with the immersion `k : Y → W`, is a proper model over `X` of the source `Y` over `U`, of dimension `n`: `W` is smooth of pure dimension `n` and proper over `X`, `Y` is a
dense open subvariety of `W`, over `X`, and `Y` is the whole inverse image of `U` in `W`. -/
structure IsProperModel (T : OpenClosedPair X U S) (n : ℕ) (Y : Rel U) (W : Rel X) (k : Morphism Y.source W.source) : Prop where
  isSmoothProper : W.IsSmoothProper n
  isOpenImmersion : IsOpenImmersion k.hom
  dense : Dense (Set.range k.hom)
  comm : k.hom ≫ W.map.hom = Y.map.hom ≫ T.j.hom
  range_eq : Set.range k.hom = W.map.hom ⁻¹' Set.range T.j.hom

/-- The restriction to `U` of a proper model of `Y` is isomorphic to `Y` over `U`. -/
noncomputable def IsProperModel.restrictIso {T : OpenClosedPair X U S} {n : ℕ} {Y : Rel U} {W : Rel X} {k : Morphism Y.source W.source} (h : IsProperModel T n Y W k) :
    Rel.IsoOver (W.restrict T.j) Y :=
  have := h.isOpenImmersion
  Section6.restrictIso T.j Y.map W.map k h.comm h.range_eq

theorem IsProperModel.restrict_cls {T : OpenClosedPair X U S} {n : ℕ} {Y : Rel U} {W : Rel X} {k : Morphism Y.source W.source} (h : IsProperModel T n Y W k) :
    K0.restrict T.j (K0.cls W) = K0.cls Y := by
  rw [K0.restrict_cls]
  exact K0.cls_iso h.restrictIso

/-- The part over `S` of a proper model of dimension `n` has dimension less than `n`. -/
theorem IsProperModel.dimension_lt {T : OpenClosedPair X U S} {n : ℕ} {Y : Rel U} {W : Rel X} {k : Morphism Y.source W.source} (h : IsProperModel T n Y W k) :
    topologicalKrullDim (W.restrict T.i).source.scheme < n :=
  dimension_restrict_lt T W h.isSmoothProper.smooth (h.range_eq ▸ h.dense)

/-- A smooth source `Y` of pure dimension `n`, proper over `U`, has a proper model over `X`: a compactification `W → X`, smooth of pure dimension `n`, in which `Y` is a dense open
subvariety and the whole part over `U`. -/
theorem exists_proper_model (hC : EquivariantCompactification) (T : OpenClosedPair X U S) {n : ℕ} {Y : Rel U} (hY : Y.IsSmoothProper n) :
    ∃ (W : Rel X) (k : Morphism Y.source W.source), IsProperModel T n Y W k := by
  obtain ⟨W, k, hW, hk, hd, hfac⟩ := hC.exists_compactification X T.trivial n (Y.push T.j) hY.smooth
  have hp : IsProper Y.map.hom := hY.proper
  have hc : k.hom ≫ W.map.hom = Y.map.hom ≫ T.j.hom := congrArg Morphism.hom hfac
  exact ⟨W, k, hW, hk, hd, hc, range_eq_preimage_of_dense T Y.map W.map k hd hc⟩

end MotivicDuality.Section6
