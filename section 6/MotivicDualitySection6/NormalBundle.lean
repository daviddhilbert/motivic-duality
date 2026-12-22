import MotivicDualitySection6.ConormalCharts
import MotivicDualitySection6.ProjConormal
import MotivicDualitySection6.SmoothCenter

/-!
# The projectivized normal bundle and the boundary for a smooth center (Proposition 6.3)

Let `S` be a smooth closed subvariety of pure codimension `r ≥ 1` in a smooth variety `X` of pure dimension `d`, with trivial action, and let `I` be its ideal sheaf. The projectivized normal
bundle `ℙ(N_{S/X}) = Proj Sym (I / I ^ 2)`, whose points are the lines in the normal spaces, is a variety over `S`, Zariski-locally isomorphic to `ℙ ^ (r - 1) × S`. It is smooth of
pure dimension `d - 1` and proper over `S`, and

`∂ [id_{X ∖ S}] = [ℙ(N_{S/X}) → S]`.

No hypothesis from the literature is used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section6

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open Classical AlgebraicGeometry CategoryTheory Limits
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

/-- A scheme over the ground field that is a variety, with the trivial action. -/
noncomputable def trivialObject (Y : Scheme.{0}) (f : Y ⟶ Spec (.of ℂ)) (h1 : LocallyOfFiniteType f) (h2 : CompactSpace Y) (h3 : IsSeparated f)
    (h4 : AlgebraicGeometry.IsReduced Y) : Object where
  scheme := Y
  toC := f
  locally_finite_type := h1
  compact := h2
  separated := h3
  reduced := h4
  action := 1
  overC := fun _ => Category.id_comp _
  finite_level := ⟨1, 1, by ext; rfl⟩
  good := fun x => by
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    exact ⟨U, hU, fun _ => hx⟩

/-- A morphism of schemes over the ground field between varieties with trivial action. -/
noncomputable def trivialMorphism {Y Z : Object} (hY : TrivialAction Y) (hZ : TrivialAction Z) (f : Y.scheme ⟶ Z.scheme) (h : f ≫ Z.toC = Y.toC) : Morphism Y Z where
  hom := f
  overC := h
  equivariant g := by
    rw [hY g, hZ g]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- In a pullback square the image of the first projection is the inverse image of the image of the second morphism. -/
theorem range_fst_of_isPullback {P Y Z W : Scheme.{0}} {fst : P ⟶ Y} {snd : P ⟶ Z} {f : Y ⟶ W} {g : Z ⟶ W} (h : IsPullback fst snd f g) :
    Set.range fst = f ⁻¹' Set.range g := by
  apply subset_antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨snd x, (congrArg (fun k : P ⟶ W => k x) h.w).symm⟩
  · rintro y ⟨z, hz⟩
    obtain ⟨x, hx, -⟩ := Scheme.exists_preimage_of_isPullback h y z hz.symm
    exact ⟨x, hx⟩

variable {X U S : Object} (T : OpenClosedPair X U S)

/-- The scheme `Proj Sym (I / I ^ 2)` over `X`, for the ideal sheaf `I` of `S`. -/
noncomputable def normalScheme : Scheme.{0} := haveI := T.isClosedImmersion; projConormal T.i.hom.ker

/-- The structure map `Proj Sym (I / I ^ 2) → X`. -/
noncomputable def normalSchemeMap : normalScheme T ⟶ X.scheme := haveI := T.isClosedImmersion; projConormalToBase T.i.hom.ker

theorem normalSchemeMap_proper : IsProper (normalSchemeMap T) := by
  have := T.isClosedImmersion
  have := X.locally_finite_type
  have h : IsLocallyNoetherian (Spec (.of ℂ)) := inferInstance
  have hX : IsLocallyNoetherian X.scheme := LocallyOfFiniteType.isLocallyNoetherian X.toC
  exact projConormalToBase_proper T.i.hom.ker

theorem range_normalSchemeMap : Set.range (normalSchemeMap T) ⊆ Set.range T.i.hom := by
  have := T.isClosedImmersion
  refine (range_projConormalToBase T.i.hom.ker).trans ?_
  rw [Scheme.Hom.support_ker]
  exact (T.i.hom.isClosedEmbedding.isClosed_range.closure_eq).subset

/-- Near every point of `S` the scheme `Proj Sym (I / I ^ 2)` is the product of an open part of `S` with projective space. -/
theorem exists_normalChart {d e m : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (hS : SmoothOfRelativeDimension e S.toC) (hd : d = e + (m + 1)) (s : S.scheme) :
    ∃ (V : Object) (v : Morphism V S) (_ : IsOpenImmersion v.hom) (k : (prodObj (projSpace m) V).scheme ⟶ normalScheme T) (_ : IsOpenImmersion k), TrivialAction V ∧
      s ∈ Set.range v.hom ∧ k ≫ normalSchemeMap T = (prodPres (projSpace m) V).snd.hom ≫ v.hom ≫ T.i.hom ∧
      Set.range k = normalSchemeMap T ⁻¹' (T.i.hom '' Set.range v.hom) := by
  have hci := T.isClosedImmersion
  have hS' : SmoothOfRelativeDimension e (T.i.hom ≫ X.toC) := by rw [T.i.overC]; exact hS
  obtain ⟨-, W, hsW, ⟨b0⟩⟩ := exists_affine_basis_cotangent T.i.hom X.toC hX hS' s
  let b := b0.reindex (finCongr (by omega : d - e = m + 1))
  obtain ⟨g, hg⟩ := exists_isPullback_quotient T.i.hom W
  -- the open part of `S`
  let R : Type := Γ(X.scheme, W.1) ⧸ T.i.hom.ker.ideal ⟨W.1, W.2⟩
  have hgo : IsOpenImmersion g := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hg.flip W.2.isOpenImmersion_fromSpec
  have := S.locally_finite_type
  have := S.separated
  have := S.reduced
  let V : Object := trivialObject (Spec (.of R)) (g ≫ S.toC) inferInstance inferInstance inferInstance (isReduced_of_isOpenImmersion g)
  have hV : TrivialAction V := fun _ => rfl
  let v : Morphism V S := trivialMorphism hV T.trivial_S g rfl
  -- the trivialization over this part
  let algR : Algebra ℂ R := (Spec.preimage (g ≫ S.toC)).hom.toAlgebra
  have halg : Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = V.toC := Spec.map_preimage (g ≫ S.toC)
  obtain ⟨q, hq⟩ := exists_isPullback_of_basis (k := ℂ) b
  rw [halg] at hq
  obtain ⟨e1, he1, he2⟩ := exists_iso_pullback (prodPres (projSpace m) V)
  have hq' : IsPullback q (symToSpec R (T.i.hom.ker.ideal ⟨W.1, W.2⟩).Cotangent) (projSpace m).toC V.toC := hq
  let e2 := e1 ≪≫ hq'.isoPullback.symm
  have he3 : e2.hom ≫ symToSpec R (T.i.hom.ker.ideal ⟨W.1, W.2⟩).Cotangent = (prodPres (projSpace m) V).snd.hom := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hq'.isoPullback_inv_snd, he2]
  have hc := projConormal_isPullback T.i.hom.ker W
  have hco : IsOpenImmersion (projConormalChart T.i.hom.ker W) := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hc.flip W.2.isOpenImmersion_fromSpec
  let k : (prodObj (projSpace m) V).scheme ⟶ normalScheme T := e2.hom ≫ projConormalChart T.i.hom.ker W
  have hgr : Set.range g = T.i.hom ⁻¹' (W.1 : Set X.scheme) := by
    exact (range_fst_of_isPullback hg).trans (congrArg _ W.2.range_fromSpec)
  have hrk : Set.range k = normalSchemeMap T ⁻¹' (W.1 : Set X.scheme) := by
    have h1 : Set.range k = Set.range (projConormalChart T.i.hom.ker W) := by
      have h2 : Function.Surjective e2.hom := e2.hom.surjective
      exact h2.range_comp (projConormalChart T.i.hom.ker W)
    exact h1.trans ((range_fst_of_isPullback hc).trans (congrArg _ W.2.range_fromSpec))
  refine ⟨V, v, hgo, k, inferInstance, hV, ?_, ?_, ?_⟩
  · change s ∈ Set.range g
    rw [hgr]
    exact hsW
  · change (e2.hom ≫ projConormalChart T.i.hom.ker W) ≫ projConormalToBase T.i.hom.ker = _
    rw [Category.assoc, hc.w, conormalPieceToSpec, Category.assoc, ← he3, Category.assoc]
    congr 2
    exact hg.w.symm
  · change _ = _ ⁻¹' (T.i.hom '' Set.range g)
    rw [hrk, hgr, Set.image_preimage_eq_range_inter]
    ext z
    exact ⟨fun h => ⟨range_normalSchemeMap T ⟨z, rfl⟩, h⟩, fun h => h.2⟩

/-- An open cover of the projectivized normal bundle by products with projective space. -/
theorem exists_normalCover {d e m : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (hS : SmoothOfRelativeDimension e S.toC) (hd : d = e + (m + 1)) :
    ∃ 𝒰 : Scheme.OpenCover.{0} (normalScheme T), ∀ j, ∃ (V : Object) (v : Morphism V S) (_ : IsOpenImmersion v.hom) (h : 𝒰.X j = (prodObj (projSpace m) V).scheme),
      𝒰.f j ≫ normalSchemeMap T = eqToHom h ≫ (prodPres (projSpace m) V).snd.hom ≫ v.hom ≫ T.i.hom := by
  choose V v hv k hk _ hs hw hr using exists_normalChart T hX hS hd
  refine ⟨.mkOfCovers S.scheme (fun s => (prodObj (projSpace m) (V s)).scheme) k (fun z => ?_) hk, fun s => ⟨V s, v s, hv s, rfl, ?_⟩⟩
  · obtain ⟨s, h⟩ := range_normalSchemeMap T ⟨z, rfl⟩
    have hz : z ∈ Set.range (k s) := by
      rw [hr s]
      exact ⟨s, hs s, h⟩
    obtain ⟨y, hy⟩ := hz
    exact ⟨s, y, hy⟩
  · exact (hw s).trans (Category.id_comp _).symm

theorem normalScheme_reduced {d e m : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (hS : SmoothOfRelativeDimension e S.toC) (hd : d = e + (m + 1)) :
    AlgebraicGeometry.IsReduced (normalScheme T) := by
  obtain ⟨𝒰, h⟩ := exists_normalCover T hX hS hd
  have (j : 𝒰.I₀) : AlgebraicGeometry.IsReduced (𝒰.X j) := by
    obtain ⟨V, -, -, hj, -⟩ := h j
    rw [hj]
    exact (prodObj (projSpace m) V).reduced
  exact AlgebraicGeometry.IsReduced.of_openCover _ 𝒰

/-- The projectivized normal bundle is smooth over the ground field, of pure dimension `d - 1`. -/
theorem normalScheme_smooth {d e m : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (hS : SmoothOfRelativeDimension e S.toC) (hd : d = e + (m + 1)) :
    SmoothOfRelativeDimension (e + m) (normalSchemeMap T ≫ X.toC) := by
  obtain ⟨𝒰, h⟩ := exists_normalCover T hX hS hd
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension (e + m)) 𝒰 fun j => ?_
  obtain ⟨V, v, hv, hj, hw⟩ := h j
  have hV : SmoothOfRelativeDimension e V.toC := by
    have h1 : SmoothOfRelativeDimension (0 + e) (v.hom ≫ S.toC) := inferInstance
    rwa [zero_add, v.overC] at h1
  have h2 : 𝒰.f j ≫ normalSchemeMap T ≫ X.toC = eqToHom hj ≫ (prodObj (projSpace m) V).toC := by
    rw [← Category.assoc, hw, ← (prodPres (projSpace m) V).snd.overC, ← v.overC, ← T.i.overC]
    simp only [Category.assoc]
  rw [h2, MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension (e + m))]
  rw [add_comm]
  exact product_smooth (prodPres (projSpace m) V) (projSpace_smooth m) hV

/-- The total space of the projectivized normal bundle `ℙ(N_{S/X})` of a smooth center, as a variety with trivial action. -/
noncomputable def projNormalObject {d e m : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (hS : SmoothOfRelativeDimension e S.toC) (hd : d = e + (m + 1)) : Object :=
  haveI := normalSchemeMap_proper T
  haveI := X.locally_finite_type
  haveI := X.compact
  haveI := X.separated
  trivialObject (normalScheme T) (normalSchemeMap T ≫ X.toC) inferInstance (QuasiCompact.compactSpace_of_compactSpace (normalSchemeMap T)) inferInstance
    (normalScheme_reduced T hX hS hd)

/-- The projection of the projectivized normal bundle to the ambient variety. -/
noncomputable def projNormalToAmbient {d e m : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (hS : SmoothOfRelativeDimension e S.toC) (hd : d = e + (m + 1)) :
    Morphism (projNormalObject T hX hS hd) X := trivialMorphism (fun _ => rfl) T.trivial (normalSchemeMap T) rfl

/-- The projectivized normal bundle `ℙ(N_{S/X}) → S` of a smooth center: the projective spectrum of the symmetric algebra of the conormal sheaf `I / I ^ 2`, over `S`. -/
noncomputable def projNormalBundle {d e m : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (hS : SmoothOfRelativeDimension e S.toC) (hd : d = e + (m + 1)) : Rel S :=
  haveI := T.isClosedImmersion
  ⟨projNormalObject T hX hS hd, immersionLift T.i (projNormalToAmbient T hX hS hd) (range_normalSchemeMap T)⟩

theorem projNormalBundle_fac {d e m : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (hS : SmoothOfRelativeDimension e S.toC) (hd : d = e + (m + 1)) :
    (projNormalBundle T hX hS hd).map.hom ≫ T.i.hom = normalSchemeMap T :=
  haveI := T.isClosedImmersion
  immersionLift_fac T.i (projNormalToAmbient T hX hS hd) (range_normalSchemeMap T)

/-- The projectivized normal bundle is smooth of pure dimension `d - 1` and proper over `S`. -/
theorem projNormalBundle_isSmoothProper {d e m : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (hS : SmoothOfRelativeDimension e S.toC) (hd : d = e + (m + 1)) :
    (projNormalBundle T hX hS hd).IsSmoothProper (e + m) := by
  refine ⟨normalScheme_smooth T hX hS hd, ?_⟩
  have := T.isClosedImmersion
  have h : IsProper ((projNormalBundle T hX hS hd).map.hom ≫ T.i.hom) := by
    rw [projNormalBundle_fac]
    exact normalSchemeMap_proper T
  exact IsProper.of_comp _ T.i.hom

/-- The projectivized normal bundle of a center of codimension `m + 1` is Zariski-locally isomorphic to `ℙ ^ m × S`. -/
theorem projNormalBundle_isLocallyTrivial {d e m : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (hS : SmoothOfRelativeDimension e S.toC) (hd : d = e + (m + 1)) :
    IsLocallyTrivial (projNormalBundle T hX hS hd) (projSpace m) := by
  intro s
  have := T.isClosedImmersion
  obtain ⟨V, v, hv, k, hk, hV, hs, hw, hr⟩ := exists_normalChart T hX hS hd s
  let k' : Morphism (prodObj (projSpace m) V) (projNormalObject T hX hS hd) :=
    trivialMorphism (trivialAction_prodObj (projSpace_trivial m) hV) (fun _ => rfl) k (by
      change k ≫ normalSchemeMap T ≫ X.toC = _
      rw [← Category.assoc, hw, ← (prodPres (projSpace m) V).snd.overC, ← v.overC, ← T.i.overC]
      simp only [Category.assoc])
  have hk' : IsImmersion k'.hom := inferInstanceAs (IsImmersion k)
  have hfac := projNormalBundle_fac T hX hS hd
  refine ⟨V, v, hv, hs, ⟨restrictIso v ((idRel V).ext (projSpace m)).map (projNormalBundle T hX hS hd).map k' ?_ ?_⟩⟩
  · refine (cancel_mono T.i.hom).mp ?_
    rw [Category.assoc, hfac]
    refine hw.trans ?_
    rw [← Category.assoc]
    congr 2
  · refine hr.trans ?_
    rw [← hfac]
    ext z
    constructor
    · rintro ⟨y, hy, h⟩
      have h1 : y = (projNormalBundle T hX hS hd).map.hom z := T.i.hom.injective h
      change (projNormalBundle T hX hS hd).map.hom z ∈ Set.range v.hom
      rw [← h1]
      exact hy
    · intro h
      exact ⟨_, h, rfl⟩

/-- **Proposition 6.3** (6.6): for a smooth center of codimension `r ≥ 1` the boundary `∂ [id_{X ∖ S}]` is the class of the projectivized normal bundle `ℙ(N_{S/X}) → S`. -/
theorem smoothCenter_boundary_eq_normalBundle {d e m : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (hS : SmoothOfRelativeDimension e S.toC)
    (hd : d = e + (m + 1)) : ambientBoundary T = RS.cls (projNormalBundle T hX hS hd) :=
  smoothCenter_boundary_eq_cls T hX (Nat.succ_pos m) (by omega) (by rwa [show d - (m + 1) = e by omega]) (projNormalBundle_isLocallyTrivial T hX hS hd)

end MotivicDuality.Section6
