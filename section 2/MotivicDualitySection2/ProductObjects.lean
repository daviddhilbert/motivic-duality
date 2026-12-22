import FubiniTheorems.Corollaries.VarietyProductMaps
import FubiniTheorems.Corollaries.VarietySubsetScissors

/-!
# Products of equivariant varieties

The library describes products of equivariant varieties by presentations. This file constructs the
product object, with the diagonal action, and its presentation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

private def rootsOfUnityPowLeft (m n : ℕ+) :
    rootsOfUnity ((m * n : ℕ+) : ℕ) ℂ →* rootsOfUnity (m : ℕ) ℂ where
  toFun ζ := ⟨ζ.val ^ (n : ℕ), by
    have hζ : ζ.val ^ ((m * n : ℕ+) : ℕ) = 1 := ζ.property
    change (ζ.val ^ (n : ℕ)) ^ (m : ℕ) = 1
    rw [← pow_mul, mul_comm (n : ℕ) (m : ℕ)]
    exact hζ⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' a b := by apply Subtype.ext; simp [mul_pow]

private def rootsOfUnityPowRight (m n : ℕ+) :
    rootsOfUnity ((m * n : ℕ+) : ℕ) ℂ →* rootsOfUnity (n : ℕ) ℂ where
  toFun ζ := ⟨ζ.val ^ (m : ℕ), by
    have hζ : ζ.val ^ ((m * n : ℕ+) : ℕ) = 1 := ζ.property
    change (ζ.val ^ (m : ℕ)) ^ (n : ℕ) = 1
    rw [← pow_mul]
    exact hζ⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' a b := by apply Subtype.ext; simp [mul_pow]

private theorem rootsOfUnityPowLeft_comp_finiteRootProjection (m n : ℕ+) :
    (rootsOfUnityPowLeft m n).comp (finiteRootProjection (m * n)) = finiteRootProjection m := by
  apply MonoidHom.ext
  intro η
  apply Subtype.ext
  exact η.property.2 m n

private theorem rootsOfUnityPowRight_comp_finiteRootProjection (m n : ℕ+) :
    (rootsOfUnityPowRight m n).comp (finiteRootProjection (m * n)) = finiteRootProjection n := by
  apply MonoidHom.ext
  intro η
  apply Subtype.ext
  change η.val (m * n) ^ (m : ℕ) = η.val n
  rw [mul_comm m n]
  exact η.property.2 n m

private theorem morphism_ext {X Y : Object} {f g : Morphism X Y} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Two equivariant varieties have a product: the reduced fibre product over the complex numbers with the
diagonal action. -/
theorem exists_product (X Y : Object) : ∃ P : Object, Nonempty (ProductPresentation P X Y) := by
  have := X.locally_finite_type
  have := Y.locally_finite_type
  have := X.compact
  have := Y.compact
  have := X.separated
  have := Y.separated
  have := X.reduced
  have := Y.reduced
  have := schemeReductionMap_isClosedImmersion (Limits.pullback X.toC Y.toC)
  have := reducedPullback_isReduced X.toC Y.toC
  let trivC : CompatibleRoots ℂ →* Aut (Spec (.of ℂ)) := 1
  have hXover : ∀ h, (X.action h).asIso.hom ≫ X.toC = X.toC ≫ (trivC h).asIso.hom := fun h => by
    change (X.action h).asIso.hom ≫ X.toC = X.toC ≫ 𝟙 _
    rw [Category.comp_id, X.overC]
  have hYover : ∀ h, (Y.action h).asIso.hom ≫ Y.toC = Y.toC ≫ (trivC h).asIso.hom := fun h => by
    change (Y.action h).asIso.hom ≫ Y.toC = Y.toC ≫ 𝟙 _
    rw [Category.comp_id, Y.overC]
  let act : CompatibleRoots ℂ →* Aut (reducedPullback X.toC Y.toC) :=
    reducedPullbackSchemeAction X.toC Y.toC X.action Y.action trivC hXover hYover
  have hQC_Y : QuasiCompact Y.toC :=
    (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr Y.compact
  have hCompact_pb : CompactSpace ↑(Limits.pullback X.toC Y.toC) :=
    QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.fst X.toC Y.toC)
  have hCompact : CompactSpace (reducedPullback X.toC Y.toC) :=
    QuasiCompact.compactSpace_of_compactSpace (schemeReductionMap (Limits.pullback X.toC Y.toC))
  have hLFT : LocallyOfFiniteType (reducedPullbackFst X.toC Y.toC ≫ X.toC) := by
    unfold reducedPullbackFst
    infer_instance
  have hSep : IsSeparated (reducedPullbackFst X.toC Y.toC ≫ X.toC) := by
    unfold reducedPullbackFst
    infer_instance
  have hFiniteLevel : ∃ N : ℕ+, ∃ ρ : rootsOfUnity (N : ℕ) ℂ →* Aut (reducedPullback X.toC Y.toC),
      act = ρ.comp (finiteRootProjection N) := by
    obtain ⟨Nx, ρx, hρx⟩ := X.finite_level
    obtain ⟨Ny, ρy, hρy⟩ := Y.finite_level
    let N : ℕ+ := Nx * Ny
    let ρx' : rootsOfUnity (N : ℕ) ℂ →* Aut X.scheme := ρx.comp (rootsOfUnityPowLeft Nx Ny)
    let ρy' : rootsOfUnity (N : ℕ) ℂ →* Aut Y.scheme := ρy.comp (rootsOfUnityPowRight Nx Ny)
    have hρx' : ρx'.comp (finiteRootProjection N) = X.action := by
      rw [hρx, MonoidHom.comp_assoc, rootsOfUnityPowLeft_comp_finiteRootProjection]
    have hρy' : ρy'.comp (finiteRootProjection N) = Y.action := by
      rw [hρy, MonoidHom.comp_assoc, rootsOfUnityPowRight_comp_finiteRootProjection]
    let trivFin : rootsOfUnity (N : ℕ) ℂ →* Aut (Spec (.of ℂ)) := 1
    have hfx' : ∀ ζ, (ρx' ζ).asIso.hom ≫ X.toC = X.toC ≫ (trivFin ζ).asIso.hom := fun ζ => by
      obtain ⟨η, rfl⟩ := finiteRootProjection_surjective N ζ
      have he : ρx' (finiteRootProjection N η) = X.action η :=
        congrArg (fun f => f η) hρx'
      rw [he]
      exact hXover η
    have hgy' : ∀ ζ, (ρy' ζ).asIso.hom ≫ Y.toC = Y.toC ≫ (trivFin ζ).asIso.hom := fun ζ => by
      obtain ⟨η, rfl⟩ := finiteRootProjection_surjective N ζ
      have he : ρy' (finiteRootProjection N η) = Y.action η :=
        congrArg (fun f => f η) hρy'
      rw [he]
      exact hYover η
    refine ⟨N, reducedPullbackSchemeAction X.toC Y.toC ρx' ρy' trivFin hfx' hgy', ?_⟩
    apply MonoidHom.ext
    intro η
    apply Aut.ext
    apply CategoryTheory.Iso.ext
    apply reducedPullback_hom_ext X.toC Y.toC
    · change (act η).asIso.hom ≫ reducedPullbackFst X.toC Y.toC =
        (reducedPullbackSchemeAction X.toC Y.toC ρx' ρy' trivFin hfx' hgy'
          (finiteRootProjection N η)).asIso.hom ≫ reducedPullbackFst X.toC Y.toC
      rw [reducedPullbackSchemeAction_fst, reducedPullbackSchemeAction_fst]
      have he : ρx' (finiteRootProjection N η) = X.action η := congrArg (fun f => f η) hρx'
      rw [he]
    · change (act η).asIso.hom ≫ reducedPullbackSnd X.toC Y.toC =
        (reducedPullbackSchemeAction X.toC Y.toC ρx' ρy' trivFin hfx' hgy'
          (finiteRootProjection N η)).asIso.hom ≫ reducedPullbackSnd X.toC Y.toC
      rw [reducedPullbackSchemeAction_snd, reducedPullbackSchemeAction_snd]
      have he : ρy' (finiteRootProjection N η) = Y.action η := congrArg (fun f => f η) hρy'
      rw [he]
  have hGood : ∀ p : reducedPullback X.toC Y.toC,
      ∃ W : (reducedPullback X.toC Y.toC).Opens, IsAffineOpen W ∧
        ∀ h : CompatibleRoots ℂ, schemePointAction act h p ∈ W := by
    intro p
    obtain ⟨U, hU, hUx⟩ := X.good (reducedPullbackFst X.toC Y.toC p)
    obtain ⟨V, hV, hVy⟩ := Y.good (reducedPullbackSnd X.toC Y.toC p)
    have : IsAffine U.toScheme := hU
    have : IsAffine V.toScheme := hV
    let μ : Limits.pullback (U.ι ≫ X.toC) (V.ι ≫ Y.toC) ⟶ Limits.pullback X.toC Y.toC :=
      Limits.pullback.map (U.ι ≫ X.toC) (V.ι ≫ Y.toC) X.toC Y.toC U.ι V.ι (𝟙 (Spec (.of ℂ)))
        (Category.comp_id _) (Category.comp_id _)
    have : IsOpenImmersion μ :=
      MorphismProperty.pullbackMap (P := @IsOpenImmersion) inferInstance inferInstance rfl rfl
    have hμ : IsAffineOpen μ.opensRange := isAffineOpen_opensRange μ
    refine ⟨schemeReductionMap (Limits.pullback X.toC Y.toC) ⁻¹ᵁ μ.opensRange,
      hμ.preimage (schemeReductionMap (Limits.pullback X.toC Y.toC)), ?_⟩
    intro h
    change schemeReductionMap (Limits.pullback X.toC Y.toC) (schemePointAction act h p) ∈ Set.range μ
    rw [Scheme.Pullback.range_map]
    constructor
    · change Limits.pullback.fst X.toC Y.toC
        (schemeReductionMap (Limits.pullback X.toC Y.toC) (schemePointAction act h p)) ∈
          Set.range U.ι
      rw [Scheme.Opens.range_ι]
      have hf : ((act h).asIso.hom ≫ reducedPullbackFst X.toC Y.toC) p =
          (reducedPullbackFst X.toC Y.toC ≫ (X.action h).asIso.hom) p :=
        congrArg (fun m => m p) (reducedPullbackSchemeAction_fst X.toC Y.toC X.action Y.action
          trivC hXover hYover h)
      exact hf.symm ▸ hUx h
    · change Limits.pullback.snd X.toC Y.toC
        (schemeReductionMap (Limits.pullback X.toC Y.toC) (schemePointAction act h p)) ∈
          Set.range V.ι
      rw [Scheme.Opens.range_ι]
      have hg : ((act h).asIso.hom ≫ reducedPullbackSnd X.toC Y.toC) p =
          (reducedPullbackSnd X.toC Y.toC ≫ (Y.action h).asIso.hom) p :=
        congrArg (fun m => m p) (reducedPullbackSchemeAction_snd X.toC Y.toC X.action Y.action
          trivC hXover hYover h)
      exact hg.symm ▸ hVy h
  let P : Object := {
    scheme := reducedPullback X.toC Y.toC
    toC := reducedPullbackFst X.toC Y.toC ≫ X.toC
    locally_finite_type := hLFT
    compact := hCompact
    separated := hSep
    reduced := reducedPullback_isReduced X.toC Y.toC
    action := act
    overC := fun h => by
      rw [← Category.assoc, reducedPullbackSchemeAction_fst, Category.assoc, X.overC]
    finite_level := hFiniteLevel
    good := hGood }
  refine ⟨P, ⟨{
    iso := CategoryTheory.Iso.refl _
    overC := Category.id_comp _
    fst_equivariant := fun h => by
      simp only [CategoryTheory.Iso.refl_hom, Category.id_comp]
      exact reducedPullbackSchemeAction_fst X.toC Y.toC X.action Y.action trivC hXover hYover h
    snd_equivariant := fun h => by
      simp only [CategoryTheory.Iso.refl_hom, Category.id_comp]
      exact reducedPullbackSchemeAction_snd X.toC Y.toC X.action Y.action trivC hXover hYover h }⟩⟩

/-- The product object. -/
def prodObj (X Y : Object) : Object := (exists_product X Y).choose

/-- The presentation of the product object. -/
def prodPres (X Y : Object) : ProductPresentation (prodObj X Y) X Y :=
  (exists_product X Y).choose_spec.some

/-- Any two presentations of a product are isomorphic, compatibly with the projections. -/
theorem exists_product_iso {P Q X Y : Object} (c : ProductPresentation P X Y)
    (d : ProductPresentation Q X Y) :
    ∃ e : Iso P Q, e.iso.hom ≫ d.fst.hom = c.fst.hom ∧ e.iso.hom ≫ d.snd.hom = c.snd.hom := by
  let eIso : P.scheme ≅ Q.scheme := c.iso ≪≫ d.iso.symm
  have hL : eIso.hom ≫ d.fst.hom = c.fst.hom := by
    change (c.iso.hom ≫ d.iso.inv) ≫ (d.iso.hom ≫ reducedPullbackFst X.toC Y.toC) =
      c.iso.hom ≫ reducedPullbackFst X.toC Y.toC
    simp only [Category.assoc, d.iso.inv_hom_id_assoc]
  have hR : eIso.hom ≫ d.snd.hom = c.snd.hom := by
    change (c.iso.hom ≫ d.iso.inv) ≫ (d.iso.hom ≫ reducedPullbackSnd X.toC Y.toC) =
      c.iso.hom ≫ reducedPullbackSnd X.toC Y.toC
    simp only [Category.assoc, d.iso.inv_hom_id_assoc]
  let m : Morphism P Q := d.morphismOfProjections eIso.hom c.fst c.snd hL hR
  exact ⟨⟨eIso, m.overC, m.equivariant⟩, hL, hR⟩

/-- The universal property of a presented product. -/
theorem exists_pair {P X Y Z : Object} (c : ProductPresentation P X Y) (f : Morphism Z X)
    (g : Morphism Z Y) : ∃ u : Morphism Z P, c.fst.comp u = f ∧ c.snd.comp u = g := by
  have := Z.reduced
  let M : Z.scheme ⟶ P.scheme :=
    reducedPullbackLift X.toC Y.toC f.hom g.hom (f.overC.trans g.overC.symm) ≫ c.iso.inv
  have hL : M ≫ c.fst.hom = f.hom := by
    dsimp only [M, ProductPresentation.fst]
    simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_fst]
  have hR : M ≫ c.snd.hom = g.hom := by
    dsimp only [M, ProductPresentation.snd]
    simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_snd]
  refine ⟨c.morphismOfProjections M f g hL hR, ?_, ?_⟩
  · exact morphism_ext hL
  · exact morphism_ext hR

/-- Associativity of products, compatibly with the last projection. -/
theorem exists_assoc_iso {X Y Z XY YZ P Q : Object} (a : ProductPresentation XY X Y)
    (b : ProductPresentation P XY Z) (c : ProductPresentation YZ Y Z)
    (d : ProductPresentation Q X YZ) :
    ∃ e : Iso P Q, e.iso.hom ≫ d.snd.hom ≫ c.snd.hom = b.snd.hom ∧
      e.iso.hom ≫ d.snd.hom ≫ c.fst.hom = b.fst.hom ≫ a.snd.hom ∧
      e.iso.hom ≫ d.fst.hom = b.fst.hom ≫ a.fst.hom := by
  obtain ⟨pYZ, hpYZ1, hpYZ2⟩ := exists_pair c (a.snd.comp b.fst) b.snd
  obtain ⟨f, hf1, hf2⟩ := exists_pair d (a.fst.comp b.fst) pYZ
  obtain ⟨qXY, hqXY1, hqXY2⟩ := exists_pair a d.fst (c.fst.comp d.snd)
  obtain ⟨g, hg1, hg2⟩ := exists_pair b qXY (c.snd.comp d.snd)
  have hf_fst : f.hom ≫ d.fst.hom = b.fst.hom ≫ a.fst.hom := congrArg Morphism.hom hf1
  have hf_snd : f.hom ≫ d.snd.hom = pYZ.hom := congrArg Morphism.hom hf2
  have hpYZ_fst : pYZ.hom ≫ c.fst.hom = b.fst.hom ≫ a.snd.hom := congrArg Morphism.hom hpYZ1
  have hpYZ_snd : pYZ.hom ≫ c.snd.hom = b.snd.hom := congrArg Morphism.hom hpYZ2
  have hg_fst : g.hom ≫ b.fst.hom = qXY.hom := congrArg Morphism.hom hg1
  have hg_snd : g.hom ≫ b.snd.hom = d.snd.hom ≫ c.snd.hom := congrArg Morphism.hom hg2
  have hqXY_fst : qXY.hom ≫ a.fst.hom = d.fst.hom := congrArg Morphism.hom hqXY1
  have hqXY_snd : qXY.hom ≫ a.snd.hom = d.snd.hom ≫ c.fst.hom := congrArg Morphism.hom hqXY2
  have hfg : f.hom ≫ g.hom = 𝟙 P.scheme := by
    apply b.hom_ext
    · apply a.hom_ext
      · calc
          ((f.hom ≫ g.hom) ≫ b.fst.hom) ≫ a.fst.hom =
              f.hom ≫ (g.hom ≫ b.fst.hom) ≫ a.fst.hom := by simp only [Category.assoc]
          _ = f.hom ≫ d.fst.hom := by rw [hg_fst, hqXY_fst]
          _ = (𝟙 P.scheme ≫ b.fst.hom) ≫ a.fst.hom := by rw [hf_fst, Category.id_comp]
      · calc
          ((f.hom ≫ g.hom) ≫ b.fst.hom) ≫ a.snd.hom =
              f.hom ≫ (g.hom ≫ b.fst.hom) ≫ a.snd.hom := by simp only [Category.assoc]
          _ = (f.hom ≫ d.snd.hom) ≫ c.fst.hom := by rw [hg_fst, hqXY_snd, Category.assoc]
          _ = (𝟙 P.scheme ≫ b.fst.hom) ≫ a.snd.hom := by rw [hf_snd, hpYZ_fst, Category.id_comp]
    · rw [Category.assoc, hg_snd, ← Category.assoc, hf_snd, hpYZ_snd, Category.id_comp]
  have hgf : g.hom ≫ f.hom = 𝟙 Q.scheme := by
    apply d.hom_ext
    · rw [Category.assoc, hf_fst, ← Category.assoc, hg_fst, hqXY_fst, Category.id_comp]
    · apply c.hom_ext
      · calc
          ((g.hom ≫ f.hom) ≫ d.snd.hom) ≫ c.fst.hom =
              g.hom ≫ (f.hom ≫ d.snd.hom) ≫ c.fst.hom := by simp only [Category.assoc]
          _ = (g.hom ≫ b.fst.hom) ≫ a.snd.hom := by rw [hf_snd, hpYZ_fst, Category.assoc]
          _ = (𝟙 Q.scheme ≫ d.snd.hom) ≫ c.fst.hom := by rw [hg_fst, hqXY_snd, Category.id_comp]
      · calc
          ((g.hom ≫ f.hom) ≫ d.snd.hom) ≫ c.snd.hom =
              g.hom ≫ (f.hom ≫ d.snd.hom) ≫ c.snd.hom := by simp only [Category.assoc]
          _ = g.hom ≫ b.snd.hom := by rw [hf_snd, hpYZ_snd]
          _ = (𝟙 Q.scheme ≫ d.snd.hom) ≫ c.snd.hom := by rw [hg_snd, Category.id_comp]
  refine ⟨⟨⟨f.hom, g.hom, hfg, hgf⟩, f.overC, f.equivariant⟩, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hf_snd, hpYZ_snd]
  · rw [← Category.assoc, hf_snd, hpYZ_fst]
  · exact hf_fst

/-- The product with a point is the second factor. -/
theorem snd_isIso_of_unit {P X Y : Object} (c : ProductPresentation P X Y) (h : IsIso X.toC) :
    IsIso c.snd.hom := by
  have := h
  have := Y.reduced
  let a : Y.scheme ⟶ X.scheme := Y.toC ≫ inv X.toC
  have ha : a ≫ X.toC = 𝟙 Y.scheme ≫ Y.toC := by
    dsimp only [a]
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  let u : Y.scheme ⟶ P.scheme := reducedPullbackLift X.toC Y.toC a (𝟙 Y.scheme) ha ≫ c.iso.inv
  have hu_fst : u ≫ c.fst.hom = a := by
    dsimp only [u, ProductPresentation.fst]
    simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_fst]
  have hu_snd : u ≫ c.snd.hom = 𝟙 Y.scheme := by
    dsimp only [u, ProductPresentation.snd]
    simp only [Category.assoc, c.iso.inv_hom_id_assoc, reducedPullbackLift_snd]
  refine ⟨u, ?_, hu_snd⟩
  apply c.hom_ext
  · rw [Category.assoc, hu_fst, Category.id_comp]
    dsimp only [a]
    rw [← Category.assoc, c.snd.overC, ← c.fst.overC, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  · rw [Category.assoc, hu_snd, Category.comp_id, Category.id_comp]

/-- The product of an empty variety with any variety is empty. -/
theorem isEmpty_of_left {P X Y : Object} (c : ProductPresentation P X Y)
    (h : IsEmpty X.scheme) : IsEmpty P.scheme :=
  ⟨fun p => h.false (c.fst.hom p)⟩

/-- A closed immersion in the first factor gives a closed immersion of products. -/
theorem map_closedImmersion {P Q X X' Y : Object} (c : ProductPresentation P X Y)
    (d : ProductPresentation Q X' Y) (f : Morphism X' X) (hf : IsClosedImmersion f.hom) :
    IsClosedImmersion (c.map d f (Morphism.id Y)).hom := by
  have := Q.reduced
  have := hf
  have : IsImmersion (Morphism.id Y).hom := inferInstanceAs (IsImmersion (𝟙 Y.scheme))
  have : IsImmersion (c.map d f (Morphism.id Y)).hom := c.map_immersion d f (Morphism.id Y)
  apply reduced_immersion_closed_of_range
  rw [ProductPresentation.map_range]
  have hY : Set.range (Morphism.id Y).hom = Set.univ := Set.range_id
  rw [hY, Set.preimage_univ, Set.inter_univ]
  exact f.hom.isClosedEmbedding.isClosed_range.preimage c.fst.hom.continuous

/-- An open immersion in the first factor gives an open immersion of products. -/
theorem map_openImmersion {P Q X X' Y : Object} (c : ProductPresentation P X Y)
    (d : ProductPresentation Q X' Y) (f : Morphism X' X) (hf : IsOpenImmersion f.hom) :
    IsOpenImmersion (c.map d f (Morphism.id Y)).hom := by
  have := Q.reduced
  have := P.reduced
  have := hf
  have : IsImmersion (Morphism.id Y).hom := inferInstanceAs (IsImmersion (𝟙 Y.scheme))
  have : IsImmersion (c.map d f (Morphism.id Y)).hom := c.map_immersion d f (Morphism.id Y)
  apply reduced_immersion_open_of_range
  rw [ProductPresentation.map_range]
  have hY : Set.range (Morphism.id Y).hom = Set.univ := Set.range_id
  rw [hY, Set.preimage_univ, Set.inter_univ]
  exact f.hom.isOpenEmbedding.isOpen_range.preimage c.fst.hom.continuous

/-- A closed immersion in the second factor gives a closed immersion of products. -/
theorem map_closedImmersion_right {P Q X Y Y' : Object} (c : ProductPresentation P X Y)
    (d : ProductPresentation Q X Y') (g : Morphism Y' Y) (hg : IsClosedImmersion g.hom) :
    IsClosedImmersion (c.map d (Morphism.id X) g).hom := by
  have := Q.reduced
  have := hg
  have : IsImmersion (Morphism.id X).hom := inferInstanceAs (IsImmersion (𝟙 X.scheme))
  have : IsImmersion (c.map d (Morphism.id X) g).hom := c.map_immersion d (Morphism.id X) g
  apply reduced_immersion_closed_of_range
  rw [ProductPresentation.map_range]
  have hX : Set.range (Morphism.id X).hom = Set.univ := Set.range_id
  rw [hX, Set.preimage_univ, Set.univ_inter]
  exact g.hom.isClosedEmbedding.isClosed_range.preimage c.snd.hom.continuous

/-- An open immersion in the second factor gives an open immersion of products. -/
theorem map_openImmersion_right {P Q X Y Y' : Object} (c : ProductPresentation P X Y)
    (d : ProductPresentation Q X Y') (g : Morphism Y' Y) (hg : IsOpenImmersion g.hom) :
    IsOpenImmersion (c.map d (Morphism.id X) g).hom := by
  have := Q.reduced
  have := P.reduced
  have := hg
  have : IsImmersion (Morphism.id X).hom := inferInstanceAs (IsImmersion (𝟙 X.scheme))
  have : IsImmersion (c.map d (Morphism.id X) g).hom := c.map_immersion d (Morphism.id X) g
  apply reduced_immersion_open_of_range
  rw [ProductPresentation.map_range]
  have hX : Set.range (Morphism.id X).hom = Set.univ := Set.range_id
  rw [hX, Set.preimage_univ, Set.univ_inter]
  exact g.hom.isOpenEmbedding.isOpen_range.preimage c.snd.hom.continuous

end MotivicDuality.Section2
