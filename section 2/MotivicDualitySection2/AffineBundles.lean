import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.Data.Finsupp.Option
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import FubiniTheorems.Decomposition.AffineSpaceProducts
import FubiniTheorems.Decomposition.AffineVarietyObjects
import FubiniTheorems.Decomposition.FiniteAffineVarietyPresentations
import MotivicDualitySection2.EquivariantFrames
import MotivicDualitySection2.ModuleStructure
import MotivicDualitySection2.Pullback
import MotivicDualitySection2.RelativeConstructible

/-!
# Equivariant affine bundles

Charts are expressed as pullback squares, with affine-linear changes of fibre
coordinates. The affine spaces in the charts are schemes over the respective opens.

Over an affine base, the global affine-linear functions form a finite projective
module. Averaging splits off the constant functions equivariantly, and the
kernel of that splitting generates the coordinate algebra as a symmetric
algebra. Eigenframes give linear product presentations over an invariant
principal open cover. Scissors give the relative class formula over general bases.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open scoped BigOperators

/-- A trivialization over an open, given by the cartesian map from affine space to the total space. -/
structure AffineBundleChart {X Y : Scheme.{0}} (p : X ⟶ Y) (r : ℕ) (U : Y.Opens) where
  /-- The map from the affine space model to the total space. -/
  toTotal : 𝔸(Fin r; U.toScheme) ⟶ X
  /-- The affine space model is the pullback of the total space to the chart open. -/
  cartesian : IsPullback toTotal (𝔸(Fin r; U.toScheme) ↘ U.toScheme) p U.ι

namespace AffineBundleChart

variable {r : ℕ} {T V : Scheme.{0}}

/-- The map over `g` with fibre coordinate formula `x ↦ A x + b`. -/
def affineMap (g : T ⟶ V) (A : Matrix (Fin r) (Fin r) Γ(T, ⊤))
    (b : Fin r → Γ(T, ⊤)) : 𝔸(Fin r; T) ⟶ 𝔸(Fin r; V) :=
  AffineSpace.homOfVector ((𝔸(Fin r; T) ↘ T) ≫ g)
    (fun k => (∑ l, (𝔸(Fin r; T) ↘ T).appTop (A k l) * AffineSpace.coord T l) +
      (𝔸(Fin r; T) ↘ T).appTop (b k))

@[simp, reassoc]
private theorem affineMap_over (g : T ⟶ V) (A : Matrix (Fin r) (Fin r) Γ(T, ⊤))
    (b : Fin r → Γ(T, ⊤)) :
    affineMap g A b ≫ (𝔸(Fin r; V) ↘ V) = (𝔸(Fin r; T) ↘ T) ≫ g :=
  AffineSpace.homOfVector_over _ _

@[reassoc]
private theorem affineMap_map {W : Scheme.{0}} (g : T ⟶ V) (h : V ⟶ W)
    (A : Matrix (Fin r) (Fin r) Γ(T, ⊤)) (b : Fin r → Γ(T, ⊤)) :
    affineMap g A b ≫ AffineSpace.map (Fin r) h = affineMap (g ≫ h) A b := by
  apply AffineSpace.hom_ext
  · simp only [AffineSpace.map_over, Category.assoc, affineMap_over_assoc, affineMap_over]
  · intro k
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
      affineMap, AffineSpace.homOfVector_appTop_coord]

@[reassoc]
private theorem map_affineMap {W : Scheme.{0}} (h : W ⟶ T) (g : T ⟶ V)
    (A : Matrix (Fin r) (Fin r) Γ(T, ⊤)) (b : Fin r → Γ(T, ⊤)) :
    AffineSpace.map (Fin r) h ≫ affineMap g A b =
      affineMap (h ≫ g) (A.map h.appTop) (h.appTop ∘ b) := by
  apply AffineSpace.hom_ext
  · simp only [Category.assoc, affineMap_over, AffineSpace.map_over_assoc]
  · intro k
    have hcoeff (x : Γ(T, ⊤)) :
        (AffineSpace.map (Fin r) h).appTop ((𝔸(Fin r; T) ↘ T).appTop x) =
          (𝔸(Fin r; W) ↘ W).appTop (h.appTop x) := by
      simp only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.map_over]
    simp only [affineMap, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.homOfVector_appTop_coord, map_add, map_sum, map_mul, hcoeff,
      AffineSpace.map_appTop_coord, Matrix.map_apply, Function.comp_apply]

variable {X Y : Scheme.{0}} {p : X ⟶ Y} {U U' : Y.Opens}

/-- The map on the total space is affine-linear in two charts over the given base map.
The overlap is tested by maps into both opens over that base map. Taking the overlap itself
recovers its coordinate formula, and pullback gives the same formula on each test scheme. -/
def IsAffineLinearOver (c : AffineBundleChart p r U) (d : AffineBundleChart p r U')
    (g : Y ⟶ Y) (e : X ⟶ X) : Prop :=
  ∀ (W : Scheme.{0}) (u : W ⟶ U.toScheme) (v : W ⟶ U'.toScheme),
    u ≫ U.ι ≫ g = v ≫ U'.ι →
    ∃ (A : Matrix (Fin r) (Fin r) Γ(W, ⊤)) (b : Fin r → Γ(W, ⊤)), IsUnit A.det ∧
      AffineSpace.map (Fin r) u ≫ c.toTotal ≫ e = affineMap v A b ≫ d.toTotal

/-- Affine linearity can be checked on the overlap itself by using its two projection maps. -/
theorem isAffineLinearOver_iff {W : Scheme.{0}} (c : AffineBundleChart p r U)
    (d : AffineBundleChart p r U') (g : Y ⟶ Y) (e : X ⟶ X) (u : W ⟶ U.toScheme)
    (v : W ⟶ U'.toScheme) (overlap : IsPullback u v (U.ι ≫ g) U'.ι) :
    c.IsAffineLinearOver d g e ↔
      ∃ (A : Matrix (Fin r) (Fin r) Γ(W, ⊤)) (b : Fin r → Γ(W, ⊤)), IsUnit A.det ∧
        AffineSpace.map (Fin r) u ≫ c.toTotal ≫ e = affineMap v A b ≫ d.toTotal := by
  refine ⟨fun H => H W u v overlap.w, ?_⟩
  rintro ⟨A, b, hA, h⟩ T a z haz
  let k := overlap.lift a z (by simpa only [Category.assoc] using haz)
  have hku : k ≫ u = a := overlap.lift_fst ..
  have hkv : k ≫ v = z := overlap.lift_snd ..
  refine ⟨A.map k.appTop, k.appTop ∘ b, ?_, ?_⟩
  · change IsUnit (k.appTop.hom.mapMatrix A).det
    rw [← k.appTop.hom.map_det]
    exact hA.map k.appTop.hom
  · simpa only [← AffineSpace.map_comp_assoc, hku, map_affineMap_assoc, hkv] using
      congrArg (AffineSpace.map (Fin r) k ≫ ·) h

end AffineBundleChart

/-- A rank-`r` equivariant affine bundle, with a finite affine open cover whose
chart transitions and action maps are affine-linear in the fibre coordinates. -/
structure EquivariantAffineBundle {E Y : Object} (π : Morphism E Y) (r : ℕ) where
  /-- The chart index type. -/
  index : Type
  /-- There are finitely many charts. -/
  finite : Finite index
  /-- The chart opens in the base. -/
  opens : index → Y.scheme.Opens
  /-- The chart opens are affine. -/
  affine : ∀ j, IsAffineOpen (opens j)
  /-- The chart opens cover the base. -/
  cover : IsOpenCover opens
  /-- The trivialization on each chart open. -/
  chart : ∀ j, AffineBundleChart π.hom r (opens j)
  /-- The action is affine-linear in the charts. The identity gives the chart transitions. -/
  action : ∀ q j k, (chart j).IsAffineLinearOver (chart k)
    (Y.action q).asIso.hom (E.action q).asIso.hom

namespace EquivariantAffineBundle

variable {E Y Z : Object} {π : Morphism E Y} {r : ℕ}

/-- The projection of an equivariant affine bundle is an affine morphism. -/
theorem isAffineHom (B : EquivariantAffineBundle π r) : IsAffineHom π.hom := by
  apply IsZariskiLocalAtTarget.of_iSup_eq_top B.opens B.cover
  intro j
  let h := isPullback_morphismRestrict π.hom (B.opens j)
  let e := (B.chart j).cartesian.isoPullback ≪≫ h.flip.isoPullback.symm
  have he : e.hom ≫ (π.hom ∣_ B.opens j) = 𝔸(Fin r; (B.opens j).toScheme) ↘ _ := by
    simp only [e, CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom, Category.assoc]
    rw [h.flip.isoPullback_inv_snd, (B.chart j).cartesian.isoPullback_hom_snd]
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsAffineHom e.hom, he]
  infer_instance

@[reassoc]
private theorem restrict_comm (i : Morphism Z Y) [IsImmersion i.hom] :
    (commonImmersionLeft π i).hom ≫ π.hom = (commonImmersionRight π i).hom ≫ i.hom :=
  reducedPullback_condition π.hom i.hom

private def liftChart (i : Morphism Z Y) [IsImmersion i.hom] {U : Y.scheme.Opens}
    (c : AffineBundleChart π.hom r U) (W : Z.scheme.Opens) (u : W.toScheme ⟶ U.toScheme)
    (hu : u ≫ U.ι = W.ι ≫ i.hom) :
    AffineBundleChart (commonImmersionRight π i).hom r W := by
  letI := Z.reduced
  let p := commonImmersionLeft π i
  let q := commonImmersionRight π i
  let a := AffineSpace.map (Fin r) u ≫ c.toTotal
  let proj := 𝔸(Fin r; W.toScheme) ↘ W.toScheme
  have square : IsPullback a proj π.hom (W.ι ≫ i.hom) :=
    hu ▸ (AffineSpace.isPullback_map u).paste_horiz c.cartesian
  let φ : 𝔸(Fin r; W.toScheme) ⟶ (commonImmersionObject π i).scheme :=
    reducedPullbackLift π.hom i.hom a (proj ≫ W.ι) (by simpa only [Category.assoc] using square.w)
  have hφp : φ ≫ p.hom = a := reducedPullbackLift_fst ..
  have hφq : φ ≫ q.hom = proj ≫ W.ι := reducedPullbackLift_snd ..
  refine ⟨φ, IsPullback.of_isLimit' ⟨hφq⟩ ?_⟩
  let lift (s : PullbackCone q.hom W.ι) : s.pt ⟶ 𝔸(Fin r; W.toScheme) :=
    square.lift (s.fst ≫ p.hom) s.snd (by
      rw [Category.assoc, restrict_comm, ← Category.assoc, s.condition, Category.assoc])
  have lift_p (s : PullbackCone q.hom W.ι) : lift s ≫ a = s.fst ≫ p.hom :=
    square.lift_fst ..
  have lift_proj (s : PullbackCone q.hom W.ι) : lift s ≫ proj = s.snd :=
    square.lift_snd ..
  refine PullbackCone.IsLimit.mk _ lift (fun s => ?_) lift_proj (fun s m h₁ h₂ => ?_)
  · apply reducedPullback_hom_ext π.hom i.hom
    · change (lift s ≫ φ) ≫ p.hom = s.fst ≫ p.hom
      rw [Category.assoc, hφp, lift_p]
    · change (lift s ≫ φ) ≫ q.hom = s.fst ≫ q.hom
      rw [Category.assoc, hφq, ← Category.assoc, lift_proj, s.condition]
  · apply square.hom_ext
    · rw [lift_p, ← h₁, Category.assoc, hφp]
    · exact h₂.trans (lift_proj s).symm

private theorem liftChart_fst (i : Morphism Z Y) [IsImmersion i.hom] {U : Y.scheme.Opens}
    (c : AffineBundleChart π.hom r U) (W : Z.scheme.Opens) (u : W.toScheme ⟶ U.toScheme)
    (hu : u ≫ U.ι = W.ι ≫ i.hom) :
    (liftChart i c W u hu).toTotal ≫ (commonImmersionLeft π i).hom =
      AffineSpace.map (Fin r) u ≫ c.toTotal := by
  let := Z.reduced
  exact reducedPullbackLift_fst ..

private structure AffineRefinement (B : EquivariantAffineBundle π r) (i : Morphism Z Y) where
  index : Type
  finite : Finite index
  opens : index → Z.scheme.Opens
  original : index → B.index
  cover : IsOpenCover opens
  affine : ∀ k, IsAffineOpen (opens k)
  le_preimage : ∀ k, opens k ≤ i.hom ⁻¹ᵁ B.opens (original k)

private theorem exists_affine_refinement (B : EquivariantAffineBundle π r) (i : Morphism Z Y) :
    Nonempty (AffineRefinement B i) := by
  let := Z.compact
  have hcover : IsOpenCover (fun j => i.hom ⁻¹ᵁ B.opens j) := B.cover.comap i.hom.base.hom
  have hrefine (z : Z.scheme) :
      ∃ (j : B.index) (W : Z.scheme.Opens),
        IsAffineOpen W ∧ z ∈ W ∧ W ≤ i.hom ⁻¹ᵁ B.opens j := by
    obtain ⟨j, hj⟩ := hcover.exists_mem z
    obtain ⟨W, ha, hz, hW⟩ := exists_isAffineOpen_mem_and_subset hj
    exact ⟨j, W, ha, hz, hW⟩
  choose j W hWa hWz hWle using hrefine
  have hW : IsOpenCover W := by
    exact le_antisymm le_top (fun z _ => Opens.mem_iSup.mpr ⟨z, hWz z⟩)
  obtain ⟨s, hs⟩ := hW.exists_finite_of_compactSpace
  exact ⟨⟨s, inferInstance, fun k : s => W k, fun k : s => j k, hs,
    fun k => hWa k, fun k => hWle k⟩⟩

/-- Restriction to an invariant locally closed subvariety preserves equivariant affine bundles. -/
def restrict (B : EquivariantAffineBundle π r) (i : Morphism Z Y) [IsImmersion i.hom] :
    EquivariantAffineBundle (commonImmersionRight π i) r := by
  let R := Classical.choice (exists_affine_refinement B i)
  let J := R.index
  let W := R.opens
  let j := R.original
  let u (k : J) : (W k).toScheme ⟶ (B.opens (j k)).toScheme :=
    IsOpenImmersion.lift (B.opens (j k)).ι ((W k).ι ≫ i.hom) (by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact R.le_preimage k z.2)
  have hu (k : J) : u k ≫ (B.opens (j k)).ι = (W k).ι ≫ i.hom :=
    IsOpenImmersion.lift_fac ..
  let d (k : J) := liftChart i (B.chart (j k)) (W k) (u k) (hu k)
  let p := commonImmersionLeft π i
  let q := commonImmersionRight π i
  have hd (k : J) :
      (d k).toTotal ≫ p.hom = AffineSpace.map (Fin r) (u k) ≫ (B.chart (j k)).toTotal :=
    liftChart_fst ..
  refine ⟨J, R.finite, W, R.affine, R.cover, d, ?_⟩
  intro η k l T a b hab
  have hbase :
      (a ≫ u k) ≫ (B.opens (j k)).ι ≫ (Y.action η).asIso.hom =
        (b ≫ u l) ≫ (B.opens (j l)).ι := by
    calc
      _ = a ≫ (u k ≫ (B.opens (j k)).ι) ≫ (Y.action η).asIso.hom := by
        simp only [Category.assoc]
      _ = (a ≫ (W k).ι ≫ (Z.action η).asIso.hom) ≫ i.hom := by
        rw [hu]
        simp only [Category.assoc, i.equivariant]
      _ = _ := by
        rw [hab]
        simp only [Category.assoc, hu]
  obtain ⟨A, t, hA, h⟩ := B.action η (j k) (j l) T (a ≫ u k) (b ≫ u l) hbase
  refine ⟨A, t, hA, ?_⟩
  apply reducedPullback_hom_ext π.hom i.hom
  · change (_ ≫ (d k).toTotal ≫ _) ≫ p.hom = (_ ≫ (d l).toTotal) ≫ p.hom
    simpa only [Category.assoc, p.equivariant, reassoc_of% hd, hd, AffineSpace.map_comp,
      AffineBundleChart.affineMap_map_assoc] using h
  · change (AffineSpace.map (Fin r) a ≫ (d k).toTotal ≫ _) ≫ q.hom =
      (AffineBundleChart.affineMap b A t ≫ (d l).toTotal) ≫ q.hom
    calc
      _ = (AffineSpace.map (Fin r) a ≫ (𝔸(Fin r; (W k).toScheme) ↘ (W k).toScheme)) ≫
          (W k).ι ≫ (Z.action η).asIso.hom := by
        simp only [Category.assoc, q.equivariant]
        rw [← Category.assoc (d k).toTotal, (d k).cartesian.w, Category.assoc]
      _ = (𝔸(Fin r; T) ↘ T) ≫ b ≫ (W l).ι := by
        rw [AffineSpace.map_over, Category.assoc, hab]
      _ = _ := by
        rw [Category.assoc, (d l).cartesian.w, AffineBundleChart.affineMap_over_assoc]

end EquivariantAffineBundle

/-! ## Scissors and linear products -/

namespace K0

private theorem affineBundle_morphism_ext {X Y : Object} {f g : Morphism X Y}
    (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

/-- The class of trivial affine space is the corresponding power of the affine line. -/
theorem ringClass_trivialAffine_pow (r : ℕ) :
    ringClass (rationalAffineObject (fun _ : Fin r => (0 : ℚ))) =
      ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r := by
  have h := PuiseuxOriginal.DiagonalConstructible.affineSpace_class r (fun _ : Fin r => (0 : ℚ))
  have h' : objectClass (rationalAffineObject (fun _ : Fin r => (0 : ℚ))) =
      objectClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r := by
    rw [← PuiseuxOriginal.DiagonalConstructible.toVarietyRing_affineSpace,
      ← PuiseuxOriginal.DiagonalConstructible.toVarietyRing_affineSpace, ← map_pow]
    congr 1
    simpa only [PuiseuxOriginal.DiagonalConstructible.affineLine, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] using h
  simpa only [ringClass, map_pow] using congrArg (Ideal.Quotient.mk linearActionIdeal) h'

/-- A product with a finite linear representation has the class of a product with trivial affine space. -/
theorem cls_linearAffineProduct {S P : Object} (X : Rel S) (N : ℕ+) (r : ℕ) (ρ : LinearRep N r)
    (p : ProductPresentation P (finiteLinearAffineObject N ρ) X.source) :
    cls ⟨P, X.map.comp p.snd⟩ =
      ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r • cls X := by
  rw [cls_ext X p, ← extHom_cls, extHom_linear N r ρ, extHom_iso (trivialFiniteAffineIso r N),
    ← ringClass_smul, ringClass_trivialAffine_pow]

private theorem cls_affineBundle_piecewise {E Y S : Object} {r : ℕ} (π : Morphism E Y)
    (f : Morphism Y S) (c : ImmersedPresentation Y Set.univ)
    (h : ∀ i : c.index, letI := c.immersion i
      cls ⟨commonImmersionObject π (c.inclusion i),
        (f.comp (c.inclusion i)).comp (commonImmersionRight π (c.inclusion i))⟩ =
        ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r •
          cls ⟨c.piece i, f.comp (c.inclusion i)⟩) :
    cls ⟨E, f.comp π⟩ =
      ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r • cls ⟨Y, f⟩ := by
  let := c.finite
  let (i : c.index) := c.immersion i
  let Z (i : c.index) := commonImmersionObject π (c.inclusion i)
  let j (i : c.index) := commonImmersionLeft π (c.inclusion i)
  let q (i : c.index) := commonImmersionRight π (c.inclusion i)
  let (i : c.index) : IsImmersion (j i).hom := reducedPullbackFst_immersion π (c.inclusion i)
  have hpart (y : Y.scheme) : ∃! i, y ∈ Set.range (c.inclusion i).hom :=
    (c.partition y).mp (Set.mem_univ y)
  have hpartE (x : E.scheme) : ∃! i, x ∈ Set.range (j i).hom := by
    have hr (i : c.index) : Set.range (j i).hom = π.hom ⁻¹' Set.range (c.inclusion i).hom :=
      reducedPullbackFst_range π.hom (c.inclusion i).hom
    simpa only [hr, Set.mem_preimage] using hpart (π.hom x)
  calc
    cls ⟨E, f.comp π⟩ = ∑ i, cls ⟨Z i, (f.comp π).comp (j i)⟩ :=
      cls_finite_immersed_partition ⟨E, f.comp π⟩ Z j hpartE
    _ = ∑ i, ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r •
          cls ⟨c.piece i, f.comp (c.inclusion i)⟩ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : (f.comp π).comp (j i) = (f.comp (c.inclusion i)).comp (q i) := by
        apply affineBundle_morphism_ext
        change (j i).hom ≫ π.hom ≫ f.hom = (q i).hom ≫ (c.inclusion i).hom ≫ f.hom
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ f.hom) (reducedPullback_condition π.hom (c.inclusion i).hom)
      rw [hc]
      exact h i
    _ = ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r • cls ⟨Y, f⟩ := by
      rw [← Finset.smul_sum, ← cls_finite_immersed_partition ⟨Y, f⟩ c.piece c.inclusion hpart]

/-- The affine-bundle class formula for morphisms that are linear products on an invariant stratification. -/
theorem cls_affineBundle_of_stratification {E Y S : Object} {r : ℕ} (π : Morphism E Y)
    (f : Morphism Y S) (c : ImmersedPresentation Y Set.univ)
    (h : ∀ i : c.index, letI := c.immersion i
      ∃ (N : ℕ+) (ρ : LinearRep N r)
        (p : ProductPresentation (commonImmersionObject π (c.inclusion i))
          (finiteLinearAffineObject N ρ) (c.piece i)),
        p.snd = commonImmersionRight π (c.inclusion i)) :
    cls ⟨E, f.comp π⟩ =
      ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r • cls ⟨Y, f⟩ := by
  apply cls_affineBundle_piecewise π f c
  intro i
  let := c.immersion i
  obtain ⟨N, ρ, p, hp⟩ := h i
  rw [← hp]
  exact cls_linearAffineProduct ⟨c.piece i, f.comp (c.inclusion i)⟩ N r ρ p

/-- The affine-bundle class formula on affine bases implies the formula on all bases. -/
private theorem cls_affineBundle_of_affine {E Y S : Object} {r : ℕ} {π : Morphism E Y}
    (B : EquivariantAffineBundle π r) (f : Morphism Y S)
    (h : ∀ {E' Y' : Object} {π' : Morphism E' Y'}, IsAffine Y'.scheme →
      EquivariantAffineBundle π' r → ∀ f' : Morphism Y' S,
      cls ⟨E', f'.comp π'⟩ =
        ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r • cls ⟨Y', f'⟩) :
    cls ⟨E, f.comp π⟩ =
      ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r • cls ⟨Y, f⟩ := by
  obtain ⟨c⟩ := finite_affine_variety_presentation Y
  apply cls_affineBundle_piecewise π f c.presentation
  intro i
  let := c.presentation.immersion i
  exact h (c.affine i) (B.restrict (c.presentation.inclusion i)) (f.comp (c.presentation.inclusion i))

private theorem sum_push_restrict_of_partition {Y : Object} {ι : Type} [Fintype ι]
    (Z : ι → Object) (j : ∀ i, Morphism (Z i) Y) [∀ i, IsImmersion (j i).hom]
    (hpart : ∀ y : Y.scheme, ∃! i, y ∈ Set.range (j i).hom) (a : K0 Y) :
    a = ∑ i, push (j i) (restrict (j i) a) := by
  have h : AddMonoidHom.id (K0 Y) = ∑ i, (push (j i)).comp (restrict (j i)) := by
    apply hom_ext
    intro X
    simp only [AddMonoidHom.id_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply,
      restrict_cls, push_cls]
    let Z' (i : ι) := commonImmersionObject X.map (j i)
    let k (i : ι) := commonImmersionLeft X.map (j i)
    let (i : ι) : IsImmersion (k i).hom := reducedPullbackFst_immersion X.map (j i)
    have hpart' (x : X.source.scheme) : ∃! i, x ∈ Set.range (k i).hom := by
      have hr (i : ι) : Set.range (k i).hom = X.map.hom ⁻¹' Set.range (j i).hom :=
        reducedPullbackFst_range X.map.hom (j i).hom
      simpa only [hr, Set.mem_preimage] using hpart (X.map.hom x)
    refine (cls_finite_immersed_partition X Z' k hpart').trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    change cls ⟨Z' i, X.map.comp (k i)⟩ =
      cls ⟨Z' i, (j i).comp (commonImmersionRight X.map (j i))⟩
    exact congrArg (fun m => cls ⟨Z' i, m⟩)
      (affineBundle_morphism_ext (reducedPullback_condition X.map.hom (j i).hom))
  exact (congrArg (fun g : K0 Y →+ K0 Y => g a) h).trans (AddMonoidHom.finsetSum_apply _ _ _)

private def liftToOpen {X Y Z : Object} (j : Morphism Y Z) [IsOpenImmersion j.hom]
    (k : Morphism X Z) (h : Set.range k.hom ⊆ Set.range j.hom) : Morphism X Y where
  hom := IsOpenImmersion.lift j.hom k.hom h
  overC := by rw [← j.overC, ← Category.assoc, IsOpenImmersion.lift_fac, k.overC]
  equivariant η := by
    apply (cancel_mono j.hom).mp
    rw [Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, j.equivariant,
      ← Category.assoc, IsOpenImmersion.lift_fac, k.equivariant]

/-- Relative classes that agree on an invariant open cover agree over the whole base. -/
private theorem eq_of_restrict_openCover {Y : Object} {ι : Type} {U : ι → Object}
    (j : ∀ i, Morphism (U i) Y) [∀ i, IsOpenImmersion (j i).hom]
    (hcover : ∀ y : Y.scheme, ∃ i, y ∈ Set.range (j i).hom) {a b : K0 Y}
    (h : ∀ i, restrict (j i) a = restrict (j i) b) : a = b := by
  let := Y.compact
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun i => Set.range (j i).hom) (fun i => (j i).hom.isOpenEmbedding.isOpen_range)
    (fun y _ => Set.mem_iUnion.mpr (hcover y))
  let n := Fintype.card ↥t
  let e : Fin n ≃ ↥t := (Fintype.equivFin ↥t).symm
  let V (i : Fin n) : Y.scheme.Opens :=
    ⟨Set.range (j (e i : ι)).hom, (j (e i : ι)).hom.isOpenEmbedding.isOpen_range⟩
  have hV (y : Y.scheme) : ∃ i, y ∈ V i := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ y))
    obtain ⟨him, hy⟩ := Set.mem_iUnion.mp hi
    refine ⟨e.symm ⟨i, him⟩, ?_⟩
    change y ∈ Set.range (j (e (e.symm ⟨i, him⟩) : ι)).hom
    rw [e.apply_symm_apply]
    exact hy
  let W := orderedOpenPiece V
  have hW (i : Fin n) : IsLocallyClosed (W i) := by
    have he : W i = (V i : Set Y.scheme) \ ⋃ k, ⋃ (_ : k < i), (V k : Set Y.scheme) := by
      ext x
      simp only [W, orderedOpenPiece, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, not_exists]
      rfl
    rw [he]
    exact (V i).isOpen.isLocallyClosed.inter
      (isOpen_iUnion fun k => isOpen_iUnion fun _ : k < i => (V k).isOpen).isClosed_compl.isLocallyClosed
  have hiW (i : Fin n) : Y.Invariant (W i) :=
    fun η => orderedOpenPiece_invariant V (schemePointAction Y.action η)
      (fun k => (j (e k : ι)).range_invariant η) i
  let Z (i : Fin n) := subsetObject Y (W i) (hW i) (hiW i)
  let k (i : Fin n) := subsetInclusion Y (W i) (hW i) (hiW i)
  let (i : Fin n) : IsImmersion (k i).hom := subsetInclusion_immersion Y (W i) (hW i) (hiW i)
  have hr (i : Fin n) : Set.range (k i).hom = W i := subsetInclusion_range Y (W i) (hW i) (hiW i)
  have hpart (y : Y.scheme) : ∃! i, y ∈ Set.range (k i).hom := by
    simpa only [hr] using orderedOpenPiece_unique V hV y
  refine (sum_push_restrict_of_partition Z k hpart a).trans
    ((Finset.sum_congr rfl fun i _ => congrArg (push (k i)) ?_).trans
      (sum_push_restrict_of_partition Z k hpart b).symm)
  have hsub : Set.range (k i).hom ⊆ Set.range (j (e i : ι)).hom := by
    rw [hr]
    exact fun _ hy => hy.1
  let l := liftToOpen (j (e i : ι)) (k i) hsub
  have hl : (j (e i : ι)).comp l = k i :=
    affineBundle_morphism_ext (IsOpenImmersion.lift_fac _ _ _)
  rw [← pullback_eq_restrict (k i), ← hl, pullback_comp, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, pullback_eq_restrict (j (e i : ι)), h]

private theorem restrict_cls_base {U Y : Object} (j : Morphism U Y) [IsImmersion j.hom] :
    restrict j (cls ⟨Y, Morphism.id Y⟩) = cls ⟨U, Morphism.id U⟩ := by
  rw [restrict_cls]
  let k := commonImmersionRight (Morphism.id Y) j
  let : IsImmersion (Morphism.id Y).hom := inferInstanceAs (IsImmersion (𝟙 Y.scheme))
  let : IsImmersion (Morphism.id U).hom := inferInstanceAs (IsImmersion (𝟙 U.scheme))
  let : IsImmersion k.hom := reducedPullbackSnd_immersion (Morphism.id Y) j
  have range_id (X : Object) : Set.range (Morphism.id X).hom = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨x, by simp [Morphism.id]⟩
  have hk : Set.range k.hom = Set.range (Morphism.id U).hom := by
    change Set.range (reducedPullbackSnd (Morphism.id Y).hom j.hom) = _
    rw [reducedPullbackSnd_range, range_id, range_id, Set.preimage_univ]
  let := (commonImmersionObject (Morphism.id Y) j).reduced
  let := U.reduced
  change cls ⟨_, k⟩ = cls ⟨U, Morphism.id U⟩
  exact cls_iso ⟨immersedPresentationIso k (Morphism.id U) hk,
    reducedImmersionIso_fac k.hom (Morphism.id U).hom hk⟩

/-- The affine-bundle class formula for linear products over an invariant open cover. -/
theorem cls_affineBundle_of_openCover {E Y S : Object} {r : ℕ} (π : Morphism E Y)
    (f : Morphism Y S) {ι : Type} {U : ι → Object}
    (j : ∀ i, Morphism (U i) Y) [∀ i, IsOpenImmersion (j i).hom]
    (hcover : ∀ y : Y.scheme, ∃ i, y ∈ Set.range (j i).hom)
    (h : ∀ i, ∃ (N : ℕ+) (ρ : LinearRep N r)
      (p : ProductPresentation (commonImmersionObject π (j i))
        (finiteLinearAffineObject N ρ) (U i)), p.snd = commonImmersionRight π (j i)) :
    cls ⟨E, f.comp π⟩ =
      ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r • cls ⟨Y, f⟩ := by
  let L := ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r
  have hy : cls ⟨E, π⟩ = L • cls ⟨Y, Morphism.id Y⟩ := by
    apply eq_of_restrict_openCover j hcover
    intro i
    obtain ⟨N, ρ, p, hp⟩ := h i
    have hs := (restrictL (j i)).map_smul L (cls ⟨Y, Morphism.id Y⟩)
    rw [restrictL_apply, restrictL_apply, restrict_cls_base] at hs
    rw [hs, restrict_cls]
    change cls ⟨_, commonImmersionRight π (j i)⟩ = L • cls ⟨U i, Morphism.id (U i)⟩
    rw [← hp]
    have hcomp : (Morphism.id (U i)).comp p.snd = p.snd :=
      affineBundle_morphism_ext (Category.comp_id _)
    simpa only [hcomp] using cls_linearAffineProduct ⟨U i, Morphism.id (U i)⟩ N r ρ p
  have hf : f.comp (Morphism.id Y) = f := affineBundle_morphism_ext (Category.id_comp _)
  simpa only [map_smul, pushL_apply, push_cls, Rel.push, hf] using congrArg (pushL f) hy

end K0

/-! ## Eigenframes on affine bases -/

section AffineEigenframeCover

variable {N : ℕ+} {A P : Type*} [CommRing A] [Algebra ℂ A]
  [AddCommGroup P] [Module A P] [Module ℂ P] [IsScalarTower ℂ A P]
  [Module.Finite A P] [Module.Projective A P]

/-- A semilinear action on a finite projective module of constant rank admits eigenframes
on a finite cover by invariant principal opens. -/
theorem exists_finite_eigenframe_cover
    (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A))
    (σ : Representation ℂ (rootsOfUnity (N : ℕ) ℂ) P)
    (hσ : ∀ g (x : A) (v : P), σ g (x • v) = ρ g x • σ g v)
    {r : ℕ} (hr : ∀ n : PrimeSpectrum A, Module.rankAtStalk P n = r) :
    ∃ t : Finset (fixedSubalgebra ρ),
      (∀ n : PrimeSpectrum A, ∃ f ∈ t, (f : A) ∉ n.asIdeal) ∧
      ∀ f ∈ t, ∃ (a : Fin r → ℤ) (p : Fin r → P),
        (∀ i, HasCyclicWeight σ (p i) (a i)) ∧
        ∃ b : Module.Basis (Fin r) (Localization.Away (f : A)) (LocalizedModule.Away (f : A) P),
          ∀ i, b i = LocalizedModule.mkLinearMap (Submonoid.powers (f : A)) P (p i) := by
  classical
  let Good (f : fixedSubalgebra ρ) := ∃ (a : Fin r → ℤ) (p : Fin r → P),
    (∀ i, HasCyclicWeight σ (p i) (a i)) ∧
    ∃ b : Module.Basis (Fin r) (Localization.Away (f : A)) (LocalizedModule.Away (f : A) P),
      ∀ i, b i = LocalizedModule.mkLinearMap (Submonoid.powers (f : A)) P (p i)
  let U (f : { f // Good f }) : TopologicalSpace.Opens (PrimeSpectrum A) :=
    PrimeSpectrum.basicOpen (f.1 : A)
  have hcover : (Set.univ : Set (PrimeSpectrum A)) ⊆ ⋃ f, (U f : Set (PrimeSpectrum A)) := by
    intro n _
    let p : Ideal (fixedSubalgebra ρ) := n.asIdeal.comap (fixedSubalgebra ρ).val.toRingHom
    have hp : p.IsPrime := Ideal.IsPrime.comap (fixedSubalgebra ρ).val.toRingHom
    obtain ⟨m, hm, hpm⟩ := p.exists_le_maximal hp.ne_top
    have := hm
    obtain ⟨f, hfm, hf⟩ := exists_eigenframe ρ σ hσ hr m
    exact Set.mem_iUnion.mpr ⟨⟨f, hf⟩, fun h => hfm (hpm h)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun f => (U f : Set (PrimeSpectrum A))) (fun f => (U f).isOpen) hcover
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro n
    obtain ⟨f, h⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ n))
    obtain ⟨hf, hn⟩ := Set.mem_iUnion.mp h
    exact ⟨f.1, Finset.mem_image.mpr ⟨f, hf, rfl⟩, hn⟩
  · intro f hf
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
    exact g.2

end AffineEigenframeCover

section SymmetricLocalCoordinates

variable {A B P : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup P] [Module A P]

/-- A basis of the localized module gives polynomial coordinates on the localized symmetric
algebra, with the variables corresponding to the localized generators. -/
private theorem exists_localized_symmetric_coordinates (i : P →ₗ[A] B)
    (hi : IsSymmetricAlgebra i) (f : A) {r : ℕ} (p : Fin r → P)
    (b : Module.Basis (Fin r) (Localization.Away f) (LocalizedModule.Away f P))
    (hb : ∀ j, b j = LocalizedModule.mkLinearMap (Submonoid.powers f) P (p j)) :
    ∃ e : MvPolynomial (Fin r) (Localization.Away f) ≃+* Localization.Away (algebraMap A B f),
      (∀ x, e (MvPolynomial.C x) = Localization.awayMap (algebraMap A B) f x) ∧
      ∀ j, e (MvPolynomial.X j) = algebraMap B _ (i (p j)) := by
  let S := Localization.Away f
  let Q := LocalizedModule.Away f P
  let g := (algebraMap A B) f
  let T := Localization.Away g
  let u : S →+* T := Localization.awayMap (algebraMap A B) f
  let _ : Algebra S T := u.toAlgebra
  have hu (x : A) : u (algebraMap A S x) = algebraMap B T (algebraMap A B x) :=
    IsLocalization.map_eq _ x
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun x => (hu x).symm
  let V := MvPolynomial (Fin r) S
  let l : P →ₗ[A] Q := LocalizedModule.mkLinearMap (Submonoid.powers f) P
  let hbase : IsBaseChange S l := LocalizedModule.isBaseChange (Submonoid.powers f) P
  let k : Q →ₗ[S] V := b.constr S MvPolynomial.X
  have hk (j : Fin r) : k (l (p j)) = MvPolynomial.X j := by
    rw [← hb j]
    exact b.constr_basis S (MvPolynomial.X : Fin r → V) j
  let φ : B →ₐ[A] V := hi.lift ((k.restrictScalars A).comp l)
  have hφ : IsUnit (φ g) := by
    change IsUnit (φ (algebraMap A B f))
    rw [φ.commutes, IsScalarTower.algebraMap_apply A S V]
    exact IsUnit.map (algebraMap S V) (IsLocalization.Away.algebraMap_isUnit f)
  let F : T →ₐ[A] V := IsLocalization.Away.liftAlgHom g hφ
  have hF (z : B) : F (algebraMap B T z) = φ z :=
    IsLocalization.Away.lift_eq g (g := φ.toRingHom) hφ z
  let G : V →ₐ[S] T := MvPolynomial.aeval fun j => algebraMap B T (i (p j))
  have hG (j : Fin r) : G (MvPolynomial.X j) = algebraMap B T (i (p j)) :=
    MvPolynomial.aeval_X _ _
  have hFu : F.toRingHom.comp u = algebraMap S V := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    apply RingHom.ext
    intro x
    change F (u (algebraMap A S x)) = algebraMap S V (algebraMap A S x)
    rw [hu, hF, φ.commutes, IsScalarTower.algebraMap_apply A S V]
  let F' : T →ₐ[S] V := ⟨F.toRingHom, fun x => RingHom.congr_fun hFu x⟩
  have hFG : F'.comp G = AlgHom.id S V := by
    apply MvPolynomial.algHom_ext
    intro j
    change F (G (MvPolynomial.X j)) = MvPolynomial.X j
    rw [hG, hF, IsSymmetricAlgebra.lift_eq]
    exact hk j
  have hGF : G.comp F' = AlgHom.id S T := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    have he : (G.restrictScalars A).comp φ = IsScalarTower.toAlgHom A B T := by
      apply hi.algHom_ext
      apply LinearMap.ext
      intro x
      change G (φ (i x)) = algebraMap B T (i x)
      rw [IsSymmetricAlgebra.lift_eq]
      change G (k (l x)) = algebraMap B T (i x)
      let ℓ : P →ₗ[A] T := (IsScalarTower.toAlgHom A B T).toLinearMap.comp i
      have hl : G.toLinearMap.comp k = hbase.lift ℓ := by
        apply b.ext
        intro j
        change G (k (b j)) = hbase.lift ℓ (b j)
        rw [hb j]
        change G (k (l (p j))) = hbase.lift ℓ (l (p j))
        rw [hk, hG, hbase.lift_eq]
        rfl
      have hh := LinearMap.congr_fun hl (l x)
      exact hh.trans (hbase.lift_eq ℓ x)
    apply RingHom.ext
    intro z
    change G (F (algebraMap B T z)) = algebraMap B T z
    rw [hF]
    exact DFunLike.congr_fun he z
  let e := AlgEquiv.ofAlgHom G F' hGF hFG
  exact ⟨e.toRingEquiv, fun x => G.commutes x, hG⟩

end SymmetricLocalCoordinates

section EquivariantSymmetricLocalCoordinates

variable {A B P : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra A B] [AddCommGroup P] [Module A P]
  [Module ℂ P] [IsScalarTower ℂ A P]

private def fixedLocalizationMap {R : Type*} [CommRing R] [Algebra ℂ R]
    (f : R) (g : R ≃ₐ[ℂ] R) (h : g f = f) :
    Localization.Away f →ₐ[ℂ] Localization.Away f :=
  IsLocalization.Away.liftAlgHom f
    (f := (IsScalarTower.toAlgHom ℂ R (Localization.Away f)).comp g.toAlgHom)
    (by
      change IsUnit (algebraMap R (Localization.Away f) (g f))
      rw [h]
      exact IsLocalization.Away.algebraMap_isUnit f)

private theorem fixedLocalizationMap_apply {R : Type*} [CommRing R] [Algebra ℂ R]
    (f : R) (g : R ≃ₐ[ℂ] R) (h : g f = f) (x : R) :
    fixedLocalizationMap f g h (algebraMap R (Localization.Away f) x) =
      algebraMap R (Localization.Away f) (g x) :=
  IsLocalization.Away.lift_eq f (by
    change IsUnit (algebraMap R (Localization.Away f) (g f))
    rw [h]
    exact IsLocalization.Away.algebraMap_isUnit f) x

/-- An action fixing the element being inverted induces an action on the localization. -/
private def fixedLocalizationAction {G R : Type*} [Group G] [CommRing R] [Algebra ℂ R]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (f : R) (hf : ∀ g, ρ g f = f) :
    G →* (Localization.Away f ≃ₐ[ℂ] Localization.Away f) := by
  let h (g : G) := fixedLocalizationMap f (ρ g) (hf g)
  have hone : h 1 = AlgHom.id ℂ (Localization.Away f) := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    apply RingHom.ext
    intro x
    change h 1 (algebraMap R _ x) = algebraMap R _ x
    simp [h, fixedLocalizationMap_apply]
  have hmul (g k : G) : h (g * k) = (h g).comp (h k) := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    apply RingHom.ext
    intro x
    change h (g * k) (algebraMap R _ x) = h g (h k (algebraMap R _ x))
    simp [h, fixedLocalizationMap_apply, AlgEquiv.mul_apply]
  let e (g : G) := AlgEquiv.ofAlgHom (h g) (h g⁻¹)
    (by rw [← hmul, mul_inv_cancel, hone]) (by rw [← hmul, inv_mul_cancel, hone])
  refine {toFun := e, map_one' := ?_, map_mul' := ?_}
  · apply AlgEquiv.coe_toAlgHom_injective
    exact hone
  · intro g k
    apply AlgEquiv.coe_toAlgHom_injective
    exact hmul g k

/-- Applying the localized action to a fraction with denominator one applies the original action
to its numerator. -/
private theorem fixedLocalizationAction_algebraMap {G R : Type*} [Group G] [CommRing R] [Algebra ℂ R]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (f : R) (hf : ∀ g, ρ g f = f) (g : G) (x : R) :
    fixedLocalizationAction ρ f hf g (algebraMap R (Localization.Away f) x) =
      algebraMap R (Localization.Away f) (ρ g x) :=
  fixedLocalizationMap_apply f (ρ g) (hf g) x

private theorem fixedSubalgebra_fixed {G : Type*} [Group G]
    (ρ : G →* (A ≃ₐ[ℂ] A)) (f : fixedSubalgebra ρ) (g : G) : ρ g (f : A) = (f : A) :=
  f.property g

variable {N : ℕ+}
  [Module.Finite A P] [Module.Projective A P]
  (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A))
  (τ : rootsOfUnity (N : ℕ) ℂ →* (B ≃ₐ[ℂ] B))
  (hτ : ∀ g x, τ g (algebraMap A B x) = algebraMap A B (ρ g x))
  (σ : Representation ℂ (rootsOfUnity (N : ℕ) ℂ) P)
  (hσ : ∀ g (x : A) (v : P), σ g (x • v) = ρ g x • σ g v)
  (i : P →ₗ[A] B) (hi : IsSymmetricAlgebra i)
  (hι : ∀ g p, τ g (i p) = i (σ g p))

include hσ hi hι in
/-- The spectrum of a symmetric algebra with a semilinear action has diagonal polynomial
coordinates on a finite invariant principal-open cover of its base. -/
private theorem exists_finite_equivariant_symmetric_charts
    {r : ℕ} (hr : ∀ n : PrimeSpectrum A, Module.rankAtStalk P n = r) :
    ∃ t : Finset (fixedSubalgebra ρ),
      (∀ n : PrimeSpectrum A, ∃ f ∈ t, (f : A) ∉ n.asIdeal) ∧
      ∀ f ∈ t, ∃ (a : Fin r → ℤ)
        (e : MvPolynomial (Fin r) (Localization.Away (f : A)) ≃+*
          Localization.Away (algebraMap A B (f : A))),
        (∀ x, e (MvPolynomial.C x) = Localization.awayMap (algebraMap A B) (f : A) x) ∧
        ∀ g,
          let ρf := fixedLocalizationAction ρ (f : A) (fixedSubalgebra_fixed ρ f)
          let τf := fixedLocalizationAction τ (algebraMap A B (f : A))
            (fun g => (hτ g (f : A)).trans (congrArg (algebraMap A B) (fixedSubalgebra_fixed ρ f g)))
          (τf g).toRingHom.comp e.toRingHom =
            e.toRingHom.comp
              (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (ρf g).toRingHom)
                (fun j => MvPolynomial.C (algebraMap ℂ _ ((g.val : ℂ) ^ a j)) *
                  MvPolynomial.X j)) := by
  obtain ⟨t, ht, hframes⟩ := exists_finite_eigenframe_cover ρ σ hσ hr
  refine ⟨t, ht, ?_⟩
  intro f hf
  obtain ⟨a, p, hp, b, hb⟩ := hframes f hf
  obtain ⟨e, heC, heX⟩ := exists_localized_symmetric_coordinates i hi (f : A) p b hb
  refine ⟨a, e, heC, ?_⟩
  intro g
  dsimp only
  let S := Localization.Away (f : A)
  let z := algebraMap A B (f : A)
  let T := Localization.Away z
  let u : S →+* T := Localization.awayMap (algebraMap A B) (f : A)
  let ρf := fixedLocalizationAction ρ (f : A) (fixedSubalgebra_fixed ρ f)
  let τf := fixedLocalizationAction τ z
    (fun g => (hτ g (f : A)).trans (congrArg (algebraMap A B) (fixedSubalgebra_fixed ρ f g)))
  have hu (x : A) : u (algebraMap A S x) = algebraMap B T (algebraMap A B x) :=
    IsLocalization.map_eq _ x
  have hcomp : (τf g).toRingHom.comp u = u.comp (ρf g).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (f : A))
    apply RingHom.ext
    intro x
    change τf g (u (algebraMap A S x)) = u (ρf g (algebraMap A S x))
    rw [hu, fixedLocalizationAction_algebraMap, fixedLocalizationAction_algebraMap, hτ, hu]
  apply MvPolynomial.ringHom_ext
  · intro x
    change τf g (e (MvPolynomial.C x)) =
      e ((MvPolynomial.eval₂Hom (MvPolynomial.C.comp (ρf g).toRingHom) _) (MvPolynomial.C x))
    rw [MvPolynomial.eval₂Hom_C]
    change τf g (e (MvPolynomial.C x)) = e (MvPolynomial.C (ρf g x))
    rw [heC, heC]
    exact RingHom.congr_fun hcomp x
  · intro j
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.eval₂Hom_X', map_mul, heC, heX]
    change τf g (algebraMap B T (i (p j))) =
      u (algebraMap ℂ S ((g.val : ℂ) ^ a j)) * algebraMap B T (i (p j))
    rw [fixedLocalizationAction_algebraMap, hι, hp j g]
    let c : ℂ := (g.val : ℂ) ^ a j
    change algebraMap B T (i (c • p j)) =
      u (algebraMap ℂ S c) * algebraMap B T (i (p j))
    rw [← algebraMap_smul A, map_smul, Algebra.smul_def, map_mul,
      IsScalarTower.algebraMap_apply ℂ A S, hu]

end EquivariantSymmetricLocalCoordinates

open scoped TensorProduct

section AffineDiagonalProduct

attribute [local instance] schemeReduction_isReduced schemeReductionMap_isClosedImmersion reducedPullback_isReduced

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B] [IsReduced A] [IsReduced B]

/-- Diagonal polynomial coordinates on a finite affine action give an equivariant product over
the base spectrum, with the linear representation determined by the coordinate weights. -/
private theorem exists_affineDiagonalProduct {N : ℕ+} {r : ℕ}
    (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A))
    (τ : rootsOfUnity (N : ℕ) ℂ →* (B ≃ₐ[ℂ] B))
    (a : Fin r → ℤ) (e : MvPolynomial (Fin r) A ≃+* B)
    (hC : ∀ c, e (MvPolynomial.C (algebraMap ℂ A c)) = algebraMap ℂ B c)
    (he : ∀ g, (τ g).toRingHom.comp e.toRingHom =
      e.toRingHom.comp
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (ρ g).toRingHom)
          (fun j => MvPolynomial.C (algebraMap ℂ A ((g.val : ℂ) ^ a j)) *
            MvPolynomial.X j))) :
    ∃ p : ProductPresentation (affineObject B N τ)
      (finiteLinearAffineObject N (diagonalLinearRepresentation N (fun j => -a j)))
      (affineObject A N ρ),
      p.snd.hom = Spec.map (CommRingCat.ofHom (e.toRingHom.comp MvPolynomial.C)) := by
  let V := MvPolynomial (Fin r) ℂ
  let w := diagonalLinearRepresentation N (fun j => -a j)
  let Aobj := affineObject A N ρ
  let Bobj := affineObject B N τ
  let Vobj := finiteLinearAffineObject N w
  let u := e.toRingHom.comp MvPolynomial.C
  let v := e.toRingHom.comp (MvPolynomial.map (algebraMap ℂ A))
  let U : Bobj.scheme ⟶ Aobj.scheme := Spec.map (CommRingCat.ofHom u)
  let V' : Bobj.scheme ⟶ Vobj.scheme := Spec.map (CommRingCat.ofHom v)
  have hU (g : rootsOfUnity (N : ℕ) ℂ) :
      (τ g).toRingHom.comp u = u.comp (ρ g).toRingHom := by
    ext x
    have h := RingHom.congr_fun (he g) (MvPolynomial.C x)
    simpa only [u, RingHom.comp_apply, MvPolynomial.eval₂Hom_C] using h
  have hV (g : rootsOfUnity (N : ℕ) ℂ) :
      (τ g).toRingHom.comp v = v.comp (linearPolynomialAction w g).toRingHom := by
    have hg : (linearPolynomialAction w g).toAlgHom = polynomialDiagonalAction a g.val := by
      change linearPolynomialMap (diagonalLinearMap (fun j => -a j) ((g⁻¹).val)) = _
      rw [linearPolynomialMap_diagonal]
      exact polynomialDiagonalAction_neg_inv a g.val
    apply MvPolynomial.ringHom_ext
    · intro c
      change τ g (e (MvPolynomial.map (algebraMap ℂ A) (MvPolynomial.C c))) =
        e (MvPolynomial.map (algebraMap ℂ A) ((linearPolynomialAction w g) (MvPolynomial.C c)))
      change _ = e (MvPolynomial.map (algebraMap ℂ A)
        ((linearPolynomialAction w g).toAlgHom (MvPolynomial.C c)))
      rw [hg, MvPolynomial.map_C, hC, (τ g).commutes]
      simp only [polynomialDiagonalAction, MvPolynomial.aeval_C]
      change algebraMap ℂ B c = e (MvPolynomial.map (algebraMap ℂ A) (MvPolynomial.C c))
      rw [MvPolynomial.map_C, hC]
    · intro j
      change τ g (e (MvPolynomial.map (algebraMap ℂ A) (MvPolynomial.X j))) =
        e (MvPolynomial.map (algebraMap ℂ A) ((linearPolynomialAction w g).toAlgHom
          (MvPolynomial.X j)))
      have h := RingHom.congr_fun (he g) (MvPolynomial.X j)
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X'] at h
      change τ g (e (MvPolynomial.X j)) =
        e (MvPolynomial.C (algebraMap ℂ A ((g.val : ℂ) ^ a j)) * MvPolynomial.X j) at h
      rw [hg, MvPolynomial.map_X, h]
      simp [polynomialDiagonalAction]
  have hpush : IsPushout (CommRingCat.ofHom (algebraMap ℂ A))
      (CommRingCat.ofHom (algebraMap ℂ V)) (CommRingCat.ofHom u) (CommRingCat.ofHom v) := by
    let t := (MvPolynomial.algebraTensorAlgEquiv (σ := Fin r) ℂ A).toRingEquiv.trans e
    refine (CommRingCat.isPushout_tensorProduct ℂ A V).of_iso
      (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _)
      t.toCommRingCatIso (by simp) (by simp) ?_ ?_
    · apply ConcreteCategory.hom_ext
      intro x
      change t (x ⊗ₜ[ℂ] (1 : V)) = e (MvPolynomial.C x)
      simp [t, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    · apply ConcreteCategory.hom_ext
      intro x
      change t ((1 : A) ⊗ₜ[ℂ] x) = e (MvPolynomial.map (algebraMap ℂ A) x)
      simp [t]
  have hp : IsPullback V' U Vobj.toC Aobj.toC :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ hpush).flip
  let : AlgebraicGeometry.IsReduced Bobj.scheme := Bobj.reduced
  let q : Bobj.scheme ≅ reducedPullback Vobj.toC Aobj.toC :=
    reducedImmersionIso hp.isoPullback.hom (schemeReductionMap _) (by
      exact (Set.range_eq_univ.mpr (Scheme.homeoOfIso hp.isoPullback).surjective).trans
        (Set.range_eq_univ.mpr (schemeReductionMap_surjective _)).symm)
  have q₁ : q.hom ≫ reducedPullbackFst Vobj.toC Aobj.toC = V' := by
    dsimp only [q, reducedPullbackFst]
    rw [← Category.assoc, reducedImmersionIso_fac]
    exact hp.isoPullback_hom_fst
  have q₂ : q.hom ≫ reducedPullbackSnd Vobj.toC Aobj.toC = U := by
    dsimp only [q, reducedPullbackSnd]
    rw [← Category.assoc, reducedImmersionIso_fac]
    exact hp.isoPullback_hom_snd
  have hUC : U ≫ Aobj.toC = Bobj.toC := by
    change Spec.map (CommRingCat.ofHom u) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B))
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext hC)
  refine ⟨⟨q, ?_, ?_, ?_⟩, q₂⟩
  · change q.hom ≫ reducedPullbackFst Vobj.toC Aobj.toC ≫ Vobj.toC = Bobj.toC
    rw [reducedPullback_condition, ← Category.assoc, q₂]
    exact hUC
  · intro η
    rw [q₁]
    let g := finiteRootProjection N η
    change (algebraSpecAction τ g).asIso.hom ≫ V' =
      V' ≫ (algebraSpecAction (linearPolynomialAction w) g).asIso.hom
    rw [algebraSpecAction_hom, algebraSpecAction_hom]
    change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom v) =
      Spec.map (CommRingCat.ofHom v) ≫ Spec.map (CommRingCat.ofHom _)
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (hV g⁻¹)
  · intro η
    rw [q₂]
    let g := finiteRootProjection N η
    change (algebraSpecAction τ g).asIso.hom ≫ U = U ≫ (algebraSpecAction ρ g).asIso.hom
    rw [algebraSpecAction_hom, algebraSpecAction_hom]
    change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom u) =
      Spec.map (CommRingCat.ofHom u) ≫ Spec.map (CommRingCat.ofHom _)
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (hU g⁻¹)

end AffineDiagonalProduct

section EquivariantAffineLocalization

variable {N : ℕ+}
  {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [IsReduced A] [IsReduced B] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]

/-- An equivariant homomorphism of complex coordinate algebras induces a morphism of their spectra. -/
private def affineMorphismOfAlgHom
    (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A))
    (τ : rootsOfUnity (N : ℕ) ℂ →* (B ≃ₐ[ℂ] B))
    (f : A →ₐ[ℂ] B) (hf : ∀ g x, τ g (f x) = f (ρ g x)) :
    Morphism (affineObject B N τ) (affineObject A N ρ) where
  hom := Spec.map (CommRingCat.ofHom f.toRingHom)
  overC := by
    change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B))
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact f.commutes
  equivariant η := by
    let z := (finiteRootProjection N η)⁻¹
    change Spec.map (CommRingCat.ofHom (τ z).toRingHom) ≫
      Spec.map (CommRingCat.ofHom f.toRingHom) =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (ρ z).toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact hf z

/-- The principal open of an invariant element is an equivariant affine variety over the base. -/
private def affineLocalizationImmersion
    (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A)) (f : A) (hf : ∀ g, ρ g f = f) :
    Morphism (affineObject (Localization.Away f) N (fixedLocalizationAction ρ f hf))
      (affineObject A N ρ) :=
  affineMorphismOfAlgHom ρ _ (IsScalarTower.toAlgHom ℂ A (Localization.Away f))
    (fixedLocalizationAction_algebraMap ρ f hf)

instance (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A)) (f : A) (hf : ∀ g, ρ g f = f) :
    IsOpenImmersion (affineLocalizationImmersion ρ f hf).hom :=
  IsOpenImmersion.of_isLocalization f

/-- The localization immersion has the corresponding principal open as its range. -/
private theorem affineLocalizationImmersion_range
    (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A)) (f : A) (hf : ∀ g, ρ g f = f) :
    Set.range (affineLocalizationImmersion ρ f hf).hom =
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away f) f

variable (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A))
  (τ : rootsOfUnity (N : ℕ) ℂ →* (B ≃ₐ[ℂ] B))
  (u : A →ₐ[ℂ] B) (hu : ∀ g x, τ g (u x) = u (ρ g x))
  (f : A) (hf : ∀ g, ρ g f = f)

omit [_root_.IsReduced A] [_root_.IsReduced B] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B] in
include hu hf in
private theorem invariant_image (g : rootsOfUnity (N : ℕ) ℂ) : τ g (u f) = u f :=
  (hu g f).trans (congrArg u (hf g))

omit [_root_.IsReduced A] [_root_.IsReduced B] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B] in
private theorem awayMapAlgHom_apply_base (x : A) :
    Localization.awayMapₐ u f (algebraMap A (Localization.Away f) x) =
      algebraMap B (Localization.Away (u f)) (u x) :=
  IsLocalization.map_eq (M := Submonoid.powers f) (T := Submonoid.powers (u f)) (by
    rintro y ⟨m, rfl⟩
    exact ⟨m, (map_pow u f m).symm⟩) x

/-- An equivariant homomorphism of coordinate algebras induces a morphism between the localizations
at one invariant element and at its image. -/
private def affineLocalizationMorphism :
    Morphism (affineObject (Localization.Away (u f)) N
      (fixedLocalizationAction τ (u f) (invariant_image ρ τ u hu f hf)))
      (affineObject (Localization.Away f) N (fixedLocalizationAction ρ f hf)) :=
  affineMorphismOfAlgHom _ _ (Localization.awayMapₐ u f) (by
    intro g
    suffices e :
        ((fixedLocalizationAction τ (u f) (invariant_image ρ τ u hu f hf) g).toRingHom).comp
          (Localization.awayMapₐ u f).toRingHom =
        (Localization.awayMapₐ u f).toRingHom.comp
          (fixedLocalizationAction ρ f hf g).toRingHom by
      exact RingHom.congr_fun e
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    apply RingHom.ext
    intro x
    change (fixedLocalizationAction τ (u f) (invariant_image ρ τ u hu f hf) g)
        (Localization.awayMapₐ u f (algebraMap A _ x)) =
      Localization.awayMapₐ u f ((fixedLocalizationAction ρ f hf g) (algebraMap A _ x))
    rw [awayMapAlgHom_apply_base, fixedLocalizationAction_algebraMap,
      fixedLocalizationAction_algebraMap, awayMapAlgHom_apply_base, hu])

private theorem affineLocalizationMorphism_comm :
    (affineLocalizationMorphism ρ τ u hu f hf).hom ≫ (affineLocalizationImmersion ρ f hf).hom =
      (affineLocalizationImmersion τ (u f) (invariant_image ρ τ u hu f hf)).hom ≫
        (affineMorphismOfAlgHom ρ τ u hu).hom := by
  change Spec.map (CommRingCat.ofHom (Localization.awayMapₐ u f).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))) =
      Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (u f)))) ≫
        Spec.map (CommRingCat.ofHom u.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact awayMapAlgHom_apply_base u f

/-- The inverse image of a principal open in an affine spectrum is the principal open of the
image element, compatibly with the action and the projection to the base open. -/
private def affineLocalizationPullbackIso :
    Rel.IsoOver
      ((⟨affineObject B N τ, affineMorphismOfAlgHom ρ τ u hu⟩ : Rel (affineObject A N ρ)).restrict
        (affineLocalizationImmersion ρ f hf))
      ⟨_, affineLocalizationMorphism ρ τ u hu f hf⟩ := by
  let π := affineMorphismOfAlgHom ρ τ u hu
  let j := affineLocalizationImmersion ρ f hf
  let k := affineLocalizationImmersion τ (u f) (invariant_image ρ τ u hu f hf)
  let T := affineObject (Localization.Away (u f)) N
    (fixedLocalizationAction τ (u f) (invariant_image ρ τ u hu f hf))
  let X := commonImmersionObject π j
  let l := commonImmersionLeft π j
  let r := commonImmersionRight π j
  have : AlgebraicGeometry.IsReduced X.scheme := X.reduced
  have : AlgebraicGeometry.IsReduced (affineObject (Localization.Away (u f)) N
      (fixedLocalizationAction τ (u f) (invariant_image ρ τ u hu f hf))).scheme :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (Localization.Away (u f)))))
  have : IsImmersion l.hom := reducedPullbackFst_immersion π j
  have hr : Set.range l.hom = Set.range k.hom := by
    change Set.range (reducedPullbackFst π.hom j.hom) = Set.range k.hom
    rw [reducedPullbackFst_range, affineLocalizationImmersion_range, affineLocalizationImmersion_range]
    rfl
  let e := reducedImmersionIso l.hom k.hom hr
  have he : e.hom ≫ k.hom = l.hom := reducedImmersionIso_fac l.hom k.hom hr
  have heq (g : CompatibleRoots ℂ) :
      (X.action g).asIso.hom ≫ e.hom = e.hom ≫ (T.action g).asIso.hom := by
    apply (cancel_mono k.hom).mp
    rw [Category.assoc, he, l.equivariant, Category.assoc, k.equivariant, ← Category.assoc, he]
  refine ⟨⟨e, ?_, heq⟩, ?_⟩
  · change e.hom ≫ T.toC = X.toC
    rw [← k.overC, ← Category.assoc, he, l.overC]
  · change e.hom ≫ (affineLocalizationMorphism ρ τ u hu f hf).hom = r.hom
    apply (cancel_mono j.hom).mp
    rw [Category.assoc, affineLocalizationMorphism_comm, ← Category.assoc, he]
    exact reducedPullback_condition π.hom j.hom

end EquivariantAffineLocalization

private theorem exists_productPresentation_of_isoOver
    {Y F : Object} {X X' : Rel Y} (e : Rel.IsoOver X X')
    (c : ProductPresentation X'.source F Y) (hc : c.snd = X'.map) :
    ∃ d : ProductPresentation X.source F Y, d.snd = X.map := by
  let d : ProductPresentation X.source F Y :=
    { iso := e.iso.iso.trans c.iso
      overC := by
        change (e.iso.iso.hom ≫ c.iso.hom) ≫ reducedPullbackFst F.toC Y.toC ≫ F.toC = X.source.toC
        rw [Category.assoc, c.overC, e.iso.overC]
      fst_equivariant := fun g => by
        change (X.source.action g).asIso.hom ≫
          ((e.iso.iso.hom ≫ c.iso.hom) ≫ reducedPullbackFst F.toC Y.toC) =
          ((e.iso.iso.hom ≫ c.iso.hom) ≫ reducedPullbackFst F.toC Y.toC) ≫ (F.action g).asIso.hom
        simp only [Category.assoc]
        rw [← Category.assoc _ e.iso.iso.hom, e.iso.equivariant, Category.assoc, c.fst_equivariant]
        simp only [Category.assoc]
      snd_equivariant := fun g => by
        change (X.source.action g).asIso.hom ≫
          ((e.iso.iso.hom ≫ c.iso.hom) ≫ reducedPullbackSnd F.toC Y.toC) =
          ((e.iso.iso.hom ≫ c.iso.hom) ≫ reducedPullbackSnd F.toC Y.toC) ≫ (Y.action g).asIso.hom
        simp only [Category.assoc]
        rw [← Category.assoc _ e.iso.iso.hom, e.iso.equivariant, Category.assoc, c.snd_equivariant]
        simp only [Category.assoc] }
  refine ⟨d, ?_⟩
  have hd : d.snd.hom = X.map.hom := by
    change (e.iso.iso.hom ≫ c.iso.hom) ≫ reducedPullbackSnd F.toC Y.toC = X.map.hom
    rw [Category.assoc]
    change e.iso.iso.hom ≫ c.snd.hom = X.map.hom
    rw [hc]
    exact e.comm
  generalize hh : d.snd = s at hd ⊢
  cases s
  cases X
  cases hd
  rfl

namespace K0

/-- The affine-bundle class formula for the spectrum of an equivariant symmetric algebra over
an affine base. The linear coordinates come from a projective module of constant rank. -/
private theorem cls_affineBundle_of_symmetricAlgebra {N : ℕ+} {S : Object} {r : ℕ}
    {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [IsReduced A] [IsReduced B] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B]
    {P : Type} [AddCommGroup P] [Module A P] [Module ℂ P] [IsScalarTower ℂ A P]
    [Module.Finite A P] [Module.Projective A P]
    (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A))
    (τ : rootsOfUnity (N : ℕ) ℂ →* (B ≃ₐ[ℂ] B))
    (hτ : ∀ g x, τ g (algebraMap A B x) = algebraMap A B (ρ g x))
    (σ : Representation ℂ (rootsOfUnity (N : ℕ) ℂ) P)
    (hσ : ∀ g (x : A) (v : P), σ g (x • v) = ρ g x • σ g v)
    (i : P →ₗ[A] B) (hi : IsSymmetricAlgebra i)
    (hι : ∀ g p, τ g (i p) = i (σ g p))
    (hr : ∀ n : PrimeSpectrum A, Module.rankAtStalk P n = r)
    (k : Morphism (affineObject A N ρ) S) :
    cls ⟨affineObject B N τ,
      k.comp (affineMorphismOfAlgHom ρ τ (IsScalarTower.toAlgHom ℂ A B) hτ)⟩ =
    ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r •
      cls ⟨affineObject A N ρ, k⟩ := by
  obtain ⟨t, ht, hcoords⟩ := exists_finite_equivariant_symmetric_charts ρ τ hτ σ hσ i hi hι hr
  let u := IsScalarTower.toAlgHom ℂ A B
  let π := affineMorphismOfAlgHom ρ τ u hτ
  let fix (f : fixedSubalgebra ρ) (g : rootsOfUnity (N : ℕ) ℂ) : ρ g (f : A) = (f : A) :=
    f.property g
  let j (f : t) := affineLocalizationImmersion ρ (f.1 : A) (fix f.1)
  let _ (f : t) : IsOpenImmersion (j f).hom := inferInstanceAs
    (IsOpenImmersion (affineLocalizationImmersion ρ (f.1 : A) (fix f.1)).hom)
  have hcover (x : (affineObject A N ρ).scheme) : ∃ f : t, x ∈ Set.range (j f).hom := by
    obtain ⟨f, hf, hx⟩ := ht x
    refine ⟨⟨f, hf⟩, ?_⟩
    rw [affineLocalizationImmersion_range]
    exact hx
  refine cls_affineBundle_of_openCover π k j hcover fun f => ?_
  obtain ⟨a, e, heC, he⟩ := hcoords f.1 f.2
  let x : A := f.1
  let ρf := fixedLocalizationAction ρ x (fix f.1)
  let τf := fixedLocalizationAction τ (u x) (invariant_image ρ τ u hτ x (fix f.1))
  have hmap (z : Localization.Away x) : e (MvPolynomial.C z) = Localization.awayMapₐ u x z :=
    heC z
  have hC (c : ℂ) :
      e (MvPolynomial.C (algebraMap ℂ (Localization.Away x) c)) =
        algebraMap ℂ (Localization.Away (u x)) c :=
    (hmap _).trans ((Localization.awayMapₐ u x).commutes c)
  obtain ⟨p, hp⟩ := exists_affineDiagonalProduct ρf τf a e hC he
  have hp' : p.snd = affineLocalizationMorphism ρ τ u hτ x (fix f.1) := by
    have hphom : p.snd.hom = (affineLocalizationMorphism ρ τ u hτ x (fix f.1)).hom := by
      rw [hp]
      change Spec.map (CommRingCat.ofHom (e.toRingHom.comp MvPolynomial.C)) =
        Spec.map (CommRingCat.ofHom (Localization.awayMapₐ u x).toRingHom)
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext hmap)
    generalize hl : p.snd = l at hphom ⊢
    generalize hm : affineLocalizationMorphism ρ τ u hτ x (fix f.1) = m at hphom ⊢
    cases l
    cases m
    cases hphom
    rfl
  obtain ⟨q, hq⟩ := exists_productPresentation_of_isoOver
    (affineLocalizationPullbackIso ρ τ u hτ x (fix f.1)) p hp'
  exact ⟨N, diagonalLinearRepresentation N (fun j => -a j), q, hq⟩

end K0

/-! ## Splitting the constants in the affine functions -/

/-- A vector that admits a functional taking it to one on a principal open cover admits such
a functional globally. -/
private theorem exists_functional_of_localized_span {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Module.FinitePresentation A M] (v : M) (s : Set A) (hs : Ideal.span s = ⊤)
    {Aloc Mloc : s → Type*}
    [∀ f, CommRing (Aloc f)] [∀ f, Algebra A (Aloc f)]
    [∀ f : s, IsLocalization.Away f.1 (Aloc f)]
    [∀ f, AddCommGroup (Mloc f)] [∀ f, Module A (Mloc f)]
    [∀ f, Module (Aloc f) (Mloc f)] [∀ f, IsScalarTower A (Aloc f) (Mloc f)]
    (u : ∀ f, M →ₗ[A] Mloc f) [∀ f : s, IsLocalizedModule (Submonoid.powers f.1) (u f)]
    (h : ∀ f : s, ∃ e : Mloc f →ₗ[Aloc f] Aloc f, e (u f v) = 1) :
    ∃ e : M →ₗ[A] A, e v = 1 := by
  let a (f : s) := Algebra.linearMap A (Aloc f)
  let dual (f : s) := Mloc f →ₗ[Aloc f] Aloc f
  let du (f : s) : (M →ₗ[A] A) →ₗ[A] dual f :=
    IsLocalizedModule.mapExtendScalars (Submonoid.powers f.1) (u f) (a f) (Aloc f)
  let ev : (M →ₗ[A] A) →ₗ[A] A := LinearMap.applyₗ (R := A) v
  have surj : Function.Surjective ev := by
    apply surjective_of_isLocalized_span s hs dual du Aloc a
    intro f
    let S := Submonoid.powers f.1
    let evloc : dual f →ₗ[Aloc f] Aloc f := LinearMap.applyₗ (R := Aloc f) (u f v)
    have hh : IsLocalizedModule.map S (du f) (a f) ev = evloc.restrictScalars A := by
      apply IsLocalizedModule.linearMap_ext S (du f) (a f)
      ext e
      change IsLocalizedModule.map S (du f) (a f) ev (du f e) = du f e (u f v)
      rw [IsLocalizedModule.map_apply]
      exact (IsLocalizedModule.map_apply S (u f) (a f) e v).symm
    rw [hh]
    obtain ⟨e, he⟩ := h f
    intro y
    refine ⟨y • e, ?_⟩
    change y * e (u f v) = y
    rw [he, mul_one]
  exact surj 1

/-- A linear functional taking an invariant vector to one can be averaged to an equivariant
functional taking that vector to one. -/
private theorem exists_equivariant_functional {G A M : Type*} [Group G] [Fintype G]
    [CommRing A] [Algebra ℂ A] [AddCommGroup M] [Module A M] [Module ℂ M]
    (ρ : G →* (A ≃ₐ[ℂ] A)) (σ : Representation ℂ G M)
    (hσ : ∀ g (x : A) (v : M), σ g (x • v) = ρ g x • σ g v)
    (v : M) (hv : ∀ g, σ g v = v) (e : M →ₗ[A] A) (he : e v = 1) :
    ∃ d : M →ₗ[A] A, d v = 1 ∧ ∀ g x, d (σ g x) = ρ g (d x) := by
  classical
  let lift (g : G) : M →ₗ[A] A :=
    { toFun := fun x => ρ g (e (σ g⁻¹ x))
      map_add' := fun x y => by simp
      map_smul' := fun a x => by
        change ρ g (e (σ g⁻¹ (a • x))) = a * ρ g (e (σ g⁻¹ x))
        rw [hσ, map_smul, smul_eq_mul, map_mul]
        congr 1
        rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl }
  let c := (Fintype.card G : ℂ)⁻¹
  let d : M →ₗ[A] A := algebraMap ℂ A c • ∑ g, lift g
  have d_apply (x : M) : d x = algebraMap ℂ A c * ∑ g, lift g x := by
    simp only [d, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  refine ⟨d, ?_, ?_⟩
  · have hones (g : G) : lift g v = 1 := by
      change ρ g (e (σ g⁻¹ v)) = 1
      rw [hv, he, map_one]
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [d_apply]
    simp only [hones, Finset.sum_const, Finset.card_univ, nsmul_one, c, ← map_natCast (algebraMap ℂ A),
      ← map_mul, inv_mul_cancel₀ hcard, map_one]
  · intro g x
    have htranslate (h : G) : lift (g * h) (σ g x) = ρ g (lift h x) := by
      change ρ (g * h) (e (σ (g * h)⁻¹ (σ g x))) = ρ g (ρ h (e (σ h⁻¹ x)))
      have hg : σ (g * h)⁻¹ (σ g x) = σ h⁻¹ x := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [hg, map_mul]
      rfl
    simp only [d_apply, map_mul, map_sum, AlgEquiv.commutes]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft g) (fun h => ρ g (lift h x))
      (fun h => lift h (σ g x)) (fun h => (htranslate h).symm) |>.symm

open AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

private def rootTransition {D : ℕ+} (N d : ℕ+) (hD : D = N * d) :
    rootsOfUnity (D : ℕ) ℂ →* rootsOfUnity (N : ℕ) ℂ where
  toFun g := ⟨g.val ^ (d : ℕ), by
    rw [mem_rootsOfUnity, ← pow_mul, Nat.mul_comm (d : ℕ) (N : ℕ)]
    have h := (mem_rootsOfUnity _ _).mp g.property
    have he : (D : ℕ) = (N : ℕ) * (d : ℕ) := congrArg PNat.val hD
    exact (congrArg (g.val ^ ·) he).symm.trans h⟩
  map_one' := by apply Subtype.ext; exact one_pow _
  map_mul' g h := by
    apply Subtype.ext
    exact mul_pow g.val h.val (d : ℕ)

private theorem rootTransition_projection {D : ℕ+} (N d : ℕ+) (hD : D = N * d) :
    (rootTransition N d hD).comp (finiteRootProjection D) = finiteRootProjection N := by
  subst D
  exact MonoidHom.ext fun η => Subtype.ext (η.property.2 N d)

/-- Two actions factoring through finite levels factor through a common finite level. -/
private theorem exists_common_finite_level (E Y : Object) :
    ∃ (N : ℕ+) (τ : rootsOfUnity (N : ℕ) ℂ →* Aut E.scheme)
      (ρ : rootsOfUnity (N : ℕ) ℂ →* Aut Y.scheme),
      E.action = τ.comp (finiteRootProjection N) ∧ Y.action = ρ.comp (finiteRootProjection N) := by
  obtain ⟨n, τ, hτ⟩ := E.finite_level
  obtain ⟨m, ρ, hρ⟩ := Y.finite_level
  refine ⟨n * m, τ.comp (rootTransition n m rfl), ρ.comp (rootTransition m n (mul_comm n m)),
    ?_, ?_⟩
  · rw [MonoidHom.comp_assoc, rootTransition_projection, hτ]
  · rw [MonoidHom.comp_assoc, rootTransition_projection, hρ]

open AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

/-- The complex algebra of global functions on a variety. -/
@[instance_reducible]
private def globalFunctionAlgebra (X : Object) : Algebra ℂ Γ(X.scheme, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.toC.appTop).hom.toAlgebra

/-- Global functions on an affine variety form a finite-type complex algebra. -/
private theorem globalFunctionAlgebra_finiteType (X : Object) [IsAffine X.scheme] :
    letI := globalFunctionAlgebra X
    Algebra.FiniteType ℂ Γ(X.scheme, ⊤) := by
  let := globalFunctionAlgebra X
  let := X.locally_finite_type
  have h := X.toC.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of ℂ)))
    (isAffineOpen_top X.scheme) (show (⊤ : X.scheme.Opens) ≤ X.toC ⁻¹ᵁ ⊤ from le_rfl)
  have hi : (homOfLE (show (⊤ : X.scheme.Opens) ≤ X.toC ⁻¹ᵁ ⊤ from le_rfl)).op =
      𝟙 (Opposite.op (⊤ : X.scheme.Opens)) := Subsingleton.elim _ _
  rw [Scheme.Hom.appLE, hi] at h
  change (X.toC.appTop ≫ X.scheme.presheaf.map (𝟙 (Opposite.op (⊤ : X.scheme.Opens)))).hom.FiniteType at h
  rw [X.scheme.presheaf.map_id, Category.comp_id] at h
  have hΓ := RingHom.FiniteType.of_surjective
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv.surjective
  exact RingHom.finiteType_algebraMap.mp (h.comp hΓ)

private theorem finiteSchemeAction_overC (X : Object) (N : ℕ+)
    (ρ : rootsOfUnity (N : ℕ) ℂ →* Aut X.scheme)
    (hρ : X.action = ρ.comp (finiteRootProjection N)) (g : rootsOfUnity (N : ℕ) ℂ) :
    (ρ g).asIso.hom ≫ X.toC = X.toC := by
  obtain ⟨η, rfl⟩ := finiteRootProjection_surjective N g
  simpa only [hρ, MonoidHom.comp_apply] using X.overC η

/-- A finite-level action on a variety acts on global functions by pullback along inverses. -/
private def globalFunctionAction (X : Object) (N : ℕ+)
    (ρ : rootsOfUnity (N : ℕ) ℂ →* Aut X.scheme)
    (hρ : X.action = ρ.comp (finiteRootProjection N)) :
    letI := globalFunctionAlgebra X
    rootsOfUnity (N : ℕ) ℂ →* (Γ(X.scheme, ⊤) ≃ₐ[ℂ] Γ(X.scheme, ⊤)) := by
  letI := globalFunctionAlgebra X
  let h (g : rootsOfUnity (N : ℕ) ℂ) := (ρ g⁻¹).asIso.hom
  refine { toFun := fun g => { (asIso (h g).appTop).commRingCatIsoToRingEquiv with
      commutes' := fun c => ?_ }, map_one' := ?_, map_mul' := ?_ }
  · have hc : X.toC.appTop ≫ (h g).appTop = X.toC.appTop := by
      rw [← Scheme.Hom.comp_appTop, finiteSchemeAction_overC X N ρ hρ]
    exact congrArg (fun k : Γ(Spec (CommRingCat.of ℂ), ⊤) ⟶ Γ(X.scheme, ⊤) =>
      k ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) hc
  · ext x
    change (h 1).appTop x = x
    simp [h, Aut.one_asIso]
  · intro g k
    ext x
    change (h (g * k)).appTop x = (h g).appTop ((h k).appTop x)
    simp only [h, mul_inv_rev, map_mul, Aut.mul_asIso, CategoryTheory.Iso.trans_hom,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- The action on global functions is the pullback along the indicated inverse. -/
private theorem globalFunctionAction_apply (X : Object) (N : ℕ+)
    (ρ : rootsOfUnity (N : ℕ) ℂ →* Aut X.scheme)
    (hρ : X.action = ρ.comp (finiteRootProjection N)) (g : rootsOfUnity (N : ℕ) ℂ)
    (x : Γ(X.scheme, ⊤)) :
    globalFunctionAction X N ρ hρ g x = (ρ g⁻¹).asIso.hom.appTop x := rfl

/-- An affine variety is equivariantly isomorphic to the spectrum of its global functions. -/
private def globalFunctionIso (X : Object) [IsAffine X.scheme] (N : ℕ+)
    (ρ : rootsOfUnity (N : ℕ) ℂ →* Aut X.scheme)
    (hρ : X.action = ρ.comp (finiteRootProjection N)) :
    letI := globalFunctionAlgebra X
    letI := globalFunctionAlgebra_finiteType X
    letI := X.reduced
    EquivariantVariety.Iso X (affineObject Γ(X.scheme, ⊤) N (globalFunctionAction X N ρ hρ)) := by
  letI := globalFunctionAlgebra X
  letI := globalFunctionAlgebra_finiteType X
  letI := X.reduced
  refine ⟨X.scheme.isoSpec, ?_, ?_⟩
  · change X.scheme.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.toC.appTop).hom) = _
    rw [CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  · intro η
    let g := finiteRootProjection N η
    rw [hρ]
    change (ρ g).asIso.hom ≫ X.scheme.toSpecΓ =
      X.scheme.toSpecΓ ≫ (algebraSpecAction (globalFunctionAction X N ρ hρ) g).asIso.hom
    rw [algebraSpecAction_hom, Scheme.toSpecΓ_naturality]
    congr 1

/-- Pullback of global functions along a morphism is a complex algebra homomorphism. -/
private def globalFunctionMap {X Y : Object} (f : Morphism X Y) :
    letI := globalFunctionAlgebra X
    letI := globalFunctionAlgebra Y
    Γ(Y.scheme, ⊤) →ₐ[ℂ] Γ(X.scheme, ⊤) := by
  letI := globalFunctionAlgebra X
  letI := globalFunctionAlgebra Y
  refine ⟨f.hom.appTop.hom, fun c => ?_⟩
  have hc : Y.toC.appTop ≫ f.hom.appTop = X.toC.appTop := by
    rw [← Scheme.Hom.comp_appTop, f.overC]
  exact congrArg (fun k : Γ(Spec (CommRingCat.of ℂ), ⊤) ⟶ Γ(X.scheme, ⊤) =>
    k ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) hc

/-- Pullback on global functions intertwines the two finite-level actions. -/
private theorem globalFunctionMap_equivariant {X Y : Object} (f : Morphism X Y) (N : ℕ+)
    (ρ : rootsOfUnity (N : ℕ) ℂ →* Aut X.scheme)
    (τ : rootsOfUnity (N : ℕ) ℂ →* Aut Y.scheme)
    (hρ : X.action = ρ.comp (finiteRootProjection N))
    (hτ : Y.action = τ.comp (finiteRootProjection N))
    (g : rootsOfUnity (N : ℕ) ℂ) (x : Γ(Y.scheme, ⊤)) :
    globalFunctionAction X N ρ hρ g (globalFunctionMap f x) =
      globalFunctionMap f (globalFunctionAction Y N τ hτ g x) := by
  obtain ⟨η, hη⟩ := finiteRootProjection_surjective N g⁻¹
  have hf := f.equivariant η
  rw [hρ, hτ, MonoidHom.comp_apply, MonoidHom.comp_apply, hη] at hf
  have he := congrArg (fun k : X.scheme ⟶ Y.scheme => k.appTop) hf
  simp only [Scheme.Hom.comp_appTop] at he
  exact congrArg (fun k : Γ(Y.scheme, ⊤) ⟶ Γ(X.scheme, ⊤) => k x) he

/-- Global functions on the source have compatible complex and base-function algebra structures. -/
private theorem globalFunctionMap_isScalarTower {X Y : Object} (f : Morphism X Y) :
    letI := globalFunctionAlgebra X
    letI := globalFunctionAlgebra Y
    letI := (globalFunctionMap f).toRingHom.toAlgebra
    IsScalarTower ℂ Γ(Y.scheme, ⊤) Γ(X.scheme, ⊤) := by
  let := globalFunctionAlgebra X
  let := globalFunctionAlgebra Y
  let := (globalFunctionMap f).toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun c => ((globalFunctionMap f).commutes c).symm

/-- The isomorphisms to affine spectra commute with the map induced by pullback of functions. -/
private theorem globalFunctionIso_naturality {X Y : Object} [IsAffine X.scheme] [IsAffine Y.scheme]
    (f : Morphism X Y) (N : ℕ+)
    (ρ : rootsOfUnity (N : ℕ) ℂ →* Aut X.scheme)
    (τ : rootsOfUnity (N : ℕ) ℂ →* Aut Y.scheme)
    (hρ : X.action = ρ.comp (finiteRootProjection N))
    (hτ : Y.action = τ.comp (finiteRootProjection N)) :
    letI := globalFunctionAlgebra X
    letI := globalFunctionAlgebra Y
    (globalFunctionIso X N ρ hρ).iso.hom ≫
      Spec.map (CommRingCat.ofHom (globalFunctionMap f).toRingHom) =
      f.hom ≫ (globalFunctionIso Y N τ hτ).iso.hom := by
  change X.scheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f.hom.appTop.hom) =
    f.hom ≫ Y.scheme.toSpecΓ
  rw [CommRingCat.ofHom_hom, Scheme.toSpecΓ_naturality]

section SemilinearRepresentations

variable {G A B : Type*} [Group G] [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B]

private def algebraRepresentation (τ : G →* (B ≃ₐ[ℂ] B)) : Representation ℂ G B where
  toFun g := (τ g).toLinearEquiv.toLinearMap
  map_one' := by ext x; exact DFunLike.congr_fun (map_one τ) x
  map_mul' g h := by ext x; exact DFunLike.congr_fun (map_mul τ g h) x

/-- An invariant submodule of a complex algebra inherits the action on the algebra. -/
private def algebraSubmoduleRepresentation (τ : G →* (B ≃ₐ[ℂ] B)) (L : Submodule A B)
    (hL : ∀ g x, x ∈ L → τ g x ∈ L) : Representation ℂ G L :=
  (algebraRepresentation τ).subrepresentation (L.restrictScalars ℂ) fun g x hx => hL g x hx

/-- The action on an invariant submodule is semilinear over the coefficient algebra. -/
private theorem algebraSubmoduleRepresentation_semilinear (ρ : G →* (A ≃ₐ[ℂ] A)) (τ : G →* (B ≃ₐ[ℂ] B))
    (hτ : ∀ g a, τ g (algebraMap A B a) = algebraMap A B (ρ g a))
    (L : Submodule A B) (hL : ∀ g x, x ∈ L → τ g x ∈ L) (g : G) (a : A) (x : L) :
    algebraSubmoduleRepresentation τ L hL g (a • x) =
      ρ g a • algebraSubmoduleRepresentation τ L hL g x := by
  apply Subtype.ext
  change τ g (a • (x : B)) = ρ g a • τ g x
  simp only [Algebra.smul_def, map_mul, hτ]

/-- The kernel of an equivariant linear functional inherits the representation. -/
private def functionalKernelRepresentation {M : Type*} [AddCommGroup M] [Module A M] [Module ℂ M]
    [IsScalarTower ℂ A M] (ρ : G →* (A ≃ₐ[ℂ] A)) (σ : Representation ℂ G M)
    (d : M →ₗ[A] A) (hd : ∀ g x, d (σ g x) = ρ g (d x)) : Representation ℂ G d.ker :=
  σ.subrepresentation (d.ker.restrictScalars ℂ) fun g x hx =>
    LinearMap.mem_ker.mpr (by rw [hd, LinearMap.mem_ker.mp hx, map_zero])

end SemilinearRepresentations

open Classical

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] {I : Type*} [DecidableEq I]

/-- A functional splitting the first basis vector has a kernel basis from subtracting
the constant components of the remaining basis vectors. -/
private theorem exists_kernel_basis (b : Module.Basis (Option I) A M) (d : M →ₗ[A] A)
    (h : d (b none) = 1) :
    ∃ u : Module.Basis I A d.ker,
      ∀ i, (u i : M) = b (some i) - d (b (some i)) • b none := by
  let k (i : I) : d.ker :=
    ⟨b (some i) - d (b (some i)) • b none, by simp [LinearMap.mem_ker, h]⟩
  let z := Finsupp.linearCombination A k
  have hk (i j : I) : b.repr (k i).val (some j) = if i = j then 1 else 0 := by
    change b.repr (b (some i) - d (b (some i)) • b none) (some j) = _
    simp [Finsupp.single_apply, eq_comm]
  have hz (w : I →₀ A) (j : I) : b.repr (z w).val (some j) = w j := by
    let a := (Finsupp.lapply (some j)).comp (b.repr.toLinearMap.comp d.ker.subtype)
    change a (z w) = w j
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    simp only [map_smul, show ∀ i, a (k i) = if i = j then 1 else 0 from fun i => hk i j,
      Finsupp.sum, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    by_cases hj : w j = 0 <;> simp [hj]
  have inj : Function.Injective z := by
    intro x y hxy
    ext j
    rw [← hz, hxy, hz]
  have surj : Function.Surjective z := by
    intro x
    let a := (b.repr x.val).some
    let y := x - z a
    have hy (i : I) : b.repr y.val (some i) = 0 := by
      change b.repr (x.val - (z a).val) (some i) = 0
      rw [map_sub, Finsupp.sub_apply, hz, Finsupp.some_apply, sub_self]
    have hconst : y.val = b.repr y.val none • b none := by
      apply b.repr.injective
      ext i
      cases i with
      | none => simp
      | some i => simp [hy i]
    have hy0 : b.repr y.val none = 0 := by
      have hd := congrArg d hconst
      simpa [LinearMap.mem_ker.mp y.property, h] using hd.symm
    refine ⟨a, ?_⟩
    apply Subtype.ext
    have hsub : x.val - (z a).val = 0 := by
      change y.val = 0
      rw [hconst, hy0, zero_smul]
    exact (sub_eq_zero.mp hsub).symm
  let u : Module.Basis I A d.ker := ⟨(LinearEquiv.ofBijective z ⟨inj, surj⟩).symm⟩
  refine ⟨u, fun i => ?_⟩
  change ((LinearEquiv.ofBijective z ⟨inj, surj⟩) (Finsupp.single i 1)).val = _
  rw [LinearEquiv.ofBijective_apply, Finsupp.linearCombination_single, one_smul]

variable {B : Type*} [CommRing B] [Algebra A B]

/-- Splitting the constants in an affine-linear coordinate module gives symmetric algebra
generators by translating the polynomial variables. -/
private theorem isSymmetricAlgebra_kernel_of_polynomial
    (b : Module.Basis (Option I) A M) (d : M →ₗ[A] A) (h : d (b none) = 1)
    (i : M →ₗ[A] B) (e : MvPolynomial I A ≃ₐ[A] B)
    (h₀ : i (b none) = 1) (h₁ : ∀ j, i (b (some j)) = e (MvPolynomial.X j)) :
    IsSymmetricAlgebra (i.comp d.ker.subtype) := by
  obtain ⟨u, hu⟩ := exists_kernel_basis b d h
  let y (j : I) := MvPolynomial.C (R := A) (d (b (some j))) (σ := I)
  let p : MvPolynomial I A →ₐ[A] MvPolynomial I A :=
    MvPolynomial.aeval fun j => MvPolynomial.X j - y j
  let q : MvPolynomial I A →ₐ[A] MvPolynomial I A :=
    MvPolynomial.aeval fun j => MvPolynomial.X j + y j
  have hpq : p.comp q = AlgHom.id A _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [p, q, y]
  have hqp : q.comp p = AlgHom.id A _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [p, q, y]
  let t := AlgEquiv.ofAlgHom p q hpq hqp
  let F := (SymmetricAlgebra.equivMvPolynomial u).trans (t.trans e)
  apply IsSymmetricAlgebra.of_equiv F
  apply u.ext
  intro j
  change e (p (SymmetricAlgebra.equivMvPolynomial u (SymmetricAlgebra.ι A d.ker (u j)))) =
    i (u j).val
  rw [SymmetricAlgebra.equivMvPolynomial_ι_apply, hu, map_sub, map_smul, h₀, h₁]
  simp only [p, MvPolynomial.aeval_X, map_sub, y, Algebra.smul_def, mul_one, sub_right_inj]
  exact e.commutes _

section KernelLocalization

variable {A Af L Lf : Type*} [CommRing A] [CommRing Af] [Algebra A Af]
  [AddCommGroup L] [AddCommGroup Lf] [Module A L] [Module A Lf]
  [Module Af Lf] [IsScalarTower A Af Lf]

/-- A commuting square of linear maps restricts to a map on the kernels. -/
private def localizedKernelMap {d : L →ₗ[A] A} (u : L →ₗ[A] Lf) {df : Lf →ₗ[Af] Af}
    (h : ∀ x, df (u x) = algebraMap A Af (d x)) :
    d.ker →ₗ[A] df.ker :=
  u.restrict (p := d.ker) (q := df.ker.restrictScalars A) fun x hx => by
    change df (u x) = 0
    rw [LinearMap.mem_ker] at hx
    rw [h, hx, map_zero]

/-- In a commuting square whose vertical maps localize both modules, the induced map on kernels
is a localization. -/
private theorem isLocalizedModule_localizedKernelMap (s : Submonoid A) [IsLocalization s Af]
    {d : L →ₗ[A] A} (u : L →ₗ[A] Lf) [IsLocalizedModule s u] {df : Lf →ₗ[Af] Af}
    (h : ∀ x, df (u x) = algebraMap A Af (d x)) :
    IsLocalizedModule s (localizedKernelMap u h) := by
  let v := Algebra.linearMap A Af
  let g := IsLocalizedModule.map s u v d
  have hg : g = df.restrictScalars A := by
    apply IsLocalizedModule.linearMap_ext s u v
    apply LinearMap.ext
    intro x
    change g (u x) = df (u x)
    rw [IsLocalizedModule.map_apply, h]
    rfl
  let e : g.ker ≃ₗ[A] (df.ker.restrictScalars A) := LinearEquiv.ofEq _ _ (by
    apply Submodule.ext
    intro x
    change g x = 0 ↔ df x = 0
    rw [hg]
    rfl)
  let k := LinearMap.toKerIsLocalized s u v d
  have : IsLocalizedModule s k := LinearMap.toKerLocalized_isLocalizedModule Af s u v d
  have hk : IsLocalizedModule s (e.toLinearMap.comp k : d.ker →ₗ[A] df.ker) := inferInstance
  have hh : (e.toLinearMap.comp k : d.ker →ₗ[A] df.ker) = localizedKernelMap u h :=
    LinearMap.ext fun x => Subtype.ext (rfl : u x = u x)
  exact hh ▸ hk

end KernelLocalization

section SymmetricBaseChange

variable {A S P Q : Type*} [CommRing A] [CommRing S] [Algebra A S]
  [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] [Module S Q] [IsScalarTower A S Q]

local instance : Algebra A (SymmetricAlgebra S Q) :=
  ((algebraMap S (SymmetricAlgebra S Q)).comp (algebraMap A S)).toAlgebra

local instance : IsScalarTower A S (SymmetricAlgebra S Q) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- A module base change induces a map of symmetric algebras. -/
private def symmetricAlgebraBaseChangeHom (l : P →ₗ[A] Q) :
    SymmetricAlgebra A P →ₐ[A] SymmetricAlgebra S Q :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι S Q).restrictScalars A ∘ₗ l)

private theorem symmetricAlgebraBaseChangeHom_ι (l : P →ₗ[A] Q) (p : P) :
    symmetricAlgebraBaseChangeHom (S := S) l (SymmetricAlgebra.ι A P p) = SymmetricAlgebra.ι S Q (l p) :=
  SymmetricAlgebra.lift_ι_apply _ _

/-- Symmetric algebra formation commutes with localization at one element. -/
private theorem isLocalizedModule_symmetricAlgebraBaseChangeHom (f : A) [IsLocalization.Away f S]
    (l : P →ₗ[A] Q) (hl : IsBaseChange S l) :
    IsLocalizedModule (Submonoid.powers f) (symmetricAlgebraBaseChangeHom (S := S) l).toLinearMap := by
  let B := SymmetricAlgebra A P
  let V := SymmetricAlgebra S Q
  let g := (algebraMap A B) f
  let T := Localization.Away g
  let u : S →+* T := IsLocalization.Away.map S T (algebraMap A B) f
  let _ : Algebra S T := u.toAlgebra
  have hu (x : A) : u (algebraMap A S x) = algebraMap B T (algebraMap A B x) :=
    IsLocalization.map_eq (M := Submonoid.powers f) (T := Submonoid.powers g) (by
      rintro y ⟨n, rfl⟩
      exact ⟨n, (map_pow (algebraMap A B) f n).symm⟩) x
  have : IsScalarTower A S T := IsScalarTower.of_algebraMap_eq fun x => (hu x).symm
  let φ : B →ₐ[A] V := symmetricAlgebraBaseChangeHom (S := S) l
  have hφ : IsUnit (φ g) := by
    change IsUnit (φ (algebraMap A B f))
    rw [φ.commutes, IsScalarTower.algebraMap_apply A S V]
    exact IsUnit.map (algebraMap S V) (IsLocalization.Away.algebraMap_isUnit f)
  let F : T →ₐ[A] V := IsLocalization.Away.liftAlgHom g hφ
  have hF (z : B) : F (algebraMap B T z) = φ z :=
    IsLocalization.Away.lift_eq g (g := φ.toRingHom) hφ z
  let L : P →ₗ[A] T :=
    (IsScalarTower.toAlgHom A B T).toLinearMap.comp (SymmetricAlgebra.ι A P)
  let G : V →ₐ[S] T := SymmetricAlgebra.lift (hl.lift L)
  have hG (p : P) : G (SymmetricAlgebra.ι S Q (l p)) =
      algebraMap B T (SymmetricAlgebra.ι A P p) := by
    rw [SymmetricAlgebra.lift_ι_apply, hl.lift_eq]
    rfl
  have hFu : F.toRingHom.comp u = algebraMap S V := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    apply RingHom.ext
    intro x
    change F (u (algebraMap A S x)) = algebraMap S V (algebraMap A S x)
    rw [hu, hF, φ.commutes, IsScalarTower.algebraMap_apply A S V]
  let F' : T →ₐ[S] V := ⟨F.toRingHom, fun x => RingHom.congr_fun hFu x⟩
  have hFG : F'.comp G = AlgHom.id S V := by
    apply SymmetricAlgebra.algHom_ext
    apply hl.algHom_ext
    intro p
    change F (G (SymmetricAlgebra.ι S Q (l p))) = SymmetricAlgebra.ι S Q (l p)
    rw [hG, hF]
    exact symmetricAlgebraBaseChangeHom_ι (S := S) l p
  have hGF : G.comp F' = AlgHom.id S T := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    have he : (G.restrictScalars A).comp φ = IsScalarTower.toAlgHom A B T := by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro p
      change G (φ (SymmetricAlgebra.ι A P p)) = algebraMap B T (SymmetricAlgebra.ι A P p)
      rw [show φ (SymmetricAlgebra.ι A P p) = _ from symmetricAlgebraBaseChangeHom_ι (S := S) l p, hG]
    apply RingHom.ext
    intro z
    change G (F (algebraMap B T z)) = algebraMap B T z
    rw [hF]
    exact DFunLike.congr_fun he z
  let e := (AlgEquiv.ofAlgHom F' G hFG hGF).restrictScalars A
  have : IsLocalizedModule (Submonoid.powers g) (Algebra.linearMap B T) := inferInstance
  have : IsLocalizedModule (Submonoid.powers f) ((Algebra.linearMap B T).restrictScalars A) :=
    IsLocalizedModule.restrictScalars_powers f _
  have ht : IsLocalizedModule (Submonoid.powers f)
      (e.toLinearEquiv.toLinearMap.comp ((Algebra.linearMap B T).restrictScalars A)) :=
    inferInstance
  have he : e.toLinearEquiv.toLinearMap.comp ((Algebra.linearMap B T).restrictScalars A) =
      (symmetricAlgebraBaseChangeHom (S := S) l).toLinearMap := LinearMap.ext hF
  exact he ▸ ht

end SymmetricBaseChange

/-- A linear generator map presents a symmetric algebra if it does so after localization at
every member of a set of elements that generates the unit ideal. -/
private theorem isSymmetricAlgebra_of_localizations {A P B : Type*} [CommRing A] [AddCommGroup P] [Module A P]
    [CommRing B] [Algebra A B] (i : P →ₗ[A] B) (s : Set A) (hs : Ideal.span s = ⊤)
    {A' P' B' : s → Type*}
    [∀ f, CommRing (A' f)] [∀ f, Algebra A (A' f)] [∀ f : s, IsLocalization.Away f.1 (A' f)]
    [∀ f, AddCommGroup (P' f)] [∀ f, Module A (P' f)] [∀ f, Module (A' f) (P' f)]
    [∀ f, IsScalarTower A (A' f) (P' f)]
    [∀ f, CommRing (B' f)] [∀ f, Algebra A (B' f)] [∀ f, Algebra (A' f) (B' f)]
    [∀ f, IsScalarTower A (A' f) (B' f)]
    (l : ∀ f, P →ₗ[A] P' f) [∀ f : s, IsLocalizedModule (Submonoid.powers f.1) (l f)]
    (u : ∀ f, B →ₐ[A] B' f) [∀ f : s, IsLocalizedModule (Submonoid.powers f.1) (u f).toLinearMap]
    (i' : ∀ f, P' f →ₗ[A' f] B' f) (hi' : ∀ f, IsSymmetricAlgebra (i' f))
    (hcomm : ∀ f x, i' f (l f x) = u f (i x)) :
    IsSymmetricAlgebra i := by
  let D := SymmetricAlgebra A P
  let D' (f : s) := SymmetricAlgebra (A' f) (P' f)
  let v (f : s) : D →ₐ[A] D' f := symmetricAlgebraBaseChangeHom (S := A' f) (l f)
  have hv (f : s) : IsLocalizedModule (Submonoid.powers f.1) (v f).toLinearMap :=
    isLocalizedModule_symmetricAlgebraBaseChangeHom f.1 (l f)
      (IsLocalizedModule.isBaseChange (Submonoid.powers f.1) (A' f) (l f))
  let F : D →ₐ[A] B := SymmetricAlgebra.lift i
  change Function.Bijective F.toLinearMap
  apply bijective_of_isLocalized_span s hs D' (fun f => (v f).toLinearMap)
    B' (fun f => (u f).toLinearMap) F.toLinearMap
  intro f
  let e := (hi' f).equiv
  let L := (e.restrictScalars A).toLinearMap
  have hL : IsLocalizedModule.map (Submonoid.powers f.1) (v f).toLinearMap (u f).toLinearMap
      F.toLinearMap = L := by
    apply IsLocalizedModule.linearMap_ext (Submonoid.powers f.1) (v f).toLinearMap (u f).toLinearMap
    change _ = (L.comp (v f).toLinearMap)
    rw [IsLocalizedModule.map_comp]
    have comm : (u f).comp F = (e.restrictScalars A).toAlgHom.comp (v f) := by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro x
      change u f (F (SymmetricAlgebra.ι A P x)) = e (v f (SymmetricAlgebra.ι A P x))
      rw [show F (SymmetricAlgebra.ι A P x) = _ from SymmetricAlgebra.lift_ι_apply i x,
        show v f (SymmetricAlgebra.ι A P x) = _ from symmetricAlgebraBaseChangeHom_ι (l f) x,
        IsSymmetricAlgebra.equiv_apply, SymmetricAlgebra.lift_ι_apply, hcomm]
    exact congrArg AlgHom.toLinearMap comm
  rw [hL]
  exact e.bijective

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators

/-! ## Global affine functions and localization -/

namespace AffineBundleChart

variable {r : ℕ} {T V : Scheme.{0}}

private instance chartAlgebra (r : ℕ) (T : Scheme.{0}) :
    Algebra Γ(T, ⊤) Γ(𝔸(Fin r; T), ⊤) :=
  (𝔸(Fin r; T) ↘ T).appTop.hom.toAlgebra

private theorem chart_smul (a : Γ(T, ⊤)) (x : Γ(𝔸(Fin r; T), ⊤)) :
    a • x = (𝔸(Fin r; T) ↘ T).appTop a * x := rfl

/-- The functions on a chart which have fibre degree at most one. -/
private def affineFunctions (r : ℕ) (T : Scheme.{0}) : Submodule Γ(T, ⊤) Γ(𝔸(Fin r; T), ⊤) :=
  Submodule.span _ (insert 1 (Set.range (AffineSpace.coord T)))

private theorem one_mem_affineFunctions :
    (1 : Γ(𝔸(Fin r; T), ⊤)) ∈ affineFunctions r T :=
  Submodule.subset_span (Set.mem_insert _ _)

private theorem coord_mem_affineFunctions (i : Fin r) :
    AffineSpace.coord T i ∈ affineFunctions r T :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))

private theorem const_mem_affineFunctions (a : Γ(T, ⊤)) :
    (𝔸(Fin r; T) ↘ T).appTop a ∈ affineFunctions r T := by
  simpa [chart_smul] using
    (affineFunctions r T).smul_mem a one_mem_affineFunctions

private theorem appTop_mul_mem_affineFunctions (a : Γ(T, ⊤)) {x : Γ(𝔸(Fin r; T), ⊤)}
    (hx : x ∈ affineFunctions r T) :
    (𝔸(Fin r; T) ↘ T).appTop a * x ∈ affineFunctions r T :=
  (affineFunctions r T).smul_mem a hx

private theorem appTop_affineFunctions {g : T ⟶ V}
    {φ : 𝔸(Fin r; T) ⟶ 𝔸(Fin r; V)}
    (hφ : φ ≫ (𝔸(Fin r; V) ↘ V) = (𝔸(Fin r; T) ↘ T) ≫ g)
    (hcoord : ∀ i : Fin r, φ.appTop (AffineSpace.coord V i) ∈ affineFunctions r T)
    {x : Γ(𝔸(Fin r; V), ⊤)} (hx : x ∈ affineFunctions r V) :
    φ.appTop x ∈ affineFunctions r T := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · intro f hf
    rcases hf with hf | ⟨i, rfl⟩
    · rw [hf, map_one]
      exact one_mem_affineFunctions
    · exact hcoord i
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro f z _ _ hf hz
    rw [map_add]
    exact Submodule.add_mem _ hf hz
  · intro a f _ hf
    rw [chart_smul, map_mul]
    have hg : (𝔸(Fin r; V) ↘ V).appTop ≫ φ.appTop =
        g.appTop ≫ (𝔸(Fin r; T) ↘ T).appTop := by
      rw [← Scheme.Hom.comp_appTop, hφ, Scheme.Hom.comp_appTop]
    have ha := congrArg (fun h : Γ(V, ⊤) ⟶ Γ(𝔸(Fin r; T), ⊤) => h a) hg
    simp only [CommRingCat.comp_apply] at ha
    rw [ha]
    exact appTop_mul_mem_affineFunctions _ hf

/-- Pullback by an affine-linear chart map preserves fibre degree at most one. -/
private theorem affineMap_appTop_mem (g : T ⟶ V) (A : Matrix (Fin r) (Fin r) Γ(T, ⊤))
    (b : Fin r → Γ(T, ⊤)) {x : Γ(𝔸(Fin r; V), ⊤)} (hx : x ∈ affineFunctions r V) :
    (affineMap g A b).appTop x ∈ affineFunctions r T := by
  refine appTop_affineFunctions (affineMap_over g A b) (fun i => ?_) hx
  rw [affineMap, AffineSpace.homOfVector_appTop_coord]
  exact Submodule.add_mem _
    (Submodule.sum_mem _ fun k _ => appTop_mul_mem_affineFunctions _ (coord_mem_affineFunctions k))
    (const_mem_affineFunctions _)

/-- Base change of a chart pulls back functions of fibre degree at most one. -/
private theorem map_appTop_mem (g : T ⟶ V) {x : Γ(𝔸(Fin r; V), ⊤)}
    (hx : x ∈ affineFunctions r V) :
    (AffineSpace.map (Fin r) g).appTop x ∈ affineFunctions r T :=
  appTop_affineFunctions (AffineSpace.map_over g)
    (fun i => by simpa only [AffineSpace.map_appTop_coord] using coord_mem_affineFunctions i) hx

end AffineBundleChart

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

namespace EquivariantAffineBundle

variable {E Y : Object} {π : Morphism E Y} {r : ℕ}

private abbrev sectionAlgebra (π : Morphism E Y) :
    Algebra Γ(Y.scheme, ⊤) Γ(E.scheme, ⊤) :=
  π.hom.appTop.hom.toAlgebra

/-- The global functions whose restrictions to the bundle charts have fibre degree at most one. -/
private def affineFunctions (B : EquivariantAffineBundle π r) :
    letI := sectionAlgebra π
    Submodule Γ(Y.scheme, ⊤) Γ(E.scheme, ⊤) := by
  letI := sectionAlgebra π
  refine {
    carrier := { x | ∀ j, (B.chart j).toTotal.appTop x ∈
      AffineBundleChart.affineFunctions r (B.opens j).toScheme }
    zero_mem' := ?_
    add_mem' := ?_
    smul_mem' := ?_ }
  · intro x y hx hy j
    rw [map_add]
    exact Submodule.add_mem _ (hx j) (hy j)
  · intro j
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro a x hx j
    change (B.chart j).toTotal.appTop (π.hom.appTop a * x) ∈ _
    rw [map_mul]
    have h : π.hom.appTop ≫ (B.chart j).toTotal.appTop =
        (B.opens j).ι.appTop ≫ (𝔸(Fin r; (B.opens j).toScheme) ↘ (B.opens j).toScheme).appTop := by
      rw [← Scheme.Hom.comp_appTop, (B.chart j).cartesian.w, Scheme.Hom.comp_appTop]
    have ha := congrArg (fun f : Γ(Y.scheme, ⊤) ⟶ Γ(𝔸(Fin r; (B.opens j).toScheme), ⊤) => f a) h
    simp only [CommRingCat.comp_apply] at ha
    rw [ha]
    exact AffineBundleChart.appTop_mul_mem_affineFunctions _ (hx j)

end EquivariantAffineBundle

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace AffineBundleChart

variable {r : ℕ} {T V : Scheme.{0}}

private def chartPolynomialEquiv (r : ℕ) (T : Scheme.{0}) [IsAffine T] :
    MvPolynomial (Fin r) Γ(T, ⊤) ≃ₐ[Γ(T, ⊤)] Γ(𝔸(Fin r; T), ⊤) :=
  AlgEquiv.ofBijective (MvPolynomial.aeval (AffineSpace.coord T)) <| by
    rw [show (MvPolynomial.aeval (R := Γ(T, ⊤)) (AffineSpace.coord T) :
        MvPolynomial (Fin r) Γ(T, ⊤) → Γ(𝔸(Fin r; T), ⊤)) =
      (AffineSpace.isoOfIsAffine (Fin r) T).hom.appTop ∘ (Scheme.ΓSpecIso _).inv by
        funext x
        change MvPolynomial.eval₂ _ _ x = _
        simp only [AffineSpace.isoOfIsAffine_hom_appTop, Function.comp_apply,
          CommRingCat.comp_apply, Iso.inv_hom_id_apply, ConcreteCategory.hom_ofHom]
        rfl]
    exact Function.Bijective.comp
      (asIso (AffineSpace.isoOfIsAffine (Fin r) T).hom.appTop).commRingCatIsoToRingEquiv.bijective
      (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv.bijective

private theorem chartPolynomialEquiv_X [IsAffine T] (i : Fin r) :
    chartPolynomialEquiv r T (MvPolynomial.X i) = AffineSpace.coord T i :=
  MvPolynomial.aeval_X _ _

private theorem chartPolynomialEquiv_C [IsAffine T] (a : Γ(T, ⊤)) :
    chartPolynomialEquiv r T (MvPolynomial.C a) = (𝔸(Fin r; T) ↘ T).appTop a :=
  (chartPolynomialEquiv r T).commutes a

private theorem chartPolynomialEquiv_naturality [IsAffine T] [IsAffine V] (g : T ⟶ V)
    (f : MvPolynomial (Fin r) Γ(V, ⊤)) :
    (AffineSpace.map (Fin r) g).appTop (chartPolynomialEquiv r V f) =
      chartPolynomialEquiv r T (MvPolynomial.map g.appTop.hom f) := by
  suffices h :
      (AffineSpace.map (Fin r) g).appTop.hom.comp (chartPolynomialEquiv r V).toRingHom =
        (chartPolynomialEquiv r T).toRingHom.comp (MvPolynomial.map g.appTop.hom) from
    DFunLike.congr_fun h f
  apply MvPolynomial.ringHom_ext'
  · ext a
    change (AffineSpace.map (Fin r) g).appTop (chartPolynomialEquiv r V (MvPolynomial.C a)) =
      chartPolynomialEquiv r T (MvPolynomial.map g.appTop.hom (MvPolynomial.C a))
    rw [MvPolynomial.map_C, chartPolynomialEquiv_C, chartPolynomialEquiv_C]
    have h := congrArg Scheme.Hom.appTop (AffineSpace.map_over (n := Fin r) g)
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h
    exact congrArg (fun k : Γ(V, ⊤) ⟶ Γ(𝔸(Fin r; T), ⊤) => k a) h
  · intro i
    change (AffineSpace.map (Fin r) g).appTop (chartPolynomialEquiv r V (MvPolynomial.X i)) =
      chartPolynomialEquiv r T (MvPolynomial.map g.appTop.hom (MvPolynomial.X i))
    rw [MvPolynomial.map_X, chartPolynomialEquiv_X, chartPolynomialEquiv_X,
      AffineSpace.map_appTop_coord]

end AffineBundleChart

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace AffineBundleChart

variable {r : ℕ} {T V : Scheme.{0}}

private theorem mem_affineFunctions_iff_support [IsAffine T]
    (f : MvPolynomial (Fin r) Γ(T, ⊤)) :
    chartPolynomialEquiv r T f ∈ affineFunctions r T ↔
      ∀ m ∈ f.support, m = 0 ∨ ∃ i : Fin r, m = Finsupp.single i 1 := by
  classical
  constructor
  · intro hf
    let p := chartPolynomialEquiv r T
    have h (x : Γ(𝔸(Fin r; T), ⊤)) (hx : x ∈ affineFunctions r T) :
        ∀ m ∈ (p.symm x).support, m = 0 ∨ ∃ i : Fin r, m = Finsupp.single i 1 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro x hx m hm
        rcases hx with hx | ⟨i, rfl⟩
        · subst x
          left
          by_contra hn
          exact (MvPolynomial.mem_support_iff.mp hm)
            (by rw [map_one, ← MvPolynomial.C_1, MvPolynomial.coeff_C_of_ne_zero hn])
        · right
          have hi : p.symm (AffineSpace.coord T i) = MvPolynomial.X i :=
            p.symm_apply_eq.mpr (chartPolynomialEquiv_X i).symm
          rw [hi, MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
          refine ⟨i, ?_⟩
          by_contra hn
          exact hm (ite_eq_right (Ne.symm hn))
      · simp
      · intro x y _ _ hx hy m hm
        rw [map_add, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply] at hm
        by_cases hx' : (p.symm x).coeff m = 0
        · exact hy m (MvPolynomial.mem_support_iff.mpr (by simpa [hx'] using hm))
        · exact hx m (MvPolynomial.mem_support_iff.mpr hx')
      · intro a x _ hx m hm
        rw [map_smul, MvPolynomial.mem_support_iff,
          MvPolynomial.coeff_smul] at hm
        exact hx m (MvPolynomial.mem_support_iff.mpr (fun hx' => hm (by simp [hx'])))
    simpa only [p.symm_apply_apply] using h (p f) hf
  · intro hf
    have hsum : chartPolynomialEquiv r T f = chartPolynomialEquiv r T
        (∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m)) :=
      congrArg (chartPolynomialEquiv r T) f.as_sum
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rcases hf m hm with h | ⟨i, h⟩
    · rw [h, ← MvPolynomial.C_apply, chartPolynomialEquiv_C]
      exact const_mem_affineFunctions _
    · rw [h, ← MvPolynomial.C_mul_X_eq_monomial, map_mul, chartPolynomialEquiv_C,
        chartPolynomialEquiv_X]
      exact appTop_mul_mem_affineFunctions _ (coord_mem_affineFunctions _)

end AffineBundleChart

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace AffineBundleChart

variable {r : ℕ} {T : Scheme.{0}}

/-- Fibre degree at most one in an affine chart can be checked on an affine open cover of its base. -/
private theorem mem_affineFunctions_of_local [IsAffine T] (z : Γ(𝔸(Fin r; T), ⊤))
    (h : ∀ x : T, ∃ W : T.Opens, x ∈ W ∧ IsAffineOpen W ∧
      (AffineSpace.map (Fin r) W.ι).appTop z ∈ affineFunctions r W.toScheme) :
    z ∈ affineFunctions r T := by
  obtain ⟨p, rfl⟩ := (chartPolynomialEquiv r T).surjective z
  apply (mem_affineFunctions_iff_support p).mpr
  intro m hm
  by_contra hn
  apply (MvPolynomial.mem_support_iff.mp hm)
  apply TopCat.Presheaf.IsSheaf.section_ext T.IsSheaf
  intro x _
  obtain ⟨W, hx, hW, hw⟩ := h x
  let : IsAffine W.toScheme := hW
  rw [chartPolynomialEquiv_naturality] at hw
  have hc : W.ι.appTop (p.coeff m) = 0 := by
    rw [← MvPolynomial.coeff_map]
    by_contra hc
    exact hn ((mem_affineFunctions_iff_support _).mp hw m (MvPolynomial.mem_support_iff.mpr hc))
  refine ⟨W, le_top, hx, ?_⟩
  have hι : W.ι.appTop ≫ W.topIso.hom = T.presheaf.map (homOfLE (x := W) le_top).op := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
    congr 1
  have hs := congrArg (fun k : Γ(T, ⊤) ⟶ Γ(T, W) => k (p.coeff m)) hι
  rw [CommRingCat.comp_apply, hc, map_zero] at hs
  simpa only [map_zero] using hs.symm

end AffineBundleChart

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

namespace EquivariantAffineBundle

variable {E Y : Object} {π : Morphism E Y} {r : ℕ}

/-- Pullback along the group action preserves global functions of fibre degree at most one. -/
private theorem action_appTop_mem_affineFunctions (B : EquivariantAffineBundle π r)
    (q : CompatibleRoots ℂ) {z : Γ(E.scheme, ⊤)} (hz : z ∈ B.affineFunctions) :
    (E.action q).asIso.hom.appTop z ∈ B.affineFunctions := by
  intro j
  let g := (Y.action q).asIso.hom
  let g' := (B.opens j).ι ≫ g
  let : IsAffine (B.opens j).toScheme := B.affine j
  apply AffineBundleChart.mem_affineFunctions_of_local
  intro x
  have hcov : iSup B.opens = ⊤ := B.cover
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show g' x ∈ iSup B.opens by rw [hcov]; trivial)
  obtain ⟨W, hW, hx, hWV⟩ := exists_isAffineOpen_mem_and_subset
    (U := g' ⁻¹ᵁ B.opens k) hk
  have hr : Set.range (W.ι ≫ g') ⊆ Set.range (B.opens k).ι := by
    rw [Scheme.Opens.range_ι]
    rintro y ⟨w, rfl⟩
    exact hWV w.2
  let v := IsOpenImmersion.lift (B.opens k).ι (W.ι ≫ g') hr
  have hv : W.ι ≫ (B.opens j).ι ≫ g = v ≫ (B.opens k).ι :=
    (IsOpenImmersion.lift_fac ..).symm
  obtain ⟨A, b, _, hab⟩ := B.action q j k W.toScheme W.ι v hv
  refine ⟨W, hx, hW, ?_⟩
  have h := congrArg (fun a : 𝔸(Fin r; W.toScheme) ⟶ E.scheme => a.appTop z) hab
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
  rw [h]
  exact AffineBundleChart.affineMap_appTop_mem v A b (hz k)

end EquivariantAffineBundle

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators

private theorem exists_uniform_power {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Finite ι] (a : R) (z : ι → M) (P : ι → Submodule R M)
    (h : ∀ i, ∃ n : ℕ, a ^ n • z i ∈ P i) :
    ∃ n : ℕ, ∀ i, a ^ n • z i ∈ P i := by
  let : Fintype ι := Fintype.ofFinite ι
  choose n hn using h
  refine ⟨Finset.univ.sup n, fun i => ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) (Finset.mem_univ i))
  rw [hk, add_comm, pow_add, mul_smul]
  exact (P i).smul_mem _ (hn i)

namespace AffineBundleChart

variable {r : ℕ} {T : Scheme.{0}}

private theorem exists_pow_smul_mem_affineFunctions [IsAffine T] (a : Γ(T, ⊤))
    (z : Γ(𝔸(Fin r; T), ⊤))
    (hz : (AffineSpace.map (Fin r) (T.basicOpen a).ι).appTop z ∈
      affineFunctions r (T.basicOpen a).toScheme) :
    ∃ n : ℕ, a ^ n • z ∈ affineFunctions r T := by
  obtain ⟨p, rfl⟩ := (chartPolynomialEquiv r T).surjective z
  let : IsAffine (T.basicOpen a).toScheme := (isAffineOpen_top T).basicOpen a
  rw [chartPolynomialEquiv_naturality] at hz
  let bad := { m : p.support // ¬ ((m : (Fin r) →₀ ℕ) = 0 ∨
    ∃ i : Fin r, (m : (Fin r) →₀ ℕ) = Finsupp.single i 1) }
  have h : ∀ m : bad, ∃ n : ℕ, a ^ n • p.coeff m.1.1 ∈ (⊥ : Submodule Γ(T, ⊤) Γ(T, ⊤)) := by
    intro m
    have hz' : (T.basicOpen a).ι.appTop (p.coeff m.1.1) = 0 := by
      rw [← MvPolynomial.coeff_map]
      by_contra hm
      exact m.2 ((mem_affineFunctions_iff_support _).mp hz _ (MvPolynomial.mem_support_iff.mpr hm))
    obtain ⟨⟨c, e, rfl⟩, hc⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers a) Γ((T.basicOpen a).toScheme, ⊤) _).mp hz'
    exact ⟨e, by simpa [Submodule.mem_bot, smul_eq_mul] using hc⟩
  obtain ⟨n, hn⟩ := exists_uniform_power a (fun m : bad => p.coeff m.1.1) (fun _ => ⊥) h
  refine ⟨n, ?_⟩
  change a ^ n • (chartPolynomialEquiv r T).toLinearEquiv p ∈ _
  rw [← map_smul]
  apply (mem_affineFunctions_iff_support _).mpr
  intro m hm
  by_contra hs
  have hm' : m ∈ p.support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul] at hm
    exact MvPolynomial.mem_support_iff.mpr (fun hc => hm (by simp [hc]))
  have hh := hn ⟨⟨m, hm'⟩, hs⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul] at hm
  exact hm (by simpa using hh)

end AffineBundleChart

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

namespace EquivariantAffineBundle

variable {E Y : Object} {π : Morphism E Y} {r : ℕ}

/-- An affine-function restriction over a principal open comes from a global affine function after
multiplication by a power of the defining element. -/
private theorem exists_pow_smul_mem_affineFunctions (B : EquivariantAffineBundle π r)
    (a : Γ(Y.scheme, ⊤)) (j : B.index) (u : (Y.scheme.basicOpen a).toScheme ⟶ (B.opens j).toScheme)
    (hu : u ≫ (B.opens j).ι = (Y.scheme.basicOpen a).ι) (z : Γ(E.scheme, ⊤))
    (hz : (AffineSpace.map (Fin r) u ≫ (B.chart j).toTotal).appTop z ∈
      AffineBundleChart.affineFunctions r (Y.scheme.basicOpen a).toScheme) :
    letI := sectionAlgebra π
    ∃ n : ℕ, a ^ n • z ∈ B.affineFunctions := by
  let : Algebra Γ(Y.scheme, ⊤) Γ(E.scheme, ⊤) := sectionAlgebra π
  let Z := Y.scheme.basicOpen a
  have h (k : B.index) : ∃ n : ℕ, (B.opens k).ι.appTop a ^ n •
      (B.chart k).toTotal.appTop z ∈ AffineBundleChart.affineFunctions r (B.opens k).toScheme := by
    let U := B.opens k
    let b := U.ι.appTop a
    let W := U.toScheme.basicOpen b
    let : IsAffine U.toScheme := B.affine k
    have hW : U.ι ⁻¹ᵁ Z = W := Scheme.preimage_basicOpen_top U.ι a
    have hr : Set.range (W.ι ≫ U.ι) ⊆ Set.range Z.ι := by
      rw [Scheme.Opens.range_ι]
      rintro y ⟨w, rfl⟩
      change (w.val : U.toScheme) ∈ U.ι ⁻¹ᵁ Z
      rw [hW]
      exact w.2
    let v := IsOpenImmersion.lift Z.ι (W.ι ≫ U.ι) hr
    have hv : v ≫ Z.ι = W.ι ≫ U.ι := IsOpenImmersion.lift_fac ..
    have hyone : ((1 : Aut Y.scheme).asIso.hom) = 𝟙 _ := rfl
    have heone : ((1 : Aut E.scheme).asIso.hom) = 𝟙 _ := rfl
    have hcomp : W.ι ≫ U.ι ≫ (Y.action 1).asIso.hom = (v ≫ u) ≫ (B.opens j).ι := by
      simpa only [map_one, hyone, Category.comp_id, Category.assoc, hu] using hv.symm
    obtain ⟨A, c, _, hac⟩ := B.action 1 k j W.toScheme W.ι (v ≫ u) hcomp
    have hac' : AffineSpace.map (Fin r) W.ι ≫ (B.chart k).toTotal =
        AffineBundleChart.affineMap v A c ≫ AffineSpace.map (Fin r) u ≫ (B.chart j).toTotal := by
      simpa only [map_one, heone, Category.comp_id,
        AffineBundleChart.affineMap_map_assoc] using hac
    have hh := congrArg (fun f : 𝔸(Fin r; W.toScheme) ⟶ E.scheme => f.appTop z) hac'
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hh
    refine AffineBundleChart.exists_pow_smul_mem_affineFunctions b _ ?_
    rw [hh]
    exact AffineBundleChart.affineMap_appTop_mem v A c
      (by simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using hz)
  let : Finite B.index := B.finite
  let : Fintype B.index := Fintype.ofFinite B.index
  choose n hn using h
  refine ⟨Finset.univ.sup n, fun k => ?_⟩
  have hcoeff : (B.chart k).toTotal.appTop (a ^ Finset.univ.sup n • z) =
      (B.opens k).ι.appTop a ^ Finset.univ.sup n • (B.chart k).toTotal.appTop z := by
    change (B.chart k).toTotal.appTop (π.hom.appTop (a ^ Finset.univ.sup n) * z) = _
    rw [map_mul, AffineBundleChart.chart_smul, ← map_pow]
    have hl : π.hom.appTop ≫ (B.chart k).toTotal.appTop =
        (B.opens k).ι.appTop ≫ (𝔸(Fin r; (B.opens k).toScheme) ↘ (B.opens k).toScheme).appTop := by
      rw [← Scheme.Hom.comp_appTop, (B.chart k).cartesian.w, Scheme.Hom.comp_appTop]
    have hl' := congrArg (fun f : Γ(Y.scheme, ⊤) ⟶ Γ(𝔸(Fin r; (B.opens k).toScheme), ⊤) => f (a ^ Finset.univ.sup n)) hl
    simp only [CommRingCat.comp_apply] at hl'
    rw [hl']
  rw [hcoeff]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) (Finset.mem_univ k))
  rw [hm, add_comm, pow_add, mul_smul]
  exact Submodule.smul_mem _ _ (hn k)

end EquivariantAffineBundle

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- A map over a base gives a linear restriction of global functions over the base's global ring. -/
private def appTopLinear {X Y U : Scheme.{0}} (p : X ⟶ Y) (q : U ⟶ Y) (i : U ⟶ X)
    (h : i ≫ p = q) :
    letI := p.appTop.hom.toAlgebra
    letI := q.appTop.hom.toAlgebra
    Γ(X, ⊤) →ₗ[Γ(Y, ⊤)] Γ(U, ⊤) := by
  letI := p.appTop.hom.toAlgebra
  letI := q.appTop.hom.toAlgebra
  refine { toFun := i.appTop, map_add' := map_add i.appTop.hom, map_smul' := ?_ }
  intro a x
  have he := congrArg (fun g : U ⟶ Y => g.appTop a) h
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at he
  change i.appTop (p.appTop a * x) = q.appTop a * i.appTop x
  rw [map_mul, he]

/-- Global functions on the pullback of a principal open in the base are obtained by localization
at the same element of the base ring. -/
private theorem isLocalizedModule_appTop_pullback_basicOpen {X Y U : Scheme.{0}} [IsAffine X]
    (p : X ⟶ Y) (a : Γ(Y, ⊤)) (i : U ⟶ X) (q : U ⟶ (Y.basicOpen a).toScheme)
    (h : IsPullback i q p (Y.basicOpen a).ι) :
    letI := p.appTop.hom.toAlgebra
    letI := (q ≫ (Y.basicOpen a).ι).appTop.hom.toAlgebra
    IsLocalizedModule (Submonoid.powers a) (appTopLinear p (q ≫ (Y.basicOpen a).ι) i h.w) := by
  let A := Γ(Y, ⊤)
  let B := Γ(X, ⊤)
  let C := Γ(U, ⊤)
  let j := q ≫ (Y.basicOpen a).ι
  let _ : Algebra A B := p.appTop.hom.toAlgebra
  let _ : Algebra A C := j.appTop.hom.toAlgebra
  let _ : Algebra B C := i.appTop.hom.toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun x => by
    change (q ≫ (Y.basicOpen a).ι).appTop x = i.appTop (p.appTop x)
    rw [← h.w, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  let b := p.appTop a
  let V := X.basicOpen b
  have hi : IsOpenImmersion i := MorphismProperty.of_isPullback h.flip inferInstance
  let e : U ≅ V.toScheme :=
    h.isoPullback ≪≫ pullbackRestrictIsoRestrict p (Y.basicOpen a) ≪≫
      X.isoOfEq (Scheme.preimage_basicOpen_top p a)
  have he : e.hom ≫ V.ι = i := by
    dsimp only [e, CategoryTheory.Iso.trans_hom]
    rw [Category.assoc, Category.assoc]
    simp only [Scheme.isoOfEq_hom_ι, pullbackRestrictIsoRestrict_hom_ι, h.isoPullback_hom_fst]
  have hloc : IsLocalization.Away b C := by
    let ev := (asIso e.hom.appTop).commRingCatIsoToRingEquiv
    let v : Γ(V.toScheme, ⊤) ≃ₐ[B] C := AlgEquiv.ofRingEquiv (f := ev) (fun x => by
      change e.hom.appTop (V.ι.appTop x) = i.appTop x
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, he])
    exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers b) v
  have hl : IsLocalizedModule (Submonoid.powers b) (Algebra.linearMap B C) := inferInstance
  have hh := IsLocalizedModule.restrictScalars_powers a (Algebra.linearMap B C)
  have hmap : (Algebra.linearMap B C).restrictScalars A = appTopLinear p j i h.w :=
    LinearMap.ext fun _ => rfl
  exact hmap ▸ hh

end MotivicDuality.Section2

namespace MotivicDuality.Section2

private theorem isLocalizedModule_restrict {R S M N : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N] [Module S N]
    [IsScalarTower R S N] (a : R) [IsLocalization.Away a S] (f : M →ₗ[R] N)
    [IsLocalizedModule (Submonoid.powers a) f] (P : Submodule R M) (Q : Submodule S N)
    (hPQ : ∀ x ∈ P, f x ∈ Q) (hQ : ∀ x, f x ∈ Q → ∃ n : ℕ, a ^ n • x ∈ P) :
    IsLocalizedModule (Submonoid.powers a) (f.restrict
      (p := P) (q := Q.restrictScalars R) hPQ) := by
  constructor
  · intro t
    rw [Module.End.isUnit_iff]
    change Function.Bijective (fun x : Q => (t : R) • x)
    have h : (fun x : Q => (t : R) • x) = fun x : Q => algebraMap R S (t : R) • x :=
      funext fun x => (algebraMap_smul S (t : R) x).symm
    rw [h]
    exact (IsLocalization.map_units S t).smul_bijective
  · intro y
    obtain ⟨⟨x, t⟩, ht⟩ := IsLocalizedModule.surj (Submonoid.powers a) f y.val
    change (t : R) • y.val = f x at ht
    obtain ⟨n, hn⟩ := hQ x (ht ▸ (Q.restrictScalars R).smul_mem (t : R) y.property)
    refine ⟨⟨⟨a ^ n • x, hn⟩, ⟨a ^ n, n, rfl⟩ * t⟩, Subtype.ext ?_⟩
    change (a ^ n * (t : R)) • y.val = f (a ^ n • x)
    rw [mul_smul, ht, map_smul]
  · intro x y h
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers a)
      (f := f) (congrArg Subtype.val h)
    exact ⟨t, Subtype.ext ht⟩

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

namespace EquivariantAffineBundle

variable {E Y : Object} {π : Morphism E Y} {r : ℕ}

private abbrev basicOpenAlgebra (Y : Scheme.{0}) (a : Γ(Y, ⊤)) :
    Algebra Γ(Y, ⊤) Γ((Y.basicOpen a).toScheme, ⊤) :=
  (Y.basicOpen a).ι.appTop.hom.toAlgebra

private abbrev basicOpenTotalAlgebra (Y : Scheme.{0}) (a : Γ(Y, ⊤)) (r : ℕ) :
    Algebra Γ(Y, ⊤) Γ(𝔸(Fin r; (Y.basicOpen a).toScheme), ⊤) :=
  ((𝔸(Fin r; (Y.basicOpen a).toScheme) ↘ (Y.basicOpen a).toScheme) ≫ (Y.basicOpen a).ι).appTop.hom.toAlgebra

private theorem basicOpenScalarTower (Y : Scheme.{0}) (a : Γ(Y, ⊤)) (r : ℕ) :
    letI := basicOpenAlgebra Y a
    letI := basicOpenTotalAlgebra Y a r
    IsScalarTower Γ(Y, ⊤) Γ((Y.basicOpen a).toScheme, ⊤) Γ(𝔸(Fin r; (Y.basicOpen a).toScheme), ⊤) := by
  let := basicOpenAlgebra Y a
  let := basicOpenTotalAlgebra Y a r
  apply IsScalarTower.of_algebraMap_eq
  intro x
  change ((𝔸(Fin r; (Y.basicOpen a).toScheme) ↘ (Y.basicOpen a).toScheme) ≫
    (Y.basicOpen a).ι).appTop x = _
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rfl

private theorem chartBasicOpenPullback (B : EquivariantAffineBundle π r)
    {a : Γ(Y.scheme, ⊤)} {j : B.index} (u : (Y.scheme.basicOpen a).toScheme ⟶ (B.opens j).toScheme)
    (hu : u ≫ (B.opens j).ι = (Y.scheme.basicOpen a).ι) :
    IsPullback (AffineSpace.map (Fin r) u ≫ (B.chart j).toTotal)
      (𝔸(Fin r; (Y.scheme.basicOpen a).toScheme) ↘ (Y.scheme.basicOpen a).toScheme) π.hom
      (Y.scheme.basicOpen a).ι :=
  hu ▸ (AffineSpace.isPullback_map u).paste_horiz (B.chart j).cartesian

/-- Restrict global affine functions to a principal open contained in a bundle chart. -/
private def affineFunctionsToBasicOpen (B : EquivariantAffineBundle π r)
    (a : Γ(Y.scheme, ⊤)) (j : B.index) (u : (Y.scheme.basicOpen a).toScheme ⟶ (B.opens j).toScheme)
    (hu : u ≫ (B.opens j).ι = (Y.scheme.basicOpen a).ι) :
    letI := sectionAlgebra π
    letI := basicOpenAlgebra Y.scheme a
    letI := basicOpenTotalAlgebra Y.scheme a r
    letI := basicOpenScalarTower Y.scheme a r
    B.affineFunctions →ₗ[Γ(Y.scheme, ⊤)]
      (AffineBundleChart.affineFunctions r (Y.scheme.basicOpen a).toScheme).restrictScalars Γ(Y.scheme, ⊤) := by
  let := sectionAlgebra π
  let := basicOpenAlgebra Y.scheme a
  let := basicOpenTotalAlgebra Y.scheme a r
  let := basicOpenScalarTower Y.scheme a r
  refine (appTopLinear π.hom _ (AffineSpace.map (Fin r) u ≫ (B.chart j).toTotal)
    (B.chartBasicOpenPullback u hu).w).restrict (fun z hz => ?_)
  change (AffineSpace.map (Fin r) u ≫ (B.chart j).toTotal).appTop z ∈
    AffineBundleChart.affineFunctions r (Y.scheme.basicOpen a).toScheme
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact AffineBundleChart.map_appTop_mem u (hz j)

/-- The module of global affine functions localizes to the degree-one functions of a principal chart. -/
private theorem isLocalizedModule_affineFunctionsToBasicOpen [IsAffine Y.scheme]
    (B : EquivariantAffineBundle π r) (a : Γ(Y.scheme, ⊤)) (j : B.index)
    (u : (Y.scheme.basicOpen a).toScheme ⟶ (B.opens j).toScheme)
    (hu : u ≫ (B.opens j).ι = (Y.scheme.basicOpen a).ι) :
    letI := sectionAlgebra π
    letI := basicOpenAlgebra Y.scheme a
    letI := basicOpenTotalAlgebra Y.scheme a r
    letI := basicOpenScalarTower Y.scheme a r
    IsLocalizedModule (Submonoid.powers a) (B.affineFunctionsToBasicOpen a j u hu) := by
  let := sectionAlgebra π
  let := basicOpenAlgebra Y.scheme a
  let := basicOpenTotalAlgebra Y.scheme a r
  let := basicOpenScalarTower Y.scheme a r
  let : IsAffineHom π.hom := B.isAffineHom
  let : IsAffine E.scheme := isAffine_of_isAffineHom π.hom
  let h := B.chartBasicOpenPullback u hu
  let f := appTopLinear π.hom _ _ h.w
  let : IsLocalizedModule (Submonoid.powers a) f := isLocalizedModule_appTop_pullback_basicOpen _ _ _ _ h
  let Q := AffineBundleChart.affineFunctions r (Y.scheme.basicOpen a).toScheme
  have hPQ (z : Γ(E.scheme, ⊤)) (hz : z ∈ B.affineFunctions) : f z ∈ Q :=
    (B.affineFunctionsToBasicOpen a j u hu ⟨z, hz⟩).property
  exact isLocalizedModule_restrict a f B.affineFunctions Q hPQ
    (fun z hz => B.exists_pow_smul_mem_affineFunctions a j u hu z hz)

end EquivariantAffineBundle

end MotivicDuality.Section2

namespace MotivicDuality.Section2

/-- A module is finite projective of constant rank if it has bases of that rank after localizing
at each member of a set that generates the unit ideal. -/
private theorem finite_projective_of_localized_bases {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (s : Set R) (hs : Ideal.span s = ⊤)
    {R' M' : s → Type*}
    [∀ f, CommRing (R' f)] [∀ f, Algebra R (R' f)]
    [∀ f : s, IsLocalization.Away f.1 (R' f)]
    [∀ f, AddCommGroup (M' f)] [∀ f, Module R (M' f)]
    [∀ f, Module (R' f) (M' f)] [∀ f, IsScalarTower R (R' f) (M' f)]
    (l : ∀ f, M →ₗ[R] M' f) [∀ f : s, IsLocalizedModule (Submonoid.powers f.1) (l f)]
    {r : ℕ} (b : ∀ f, Module.Basis (Fin r) (R' f) (M' f)) :
    Module.Finite R M ∧ Module.Projective R M ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r := by
  have hfree (f : s) : Module.Free (R' f) (M' f) := Module.Free.of_basis (b f)
  have hfin (f : s) : Module.Finite (R' f) (M' f) := Module.Finite.of_basis (b f)
  have hpres : Module.FinitePresentation R M :=
    Module.FinitePresentation.of_localizationSpan' s hs (Rₚ := R') l fun f => by
      have := hfree f
      have := hfin f
      exact Module.finitePresentation_of_projective (R' f) (M' f)
  have hflat : Module.Flat R M :=
    Module.flat_of_isLocalized_span R M s hs M' l fun f => by
      have := hfree f
      have : Module.Flat R (R' f) := IsLocalization.flat (R' f) (Submonoid.powers f.1)
      exact Module.Flat.trans R (R' f) (M' f)
  refine ⟨inferInstance, Module.Flat.projective_of_finitePresentation, ?_⟩
  intro p
  have hcov : ⨆ f : s, PrimeSpectrum.basicOpen f.1 = ⊤ :=
    PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr (by simpa only [Subtype.range_val] using hs)
  obtain ⟨f, hfp⟩ := TopologicalSpace.Opens.mem_iSup.mp (show p ∈ ⨆ f : s,
      PrimeSpectrum.basicOpen f.1 by rw [hcov]; trivial)
  obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (R' f))) := by
    rw [PrimeSpectrum.localization_away_comap_range (R' f) f.1]
    exact hfp
  have : Nontrivial (R' f) := (Ideal.Quotient.mk q.asIdeal).domain_nontrivial
  have := hfree f
  rw [← Module.rankAtStalk_isBaseChange
    (IsLocalizedModule.isBaseChange (Submonoid.powers f.1) (R' f) (l f)),
    Module.rankAtStalk_eq_finrank_of_free]
  change Module.finrank (R' f) (M' f) = r
  simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis (b f)

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

namespace AffineBundleChart

private theorem linearIndependent_one_X (R σ : Type) [CommRing R] :
    LinearIndependent R (fun i : Option σ => i.elim (1 : MvPolynomial σ R) MvPolynomial.X) := by
  classical
  let m (i : Option σ) : σ →₀ ℕ := i.elim 0 (fun j => Finsupp.single j 1)
  have hm : Function.Injective m := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        exact False.elim (Finsupp.single_ne_zero.mpr one_ne_zero hij.symm)
    | some i =>
      cases j with
      | none => simp [m] at hij
      | some j =>
        exact congrArg some (Finsupp.single_left_injective one_ne_zero hij)
  have h := (MvPolynomial.basisMonomials σ R).linearIndependent.comp m hm
  convert h using 1
  funext i
  cases i <;> simp [m, MvPolynomial.X]

private theorem linearIndependent_affineCoordinates (r : ℕ) (T : Scheme.{0}) [IsAffine T] :
    LinearIndependent Γ(T, ⊤) (fun i : Option (Fin r) =>
      i.elim (1 : Γ(𝔸(Fin r; T), ⊤)) (AffineSpace.coord T)) := by
  have h := (linearIndependent_one_X Γ(T, ⊤) (Fin r)).map' (chartPolynomialEquiv r T).toLinearMap
    (LinearMap.ker_eq_bot.mpr (chartPolynomialEquiv r T).injective)
  convert h using 1
  funext i
  change i.elim 1 (AffineSpace.coord T) =
    chartPolynomialEquiv r T (i.elim 1 MvPolynomial.X)
  cases i <;> simp [chartPolynomialEquiv_X]

private theorem range_affineCoordinates (r : ℕ) (T : Scheme.{0}) :
    Set.range (fun i : Option (Fin r) => i.elim (1 : Γ(𝔸(Fin r; T), ⊤)) (AffineSpace.coord T)) =
    insert 1 (Set.range (AffineSpace.coord T)) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | none => exact Set.mem_insert _ _
    | some k => exact Set.mem_insert_of_mem _ (Set.mem_range_self k)
  · rintro (h | ⟨k, rfl⟩)
    · exact ⟨none, h.symm⟩
    · exact ⟨some k, rfl⟩

/-- A basis of chart affine functions given by one and the coordinate functions. -/
private def affineFunctionsBasis (r : ℕ) (T : Scheme.{0}) [IsAffine T] :
    Module.Basis (Option (Fin r)) Γ(T, ⊤) (affineFunctions r T) :=
  (Module.Basis.span (linearIndependent_affineCoordinates r T)).map <|
    LinearEquiv.ofEq _ _ (congrArg (Submodule.span Γ(T, ⊤)) (range_affineCoordinates r T))

/-- The affine-function basis vector indexed by `none` is the constant one function. -/
private theorem affineFunctionsBasis_none (r : ℕ) (T : Scheme.{0}) [IsAffine T] :
    (affineFunctionsBasis r T none).val = 1 := by
  rw [affineFunctionsBasis, Module.Basis.map_apply]
  change ((Module.Basis.span (linearIndependent_affineCoordinates r T)) none).val = 1
  exact Module.Basis.coe_span_apply (linearIndependent_affineCoordinates r T) none

/-- The affine-function basis vectors indexed by `some` are the coordinate functions. -/
private theorem affineFunctionsBasis_some (r : ℕ) (T : Scheme.{0}) [IsAffine T] (i : Fin r) :
    (affineFunctionsBasis r T (some i)).val = AffineSpace.coord T i := by
  rw [affineFunctionsBasis, Module.Basis.map_apply]
  change ((Module.Basis.span (linearIndependent_affineCoordinates r T)) (some i)).val = _
  exact Module.Basis.coe_span_apply (linearIndependent_affineCoordinates r T) (some i)

end AffineBundleChart

namespace EquivariantAffineBundle

variable {E Y : Object} {π : Morphism E Y} {r : ℕ}

/-- The principal opens of the base that are contained in a bundle chart. -/
private def principalChartSet (B : EquivariantAffineBundle π r) : Set Γ(Y.scheme, ⊤) :=
  { a | ∃ j, Y.scheme.basicOpen a ≤ B.opens j }

/-- The principal opens contained in bundle charts cover an affine base. -/
private theorem span_principalChartSet [IsAffine Y.scheme] (B : EquivariantAffineBundle π r) :
    Ideal.span B.principalChartSet = ⊤ := by
  apply (isAffineOpen_top Y.scheme).iSup_basicOpen_eq_self_iff.mp
  apply top_unique
  intro x _
  have hc : iSup B.opens = ⊤ := B.cover
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (show x ∈ iSup B.opens by rw [hc]; trivial)
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, hxa, ha⟩ := (isBasis_basicOpen Y.scheme).exists_subset_of_mem_open hj (B.opens j).isOpen
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨a, j, ha⟩, hxa⟩

private def chartBasicOpenIndex (B : EquivariantAffineBundle π r) (a : B.principalChartSet) :
    B.index := a.property.choose

private def chartBasicOpenHom (B : EquivariantAffineBundle π r) (a : B.principalChartSet) :
    (Y.scheme.basicOpen a.val).toScheme ⟶ (B.opens (B.chartBasicOpenIndex a)).toScheme :=
  Y.scheme.homOfLE a.property.choose_spec

@[reassoc]
private theorem chartBasicOpenHom_ι (B : EquivariantAffineBundle π r) (a : B.principalChartSet) :
    B.chartBasicOpenHom a ≫ (B.opens (B.chartBasicOpenIndex a)).ι = (Y.scheme.basicOpen a.val).ι :=
  Y.scheme.homOfLE_ι a.property.choose_spec

/-- Global affine functions form a finite projective module of rank one plus the bundle rank. -/
private theorem finite_projective_affineFunctions [IsAffine Y.scheme] (B : EquivariantAffineBundle π r) :
    letI := sectionAlgebra π
    Module.Finite Γ(Y.scheme, ⊤) B.affineFunctions ∧
      Module.Projective Γ(Y.scheme, ⊤) B.affineFunctions ∧
      ∀ p : PrimeSpectrum Γ(Y.scheme, ⊤), Module.rankAtStalk B.affineFunctions p = r + 1 := by
  let := sectionAlgebra π
  let s := B.principalChartSet
  let R' (a : s) : Type := Γ((Y.scheme.basicOpen a.val).toScheme, ⊤)
  let M' (a : s) : Type := AffineBundleChart.affineFunctions r (Y.scheme.basicOpen a.val).toScheme
  let : ∀ a : s, Algebra Γ(Y.scheme, ⊤) (R' a) := fun a => basicOpenAlgebra Y.scheme a.val
  let : ∀ a : s, IsLocalization.Away a.val (R' a) := fun a => Γ_restrict_isLocalization Y.scheme a.val
  let : ∀ a : s, Algebra Γ(Y.scheme, ⊤)
    Γ(𝔸(Fin r; (Y.scheme.basicOpen a.val).toScheme), ⊤) := fun a => basicOpenTotalAlgebra Y.scheme a.val r
  let : ∀ a : s, IsScalarTower Γ(Y.scheme, ⊤) (R' a)
    Γ(𝔸(Fin r; (Y.scheme.basicOpen a.val).toScheme), ⊤) := fun a => basicOpenScalarTower Y.scheme a.val r
  let l (a : s) := B.affineFunctionsToBasicOpen a.val (B.chartBasicOpenIndex a)
    (B.chartBasicOpenHom a) (B.chartBasicOpenHom_ι a)
  let : ∀ a : s, IsLocalizedModule (Submonoid.powers a.val) (l a) :=
    fun a => B.isLocalizedModule_affineFunctionsToBasicOpen a.val (B.chartBasicOpenIndex a)
      (B.chartBasicOpenHom a) (B.chartBasicOpenHom_ι a)
  apply finite_projective_of_localized_bases s B.span_principalChartSet (R' := R') (M' := M') l
  intro a
  let : IsAffine (Y.scheme.basicOpen a.val).toScheme :=
    (isAffineOpen_top Y.scheme).basicOpen a.val
  exact (AffineBundleChart.affineFunctionsBasis r _).reindex (finSuccEquiv r).symm

end EquivariantAffineBundle

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

namespace EquivariantAffineBundle

variable {E Y : Object} {π : Morphism E Y} {r : ℕ}

/-- The constant function one in the module of global affine functions. -/
private def affineFunctionsOne (B : EquivariantAffineBundle π r) : B.affineFunctions :=
  ⟨1, fun j => by
    rw [map_one]
    exact AffineBundleChart.one_mem_affineFunctions⟩

/-- Over an affine base the affine-function module admits a functional taking the constant one
function to one. -/
private theorem exists_affineFunctionsFunctional [IsAffine Y.scheme] (B : EquivariantAffineBundle π r) :
    letI := sectionAlgebra π
    ∃ e : B.affineFunctions →ₗ[Γ(Y.scheme, ⊤)] Γ(Y.scheme, ⊤), e B.affineFunctionsOne = 1 := by
  let := sectionAlgebra π
  have hf := B.finite_projective_affineFunctions
  let : Module.Finite Γ(Y.scheme, ⊤) B.affineFunctions := hf.1
  let : Module.Projective Γ(Y.scheme, ⊤) B.affineFunctions := hf.2.1
  let : Module.FinitePresentation Γ(Y.scheme, ⊤) B.affineFunctions :=
    Module.finitePresentation_of_projective _ _
  let s := B.principalChartSet
  let R' (a : s) : Type := Γ((Y.scheme.basicOpen a.val).toScheme, ⊤)
  let M' (a : s) : Type := AffineBundleChart.affineFunctions r (Y.scheme.basicOpen a.val).toScheme
  let : ∀ a : s, Algebra Γ(Y.scheme, ⊤) (R' a) := fun a => basicOpenAlgebra Y.scheme a.val
  let : ∀ a : s, IsLocalization.Away a.val (R' a) := fun a => Γ_restrict_isLocalization Y.scheme a.val
  let : ∀ a : s, Algebra Γ(Y.scheme, ⊤)
    Γ(𝔸(Fin r; (Y.scheme.basicOpen a.val).toScheme), ⊤) := fun a => basicOpenTotalAlgebra Y.scheme a.val r
  let : ∀ a : s, IsScalarTower Γ(Y.scheme, ⊤) (R' a)
    Γ(𝔸(Fin r; (Y.scheme.basicOpen a.val).toScheme), ⊤) := fun a => basicOpenScalarTower Y.scheme a.val r
  let l (a : s) := B.affineFunctionsToBasicOpen a.val (B.chartBasicOpenIndex a)
    (B.chartBasicOpenHom a) (B.chartBasicOpenHom_ι a)
  let : ∀ a : s, IsLocalizedModule (Submonoid.powers a.val) (l a) :=
    fun a => B.isLocalizedModule_affineFunctionsToBasicOpen a.val (B.chartBasicOpenIndex a)
      (B.chartBasicOpenHom a) (B.chartBasicOpenHom_ι a)
  apply exists_functional_of_localized_span B.affineFunctionsOne s B.span_principalChartSet
    (Aloc := R') (Mloc := M') l
  intro a
  let : IsAffine (Y.scheme.basicOpen a.val).toScheme :=
    (isAffineOpen_top Y.scheme).basicOpen a.val
  let b := AffineBundleChart.affineFunctionsBasis r (Y.scheme.basicOpen a.val).toScheme
  have hl : l a B.affineFunctionsOne = b none := by
    apply Subtype.ext
    change (AffineSpace.map (Fin r) (B.chartBasicOpenHom a) ≫
      (B.chart (B.chartBasicOpenIndex a)).toTotal).appTop 1 = (b none).val
    rw [map_one, AffineBundleChart.affineFunctionsBasis_none]
  exact ⟨b.coord none, (congrArg (b.coord none) hl).trans (by simp)⟩

end EquivariantAffineBundle

end MotivicDuality.Section2

namespace MotivicDuality.Section2

/-- The kernel of a split functional on a finite projective module of constant rank
`r + 1` is finite projective of constant rank `r`. -/
private theorem finite_projective_ker_of_split_functional {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.Projective R M] {r : ℕ}
    (hM : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r + 1)
    (f : M →ₗ[R] R) (u : M) (hu : f u = 1) :
    Module.Finite R f.ker ∧ Module.Projective R f.ker ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk f.ker p = r := by
  let j := LinearMap.toSpanSingleton R M u
  have hj : f.comp j = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change f (x • u) = x
    rw [map_smul, hu, smul_eq_mul, mul_one]
  let e : (f.ker × R) ≃ₗ[R] M :=
    lequivProdOfRightSplitExact f.ker.subtype_injective (Submodule.range_subtype _) hj
  let ι : f.ker →ₗ[R] M := e.toLinearMap.comp (LinearMap.inl R f.ker R)
  let l : M →ₗ[R] f.ker := (LinearMap.fst R f.ker R).comp e.symm.toLinearMap
  have hl (x : f.ker) : l (ι x) = x := by
    change (e.symm (e (x, 0))).1 = x
    rw [e.symm_apply_apply]
  have : Module.Finite R f.ker := Module.Finite.of_surjective l fun x => ⟨ι x, hl x⟩
  have : Module.Projective R f.ker := .of_split ι l (LinearMap.ext hl)
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro p
  have : Nontrivial R := (Ideal.Quotient.mk p.asIdeal).domain_nontrivial
  have hh := congrFun (Module.rankAtStalk_eq_of_equiv e) p
  rw [Module.rankAtStalk_prod, Module.rankAtStalk_self, hM] at hh
  change Module.rankAtStalk f.ker p + 1 = r + 1 at hh
  omega

end MotivicDuality.Section2

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

namespace EquivariantAffineBundle

variable {E Y : Object} {π : Morphism E Y} {r : ℕ}

set_option maxHeartbeats 1000000 in
/-- The kernel of a functional taking the constant function one to one generates the full
coordinate algebra of an affine bundle over an affine base as a symmetric algebra. -/
private theorem isSymmetricAlgebra_kernel_affineFunctions [IsAffine Y.scheme]
    (B : EquivariantAffineBundle π r) :
    letI := sectionAlgebra π
    ∀ (d : B.affineFunctions →ₗ[Γ(Y.scheme, ⊤)] Γ(Y.scheme, ⊤)), d B.affineFunctionsOne = 1 →
      IsSymmetricAlgebra (B.affineFunctions.subtype.comp d.ker.subtype) := by
  let := sectionAlgebra π
  intro d hd
  let : IsAffineHom π.hom := B.isAffineHom
  let : IsAffine E.scheme := isAffine_of_isAffineHom π.hom
  let s := B.principalChartSet
  let T (a : s) := (Y.scheme.basicOpen a.val).toScheme
  let A' (a : s) : Type := Γ(T a, ⊤)
  let B' (a : s) : Type := Γ(𝔸(Fin r; T a), ⊤)
  let commA' (a : s) : CommRing (A' a) := inferInstanceAs (CommRing Γ(T a, ⊤))
  let commB' (a : s) : CommRing (B' a) := inferInstanceAs (CommRing Γ(𝔸(Fin r; T a), ⊤))
  let M' (a : s) : Type := AffineBundleChart.affineFunctions r (T a)
  let algA' : ∀ a : s, Algebra Γ(Y.scheme, ⊤) (A' a) := fun a => basicOpenAlgebra Y.scheme a.val
  let awayA' : ∀ a : s, IsLocalization.Away a.val (A' a) := fun a => Γ_restrict_isLocalization Y.scheme a.val
  let algB' : ∀ a : s, Algebra Γ(Y.scheme, ⊤) (B' a) := fun a => basicOpenTotalAlgebra Y.scheme a.val r
  let algAB' : ∀ a : s, Algebra (A' a) (B' a) := fun a => AffineBundleChart.chartAlgebra r (T a)
  let towerB' : ∀ a : s, IsScalarTower Γ(Y.scheme, ⊤) (A' a) (B' a) :=
    fun a => basicOpenScalarTower Y.scheme a.val r
  let v (a : s) := B.affineFunctionsToBasicOpen a.val (B.chartBasicOpenIndex a)
    (B.chartBasicOpenHom a) (B.chartBasicOpenHom_ι a)
  let : ∀ a : s, IsLocalizedModule (Submonoid.powers a.val) (v a) :=
    fun a => B.isLocalizedModule_affineFunctionsToBasicOpen a.val (B.chartBasicOpenIndex a)
      (B.chartBasicOpenHom a) (B.chartBasicOpenHom_ι a)
  let d' (a : s) : M' a →ₗ[A' a] A' a :=
    (IsLocalizedModule.isBaseChange (Submonoid.powers a.val) (A' a) (v a)).lift
      ((Algebra.linearMap Γ(Y.scheme, ⊤) (A' a)).comp d)
  have hd' (a : s) (x : B.affineFunctions) : d' a (v a x) = algebraMap Γ(Y.scheme, ⊤) (A' a) (d x) :=
    IsBaseChange.lift_eq _ _ _
  let l (a : s) := localizedKernelMap (v a) (hd' a)
  let locL : ∀ a : s, IsLocalizedModule (Submonoid.powers a.val) (l a) :=
    fun a => isLocalizedModule_localizedKernelMap _ (v a) (hd' a)
  let w (a : s) := AffineSpace.map (Fin r) (B.chartBasicOpenHom a) ≫
    (B.chart (B.chartBasicOpenIndex a)).toTotal
  let h (a : s) := B.chartBasicOpenPullback (B.chartBasicOpenHom a) (B.chartBasicOpenHom_ι a)
  let u (a : s) : Γ(E.scheme, ⊤) →ₐ[Γ(Y.scheme, ⊤)] B' a := by
    refine ⟨(w a).appTop.hom, fun x => ?_⟩
    change (w a).appTop (π.hom.appTop x) =
      ((𝔸(Fin r; T a) ↘ T a) ≫ (Y.scheme.basicOpen a.val).ι).appTop x
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, (h a).w]
  let locU : ∀ a : s, IsLocalizedModule (Submonoid.powers a.val) (u a).toLinearMap := fun a =>
    isLocalizedModule_appTop_pullback_basicOpen _ _ _ _ (h a)
  let K (a : s) : Type := (d' a).ker
  let addK : ∀ a : s, AddCommGroup (K a) := fun a => inferInstanceAs (AddCommGroup (d' a).ker)
  let modK : ∀ a : s, Module Γ(Y.scheme, ⊤) (K a) := fun a => inferInstanceAs
    (Module Γ(Y.scheme, ⊤) (d' a).ker)
  let modAK : ∀ a : s, Module (A' a) (K a) := fun a => inferInstanceAs (Module (A' a) (d' a).ker)
  let towerK : ∀ a : s, IsScalarTower Γ(Y.scheme, ⊤) (A' a) (K a) := fun a => inferInstanceAs
    (IsScalarTower Γ(Y.scheme, ⊤) (A' a) (d' a).ker)
  let i' (a : s) : (d' a).ker →ₗ[A' a] B' a :=
    (AffineBundleChart.affineFunctions r (T a)).subtype.comp (d' a).ker.subtype
  refine @isSymmetricAlgebra_of_localizations Γ(Y.scheme, ⊤) d.ker Γ(E.scheme, ⊤)
    inferInstance inferInstance inferInstance inferInstance (sectionAlgebra π)
    (B.affineFunctions.subtype.comp d.ker.subtype) s B.span_principalChartSet A' K B'
    commA' algA' awayA' addK modK modAK towerK commB' algB' algAB' towerB'
    l locL u locU i' ?_ (fun _ _ => rfl)
  intro a
  let : IsAffine (T a) := (isAffineOpen_top Y.scheme).basicOpen a.val
  let b := AffineBundleChart.affineFunctionsBasis r (T a)
  have h1 : d' a (b none) = 1 := by
    have hv1 : v a B.affineFunctionsOne = b none := by
      apply Subtype.ext
      change (w a).appTop 1 = (b none).val
      rw [map_one, AffineBundleChart.affineFunctionsBasis_none]
    rw [← hv1, hd', hd, map_one]
  refine isSymmetricAlgebra_kernel_of_polynomial b (d' a) h1
    (AffineBundleChart.affineFunctions r (T a)).subtype
    (AffineBundleChart.chartPolynomialEquiv r (T a)) (AffineBundleChart.affineFunctionsBasis_none r (T a)) ?_
  intro j
  rw [AffineBundleChart.chartPolynomialEquiv_X]
  change (b (some j)).val = AffineSpace.coord (T a) j
  dsimp only [b]
  rw [AffineBundleChart.affineFunctionsBasis, Module.Basis.map_apply]
  exact Module.Basis.coe_span_apply _ _

private theorem exists_affineFunctionsEquivariantFunctional [IsAffine Y.scheme]
    (B : EquivariantAffineBundle π r) (N : ℕ+)
    (aE : rootsOfUnity (N : ℕ) ℂ →* Aut E.scheme) (aY : rootsOfUnity (N : ℕ) ℂ →* Aut Y.scheme)
    (hE : E.action = aE.comp (finiteRootProjection N))
    (hY : Y.action = aY.comp (finiteRootProjection N)) :
    letI := globalFunctionAlgebra E
    letI := globalFunctionAlgebra Y
    letI := sectionAlgebra π
    ∃ d : B.affineFunctions →ₗ[Γ(Y.scheme, ⊤)] Γ(Y.scheme, ⊤), d B.affineFunctionsOne = 1 ∧
      ∀ (g : rootsOfUnity (N : ℕ) ℂ) (x : B.affineFunctions),
        ∃ y : B.affineFunctions, (y : Γ(E.scheme, ⊤)) = globalFunctionAction E N aE hE g x ∧
          d y = globalFunctionAction Y N aY hY g (d x) := by
  let := globalFunctionAlgebra E
  let := globalFunctionAlgebra Y
  let := sectionAlgebra π
  let : IsScalarTower ℂ Γ(Y.scheme, ⊤) Γ(E.scheme, ⊤) := globalFunctionMap_isScalarTower π
  let : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  let : Fintype (rootsOfUnity (N : ℕ) ℂ) := Fintype.ofFinite _
  let τ := globalFunctionAction E N aE hE
  let ρ := globalFunctionAction Y N aY hY
  have hτ (g : rootsOfUnity (N : ℕ) ℂ) (x : Γ(Y.scheme, ⊤)) :
      τ g (algebraMap Γ(Y.scheme, ⊤) Γ(E.scheme, ⊤) x) =
        algebraMap Γ(Y.scheme, ⊤) Γ(E.scheme, ⊤) (ρ g x) :=
    globalFunctionMap_equivariant π N aE aY hE hY g x
  have hL (g : rootsOfUnity (N : ℕ) ℂ) (x : Γ(E.scheme, ⊤)) (hx : x ∈ B.affineFunctions) :
      τ g x ∈ B.affineFunctions := by
    obtain ⟨η, hη⟩ := finiteRootProjection_surjective N g⁻¹
    have hs := B.action_appTop_mem_affineFunctions η hx
    rw [hE, MonoidHom.comp_apply, hη] at hs
    exact hs
  let σ := algebraSubmoduleRepresentation τ B.affineFunctions hL
  have hv (g : rootsOfUnity (N : ℕ) ℂ) : σ g B.affineFunctionsOne = B.affineFunctionsOne := by
    apply Subtype.ext
    exact (τ g).map_one
  obtain ⟨e, he⟩ := B.exists_affineFunctionsFunctional
  obtain ⟨d, hd, hd'⟩ := exists_equivariant_functional ρ σ
    (algebraSubmoduleRepresentation_semilinear ρ τ hτ B.affineFunctions hL) B.affineFunctionsOne hv e he
  exact ⟨d, hd, fun g x => ⟨σ g x, rfl, hd' g x⟩⟩

end EquivariantAffineBundle

/-- The augmentation of an equivariant symmetric algebra is an equivariant retraction
of the coefficient algebra. -/
private theorem exists_equivariantAugmentation {G : Type} [Monoid G]
    {A B P : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] [AddCommGroup P] [Module A P] [Module ℂ P]
    (ρ : G →* (A ≃ₐ[ℂ] A)) (τ : G →* (B ≃ₐ[ℂ] B))
    (σ : Representation ℂ G P) (hτ : ∀ g a, τ g (algebraMap A B a) = algebraMap A B (ρ g a))
    (i : P →ₗ[A] B) (hi : IsSymmetricAlgebra i)
    (hι : ∀ g p, τ g (i p) = i (σ g p)) :
    ∃ ε : B →ₐ[ℂ] A, (∀ a, ε (algebraMap A B a) = a) ∧
      ∀ g b, ρ g (ε b) = ε (τ g b) := by
  let ε := hi.lift (0 : P →ₗ[A] A)
  have hbase (a : A) : ε (algebraMap A B a) = a := ε.commutes a
  have hzero (p : P) : ε (i p) = 0 := hi.lift_eq _ p
  refine ⟨ε.restrictScalars ℂ, hbase, ?_⟩
  intro g b
  change ρ g (ε b) = ε (τ g b)
  induction b using hi.induction with
  | algebraMap a => rw [hτ, hbase, hbase]
  | ι p => simp only [hι, hzero, map_zero]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

section EquivariantAffineSection

variable {N : ℕ+}
  {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [IsReduced A] [IsReduced B] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]

/-- The spectrum of an equivariant symmetric algebra has its equivariant zero section. -/
private theorem exists_equivariantSymmetricSection
    [Algebra A B] [IsScalarTower ℂ A B] {P : Type}
    [AddCommGroup P] [Module A P] [Module ℂ P]
    (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A))
    (τ : rootsOfUnity (N : ℕ) ℂ →* (B ≃ₐ[ℂ] B))
    (σ : Representation ℂ (rootsOfUnity (N : ℕ) ℂ) P)
    (hτ : ∀ g a, τ g (algebraMap A B a) = algebraMap A B (ρ g a))
    (i : P →ₗ[A] B) (hi : IsSymmetricAlgebra i)
    (hι : ∀ g p, τ g (i p) = i (σ g p)) :
    ∃ s : Morphism (affineObject A N ρ) (affineObject B N τ),
      (affineMorphismOfAlgHom ρ τ (IsScalarTower.toAlgHom ℂ A B) hτ).comp s =
        Morphism.id (affineObject A N ρ) := by
  obtain ⟨ε, hεA, hε⟩ := exists_equivariantAugmentation ρ τ σ hτ i hi hι
  refine ⟨affineMorphismOfAlgHom τ ρ ε hε, ?_⟩
  have h :
      Spec.map (CommRingCat.ofHom ε.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A B)) = 𝟙 (Spec (CommRingCat.of A)) := by
    rw [← Spec.map_comp]
    have he : CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom ε.toRingHom =
        𝟙 (CommRingCat.of A) := CommRingCat.hom_ext (RingHom.ext hεA)
    rw [he, Spec.map_id]
  generalize hl : (affineMorphismOfAlgHom ρ τ (IsScalarTower.toAlgHom ℂ A B) hτ).comp
      (affineMorphismOfAlgHom τ ρ ε hε) = l
  generalize hr : Morphism.id (affineObject A N ρ) = m
  have he : l.hom = m.hom := by rw [← hl, ← hr]; exact h
  cases l
  cases m
  cases he
  rfl

end EquivariantAffineSection

/-- An equivariant section transports along compatible equivariant isomorphisms of total space
and base. -/
private theorem exists_section_of_equivariantIso {E E' Y Y' : Object}
    (π : Morphism E Y) (π' : Morphism E' Y') (eE : EquivariantVariety.Iso E E')
    (eY : EquivariantVariety.Iso Y Y')
    (h : eE.iso.hom ≫ π'.hom = π.hom ≫ eY.iso.hom)
    (s : Morphism Y' E') (hs : π'.comp s = Morphism.id Y') :
    ∃ t : Morphism Y E, π.comp t = Morphism.id Y := by
  let t := eE.symm.toMorphism.comp (s.comp eY.toMorphism)
  have he : eE.iso.inv ≫ π.hom = π'.hom ≫ eY.iso.inv := by
    apply (cancel_mono eY.iso.hom).mp
    rw [Category.assoc, ← h, ← Category.assoc eE.iso.inv, eE.iso.inv_hom_id, Category.id_comp,
      Category.assoc, eY.iso.inv_hom_id, Category.comp_id]
  have hs' : s.hom ≫ π'.hom = 𝟙 Y'.scheme :=
    congrArg (fun u : Morphism Y' Y' => u.hom) hs
  have ht : (π.comp t).hom = (Morphism.id Y).hom := by
    change ((eY.iso.hom ≫ s.hom) ≫ eE.iso.inv) ≫ π.hom = 𝟙 Y.scheme
    rw [Category.assoc, he, Category.assoc, ← Category.assoc s.hom, hs', Category.id_comp,
      eY.iso.hom_inv_id]
  refine ⟨t, ?_⟩
  generalize hl : π.comp t = l at ht ⊢
  generalize hr : Morphism.id Y = m at ht ⊢
  cases l
  cases m
  cases ht
  rfl

/-! ## The affine-bundle relation -/

namespace K0

variable {E Y : Object} {π : Morphism E Y} {r : ℕ}

set_option maxHeartbeats 3000000 in
private theorem affineBundle_affine [IsAffine Y.scheme] (B : EquivariantAffineBundle π r) :
    (∃ s : Morphism Y E, π.comp s = Morphism.id Y) ∧
      ∀ {S : Object} (f : Morphism Y S), cls ⟨E, f.comp π⟩ =
        ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r • cls ⟨Y, f⟩ := by
  let := B.isAffineHom
  let := isAffine_of_isAffineHom π.hom
  let := E.reduced
  let := Y.reduced
  let := globalFunctionAlgebra E
  let := globalFunctionAlgebra Y
  let := globalFunctionAlgebra_finiteType E
  let := globalFunctionAlgebra_finiteType Y
  let := EquivariantAffineBundle.sectionAlgebra π
  let : IsScalarTower ℂ Γ(Y.scheme, ⊤) Γ(E.scheme, ⊤) := globalFunctionMap_isScalarTower π
  obtain ⟨N, aE, aY, hE, hY⟩ := exists_common_finite_level E Y
  obtain ⟨d, hd, hd'⟩ := B.exists_affineFunctionsEquivariantFunctional N aE aY hE hY
  let τ := globalFunctionAction E N aE hE
  let ρ := globalFunctionAction Y N aY hY
  have hτ (g : rootsOfUnity (N : ℕ) ℂ) (x : Γ(Y.scheme, ⊤)) :
      τ g (algebraMap Γ(Y.scheme, ⊤) Γ(E.scheme, ⊤) x) =
        algebraMap Γ(Y.scheme, ⊤) Γ(E.scheme, ⊤) (ρ g x) :=
    globalFunctionMap_equivariant π N aE aY hE hY g x
  have hL (g : rootsOfUnity (N : ℕ) ℂ) (x : Γ(E.scheme, ⊤)) (hx : x ∈ B.affineFunctions) :
      τ g x ∈ B.affineFunctions := by
    obtain ⟨y, hy, _⟩ := hd' g ⟨x, hx⟩
    exact hy ▸ y.property
  let σ := algebraSubmoduleRepresentation τ B.affineFunctions hL
  have hσ (g : rootsOfUnity (N : ℕ) ℂ) (x : B.affineFunctions) : d (σ g x) = ρ g (d x) := by
    obtain ⟨y, hy, hdy⟩ := hd' g x
    have hxy : σ g x = y := Subtype.ext hy.symm
    rw [hxy, hdy]
  let σ' := functionalKernelRepresentation ρ σ d hσ
  have hσ' (g : rootsOfUnity (N : ℕ) ℂ) (a : Γ(Y.scheme, ⊤)) (x : d.ker) :
      σ' g (a • x) = ρ g a • σ' g x := by
    apply Subtype.ext
    exact algebraSubmoduleRepresentation_semilinear ρ τ hτ B.affineFunctions hL g a x.val
  let ι := B.affineFunctions.subtype.comp d.ker.subtype
  have hι (g : rootsOfUnity (N : ℕ) ℂ) (x : d.ker) : τ g (ι x) = ι (σ' g x) := rfl
  have hr := B.finite_projective_affineFunctions
  let := hr.1
  let := hr.2.1
  have hk := finite_projective_ker_of_split_functional hr.2.2 d B.affineFunctionsOne hd
  let := hk.1
  let := hk.2.1
  let iAdd : AddCommGroup d.ker := inferInstance
  let iBase : Module Γ(Y.scheme, ⊤) d.ker := inferInstance
  let iComplex : Module ℂ d.ker := inferInstance
  let iTower : IsScalarTower ℂ Γ(Y.scheme, ⊤) d.ker := inferInstance
  let eE := globalFunctionIso E N aE hE
  let eY := globalFunctionIso Y N aY hY
  let π' := affineMorphismOfAlgHom (N := N) ρ τ (IsScalarTower.toAlgHom ℂ Γ(Y.scheme, ⊤) Γ(E.scheme, ⊤)) hτ
  have hc : eE.iso.hom ≫ π'.hom = π.hom ≫ eY.iso.hom :=
    globalFunctionIso_naturality π N aE aY hE hY
  have hi : IsSymmetricAlgebra ι := B.isSymmetricAlgebra_kernel_affineFunctions d hd
  refine ⟨?_, ?_⟩
  · have hsection : ∃ s, π'.comp s = Morphism.id _ :=
      @exists_equivariantSymmetricSection N Γ(Y.scheme, ⊤) Γ(E.scheme, ⊤)
        inferInstance inferInstance (globalFunctionAlgebra Y) (globalFunctionAlgebra E)
        inferInstance inferInstance (globalFunctionAlgebra_finiteType Y) (globalFunctionAlgebra_finiteType E)
        (EquivariantAffineBundle.sectionAlgebra π) (globalFunctionMap_isScalarTower π)
        d.ker iAdd iBase iComplex ρ τ σ' hτ ι hi hι
    obtain ⟨s, hs⟩ := hsection
    exact exists_section_of_equivariantIso π π' eE eY hc s hs
  intro S f
  let f' := f.comp eY.symm.toMorphism
  have hEcls : cls ⟨E, f.comp π⟩ = cls ⟨_, f'.comp π'⟩ := by
    apply cls_iso
    refine ⟨eE, ?_⟩
    change eE.iso.hom ≫ π'.hom ≫ eY.iso.inv ≫ f.hom = π.hom ≫ f.hom
    rw [← Category.assoc eE.iso.hom, hc, Category.assoc, eY.iso.hom_inv_id_assoc]
  have hYcls : cls ⟨Y, f⟩ = cls ⟨_, f'⟩ := by
    exact cls_iso ⟨eY, eY.iso.hom_inv_id_assoc f.hom⟩
  have hclass : cls ⟨_, f'.comp π'⟩ =
      ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r • cls ⟨_, f'⟩ :=
    @cls_affineBundle_of_symmetricAlgebra N S r Γ(Y.scheme, ⊤) Γ(E.scheme, ⊤)
      inferInstance inferInstance (globalFunctionAlgebra Y) (globalFunctionAlgebra E)
      inferInstance inferInstance (globalFunctionAlgebra_finiteType Y) (globalFunctionAlgebra_finiteType E)
      (EquivariantAffineBundle.sectionAlgebra π) (globalFunctionMap_isScalarTower π)
      d.ker iAdd iBase iComplex iTower hk.1 hk.2.1 ρ τ hτ σ' hσ' ι hi hι hk.2.2 f'
  exact hEcls.trans (hclass.trans (congrArg
    (fun x : K0 S => ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r • x) hYcls.symm))

/-- An equivariant affine bundle contributes the Lefschetz power times the class of its base. -/
theorem cls_affineBundle {S : Object} (B : EquivariantAffineBundle π r) (f : Morphism Y S) :
    cls ⟨E, f.comp π⟩ =
      ringClass (rationalAffineObject (fun _ : Fin 1 => (0 : ℚ))) ^ r • cls ⟨Y, f⟩ := by
  apply cls_affineBundle_of_affine B f
  intro E' Y' π' hY B' f'
  let := hY
  exact (affineBundle_affine B').2 f'

end K0

/-- An equivariant affine bundle over an affine base has an equivariant section. -/
theorem EquivariantAffineBundle.exists_equivariantSection {E Y : Object} {π : Morphism E Y}
    {r : ℕ} [IsAffine Y.scheme] (B : EquivariantAffineBundle π r) :
    ∃ s : Morphism Y E, π.comp s = Morphism.id Y :=
  (K0.affineBundle_affine B).1

end MotivicDuality.Section2
