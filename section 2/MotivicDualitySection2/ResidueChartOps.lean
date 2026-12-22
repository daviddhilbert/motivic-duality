import MotivicDualitySection2.ResidueCharts
import MotivicDualitySection2.ExternalProducts
import MotivicDualitySection2.ProductObjects
import MotivicDualitySection2.LabelledVolumeLaws

/-! # Products and restrictions of residue charts -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open scoped AlgebraicGeometry
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open Labelled

attribute [local instance] chartAlgebra Object.reduced reducedPullback_isReduced

section AffineProduct

variable {S T : Object}

private abbrev productOpen (U : S.scheme.Opens) (V : T.scheme.Opens) :
    (prodObj S T).scheme.Opens :=
  (prodPres S T).fst.hom ⁻¹ᵁ U ⊓ (prodPres S T).snd.hom ⁻¹ᵁ V

private def productOpenHom {U : S.scheme.Opens} {V : T.scheme.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    reducedPullback (Spec.map (chartToC S U)) (Spec.map (chartToC T V)) ⟶
      (prodObj S T).scheme :=
  reducedPullbackMap _ _ S.toC T.toC hU.fromSpec hV.fromSpec
    (chartToC_spec S hU) (chartToC_spec T hV) ≫ (prodPres S T).iso.inv

private theorem productOpenHom_range {U : S.scheme.Opens} {V : T.scheme.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    Set.range (productOpenHom hU hV) = productOpen U V := by
  let P := prodPres S T
  change Set.range (P.iso.inv ∘ reducedPullbackMap _ _ S.toC T.toC hU.fromSpec hV.fromSpec
    (chartToC_spec S hU) (chartToC_spec T hV)) = _
  rw [Set.range_comp, reducedPullbackMap_range, hU.range_fromSpec, hV.range_fromSpec]
  change (Scheme.homeoOfIso P.iso).toEquiv.symm '' _ = _
  rw [Equiv.image_symm_eq_preimage]
  rfl

private theorem productOpenHom_open {U : S.scheme.Opens} {V : T.scheme.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) : IsOpenImmersion (productOpenHom hU hV) := by
  let := reducedPullbackMap_immersion _ _ S.toC T.toC hU.fromSpec hV.fromSpec
    (chartToC_spec S hU) (chartToC_spec T hV)
  let : IsImmersion (productOpenHom hU hV) := by
    unfold productOpenHom
    infer_instance
  apply reduced_immersion_open_of_range
  rw [productOpenHom_range]
  exact (productOpen U V).isOpen

private abbrev affineToC (n : ℕ) :
    (labelSpace n).scheme ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ)))

private theorem chartPolynomial_overC {U : S.scheme.Opens} {n : ℕ}
    (F : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(S.scheme, U)) :
    Spec.map (chartToC S U) = Spec.map (CommRingCat.ofHom F.toRingHom) ≫ affineToC n := by
  rw [affineToC, ← Spec.map_comp]
  congr 1
  ext z
  exact (F.commutes z).symm

private abbrev affineProductMap {U : S.scheme.Opens} {V : T.scheme.Opens} {n m : ℕ}
    (F : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(S.scheme, U))
    (G : MvPolynomial (Fin m) ℂ →ₐ[ℂ] Γ(T.scheme, V)) :=
  reducedPullbackMap _ _ (affineToC n) (affineToC m)
    (Spec.map (CommRingCat.ofHom F.toRingHom)) (Spec.map (CommRingCat.ofHom G.toRingHom))
    (chartPolynomial_overC F) (chartPolynomial_overC G)

private def affineProductEmbedding {U : S.scheme.Opens} {V : T.scheme.Opens} {n m : ℕ}
    (F : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(S.scheme, U))
    (G : MvPolynomial (Fin m) ℂ →ₐ[ℂ] Γ(T.scheme, V)) :
    reducedPullback (Spec.map (chartToC S U)) (Spec.map (chartToC T V)) ⟶
      (labelSpace (n + m)).scheme :=
  affineProductMap F G ≫ (affineSpaceReducedProductIso n m).inv

private theorem affineProductEmbedding_closed {U : S.scheme.Opens} {V : T.scheme.Opens}
    {n m : ℕ} (F : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(S.scheme, U))
    (G : MvPolynomial (Fin m) ℂ →ₐ[ℂ] Γ(T.scheme, V))
    (hF : Function.Surjective F) (hG : Function.Surjective G) :
    IsClosedImmersion (affineProductEmbedding F G) := by
  let : IsClosedImmersion (Spec.map (CommRingCat.ofHom F.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hF
  let : IsClosedImmersion (Spec.map (CommRingCat.ofHom G.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hG
  unfold affineProductEmbedding
  let R := affineProductMap F G
  change IsClosedImmersion (R ≫ (affineSpaceReducedProductIso n m).inv)
  let : IsImmersion R := reducedPullbackMap_immersion _ _ _ _ _ _ _ _
  let : IsClosedImmersion R := by
    apply reduced_immersion_closed_of_range
    rw [reducedPullbackMap_range]
    exact (((Spec.map (CommRingCat.ofHom F.toRingHom)).isClosedEmbedding.isClosed_range).preimage
      (reducedPullbackFst _ _).continuous).inter
      (((Spec.map (CommRingCat.ofHom G.toRingHom)).isClosedEmbedding.isClosed_range).preimage
        (reducedPullbackSnd _ _).continuous)
  infer_instance

private theorem affineProductEmbedding_fst {U : S.scheme.Opens} {V : T.scheme.Opens}
    {n m : ℕ} (F : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(S.scheme, U))
    (G : MvPolynomial (Fin m) ℂ →ₐ[ℂ] Γ(T.scheme, V)) :
    affineProductEmbedding F G ≫ affineSpaceLeft n m =
      reducedPullbackFst _ _ ≫ Spec.map (CommRingCat.ofHom F.toRingHom) := by
  unfold affineProductEmbedding
  rw [← affineSpaceReducedProductIso_fst n m]
  simp only [Category.assoc, CategoryTheory.Iso.inv_hom_id_assoc]
  exact reducedPullbackMap_fst _ _ _ _ _ _ _ _

private theorem affineProductEmbedding_snd {U : S.scheme.Opens} {V : T.scheme.Opens}
    {n m : ℕ} (F : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(S.scheme, U))
    (G : MvPolynomial (Fin m) ℂ →ₐ[ℂ] Γ(T.scheme, V)) :
    affineProductEmbedding F G ≫ affineSpaceRight n m =
      reducedPullbackSnd _ _ ≫ Spec.map (CommRingCat.ofHom G.toRingHom) := by
  unfold affineProductEmbedding
  rw [← affineSpaceReducedProductIso_snd n m]
  simp only [Category.assoc, CategoryTheory.Iso.inv_hom_id_assoc]
  exact reducedPullbackMap_snd _ _ _ _ _ _ _ _

private theorem productOpen_affine (a : AffineCoordinates S) (b : AffineCoordinates T)
    (i : Fin a.m) (j : Fin b.m) : IsAffineOpen (productOpen (a.U i) (b.U j)) := by
  let f := productOpenHom (a.affine i) (b.affine j)
  let e := affineProductEmbedding (a.polynomialMap i) (b.polynomialMap j)
  let := productOpenHom_open (a.affine i) (b.affine j)
  let : IsClosedImmersion e := affineProductEmbedding_closed _ _
    (a.polynomialMap_surjective i) (b.polynomialMap_surjective j)
  let : IsAffine (labelSpace (a.n i + b.n j)).scheme :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (Fin (a.n i + b.n j)) ℂ))))
  let : IsAffine (reducedPullback (Spec.map (chartToC S (a.U i)))
      (Spec.map (chartToC T (b.U j)))) := isAffine_of_isAffineHom e
  have h := (f.isAffineOpen_iff_of_isOpenImmersion (U := ⊤)).mpr (isAffineOpen_top _)
  rw [Scheme.Hom.image_top_eq_opensRange] at h
  have he : f.opensRange = productOpen (a.U i) (b.U j) :=
    TopologicalSpace.Opens.ext (productOpenHom_range (a.affine i) (b.affine j))
  exact he ▸ h

private def chartPullback {X Y : Object} (f : Morphism X Y)
    {U : Y.scheme.Opens} {V : X.scheme.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ f.hom ⁻¹ᵁ U) :
    Γ(Y.scheme, U) →ₐ[ℂ] Γ(X.scheme, V) :=
  ⟨(f.hom.appLE U V h).hom, fun z => by
    have he : chartToC Y U ≫ f.hom.appLE U V h = chartToC X V := by
      apply Spec.map_injective
      rw [Spec.map_comp, chartToC_spec Y hU, ← Category.assoc,
        IsAffineOpen.SpecMap_appLE_fromSpec _ hU hV h, Category.assoc, f.overC, chartToC_spec X hV]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) z⟩

private theorem chartPullback_spec {X Y : Object} (f : Morphism X Y)
    {U : Y.scheme.Opens} {V : X.scheme.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ f.hom ⁻¹ᵁ U) :
    Spec.map (CommRingCat.ofHom (chartPullback f hU hV h).toRingHom) ≫ hU.fromSpec =
      hV.fromSpec ≫ f.hom :=
  IsAffineOpen.SpecMap_appLE_fromSpec _ hU hV h

private theorem packed_aEval_left {n m : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (x : Fin n → R) (y : Fin m → R) :
    (MvPolynomial.aeval (R := ℂ) (Fin.append x y)).comp
      (MvPolynomial.rename (Fin.castAdd m)) = MvPolynomial.aeval x := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X, Fin.append_left]

private theorem packed_aEval_right {n m : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (x : Fin n → R) (y : Fin m → R) :
    (MvPolynomial.aeval (R := ℂ) (Fin.append x y)).comp
      (MvPolynomial.rename (Fin.natAdd n)) = MvPolynomial.aeval y := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X, Fin.append_right]

private theorem packed_spec_ext {W : Scheme} {n m : ℕ}
    (f g : W ⟶ (labelSpace (n + m)).scheme)
    (hf : f ≫ affineSpaceLeft n m = g ≫ affineSpaceLeft n m)
    (hg : f ≫ affineSpaceRight n m = g ≫ affineSpaceRight n m) : f = g :=
  (polynomial_affine_pullback n m).hom_ext hf hg

private theorem surjective_of_closed_spec {R D : CommRingCat} (f : R ⟶ D)
    [IsClosedImmersion (Spec.map f)] : Function.Surjective f := by
  have he : (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop ≫ (Scheme.ΓSpecIso D).hom = f := by
    rw [Scheme.ΓSpecIso_naturality, CategoryTheory.Iso.inv_hom_id_assoc]
  rw [← he]
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso D).hom).surjective.comp
    ((IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map f)).2.comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).surjective)

private def productOpenLeft (a : AffineCoordinates S) (b : AffineCoordinates T)
    (i : Fin a.m) (j : Fin b.m) : Γ(S.scheme, a.U i) →ₐ[ℂ]
      Γ((prodObj S T).scheme, productOpen (a.U i) (b.U j)) :=
  chartPullback (prodPres S T).fst (a.affine i) (productOpen_affine a b i j) inf_le_left

private def productOpenRight (a : AffineCoordinates S) (b : AffineCoordinates T)
    (i : Fin a.m) (j : Fin b.m) : Γ(T.scheme, b.U j) →ₐ[ℂ]
      Γ((prodObj S T).scheme, productOpen (a.U i) (b.U j)) :=
  chartPullback (prodPres S T).snd (b.affine j) (productOpen_affine a b i j) inf_le_right

private theorem productOpen_generates (a : AffineCoordinates S) (b : AffineCoordinates T)
    (i : Fin a.m) (j : Fin b.m) :
    Function.Surjective (MvPolynomial.aeval (R := ℂ) (Fin.append
      (productOpenLeft a b i j ∘ a.coord i) (productOpenRight a b i j ∘ b.coord j))) := by
  let h := productOpen_affine a b i j
  let L := productOpenHom (a.affine i) (b.affine j)
  let E := affineProductEmbedding (a.polynomialMap i) (b.polynomialMap j)
  let : IsOpenImmersion L := productOpenHom_open _ _
  let : IsClosedImmersion E := affineProductEmbedding_closed _ _
    (a.polynomialMap_surjective i) (b.polynomialMap_surjective j)
  let e := reducedImmersionIso h.fromSpec L (by
    rw [h.range_fromSpec, productOpenHom_range])
  have he : e.hom ≫ L = h.fromSpec := reducedImmersionIso_fac _ _ _
  let F := MvPolynomial.aeval (R := ℂ) (Fin.append
    (productOpenLeft a b i j ∘ a.coord i) (productOpenRight a b i j ∘ b.coord j))
  have hL : e.hom ≫ reducedPullbackFst (Spec.map (chartToC S (a.U i)))
        (Spec.map (chartToC T (b.U j))) =
      Spec.map (CommRingCat.ofHom (productOpenLeft a b i j).toRingHom) := by
    apply (cancel_mono (a.affine i).fromSpec).mp
    rw [productOpenLeft, chartPullback_spec, ← he]
    simp only [Category.assoc]
    congr 1
    simp only [L, productOpenHom, ProductPresentation.fst, Category.assoc, Iso.inv_hom_id_assoc]
    exact (reducedPullbackMap_fst _ _ _ _ _ _ _ _).symm
  have hR : e.hom ≫ reducedPullbackSnd (Spec.map (chartToC S (a.U i)))
        (Spec.map (chartToC T (b.U j))) =
      Spec.map (CommRingCat.ofHom (productOpenRight a b i j).toRingHom) := by
    apply (cancel_mono (b.affine j).fromSpec).mp
    rw [productOpenRight, chartPullback_spec, ← he]
    simp only [Category.assoc]
    congr 1
    simp only [L, productOpenHom, ProductPresentation.snd, Category.assoc, Iso.inv_hom_id_assoc]
    exact (reducedPullbackMap_snd _ _ _ _ _ _ _ _).symm
  have hF : Spec.map (CommRingCat.ofHom F.toRingHom) = e.hom ≫ E := by
    apply packed_spec_ext
    · rw [Category.assoc, affineProductEmbedding_fst, ← Category.assoc, hL,
        ← specMapAlgHom_comp]
      change Spec.map (CommRingCat.ofHom F.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Fin.castAdd (b.n j))).toRingHom) = _
      rw [← specMapAlgHom_comp, show F.comp (MvPolynomial.rename (Fin.castAdd (b.n j))) =
        (productOpenLeft a b i j).comp (a.polynomialMap i) by
          rw [packed_aEval_left]
          ext k
          simp [AffineCoordinates.polynomialMap]]
    · rw [Category.assoc, affineProductEmbedding_snd, ← Category.assoc, hR,
        ← specMapAlgHom_comp]
      change Spec.map (CommRingCat.ofHom F.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Fin.natAdd (a.n i))).toRingHom) = _
      rw [← specMapAlgHom_comp, show F.comp (MvPolynomial.rename (Fin.natAdd (a.n i))) =
        (productOpenRight a b i j).comp (b.polynomialMap j) by
          rw [packed_aEval_right]
          ext k
          simp [AffineCoordinates.polynomialMap]]
  let : IsClosedImmersion (Spec.map (CommRingCat.ofHom F.toRingHom)) := by
    rw [hF]
    infer_instance
  exact surjective_of_closed_spec (CommRingCat.ofHom F.toRingHom)

namespace AffineCoordinates

/-- The product cover has product opens with generators pulled back from both factors. -/
def prod (a : AffineCoordinates S) (b : AffineCoordinates T) :
    AffineCoordinates (prodObj S T) where
  m := a.m * b.m
  U k := productOpen (a.U (finProdFinEquiv.symm k).1) (b.U (finProdFinEquiv.symm k).2)
  affine k := productOpen_affine a b _ _
  cover x := by
    obtain ⟨i, hi⟩ := a.cover ((prodPres S T).fst.hom x)
    obtain ⟨j, hj⟩ := b.cover ((prodPres S T).snd.hom x)
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨hi, hj⟩
  n k := a.n (finProdFinEquiv.symm k).1 + b.n (finProdFinEquiv.symm k).2
  coord k := Fin.append
    (productOpenLeft a b _ _ ∘ a.coord (finProdFinEquiv.symm k).1)
    (productOpenRight a b _ _ ∘ b.coord (finProdFinEquiv.symm k).2)
  generates k := productOpen_generates a b _ _

end AffineCoordinates

end AffineProduct

namespace ResidueChart

section Product

variable {S T : Object} (c : ResidueChart S) (d : ResidueChart T)

private abbrev prodPresentation : ImmersedPresentation (prodObj S T) Set.univ where
  index := c.pres.index × d.pres.index
  finite := by
    letI := c.pres.finite
    letI := d.pres.finite
    infer_instance
  piece p := prodObj (c.pres.piece p.1) (d.pres.piece p.2)
  inclusion p := prodMap (c.pres.inclusion p.1) (d.pres.inclusion p.2)
  immersion p := by
    let := c.pres.immersion p.1
    let := d.pres.immersion p.2
    exact (prodPres S T).map_immersion _ _ _
  contained _ := Set.subset_univ _
  partition x := by
    have h (p : c.pres.index × d.pres.index) :
        x ∈ Set.range (prodMap (c.pres.inclusion p.1) (d.pres.inclusion p.2)).hom ↔
          (prodPres S T).fst.hom x ∈ Set.range (c.pres.inclusion p.1).hom ∧
          (prodPres S T).snd.hom x ∈ Set.range (d.pres.inclusion p.2).hom := by
      change x ∈ Set.range ((prodPres S T).map _ _ _).hom ↔ _
      rw [ProductPresentation.map_range]
      rfl
    refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
    obtain ⟨i, hi, hi'⟩ := (c.pres.partition ((prodPres S T).fst.hom x)).mp (Set.mem_univ _)
    obtain ⟨j, hj, hj'⟩ := (d.pres.partition ((prodPres S T).snd.hom x)).mp (Set.mem_univ _)
    exact ⟨(i, j), (h _).mpr ⟨hi, hj⟩,
      fun q hq => Prod.ext (hi' q.1 ((h q).mp hq).1) (hj' q.2 ((h q).mp hq).2)⟩

private def prodEmbedding (p : (prodPresentation c d).index) :
    Morphism ((prodPresentation c d).piece p) (labelSpace (c.dim p.1 + d.dim p.2)) :=
  (labelSpaceProductMap (c.dim p.1) (d.dim p.2)).comp (prodMap (c.emb p.1) (d.emb p.2))

private theorem prodEmbedding_fst (p : (prodPresentation c d).index) :
    (prodEmbedding c d p).hom ≫ affineSpaceLeft (c.dim p.1) (d.dim p.2) =
      (prodPres (c.pres.piece p.1) (d.pres.piece p.2)).fst.hom ≫ (c.emb p.1).hom := by
  change (_ ≫ (labelSpaceProductMap _ _).hom) ≫ _ = _
  rw [Category.assoc, labelSpaceProductMap_fst]
  exact (prodPres (labelSpace (c.dim p.1)) (labelSpace (d.dim p.2))).mapHom_fst _ _ _

private theorem prodEmbedding_snd (p : (prodPresentation c d).index) :
    (prodEmbedding c d p).hom ≫ affineSpaceRight (c.dim p.1) (d.dim p.2) =
      (prodPres (c.pres.piece p.1) (d.pres.piece p.2)).snd.hom ≫ (d.emb p.2).hom := by
  change (_ ≫ (labelSpaceProductMap _ _).hom) ≫ _ = _
  rw [Category.assoc, labelSpaceProductMap_snd]
  exact (prodPres (labelSpace (c.dim p.1)) (labelSpace (d.dim p.2))).mapHom_snd _ _ _

private def affineLift {X W : Scheme} {U : X.Opens} (hU : IsAffineOpen U) (f : W ⟶ X)
    (hf : Set.range f ⊆ U) : W ⟶ Spec Γ(X, U) :=
  IsOpenImmersion.lift hU.fromSpec f (by rwa [hU.range_fromSpec])

private theorem affineLift_fac {X W : Scheme} {U : X.Opens} (hU : IsAffineOpen U)
    (f : W ⟶ X) (hf : Set.range f ⊆ U) : affineLift hU f hf ≫ hU.fromSpec = f :=
  IsOpenImmersion.lift_fac _ _ _

private structure PieceCoordinates {X W : Object} {e n : ℕ} (U : X.scheme.Opens)
    (hU : IsAffineOpen U) (a : Fin n → Γ(X.scheme, U)) (f : Morphism W X)
    (g : Morphism W (labelSpace e)) where
  sub : Set.range f.hom ⊆ U
  poly : Fin e → MvPolynomial (Fin n) ℂ
  unit : ∀ l, Set.range f.hom ⊆ X.scheme.basicOpen (MvPolynomial.aeval (R := ℂ) a (poly l))
  coords : affineLift hU f.hom sub ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.aeval (R := ℂ) (fun l => MvPolynomial.aeval (R := ℂ) a (poly l))).toRingHom) =
      g.hom

private def productPolynomials {n m e e' : ℕ} (F : Fin e → MvPolynomial (Fin n) ℂ)
    (G : Fin e' → MvPolynomial (Fin m) ℂ) : Fin (e + e') → MvPolynomial (Fin (n + m)) ℂ :=
  Fin.append (MvPolynomial.rename (Fin.castAdd m) ∘ F) (MvPolynomial.rename (Fin.natAdd n) ∘ G)

private theorem productPolynomials_eval {n m e e' : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (F : Fin e → MvPolynomial (Fin n) ℂ) (G : Fin e' → MvPolynomial (Fin m) ℂ)
    (x : Fin n → R) (y : Fin m → R) :
    (fun l => MvPolynomial.aeval (R := ℂ) (Fin.append x y) (productPolynomials F G l)) =
      Fin.append (MvPolynomial.aeval (R := ℂ) x ∘ F) (MvPolynomial.aeval (R := ℂ) y ∘ G) := by
  funext l
  refine Fin.addCases (fun k => ?_) (fun k => ?_) l
  · simpa only [productPolynomials, Fin.append_left, Function.comp_apply, AlgHom.comp_apply]
      using AlgHom.congr_fun (packed_aEval_left x y) (F k)
  · simpa only [productPolynomials, Fin.append_right, Function.comp_apply, AlgHom.comp_apply]
      using AlgHom.congr_fun (packed_aEval_right x y) (G k)

private theorem aeval_comp {n : ℕ} {R D : Type} [CommRing R] [CommRing D]
    [Algebra ℂ R] [Algebra ℂ D] (f : R →ₐ[ℂ] D) (a : Fin n → R) :
    MvPolynomial.aeval (R := ℂ) (f ∘ a) = f.comp (MvPolynomial.aeval a) := by
  apply MvPolynomial.algHom_ext
  intro k
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Function.comp_apply]

private theorem mapsTo_basicOpen {X Y W : Scheme} {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (f : W ⟶ X) (g : W ⟶ Y) (hf : Set.range f ⊆ U) (hg : Set.range g ⊆ V)
    (A : Γ(Y, V) ⟶ Γ(X, U))
    (hA : affineLift hU f hf ≫ Spec.map A = affineLift hV g hg)
    (p : Γ(Y, V)) (hp : Set.range g ⊆ Y.basicOpen p) :
    Set.range f ⊆ X.basicOpen (A p) := by
  rintro _ ⟨y, rfl⟩
  rw [← affineLift_fac hU f hf, Scheme.Hom.comp_apply]
  change affineLift hU f hf y ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen (A p)
  rw [hU.fromSpec_preimage_basicOpen]
  have hy := hp (Set.mem_range_self y)
  rw [← affineLift_fac hV g hg, Scheme.Hom.comp_apply] at hy
  change affineLift hV g hg y ∈ hV.fromSpec ⁻¹ᵁ Y.basicOpen p at hy
  rw [hV.fromSpec_preimage_basicOpen, ← hA, Scheme.Hom.comp_apply] at hy
  exact hy

private abbrev ProductPieceCoordinates (p : (prodPresentation c d).index)
    (ij : Fin c.cover.m × Fin d.cover.m) :=
  PieceCoordinates (productOpen (c.cover.U ij.1) (d.cover.U ij.2))
    (productOpen_affine c.cover d.cover ij.1 ij.2)
    (Fin.append (productOpenLeft c.cover d.cover ij.1 ij.2 ∘ c.cover.coord ij.1)
      (productOpenRight c.cover d.cover ij.1 ij.2 ∘ d.cover.coord ij.2))
    ((prodPresentation c d).inclusion p) (prodEmbedding c d p)

private def prodCoordinatesAt (p : (prodPresentation c d).index) :
    ProductPieceCoordinates c d p (c.chart p.1, d.chart p.2) := by
  let i := c.chart p.1
  let j := d.chart p.2
  let f := (prodPresentation c d).inclusion p
  let P := prodPres S T
  let Q := prodPres (c.pres.piece p.1) (d.pres.piece p.2)
  have hfL : f.hom ≫ P.fst.hom = Q.fst.hom ≫ (c.pres.inclusion p.1).hom :=
    P.mapHom_fst Q _ _
  have hfR : f.hom ≫ P.snd.hom = Q.snd.hom ≫ (d.pres.inclusion p.2).hom :=
    P.mapHom_snd Q _ _
  have sub : Set.range f.hom ⊆ productOpen (c.cover.U i) (d.cover.U j) := by
    change Set.range (P.map Q _ _).hom ⊆ _
    rw [ProductPresentation.map_range]
    exact fun _ hx => ⟨c.sub_chart p.1 hx.1, d.sub_chart p.2 hx.2⟩
  let H := productOpen_affine c.cover d.cover i j
  let L := productOpenLeft c.cover d.cover i j
  let R := productOpenRight c.cover d.cover i j
  let lift := affineLift H f.hom sub
  let liftL := residueChartLift c.cover i (c.pres.inclusion p.1).hom (c.sub_chart p.1)
  let liftR := residueChartLift d.cover j (d.pres.inclusion p.2).hom (d.sub_chart p.2)
  have hL : lift ≫ Spec.map (CommRingCat.ofHom L.toRingHom) = Q.fst.hom ≫ liftL := by
    apply (cancel_mono (c.cover.affine i).fromSpec).mp
    simp only [Category.assoc, L, productOpenLeft, chartPullback_spec, liftL, residueChartLift_fac]
    rw [← Category.assoc, affineLift_fac]
    exact hfL
  have hR : lift ≫ Spec.map (CommRingCat.ofHom R.toRingHom) = Q.snd.hom ≫ liftR := by
    apply (cancel_mono (d.cover.affine j).fromSpec).mp
    simp only [Category.assoc, R, productOpenRight, chartPullback_spec, liftR, residueChartLift_fac]
    rw [← Category.assoc, affineLift_fac]
    exact hfR
  have hsL : Set.range (Q.fst.hom ≫ (c.pres.inclusion p.1).hom) ⊆
      Set.range (c.pres.inclusion p.1).hom := by
    rintro x ⟨y, hy⟩
    exact ⟨Q.fst.hom y, hy⟩
  have hsR : Set.range (Q.snd.hom ≫ (d.pres.inclusion p.2).hom) ⊆
      Set.range (d.pres.inclusion p.2).hom := by
    rintro x ⟨y, hy⟩
    exact ⟨Q.snd.hom y, hy⟩
  let F := fun l => c.cover.polynomialMap i (c.fn p.1 l)
  let G := fun l => d.cover.polynomialMap j (d.fn p.2 l)
  have hEval :
      (fun l => MvPolynomial.aeval (R := ℂ)
        (Fin.append (L ∘ c.cover.coord i) (R ∘ d.cover.coord j))
        (productPolynomials (c.fn p.1) (d.fn p.2) l)) = Fin.append (L ∘ F) (R ∘ G) := by
    rw [productPolynomials_eval, aeval_comp, aeval_comp]
    rfl
  refine ⟨sub, productPolynomials (c.fn p.1) (d.fn p.2), ?_, ?_⟩
  · change ∀ l, Set.range f.hom ⊆ (prodObj S T).scheme.basicOpen
      (MvPolynomial.aeval (R := ℂ) (Fin.append (L ∘ c.cover.coord i) (R ∘ d.cover.coord j))
        (productPolynomials (c.fn p.1) (d.fn p.2) l))
    intro l
    rw [congrFun hEval l]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · rw [Fin.append_left]
      exact mapsTo_basicOpen H (c.cover.affine i) f.hom (Q.fst.hom ≫ (c.pres.inclusion p.1).hom)
        sub (hsL.trans (c.sub_chart p.1))
        (CommRingCat.ofHom L.toRingHom)
        (by
          rw [hL]
          apply (cancel_mono (c.cover.affine i).fromSpec).mp
          simp only [Category.assoc, liftL, residueChartLift_fac, affineLift_fac])
        (F k) (hsL.trans (c.unit p.1 k))
    · rw [Fin.append_right]
      exact mapsTo_basicOpen H (d.cover.affine j) f.hom (Q.snd.hom ≫ (d.pres.inclusion p.2).hom)
        sub (hsR.trans (d.sub_chart p.2))
        (CommRingCat.ofHom R.toRingHom)
        (by
          rw [hR]
          apply (cancel_mono (d.cover.affine j).fromSpec).mp
          simp only [Category.assoc, liftR, residueChartLift_fac, affineLift_fac])
        (G k) (hsR.trans (d.unit p.2 k))
  · change lift ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.aeval (R := ℂ) (fun l => MvPolynomial.aeval (R := ℂ)
        (Fin.append (L ∘ c.cover.coord i) (R ∘ d.cover.coord j))
        (productPolynomials (c.fn p.1) (d.fn p.2) l))).toRingHom) = (prodEmbedding c d p).hom
    rw [hEval]
    apply packed_spec_ext
    · rw [prodEmbedding_fst, Category.assoc]
      change lift ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.aeval (R := ℂ) (Fin.append (L ∘ F) (R ∘ G))).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Fin.castAdd (d.dim p.2))).toRingHom)
        = _
      rw [← specMapAlgHom_comp, packed_aEval_left, aeval_comp, specMapAlgHom_comp,
        ← Category.assoc, hL, Category.assoc]
      exact congrArg (Q.fst.hom ≫ ·) (c.emb_coords p.1)
    · rw [prodEmbedding_snd, Category.assoc]
      change lift ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.aeval (R := ℂ) (Fin.append (L ∘ F) (R ∘ G))).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Fin.natAdd (c.dim p.1))).toRingHom)
        = _
      rw [← specMapAlgHom_comp, packed_aEval_right, aeval_comp, specMapAlgHom_comp,
        ← Category.assoc, hR, Category.assoc]
      exact congrArg (Q.snd.hom ≫ ·) (d.emb_coords p.2)

private def prodCoordinates (p : (prodPresentation c d).index) :
    ProductPieceCoordinates c d p (finProdFinEquiv.symm (finProdFinEquiv (c.chart p.1, d.chart p.2))) :=
  (finProdFinEquiv.symm_apply_apply (c.chart p.1, d.chart p.2)).symm ▸ prodCoordinatesAt c d p

/-- The product chart partitions the product by pairs of pieces and packs their labels. -/
def prod : ResidueChart (prodObj S T) where
  cover := c.cover.prod d.cover
  pres := prodPresentation c d
  chart p := finProdFinEquiv (c.chart p.1, d.chart p.2)
  sub_chart p := (prodCoordinates c d p).sub
  dim p := c.dim p.1 + d.dim p.2
  fn p := (prodCoordinates c d p).poly
  unit p := (prodCoordinates c d p).unit
  emb := prodEmbedding c d
  emb_immersion p := by
    let := c.emb_immersion p.1
    let := d.emb_immersion p.2
    let : IsImmersion (prodMap (c.emb p.1) (d.emb p.2)).hom :=
      (prodPres (labelSpace (c.dim p.1)) (labelSpace (d.dim p.2))).map_immersion _ _ _
    let : IsIso (labelSpaceProductMap (c.dim p.1) (d.dim p.2)).hom :=
      inferInstanceAs (IsIso (labelSpaceProductIso (c.dim p.1) (d.dim p.2)).iso.hom)
    exact Morphism.comp_immersion _ _
  emb_coords p := (prodCoordinates c d p).coords

/-- The label image of a product piece is the product of its two label images. -/
theorem prod_image (p : c.pres.index × d.pres.index) :
    (c.prod d).image p = labelProductLocus (c.image p.1) (d.image p.2) := by
  let e := labelSpaceProductIso (c.dim p.1) (d.dim p.2)
  let E := (Scheme.homeoOfIso e.iso).toEquiv
  change Set.range (E ∘ (prodMap (c.emb p.1) (d.emb p.2)).hom) = _
  rw [Set.range_comp, Equiv.image_eq_preimage_symm]
  change (⇑e.iso.inv) ⁻¹' Set.range ((prodPres _ _).map _ _ _).hom = _
  rw [ProductPresentation.map_range]
  have hL : e.iso.inv ≫ (prodPres (labelSpace (c.dim p.1)) (labelSpace (d.dim p.2))).fst.hom =
      affineSpaceLeft (c.dim p.1) (d.dim p.2) := by
    rw [← labelSpaceProductMap_fst, ← Category.assoc]
    exact (Category.assoc _ _ _).trans (e.iso.inv_hom_id_assoc _)
  have hR : e.iso.inv ≫ (prodPres (labelSpace (c.dim p.1)) (labelSpace (d.dim p.2))).snd.hom =
      affineSpaceRight (c.dim p.1) (d.dim p.2) := by
    rw [← labelSpaceProductMap_snd, ← Category.assoc]
    exact (Category.assoc _ _ _).trans (e.iso.inv_hom_id_assoc _)
  change (e.iso.inv ≫ (prodPres (labelSpace (c.dim p.1)) (labelSpace (d.dim p.2))).fst.hom)
      ⁻¹' c.image p.1 ∩
    (e.iso.inv ≫ (prodPres (labelSpace (c.dim p.1)) (labelSpace (d.dim p.2))).snd.hom)
      ⁻¹' d.image p.2 = _
  rw [hL, hR]
  rfl

private theorem resPoints_congr {n : ℕ} {C D : Set (labelSpace n).scheme}
    (hC : IsConstructible C) (hD : IsConstructible D) (hCT : C ⊆ torusLocus n) (hDT : D ⊆ torusLocus n)
    (h : C = D) : resPoints C hC hCT = resPoints D hD hDT := by
  subst D
  rfl

/-- The labels of a product piece are the packed product of the labels of its factors. -/
theorem prod_labels (p : c.pres.index × d.pres.index) :
    (c.prod d).labels p = residueLabelProduct (c.labels p.1) (d.labels p.2) := by
  let hC := c.image_constructible p.1
  let hD := d.image_constructible p.2
  let hCT := c.image_subset_torusLocus p.1
  let hDT := d.image_subset_torusLocus p.2
  exact (resPoints_congr ((c.prod d).image_constructible p)
    (labelProductLocus_constructible hC hD) ((c.prod d).image_subset_torusLocus p)
    (labelProductLocus_torus hCT hDT) (prod_image c d p)).trans
      (resPoints_labelProductLocus hC hD hCT hDT)

end Product

variable {S C : Object}

private def restrictionCover (C : Object) (hC : TrivialAction C) : ResidueChart C :=
  (exists_residueChart C hC (Classical.choice (exists_affineCoordinates C))).choose

/-- Restrict a chart by refining a chart on the immersed source by the old pieces. -/
def restrict (c : ResidueChart S) (i : Morphism C S) [IsImmersion i.hom]
    (hC : TrivialAction C) : ResidueChart C := by
  let a := restrictionCover C hC
  let q (k : a.pres.index) := c.pres.pullback (i.comp (a.pres.inclusion k))
  let p := a.pres.refine q
  let left (j : p.index) := (q j.1).inclusion j.2
  letI (j : p.index) : IsImmersion (left j).hom := (q j.1).immersion j.2
  have sub (j : p.index) : Set.range (p.inclusion j).hom ⊆ a.cover.U (a.chart j.1) := by
    rintro _ ⟨y, rfl⟩
    exact a.sub_chart j.1 ⟨(left j).hom y, rfl⟩
  refine
    { cover := a.cover
      pres := p
      chart := fun j => a.chart j.1
      sub_chart := sub
      dim := fun j => a.dim j.1
      fn := fun j => a.fn j.1
      unit := ?_
      emb := fun j => (a.emb j.1).comp (left j)
      emb_immersion := fun j => ?_
      emb_coords := fun j => ?_ }
  · rintro j l _ ⟨y, rfl⟩
    exact a.unit j.1 l ⟨(left j).hom y, rfl⟩
  · let := a.emb_immersion j.1
    exact Morphism.comp_immersion _ _
  · have h : residueChartLift a.cover (a.chart j.1) (p.inclusion j).hom (sub j) =
        (left j).hom ≫ residueChartLift a.cover (a.chart j.1) (a.pres.inclusion j.1).hom
          (a.sub_chart j.1) := by
      apply (cancel_mono (a.cover.affine (a.chart j.1)).fromSpec).mp
      rw [residueChartLift_fac, Category.assoc, residueChartLift_fac]
      rfl
    rw [h, Category.assoc, a.emb_coords]
    rfl

/-- The old piece containing the image of a restricted piece. -/
def restrictParent (c : ResidueChart S) (i : Morphism C S) [IsImmersion i.hom]
    (hC : TrivialAction C) (j : (c.restrict i hC).pres.index) : c.pres.index :=
  j.2

/-- The induced morphism from a restricted piece to its old piece. -/
def restrictToParent (c : ResidueChart S) (i : Morphism C S) [IsImmersion i.hom]
    (hC : TrivialAction C) (j : (c.restrict i hC).pres.index) :
    Morphism ((c.restrict i hC).pres.piece j) (c.pres.piece (c.restrictParent i hC j)) :=
  letI := c.pres.immersion j.2
  commonImmersionRight (i.comp ((restrictionCover C hC).pres.inclusion j.1))
    (c.pres.inclusion j.2)

/-- The morphism to the old piece commutes with both maps into the ambient base. -/
@[reassoc]
theorem restrictToParent_fac (c : ResidueChart S) (i : Morphism C S) [IsImmersion i.hom]
    (hC : TrivialAction C) (j : (c.restrict i hC).pres.index) :
    (c.restrictToParent i hC j).hom ≫ (c.pres.inclusion (c.restrictParent i hC j)).hom =
      ((c.restrict i hC).pres.inclusion j).hom ≫ i.hom := by
  change reducedPullbackSnd
      (((restrictionCover C hC).pres.inclusion j.1).hom ≫ i.hom)
      (c.pres.inclusion j.2).hom ≫ (c.pres.inclusion j.2).hom =
    (reducedPullbackFst _ _ ≫ ((restrictionCover C hC).pres.inclusion j.1).hom) ≫ i.hom
  rw [Category.assoc, reducedPullback_condition]

/-- Each restricted piece immerses into its old piece. -/
theorem restrictToParent_immersion (c : ResidueChart S) (i : Morphism C S)
    [IsImmersion i.hom] (hC : TrivialAction C) (j : (c.restrict i hC).pres.index) :
    IsImmersion (c.restrictToParent i hC j).hom := by
  let := (restrictionCover C hC).pres.immersion j.1
  let : IsImmersion (i.comp ((restrictionCover C hC).pres.inclusion j.1)).hom :=
    Morphism.comp_immersion _ _
  exact reducedPullbackSnd_immersion _ _

/-- The image of each restricted piece is contained in its old piece. -/
theorem restrict_piece_sub (c : ResidueChart S) (i : Morphism C S) [IsImmersion i.hom]
    (hC : TrivialAction C) (j : (c.restrict i hC).pres.index) :
    Set.range (i.comp ((c.restrict i hC).pres.inclusion j)).hom ⊆
      Set.range (c.pres.inclusion (c.restrictParent i hC j)).hom := by
  change Set.range (((c.restrict i hC).pres.inclusion j).hom ≫ i.hom) ⊆ _
  rw [← c.restrictToParent_fac i hC j]
  rintro _ ⟨y, rfl⟩
  exact ⟨(c.restrictToParent i hC j).hom y, rfl⟩

end ResidueChart

end MotivicDuality.Section2
