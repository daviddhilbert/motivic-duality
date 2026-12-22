import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import MotivicDualitySection5.BasicPuncture
import MotivicDualitySection6.Arrangements

/-!
# The coordinate axes in affine space (6.8)

Let `S` be the union of the three coordinate axes `A₁, A₂, A₃` of `𝔸³`, and `o` the origin. Then

`∂ [id_{𝔸³ ∖ S}] = [ℙ¹ × A₁ → S] + [ℙ¹ × A₂ → S] + [ℙ¹ × A₃ → S] - 2 [ℙ² × o → S]`,

and `D_S α = 𝕃 ^ (-2) α` for this class. The subvariety `S` is not the zero locus of a regular function on `𝔸³`. No hypothesis from the literature is used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section6

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

/-! ### Morphisms of affine spaces -/

/-- A morphism of affine spaces with trivial action, from a homomorphism of polynomial rings. -/
noncomputable def affineMorphism {n m : ℕ} (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ) : Morphism (labelSpace m) (labelSpace n) where
  hom := Spec.map (CommRingCat.ofHom φ.toRingHom)
  overC := by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin m) ℂ)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) φ.comp_algebraMap
  equivariant g := by
    rw [labelSpace_trivial m g, labelSpace_trivial n g]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem affineMorphism_closed {n m : ℕ} (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ) (h : Function.Surjective φ) :
    IsClosedImmersion (affineMorphism φ).hom := IsClosedImmersion.spec_of_surjective _ h

/-- The image of a coordinate subspace: if `φ` has a section `ψ`, kills the variables in `J`, and `ψ (φ X_i) = X_i` for the other variables, then the image is the locus where the
variables in `J` vanish. -/
theorem range_affineMorphism {n m : ℕ} (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ) (ψ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (h : Function.Surjective φ) (J : Set (Fin n)) (hJ : ∀ j ∈ J, φ (MvPolynomial.X j) = 0) (hψ : ∀ j ∉ J, ψ (φ (MvPolynomial.X j)) = MvPolynomial.X j) :
    Set.range (affineMorphism φ).hom = PrimeSpectrum.zeroLocus (MvPolynomial.X '' J : Set (MvPolynomial (Fin n) ℂ)) := by
  have h1 : Set.range (affineMorphism φ).hom = PrimeSpectrum.zeroLocus (RingHom.ker φ.toRingHom : Set (MvPolynomial (Fin n) ℂ)) :=
    _root_.range_comap_of_surjective _ φ.toRingHom h
  rw [h1]
  apply subset_antisymm
  · refine PrimeSpectrum.zeroLocus_anti_mono ?_
    rintro _ ⟨j, hj, rfl⟩
    exact hJ j hj
  · intro p hp f hf
    -- modulo `p` the composite `ψ ∘ φ` is the identity
    have h2 : (Ideal.Quotient.mkₐ ℂ p.asIdeal).comp (ψ.comp φ) = Ideal.Quotient.mkₐ ℂ p.asIdeal := by
      refine MvPolynomial.algHom_ext fun j => ?_
      by_cases hj : j ∈ J
      · have h3 : MvPolynomial.X j ∈ p.asIdeal := hp ⟨j, hj, rfl⟩
        change Ideal.Quotient.mk p.asIdeal (ψ (φ (MvPolynomial.X j))) = Ideal.Quotient.mk p.asIdeal (MvPolynomial.X j)
        rw [hJ j hj, map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem.mpr h3]
      · change Ideal.Quotient.mk p.asIdeal (ψ (φ (MvPolynomial.X j))) = Ideal.Quotient.mk p.asIdeal (MvPolynomial.X j)
        rw [hψ j hj]
    have h4 : φ f = 0 := hf
    have h5 := DFunLike.congr_fun h2 f
    change Ideal.Quotient.mk p.asIdeal (ψ (φ f)) = Ideal.Quotient.mk p.asIdeal f at h5
    rw [h4, map_zero, map_zero] at h5
    exact Ideal.Quotient.eq_zero_iff_mem.mp h5.symm

/-! ### The axes -/

/-- Affine space of dimension three, with trivial action. -/
abbrev affineThreeSpace : Object := labelSpace 3

instance affineSpace_smooth (n : ℕ) : SmoothOfRelativeDimension n (labelSpace n).toC := by
  change SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  change RingHom.IsStandardSmoothOfRelativeDimension n (algebraMap ℂ (MvPolynomial (Fin n) ℂ))
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact inferInstanceAs (Algebra.IsStandardSmoothOfRelativeDimension n ℂ (MvPolynomial (Fin n) ℂ))

/-- The coordinate axis `A_i`, as the locus where the other two coordinates vanish. -/
def axisSet (i : Fin 3) : Set affineThreeSpace.scheme := PrimeSpectrum.zeroLocus (MvPolynomial.X '' {j | j ≠ i} : Set (MvPolynomial (Fin 3) ℂ))

/-- The origin, as the locus where all coordinates vanish. -/
def originSet : Set affineThreeSpace.scheme := PrimeSpectrum.zeroLocus (MvPolynomial.X '' Set.univ : Set (MvPolynomial (Fin 3) ℂ))

theorem isClosed_axisSet (i : Fin 3) : IsClosed (axisSet i) := PrimeSpectrum.isClosed_zeroLocus _

/-- The immersion `t ↦ t e_i` of the affine line as the `i`-th axis. -/
noncomputable def axisInclusion (i : Fin 3) : Morphism affineLine affineThreeSpace :=
  affineMorphism (MvPolynomial.aeval fun j => if j = i then MvPolynomial.X 0 else 0)

/-- The inclusion of the origin. -/
noncomputable def originInclusion : Morphism (labelSpace 0) affineThreeSpace := affineMorphism (MvPolynomial.aeval fun _ => 0)

theorem axis_surjective (i : Fin 3) :
    Function.Surjective (MvPolynomial.aeval (R := ℂ) fun j : Fin 3 => if j = i then (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) else 0) := by
  intro f
  refine ⟨MvPolynomial.aeval (fun _ => MvPolynomial.X i) f, ?_⟩
  have h : (MvPolynomial.aeval (R := ℂ) fun j : Fin 3 => if j = i then (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) else 0).comp
      (MvPolynomial.aeval (fun _ : Fin 1 => (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ))) = AlgHom.id ℂ _ := by
    refine MvPolynomial.algHom_ext fun j => ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ite_eq_left rfl, Subsingleton.elim j 0]
    rfl
  exact DFunLike.congr_fun h f

instance axisInclusion_closed (i : Fin 3) : IsClosedImmersion (axisInclusion i).hom := affineMorphism_closed _ (axis_surjective i)

theorem range_axisInclusion (i : Fin 3) : Set.range (axisInclusion i).hom = axisSet i := by
  refine range_affineMorphism _ (MvPolynomial.aeval fun _ => MvPolynomial.X i) (axis_surjective i) {j | j ≠ i} ?_ ?_
  · intro j hj
    rw [MvPolynomial.aeval_X, ite_eq_right hj]
  · intro j hj
    have hj' : j = i := not_not.mp hj
    rw [MvPolynomial.aeval_X, ite_eq_left hj', MvPolynomial.aeval_X, hj']

theorem origin_surjective : Function.Surjective (MvPolynomial.aeval (R := ℂ) fun _ : Fin 3 => (0 : MvPolynomial (Fin 0) ℂ)) := by
  intro f
  obtain ⟨c, rfl⟩ := (MvPolynomial.C_surjective (Fin 0)) f
  exact ⟨MvPolynomial.C c, MvPolynomial.aeval_C _ _⟩

instance originInclusion_closed : IsClosedImmersion originInclusion.hom := affineMorphism_closed _ origin_surjective

theorem range_originInclusion : Set.range originInclusion.hom = originSet :=
  range_affineMorphism _ (MvPolynomial.aeval fun j => j.elim0) origin_surjective Set.univ (fun j _ => by rw [MvPolynomial.aeval_X])
    (fun j hj => (hj (Set.mem_univ j)).elim)

/-- The intersection of two or three axes is the origin. -/
theorem biInter_axisSet {I : Finset (Fin 3)} (h : 1 < I.card) : ⋂ i ∈ I, axisSet i = originSet := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
  apply subset_antisymm
  · intro p hp
    rintro _ ⟨j, -, rfl⟩
    have hpa : p ∈ axisSet a := Set.mem_iInter₂.mp hp a ha
    have hpb : p ∈ axisSet b := Set.mem_iInter₂.mp hp b hb
    by_cases hj : j = a
    · exact hpb ⟨j, fun h => hab (hj.symm.trans h), rfl⟩
    · exact hpa ⟨j, hj, rfl⟩
  · intro p hp
    exact Set.mem_iInter₂.mpr fun i _ => PrimeSpectrum.zeroLocus_anti_mono (Set.image_mono (Set.subset_univ _)) hp

/-- The pair of `𝔸³` and the union of the three coordinate axes. -/
noncomputable def axesPair := OpenClosedPair.ofClosedSet (labelSpace_trivial 3) (⋃ i, axisSet i) (isClosed_iUnion_of_finite isClosed_axisSet)

theorem range_axesPair : Set.range axesPair.i.hom = ⋃ i, axisSet i := OpenClosedPair.ofClosedSet_range_i _ _ _

theorem axis_subset (i : Fin 3) : Set.range (axisInclusion i).hom ⊆ Set.range axesPair.i.hom := by
  rw [range_axisInclusion, range_axesPair]
  exact Set.subset_iUnion axisSet i

theorem origin_subset : Set.range originInclusion.hom ⊆ Set.range axesPair.i.hom := by
  rw [range_originInclusion, range_axesPair, ← biInter_axisSet (I := {0, 1}) (by decide)]
  exact (Set.biInter_subset_of_mem (Finset.mem_insert_self 0 {1})).trans (Set.subset_iUnion axisSet 0)

/-- The axis `A_i ≅ 𝔸¹` as a source over the union `S` of the axes. -/
noncomputable def axisSource (i : Fin 3) := closedSource axesPair (axisInclusion i) (axis_subset i)

/-- The origin as a source over the union `S` of the axes. -/
noncomputable def originSource := closedSource axesPair originInclusion origin_subset

theorem axisSource_isSmoothProper (i : Fin 3) : (axisSource i).IsSmoothProper 1 := closedSource_isSmoothProper _ (affineSpace_smooth 1) _ _

theorem originSource_isSmoothProper : originSource.IsSmoothProper 0 := closedSource_isSmoothProper _ (affineSpace_smooth 0) _ _

/-- A sum over the nonempty subsets of a set with three elements. -/
theorem sum_nonempty_fin_three {M : Type*} [AddCommGroup M] (G : Finset (Fin 3) → M) :
    ∑ I : {I : Finset (Fin 3) // I.Nonempty}, G I.1 = (∑ i, G {i}) + (G {0, 1} + G {0, 2} + G {1, 2}) + G {0, 1, 2} := by
  rw [← Finset.sum_subtype ({{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) (by decide) G, Fin.sum_univ_three]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

/-- The source of a stratum of the arrangement of the axes. -/
theorem stratumSource_axis (I : {I : Finset (Fin 3) // I.Nonempty}) (i : Fin 3) (h : I.1 = {i}) :
    RS.cls (stratumSource axesPair axisSet isClosed_axisSet range_axesPair I) = RS.cls (axisSource i) := by
  have hr : Set.range (axisInclusion i).hom = Set.range (stratumInclusion axesPair axisSet isClosed_axisSet I.1).hom := by
    rw [range_axisInclusion, range_stratumInclusion, h, Finset.set_biInter_singleton]
  exact closedSource_cls_eq axesPair _ (axisInclusion i) _ hr

theorem stratumSource_origin (I : {I : Finset (Fin 3) // I.Nonempty}) (h : 1 < I.1.card) :
    RS.cls (stratumSource axesPair axisSet isClosed_axisSet range_axesPair I) = RS.cls originSource := by
  have hr : Set.range originInclusion.hom = Set.range (stratumInclusion axesPair axisSet isClosed_axisSet I.1).hom := by
    rw [range_originInclusion, range_stratumInclusion, biInter_axisSet h]
  exact closedSource_cls_eq axesPair _ originInclusion _ hr

/-- The set consisting of the origin is not empty. -/
theorem originSet_nonempty : originSet.Nonempty := by
  rw [← range_originInclusion]
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum (MvPolynomial (Fin 0) ℂ)) := inferInstance
  exact ⟨originInclusion.hom p, p, rfl⟩

/-- `[id_S] = [A₁ → S] + [A₂ → S] + [A₃ → S] - 2 [o → S]`. -/
theorem idRel_axes : RS.cls (idRel _) = (∑ i, RS.cls (axisSource i)) - 2 • RS.cls originSource := by
  let G : Finset (Fin 3) → RS _ := fun I => if h : I.Nonempty then
    (-1 : ℤ) ^ (I.card - 1) • RS.cls (stratumSource axesPair axisSet isClosed_axisSet range_axesPair ⟨I, h⟩) else 0
  have hne (I : Finset (Fin 3)) : (⋂ i ∈ I, axisSet i).Nonempty := by
    obtain ⟨p, hp⟩ := originSet_nonempty
    exact ⟨p, Set.mem_iInter₂.mpr fun i _ => PrimeSpectrum.zeroLocus_anti_mono (Set.image_mono (Set.subset_univ _)) hp⟩
  have h := idRel_eq_sum_strata axesPair axisSet isClosed_axisSet range_axesPair
  rw [Finset.filter_true_of_mem fun I _ => hne I.1] at h
  have h1 : ∀ I : {I : Finset (Fin 3) // I.Nonempty},
      (-1 : ℤ) ^ (I.1.card - 1) • RS.cls (stratumSource axesPair axisSet isClosed_axisSet range_axesPair I) = G I.1 := fun I => by
    simp only [G, I.2, dite_true]
  have hs (i : Fin 3) : G {i} = RS.cls (axisSource i) := by
    rw [← h1 ⟨{i}, Finset.singleton_nonempty i⟩, stratumSource_axis _ i rfl, Finset.card_singleton, Nat.sub_self, pow_zero, one_smul]
  have h2 (I : Finset (Fin 3)) (hI : I.card = 2) : G I = -RS.cls originSource := by
    rw [← h1 ⟨I, Finset.card_pos.mp (by omega)⟩, stratumSource_origin _ (by change 1 < I.card; omega), hI, show 2 - 1 = 1 from rfl, pow_one, neg_smul, one_smul]
  have h3 : G {0, 1, 2} = RS.cls originSource := by
    rw [← h1 ⟨{0, 1, 2}, Finset.insert_nonempty _ _⟩, stratumSource_origin _ (by decide), show ({0, 1, 2} : Finset (Fin 3)).card - 1 = 2 by decide]
    norm_num
  rw [h, Finset.sum_congr rfl fun I _ => h1 I, sum_nonempty_fin_three G, h3, h2 _ (by decide), h2 _ (by decide), h2 _ (by decide), Finset.sum_congr rfl fun i _ => hs i]
  abel

/-- (6.8): the boundary class of the complement of the three axes. -/
theorem axes_boundary : ambientBoundary axesPair =
    (∑ i, RS.cls ((axisSource i).ext (projSpace 1))) - 2 • RS.cls (originSource.ext (projSpace 2)) := by
  let Z : Option (Fin 3) → Rel _ := fun ν => ν.elim originSource axisSource
  have h := ambientBoundary_of_combination axesPair (d := 3) (affineSpace_smooth 3) Finset.univ (fun ν : Option (Fin 3) => ν.elim (-2) fun _ => 1)
    (fun ν => ν.elim 0 fun _ => 1) Z (fun ν _ => by
      cases ν with
      | none => exact originSource_isSmoothProper
      | some i => exact axisSource_isSmoothProper i) (fun ν _ => by cases ν <;> simp) (by
      rw [idRel_axes, Fintype.sum_option]
      simp only [Z, Option.elim, one_smul]
      rw [neg_smul, sub_eq_neg_add, ofNat_zsmul])
  rw [h, Fintype.sum_option]
  simp only [Z, Option.elim, one_smul]
  rw [neg_smul, sub_eq_neg_add, ofNat_zsmul]

/-- The class lies in `G_2(S)`: all sources in (6.8) are smooth surfaces, proper over `S`. -/
theorem axes_boundary_mem_geom : ambientBoundary axesPair ∈ geom _ 2 := by
  rw [axes_boundary]
  refine sub_mem (sum_mem fun i _ => cls_mem_geom_of_eq rfl (ext_projSpace_isSmoothProper 1 (axisSource_isSmoothProper i))) (nsmul_mem ?_ 2)
  exact cls_mem_geom_of_eq rfl (ext_projSpace_isSmoothProper 2 originSource_isSmoothProper)

/-- `D_S α = 𝕃 ^ (-2) α` for the boundary class of the axes. -/
theorem relDuality_axes_boundary : relDuality axesPair.trivial_S (ambientBoundary axesPair) = (↑(Lunit ^ (-2 : ℤ)) : Rloc) • ambientBoundary axesPair :=
  geom_le_eigen axesPair.trivial_S 2 axes_boundary_mem_geom

/-- The union of the axes is not the zero locus of a polynomial function on `𝔸³`. -/
theorem axes_ne_zeroLocus (f : MvPolynomial (Fin 3) ℂ) : (⋃ i, axisSet i) ≠ PrimeSpectrum.zeroLocus {f} := by
  intro h
  -- a minimal prime `q` over `(f)` below the ideal of the origin
  obtain ⟨o, ho⟩ := originSet_nonempty
  have hsub (p : PrimeSpectrum (MvPolynomial (Fin 3) ℂ)) : f ∈ p.asIdeal ↔ p ∈ ⋃ i, axisSet i := by
    rw [h]
    exact Set.singleton_subset_iff.symm
  have hfo : f ∈ o.asIdeal := (hsub o).mpr (Set.mem_iUnion.mpr ⟨0, PrimeSpectrum.zeroLocus_anti_mono (Set.image_mono (Set.subset_univ _)) ho⟩)
  have hoprime : o.asIdeal.IsPrime := o.isPrime
  obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem o.asIdeal).mpr hfo)
  have hqp : q.IsPrime := hq.1.1
  have hq1 : q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {f}) q hq
  -- the prime `q` lies on an axis, so it contains two of the coordinates
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ((hsub ⟨q, hqp⟩).mp ((Ideal.span_singleton_le_iff_mem q).mp hq.1.2))
  have hX (j : Fin 3) (hj : j ≠ i) : (MvPolynomial.X j : MvPolynomial (Fin 3) ℂ) ∈ q := hi ⟨j, hj, rfl⟩
  obtain ⟨j, k, hj, hk, hjk⟩ : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
    clear hi hX
    revert i
    decide
  have hpj : (Ideal.span {(MvPolynomial.X j : MvPolynomial (Fin 3) ℂ)}).IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero j)).mpr (MvPolynomial.X_prime (i := j))
  have h1 : Ideal.span {(MvPolynomial.X j : MvPolynomial (Fin 3) ℂ)} < q := by
    refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem q).mpr (hX j hj)) fun he => ?_
    have h2 := hX k hk
    rw [← he, Ideal.mem_span_singleton, MvPolynomial.X_dvd_X] at h2
    exact hjk h2
  have h0 : (⊥ : Ideal (MvPolynomial (Fin 3) ℂ)) < Ideal.span {(MvPolynomial.X j : MvPolynomial (Fin 3) ℂ)} :=
    bot_lt_iff_ne_bot.mpr fun he => MvPolynomial.X_ne_zero j (Ideal.span_singleton_eq_bot.mp he)
  have hb : (⊥ : Ideal (MvPolynomial (Fin 3) ℂ)).IsPrime := Ideal.isPrime_bot
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime h0
  have h3 := Ideal.height_add_one_le_of_lt_of_isPrime h1
  have h4 : (1 : ℕ∞) + 1 ≤ 1 := le_trans (add_le_add_left (le_trans (le_add_self) h2) 1) (h3.trans hq1)
  exact absurd h4 (by decide)

end MotivicDuality.Section6
