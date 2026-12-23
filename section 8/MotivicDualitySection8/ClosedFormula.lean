import MotivicDualitySection8.TripleVolumes
import MotivicDualitySection8.ResidueCurve
import MotivicDualitySection7.Corollaries

/-!
# The nearby class of `xy(x + y)`

The value of the refined volume of the nearby tube gives the nearby class over `S`, in terms of the strata of `S` and in terms of smooth
curves that are proper over `S`. Its stalk at the origin and its costalk follow.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open MotivicDuality.Section6 MotivicDuality.Section7
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section3 DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Hm (Rloc Lunit)

instance plane_smooth : SmoothOfRelativeDimension 2 (labelSpace 2).toC := affineSpace_smooth 2

/-- The nearby class `ψ_f` of `f = xy(x + y)`, over `S = f⁻¹(0)`. -/
def tripleNearby : RS tripleLocus := nearbyClass (labelSpace_trivial 2) tripleFunction

/-- The nearby class, from the refined volume of the nearby tube. -/
theorem tripleNearby_eq_tubeClass : tripleNearby = tubeClass := by
  obtain ⟨c, hc⟩ := exists_nearbyResidueChart (labelSpace_trivial 2) tripleFunction (spaceCoordinates 2)
  have h := (volLog_nearbyTube (labelSpace_trivial 2) tripleFunction (d := 2) (spaceCoordinates 2) c hc).symm.trans (volLog_nearTube c hc)
  have hu : IsUnit (CoeffAlg.a Lunit ^ 2) := (CoeffAlg.aUnit Lunit).isUnit.pow 2
  exact RefinedModule.of_injective (hu.smul_left_cancel.mp h)

/-! ### The strata of `S` -/

theorem tripleLocus_trivial : TrivialAction tripleLocus := triplePair.trivial_S

/-- The pair of `S` and its origin. -/
abbrev originPairS := OpenClosedPair.ofClosed tripleLocus_trivial tripleOrigin

/-- The complement `S°` of the origin in `S`. -/
abbrev tripleOpen : Object :=
  subsetObject tripleLocus (Set.range tripleOrigin.hom)ᶜ tripleOrigin.hom.isClosedEmbedding.isClosed_range.isOpen_compl.isLocallyClosed
    (tripleLocus_trivial.invariant _)

/-- The class `[S° → S]`. -/
def tripleOpenClass : RS tripleLocus := RS.cls ⟨tripleOpen, originPairS.j⟩

theorem originClass_eq_push : originClass = RS.push tripleOrigin (RS.cls (idRel pt)) := by
  rw [originClass, overOrigin, ← RS.push_cls, Rel.eq_toPt (idRel pt)]

theorem tripleOpenClass_eq_push : tripleOpenClass = RS.push originPairS.j (RS.cls (idRel tripleOpen)) := by
  rw [RS.push_cls]
  exact congrArg RS.cls (congrArg (Rel.mk tripleOpen) (morphism_ext (Category.id_comp _).symm))

/-- `[id_S] = [S° → S] + [o → S]`. -/
theorem idRel_eq_open_add : RS.cls (idRel tripleLocus) = tripleOpenClass + originClass := by
  rw [← originPairS.scissors (RS.cls (idRel tripleLocus)), restrict_idRel, restrict_j_idRel, tripleOpenClass_eq_push, originClass_eq_push]
  rfl

/-- The intersection of two or three of the lines is the origin. -/
theorem biInter_lineSet {I : Finset (Fin 3)} (h : 1 < I.card) : ⋂ i ∈ I, lineSet i = planeOriginSet := by
  have key (p : (labelSpace 2).scheme) (hp : MvPolynomial.X 0 ∈ PrimeSpectrum.asIdeal p ∧ MvPolynomial.X 1 ∈ PrimeSpectrum.asIdeal p) :
      p ∈ planeOriginSet := by
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact hp.1
    · exact hp.2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
  apply subset_antisymm
  · intro p hp
    have hpa := mem_lineSet.mp (Set.mem_iInter₂.mp hp a ha)
    have hpb := mem_lineSet.mp (Set.mem_iInter₂.mp hp b hb)
    apply key
    have h02 (h0 : MvPolynomial.X 0 ∈ PrimeSpectrum.asIdeal p) (h2 : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ∈
        PrimeSpectrum.asIdeal p) : MvPolynomial.X 1 ∈ PrimeSpectrum.asIdeal p := by
      have := Ideal.sub_mem _ h2 h0
      rwa [add_sub_cancel_left] at this
    have h12 (h0 : MvPolynomial.X 1 ∈ PrimeSpectrum.asIdeal p) (h2 : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ∈
        PrimeSpectrum.asIdeal p) : MvPolynomial.X 0 ∈ PrimeSpectrum.asIdeal p := by
      have := Ideal.sub_mem _ h2 h0
      rwa [add_sub_cancel_right] at this
    fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
    · exact ⟨hpa, hpb⟩
    · exact ⟨hpa, h02 hpa hpb⟩
    · exact ⟨hpb, hpa⟩
    · exact ⟨h12 hpa hpb, hpa⟩
    · exact ⟨hpb, h02 hpb hpa⟩
    · exact ⟨h12 hpb hpa, hpb⟩
  · intro p hp
    have h0 : MvPolynomial.X 0 ∈ PrimeSpectrum.asIdeal p := hp ⟨0, rfl⟩
    have h1 : MvPolynomial.X 1 ∈ PrimeSpectrum.asIdeal p := hp ⟨1, rfl⟩
    refine Set.mem_iInter₂.mpr fun i _ => mem_lineSet.mpr ?_
    fin_cases i
    · exact h0
    · exact h1
    · exact Ideal.add_mem _ h0 h1

/-- The inclusion of the origin in the plane. -/
def planeOrigin : Morphism (labelSpace 0) (labelSpace 2) := affineMorphism (zeroHom 2)

instance planeOrigin_closed : IsClosedImmersion planeOrigin.hom := affineMorphism_closed _ (zeroHom_surjective 2)

theorem range_planeOrigin : Set.range planeOrigin.hom = planeOriginSet := by
  refine (range_affineMorphism (zeroHom 2) (MvPolynomial.aeval fun j => j.elim0) (zeroHom_surjective 2) Set.univ
    (fun j _ => by rw [zeroHom, MvPolynomial.aeval_X]) fun j hj => (hj (Set.mem_univ j)).elim).trans ?_
  rw [Set.image_univ]
  rfl

theorem planeOrigin_subset : Set.range planeOrigin.hom ⊆ Set.range triplePair.i.hom := by
  rw [range_planeOrigin, range_triplePair, ← biInter_lineSet (I := {0, 1}) (by decide)]
  exact (Set.biInter_subset_of_mem (Finset.mem_insert_self 0 {1})).trans (Set.subset_iUnion lineSet 0)

theorem cls_planeOrigin : RS.cls (closedSource triplePair planeOrigin planeOrigin_subset) = originClass := by
  rw [← cls_originLabel]
  refine congrArg RS.cls (congrArg (Rel.mk (labelSpace 0)) (morphism_ext ((cancel_mono triplePair.i.hom).mp ?_)))
  rw [immersionLift_fac]
  exact originLabel_fac.symm

theorem planeOriginSet_nonempty : planeOriginSet.Nonempty := by
  rw [← range_planeOrigin]
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum (MvPolynomial (Fin 0) ℂ)) := inferInstance
  exact ⟨planeOrigin.hom p, p, rfl⟩

theorem biInter_lineSet_nonempty (I : Finset (Fin 3)) : (⋂ i ∈ I, lineSet i).Nonempty := by
  obtain ⟨p, hp⟩ := planeOriginSet_nonempty
  rw [← biInter_lineSet (I := Finset.univ) (by decide)] at hp
  exact ⟨p, Set.mem_iInter₂.mpr fun i _ => Set.mem_iInter₂.mp hp i (Finset.mem_univ i)⟩

/-- The strata of the arrangement of the three lines, over `S`. -/
theorem stratumSource_line (I : {I : Finset (Fin 3) // I.Nonempty}) (i : Fin 3) (h : I.1 = {i}) :
    RS.cls (stratumSource triplePair lineSet isClosed_lineSet range_triplePair I) = RS.cls (lineSource i) := by
  have hr : Set.range (lineInclusion i).hom = Set.range (stratumInclusion triplePair lineSet isClosed_lineSet I.1).hom := by
    rw [range_lineInclusion, range_stratumInclusion, h, Finset.set_biInter_singleton]
  exact closedSource_cls_eq triplePair _ (lineInclusion i) _ hr

theorem stratumSource_planeOrigin (I : {I : Finset (Fin 3) // I.Nonempty}) (h : 1 < I.1.card) :
    RS.cls (stratumSource triplePair lineSet isClosed_lineSet range_triplePair I) = originClass := by
  have hr : Set.range planeOrigin.hom = Set.range (stratumInclusion triplePair lineSet isClosed_lineSet I.1).hom := by
    rw [range_planeOrigin, range_stratumInclusion, biInter_lineSet h]
  rw [← cls_planeOrigin]
  exact closedSource_cls_eq triplePair _ planeOrigin _ hr

/-- A sum over the nonempty subsets of `{L₁, L₂, L₃}`, for a function that depends on the stratum only. -/
theorem sum_strata {M : Type*} [AddCommGroup M] (F : {I : Finset (Fin 3) // I.Nonempty} → M) (A : Fin 3 → M) (B : M)
    (h1 : ∀ I i, I.1 = {i} → F I = A i) (h2 : ∀ I, 1 < I.1.card → F I = (-1 : ℤ) ^ (I.1.card - 1) • B) :
    ∑ I : {I : Finset (Fin 3) // I.Nonempty} with (⋂ i ∈ I.1, lineSet i).Nonempty, F I = (∑ i, A i) - 2 • B := by
  let G : Finset (Fin 3) → M := fun I => if h : I.Nonempty then F ⟨I, h⟩ else 0
  have h0 : ∀ I : {I : Finset (Fin 3) // I.Nonempty}, F I = G I.1 := fun I => by simp only [G, I.2, dite_true]
  have hs (i : Fin 3) : G {i} = A i := by rw [← h0 ⟨{i}, Finset.singleton_nonempty i⟩, h1 _ i rfl]
  have hd (I : Finset (Fin 3)) (hI : I.card = 2) : G I = -B := by
    rw [← h0 ⟨I, Finset.card_pos.mp (by omega)⟩, h2 _ (by change 1 < I.card; omega)]
    change (-1 : ℤ) ^ (I.card - 1) • B = _
    rw [hI, show 2 - 1 = 1 from rfl, pow_one, neg_smul, one_smul]
  have ht : G {0, 1, 2} = B := by
    rw [← h0 ⟨{0, 1, 2}, Finset.insert_nonempty _ _⟩, h2 _ (by decide), show ({0, 1, 2} : Finset (Fin 3)).card - 1 = 2 by decide]
    norm_num
  rw [Finset.filter_true_of_mem fun I _ => biInter_lineSet_nonempty I.1, Finset.sum_congr rfl fun I _ => h0 I, sum_nonempty_fin_three G, ht,
    hd _ (by decide), hd _ (by decide), hd _ (by decide), Finset.sum_congr rfl fun i _ => hs i]
  abel

/-- `[id_S] = [L₁ → S] + [L₂ → S] + [L₃ → S] - 2 [o → S]`. -/
theorem idRel_triple : RS.cls (idRel tripleLocus) = (∑ i, RS.cls (lineSource i)) - 2 • originClass := by
  rw [idRel_eq_sum_strata triplePair lineSet isClosed_lineSet range_triplePair]
  refine sum_strata _ _ _ (fun I i h => ?_) fun I h => ?_
  · rw [stratumSource_line I i h, h, Finset.card_singleton, Nat.sub_self, pow_zero, one_smul]
  · rw [stratumSource_planeOrigin I h]

/-- `[S° → S]` is the sum of the classes of the three punctured lines. -/
theorem tripleOpenClass_eq : tripleOpenClass = (∑ i, RS.cls (lineSource i)) - 3 • originClass := by
  have h := idRel_eq_open_add
  rw [idRel_triple] at h
  rw [eq_sub_iff_add_eq, show (3 : ℕ) • originClass = originClass + 2 • originClass by rw [succ_nsmul' originClass 2], ← add_assoc, ← h]
  abel

theorem sum_puncturedLineClass : puncturedLineClass 0 + (puncturedLineClass 1 + puncturedLineClass 2) = tripleOpenClass := by
  rw [tripleOpenClass_eq, puncturedLineClass_eq, puncturedLineClass_eq, puncturedLineClass_eq, Fin.sum_univ_three]
  abel

/-! ### The nearby class -/

/-- The classes of `V` and `W`: `[V] = [W] - 3`. -/
theorem rClass_levelCurve : rClass levelCurve = rClass residueCurve - 3 := by
  have h : rClass residueCurve = rClass levelCurve + 3 := by
    change algebraMap ModifiedRing Rloc (Ideal.Quotient.mk linearActionIdeal (objectClass residueCurve)) = _
    rw [objectClass_residueCurve, map_add, map_add, map_ofNat, map_ofNat]
    rfl
  rw [h, add_sub_cancel_right]

theorem rClass_projLine : rClass (projSpace 1) = 1 + (Lunit : Rloc) := by
  rw [rClass_projSpace, projClass, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]

/-- `ψ_f = [S° → S] + [V → o → S] + 3 (1 - 𝕃) [o → S]`. -/
theorem tripleNearby_open : tripleNearby = tripleOpenClass + RS.cls (overOrigin levelCurve) + (3 * (1 - (Lunit : Rloc))) • RS.cls (overOrigin pt) := by
  rw [tripleNearby_eq_tubeClass, tubeClass, sum_puncturedLineClass, cls_overOrigin' levelCurve, localCoefficient, add_assoc, ← originClass, ← add_smul,
    add_comm]
  congr 2
  ring

/-- `ψ_f = [L₁ → S] + [L₂ → S] + [L₃ → S] + [W → o → S] - 3 [ℙ¹ → o → S]`. -/
theorem tripleNearby_closed : tripleNearby =
    (∑ i, RS.cls (lineSource i)) + RS.cls (overOrigin residueCurve) - 3 • RS.cls (overOrigin (projSpace 1)) := by
  rw [tripleNearby_open, tripleOpenClass_eq, cls_overOrigin' levelCurve, cls_overOrigin' residueCurve, cls_overOrigin' (projSpace 1), rClass_levelCurve,
    rClass_projLine, ← originClass, ← Nat.cast_smul_eq_nsmul Rloc, ← Nat.cast_smul_eq_nsmul Rloc, smul_smul]
  have h : (rClass residueCurve - 3) • originClass + (3 * (1 - (Lunit : Rloc))) • originClass =
      ((3 : ℕ) : Rloc) • originClass + (rClass residueCurve • originClass - (((3 : ℕ) : Rloc) * (1 + (Lunit : Rloc))) • originClass) := by
    rw [← sub_smul, ← add_smul, ← add_smul]
    congr 1
    push_cast
    ring
  rw [add_assoc, h]
  abel

/-! ### The sources of the closed formula are smooth curves, proper over `S` -/

theorem overOrigin_isSmoothProper {W : Object} {n : ℕ} (hs : SmoothOfRelativeDimension n W.toC) (hp : IsProper W.toC) :
    (overOrigin W).IsSmoothProper n :=
  ⟨hs, inferInstanceAs (IsProper (W.toC ≫ tripleOrigin.hom))⟩

theorem residueSource_isSmoothProper : (overOrigin residueCurve).IsSmoothProper 1 :=
  overOrigin_isSmoothProper residueCurve_smooth residueCurve_isProper

theorem projSource_isSmoothProper : (overOrigin (projSpace 1)).IsSmoothProper 1 :=
  overOrigin_isSmoothProper (projSpace_smooth 1) (projSpace_proper 1)

theorem tripleNearby_mem_geom : tripleNearby ∈ geom tripleLocus 1 := by
  rw [tripleNearby_closed]
  exact sub_mem (add_mem (sum_mem fun i _ => cls_mem_geom_of_eq rfl (lineSource_isSmoothProper i))
    (cls_mem_geom_of_eq rfl residueSource_isSmoothProper)) (nsmul_mem (cls_mem_geom_of_eq rfl projSource_isSmoothProper) 3)

/-- `D_S ψ_f = 𝕃⁻¹ ψ_f`, from the closed formula. -/
theorem relDuality_tripleNearby : relDuality tripleLocus_trivial tripleNearby = (↑(Lunit⁻¹) : Rloc) • tripleNearby := by
  have h := geom_le_eigen tripleLocus_trivial 1 tripleNearby_mem_geom
  rwa [mem_eigen, zpow_neg_one] at h

end MotivicDuality.Section8
