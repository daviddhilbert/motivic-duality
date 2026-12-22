import MotivicDualitySection2.ResidueKernel
import MotivicDualitySection2.LabelledGround
import FubiniTheorems.Fubini.Completed18LocalLift
import FubiniTheorems.Fubini.Completed18RVSpecialRelation
import FubiniTheorems.Fubini.NativeVFIntegral
import IntegrationSection6.FiniteGammaCoproductLifts
import IntegrationSection6.GammaIspUniversalPresentation
import IntegrationSection6.GammaRVArbitraryPadding

/-! # Comparison of fibre presentations modulo the principal relation -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4 SpecialTransformations.Section5
open IntegrationInACVF.Section6 IntegrationInACVF.Section6.FiniteRV
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section8.Closed (ambient)
open Labelled

open scoped BigOperators

local instance {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF] {B : Base (M := M)} :
    Fact (B.real ⊆ (Set.univ : Set M)) := ⟨Set.subset_univ _⟩

/-- Common blowups give equivalence modulo the basic nonzero relation after resolution. -/
theorem gammaIspRingConAt_le_nonzeroBasic {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {B : Base (M := M)} {κ : Cardinal} (hκ : Cardinal.aleph0 ≤ κ)
    (hs : Saturated M κ) (h00 : M ⊨ Axioms.ACVF00) (hreal : Cardinal.mk B.real < κ) :
    gammaIspRingConAt (S := Set.univ) hκ hs h00 hreal ≤
      (ringConGen (gammaNonzeroBasicRelation (B := B))).comap gammaGradedResolutionAt := by
  apply gammaIspRingConAt_least_basic hκ hs h00 hreal
  change ringConGen (gammaNonzeroBasicRelation (B := B))
    (gammaGradedResolutionAt (gammaGradedClassAt (gammaOneAt (Set.subset_univ _))))
    (gammaGradedResolutionAt (gammaGradedClassAt (gammaPositiveAt (Set.subset_univ _))))
  rw [gammaGradedResolutionAt_one_factor, gammaGradedResolutionAt_positive_factor]
  exact RingConGen.Rel.of _ _ ⟨rfl, rfl⟩

private theorem toModP_eq_of_resolutions {B : Base (M := 𝕌)}
    {κ : Cardinal} {hκ : Cardinal.aleph0 ≤ κ}
    {hs : Saturated 𝕌 κ} {h00 : 𝕌 ⊨ Axioms.ACVF00} {hreal : Cardinal.mk B.real < κ}
    {k : ℕ} {U V : GammaObjectAt B Set.univ k} (H : GammaIsp hκ hs h00 hreal U.toGamma V.toGamma)
    {x y : GammaGroundRVPositiveSemiring ambient.hc B}
    (hx : gammaGradedResolutionAt (gammaGradedClassAt U) = completed18RVPositiveEquiv x)
    (hy : gammaGradedResolutionAt (gammaGradedClassAt V) = completed18RVPositiveEquiv y) :
    toModP B (Algebra.GrothendieckAddGroup.of x) =
      toModP B (Algebra.GrothendieckAddGroup.of y) := by
  have h := gammaIspRingConAt_le_nonzeroBasic hκ hs h00 hreal
    ((gammaIspRingConAt_class_iff hκ hs h00 hreal U V).mpr H.at_univ)
  change ringConGen (gammaNonzeroBasicRelation (B := B))
    (gammaGradedResolutionAt (gammaGradedClassAt U))
    (gammaGradedResolutionAt (gammaGradedClassAt V)) at h
  rw [hx, hy] at h
  have he := (gammaGroundRVSpecialCongruence ambient.hc B).eq.mpr
    ((completed18RVSpecial_iff x y).mpr h)
  have hn := congrArg (nativeRVPositiveNormalized (hc := ambient.hc) (B := B)) he
  change nativeRVPositiveNormalized
    ((gammaGroundRVSpecialCongruence ambient.hc B).mk' x) =
    nativeRVPositiveNormalized ((gammaGroundRVSpecialCongruence ambient.hc B).mk' y) at hn
  rw [nativeRVPositiveNormalized, RingCon.lift_mk', RingCon.lift_mk'] at hn
  exact hn

variable {B : Base (M := 𝕌)}

private def presentationCoprod {N : ℕ} :
    {n : ℕ} → (Fin n → GammaObjectAt B Set.univ N) → GammaObjectAt B Set.univ N
  | 0, _ => gammaEmptyAt (Set.subset_univ _)
  | _ + 1, rows => gammaCoprodAt (rows 0) (presentationCoprod fun i => rows i.succ)

/-- The coproduct of ground RV objects padded to a common degree. -/
def paddedRVCoprod {n N : ℕ} (d : Fin n → ℕ)
    (U : ∀ i, RVObjectOver B (d i)) (h : ∀ i, d i ≤ N) : GammaObjectAt B Set.univ N :=
  presentationCoprod fun i => gammaRaiseRVToAt (h i) (groundRVAt (U i))

private theorem presentationCoprod_resolution {n N : ℕ}
    (rows : Fin n → GammaObjectAt B Set.univ N) :
    gammaGradedResolutionAt (gammaGradedClassAt (presentationCoprod rows)) =
      ∑ i, gammaNonzeroResolutionAt N (gammaIsoClassAt (rows i)) := by
  induction n with
  | zero =>
      simp only [presentationCoprod, gammaGradedClassAt, gammaIsoClassAt_empty, map_zero,
        Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
      rw [presentationCoprod, gammaGradedClassAt_coprod, map_add, ih, Fin.sum_univ_succ,
        gammaGradedClassAt, gammaGradedResolutionAt_of]

private theorem paddedRVCoprod_resolution {n N : ℕ} (d : Fin n → ℕ)
    (U : ∀ i, RVObjectOver B (d i)) (h : ∀ i, d i ≤ N) :
    gammaGradedResolutionAt (gammaGradedClassAt (paddedRVCoprod d U h)) =
      completed18RVPositiveEquiv (∑ i, gammaGroundRVSemiringClass (U i)) := by
  rw [paddedRVCoprod, presentationCoprod_resolution,
    (completed18RVPositiveEquiv (hc := ambient.hc) (B := B)).map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [gammaRaiseRVToAt_resolution, completed18RVPositiveEquiv_class]
  exact gammaNonzeroResolutionAt_pure (d i)
    (gammaNonzeroClassAt (groundRVAt (U i)) (groundRVAt_full (U i)))

private theorem of_sum_positive_classes {n : ℕ} {d : Fin n → ℕ}
    (rows : ∀ i, RVObjectOver B (d i)) :
    Algebra.GrothendieckAddGroup.of (∑ i, gammaGroundRVSemiringClass (rows i)) =
      ∑ i, Labelled.rvClass (rows i) := by
  let f : GammaGroundRVPositiveSemiring ambient.hc B →+ KRVStar B :=
    Algebra.GrothendieckAddGroup.ofRingHom.toAddMonoidHom
  change f (∑ i, gammaGroundRVSemiringClass (rows i)) = ∑ i, f (gammaGroundRVSemiringClass (rows i))
  exact map_sum f _ Finset.univ

/-- Common blowups identify the sums of the original RV classes modulo the principal relation. -/
theorem toModP_eq_of_common_blowup {κ : Cardinal} (hκ : Cardinal.aleph0 ≤ κ)
    (hs : Saturated 𝕌 κ) (h00 : 𝕌 ⊨ Axioms.ACVF00) (hreal : Cardinal.mk B.real < κ)
    {n m N : ℕ} {d : Fin n → ℕ} {d' : Fin m → ℕ}
    (rows : ∀ i, RVObjectOver B (d i)) (rows' : ∀ j, RVObjectOver B (d' j))
    (h : ∀ i, d i ≤ N) (h' : ∀ j, d' j ≤ N)
    (H : GammaIsp hκ hs h00 hreal (paddedRVCoprod d rows h).toGamma
      (paddedRVCoprod d' rows' h').toGamma) :
    toModP B (∑ i, Labelled.rvClass (rows i)) = toModP B (∑ j, Labelled.rvClass (rows' j)) := by
  have he := toModP_eq_of_resolutions H
    (paddedRVCoprod_resolution d rows h) (paddedRVCoprod_resolution d' rows' h')
  rw [of_sum_positive_classes rows, of_sum_positive_classes rows'] at he
  exact he

/-- A definable partition of a VF object with an actual lift bijection on each part. -/
structure FibrePresentation (A : VFStarObject B) (ι : Type*) where
  degree : ι → ℕ
  row : ∀ i, RVObjectOver B (degree i)
  part : ι → GammaGroundDefSet ambient.hc B (rawMixedSpace (M := 𝕌) A.vfArity A.rvArity)
  cover : (⋃ i, (part i).carrier) = A.domain.carrier
  disjoint : Pairwise (fun i j => Disjoint (part i).carrier (part j).carrier)
  bijection : ∀ i, GammaGroundBijection (part i) (liftRV (row i)).domain

private def FibrePresentation.reindex {A : VFStarObject B} {ι ι' : Type*}
    (P : FibrePresentation A ι) (e : ι' ≃ ι) : FibrePresentation A ι' where
  degree i := P.degree (e i)
  row i := P.row (e i)
  part i := P.part (e i)
  cover := by
    rw [← P.cover]
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩
  disjoint := fun _ _ hij => P.disjoint (e.injective.ne hij)
  bijection i := P.bijection (e i)

private def presentationCoprodLiftIso {l N n m : ℕ}
    (rows : Fin l → GammaObjectAt B Set.univ N) (parts : Fin l → Set (Point (M := 𝕌) n m))
    (iso : ∀ i, GammaIso B (parts i) (rows i).toGamma.lift)
    (hd : Pairwise (fun i j => Disjoint (parts i) (parts j))) :
    GammaIso B (⋃ i, parts i) (presentationCoprod rows).toGamma.lift := by
  induction l with
  | zero =>
    let D := GammaGroundDefSet.empty ambient.hc B (rawMixedSpace (M := 𝕌) n m)
    let E := GammaGroundDefSet.empty ambient.hc B (rawMixedSpace (M := 𝕌) N 0)
    let e := groundMixed_gamma_iso (GammaGroundBijection.ofEmpty (A := D) (B := E) rfl rfl)
    apply e.congr
    · change ∅ = ⋃ i, parts i
      simp
    · change ∅ = (gammaEmptyAt (B := B) (S := Set.univ) (n := N) (Set.subset_univ _)).toGamma.lift
      ext p
      constructor
      · exact False.elim
      · rintro ⟨x, _, _⟩
        exact False.elim x.property
  | succ l ih =>
    let U := rows 0
    let V := presentationCoprod (fun i => rows i.succ)
    let e := (iso 0).trans (gammaLogicInput B)
      (gammaIso_leftTag U.toGamma.lift U.toGamma.toGammaRVObject.lift_definable
        (rvObjectArity V.object.obj))
    let f := (ih (fun i => rows i.succ) (fun i => parts i.succ) (fun i => iso i.succ)
      (fun _ _ hij => hd (Fin.succ_injective _ |>.ne hij))).trans (gammaLogicInput B)
        (gammaIso_rightTag V.toGamma.lift V.toGamma.toGammaRVObject.lift_definable
          (rvObjectArity U.object.obj))
    have hdisj : Disjoint (parts 0) (⋃ i : Fin l, parts i.succ) := by
      rw [Set.disjoint_iUnion_right]
      intro i
      exact hd (Fin.succ_ne_zero i).symm
    exact (gammaIso_disjointUnion e f hdisj (tagged_sets_disjoint _ _)).congr
      (Set.iUnion_fin_add_one_eq_iUnion_succ parts).symm (gammaCoprodAt_lift U V).symm

private def FibrePresentation.liftIso {A : VFStarObject B} {l N : ℕ}
    (P : FibrePresentation A (Fin l)) (h : ∀ i, P.degree i ≤ N) :
    GammaIso B A.domain.carrier (paddedRVCoprod P.degree P.row h).toGamma.lift := by
  let rows (i : Fin l) := gammaRaiseRVToAt (h i) (groundRVAt (P.row i))
  let e (i : Fin l) : GammaIso B (P.part i).carrier (rows i).toGamma.lift :=
    ((groundMixed_gamma_iso (P.bijection i)).congr rfl (groundRVAt_lift_domain (P.row i)).symm).trans
      (gammaLogicInput B) (Classical.choice (gammaRaiseRVToAt_lift (h i) (groundRVAt (P.row i))))
  exact (presentationCoprodLiftIso rows (fun i => (P.part i).carrier) e P.disjoint).congr P.cover rfl

private theorem compareFibrePresentations {κ : Cardinal} (hκ : Cardinal.aleph0 ≤ κ)
    (hs : Saturated 𝕌 κ) (h00 : 𝕌 ⊨ Axioms.ACVF00) (hreal : Cardinal.mk B.real < κ)
    (kernel : ∀ {k : ℕ} (U V : GammaRVFiniteObject B k),
      GammaIso B U.lift V.lift → GammaIsp hκ hs h00 hreal U V)
    {A : VFStarObject B} {ν μ : Type*} [Fintype ν] [Fintype μ]
    (P : FibrePresentation A ν) (Q : FibrePresentation A μ) :
    toModP B (∑ i, Labelled.rvClass (P.row i)) = toModP B (∑ j, Labelled.rvClass (Q.row j)) := by
  let e := (Fintype.equivFin ν).symm
  let f := (Fintype.equivFin μ).symm
  let P' := P.reindex e
  let Q' := Q.reindex f
  let N := max (Finset.univ.sup P'.degree) (Finset.univ.sup Q'.degree)
  have h (i : Fin (Fintype.card ν)) : P'.degree i ≤ N :=
    (Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _)
  have h' (j : Fin (Fintype.card μ)) : Q'.degree j ≤ N :=
    (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
  have hP := Fintype.sum_equiv e (fun i => Labelled.rvClass (P'.row i))
    (fun i => Labelled.rvClass (P.row i)) (fun _ => rfl)
  have hQ := Fintype.sum_equiv f (fun j => Labelled.rvClass (Q'.row j))
    (fun j => Labelled.rvClass (Q.row j)) (fun _ => rfl)
  let logic := gammaLogicInput B
  let iso := ((P'.liftIso h).symm logic).trans logic (Q'.liftIso h')
  rw [← hP, ← hQ]
  exact toModP_eq_of_common_blowup hκ hs h00 hreal P'.row Q'.row h h'
    (kernel _ _ iso)

/-- Two fibre presentations over a small base give the same RV class modulo the principal relation. -/
theorem toModP_eq_of_presentations {κ : Cardinal} (hκ : Cardinal.aleph0 < κ)
    (hs : Saturated 𝕌 κ) (h00 : 𝕌 ⊨ Axioms.ACVF00)
    (hreal : Cardinal.mk B.real < κ) (hgamma : Cardinal.mk B.gamma < κ)
    (δ : GammaU) (hδ : δ ∈ B.gamma) (hδ1 : 1 < δ) (FBase : VFFieldBase B.real)
    {A : VFStarObject B} {ν μ : Type*} [Fintype ν] [Fintype μ]
    (P : FibrePresentation A ν) (Q : FibrePresentation A μ) :
    toModP B (∑ i, Labelled.rvClass (P.row i)) = toModP B (∑ j, Labelled.rvClass (Q.row j)) :=
  compareFibrePresentations hκ.le hs h00 hreal
    (kernel_small hκ hs h00 hreal hgamma δ hδ hδ1 FBase) P Q

/-- Two fibre presentations over the ground with an RV tuple named give the same normalized RV class. -/
theorem toModP_eq_of_presentations_Br {e : ℕ} (r : Fin e → RV0U)
    {A : VFStarObject (Br r)} {ν μ : Type*} [Fintype ν] [Fintype μ]
    (P : FibrePresentation A ν) (Q : FibrePresentation A μ) :
    toModP (Br r) (∑ i, Labelled.rvClass (P.row i)) = toModP (Br r) (∑ j, Labelled.rvClass (Q.row j)) :=
  compareFibrePresentations ambient.G.uncountable.le
    ambient.G.saturated ambient.G.model00 (small_Br r).1 (kernel_Br r) P Q

end MotivicDuality.Section2
