import MotivicDualitySection2.LabelledPresentation
import MotivicDualitySection2.LabelledGermInvariant
import MotivicDualitySection2.FibreComparison

/-! # Independence of labelled VF presentations -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2.Labelled

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)

open scoped BigOperators

variable {e : ℕ} {Λ : Labels e}

/-- The fibre of a labelled VF object at `r`, over the ground with `r` adjoined. -/
def LabelledVFObject.fibre (X : LabelledVFObject Λ) (r : Λ) : VFStarObject (Br r.val) where
  vfArity := X.A.vfArity
  rvArity := X.A.rvArity
  domain := X.h.fibre r ⟨rvValues r.val, ⟨r.val, rfl⟩⟩ (decode_rvValues r.val)
  finite a := (X.A.finite a).subset (by
    rintro w ⟨x, hx, _⟩
    change (a, w) ∈ X.A.domain.carrier
    exact hx ▸ x.property)

private theorem mem_lift_row {k : ℕ} (r : Λ) (U : LabelledRVObject Λ k)
    (q : (rawMixedSpace (M := 𝕌) k U.arity).Carrier) :
    q ∈ (liftRV (row r U)).domain.carrier ↔
      ∃ hq : q ∈ (labelledLift U).carrier, U.label (labelledLiftProjection U ⟨q, hq⟩) = r := by
  change q ∈ (gammaGroundObjectLift (row r U)).carrier ↔ _
  rw [mem_gammaGroundObjectLift]
  constructor
  · rintro ⟨v, hv, hvol⟩
    obtain ⟨u, hu, hlabel⟩ := v.property
    have hq₂ : q.2 ∈ U.domain.carrier := (hu.trans hv) ▸ u.property
    have hvolume : ((row r U).volume v).val = (U.p ⟨q.2, hq₂⟩).val :=
      congrArg (fun w : U.domain => (U.p w).val) (Subtype.ext hv)
    refine ⟨⟨hq₂, hvol.symm.trans hvolume⟩, ?_⟩
    exact (congrArg U.label (Subtype.ext (hu.trans hv).symm)).trans hlabel
  · rintro ⟨hq, hlabel⟩
    let u := labelledLiftProjection U ⟨q, hq⟩
    let v : (row r U).domain := ⟨q.2, u, rfl, hlabel⟩
    exact ⟨v, rfl, hq.choose_spec.symm⟩

variable {X : LabelledVFObject Λ}

private def Presentation.fibreBijection (P : Presentation X) (r : Λ) (i : Fin P.N) :
    GammaGroundBijection
      ((P.part i).monoReal (T := (Br r.val).real) Set.subset_union_left)
      ((labelledLift (P.obj i)).monoReal (T := (Br r.val).real) Set.subset_union_left) :=
  (P.bij i).monoReal Set.subset_union_left

private def Presentation.fibrePart (P : Presentation X) (r : Λ) (i : Fin P.N) :
    GammaGroundDefSet ambient.hc (Br r.val) (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity) :=
  (P.fibreBijection r i).inverseImage (liftRV (row r (P.obj i))).domain

private theorem Presentation.mem_fibrePart (P : Presentation X) (r : Λ) (i : Fin P.N)
    (x : (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity).Carrier) :
    x ∈ (P.fibrePart r i).carrier ↔
      ∃ a : P.part i, a.val = x ∧ X.h ⟨a.val, P.part_subset i a.property⟩ = r := by
  constructor
  · rintro ⟨a, ha, hmem⟩
    obtain ⟨_, hlabel⟩ := (mem_lift_row r (P.obj i) ((P.bij i).map a).val).mp hmem
    exact ⟨a, ha, (P.label i a).symm.trans hlabel⟩
  · rintro ⟨a, ha, hlabel⟩
    refine ⟨a, ha, (mem_lift_row r (P.obj i) ((P.bij i).map a).val).mpr ?_⟩
    exact ⟨((P.bij i).map a).property, (P.label i a).trans hlabel⟩

/-- A presentation restricts to a presentation of the VF fibre by its RV rows at `r`. -/
def Presentation.fibre (P : Presentation X) (r : Λ) : FibrePresentation (X.fibre r) (Fin P.N) where
  degree := P.deg
  row i := row r (P.obj i)
  part := P.fibrePart r
  cover := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨a, ha, hlabel⟩ := (P.mem_fibrePart r i x).mp hi
      exact ⟨⟨a.val, P.part_subset i a.property⟩, ha, hlabel⟩
    · rintro ⟨a, rfl, hlabel⟩
      have ha : a.val ∈ ⋃ i, (P.part i).carrier := P.cover.symm ▸ a.property
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
      exact Set.mem_iUnion.mpr ⟨i, (P.mem_fibrePart r i a.val).mpr ⟨⟨a.val, hi⟩, rfl, hlabel⟩⟩
  disjoint i j hij := (P.disjoint i j hij).mono
    ((P.fibreBijection r i).inverseImage_subset _) ((P.fibreBijection r j).inverseImage_subset _)
  bijection i := (P.fibreBijection r i).restrictTarget _ fun q hq =>
    ((mem_lift_row r (P.obj i) q).mp hq).choose

private theorem spreadStar_sum_rows (P : Presentation X) (r : Λ) :
    spreadStar r (∑ i, rvClass (row r (P.obj i))) = germ r P.cls := by
  rw [Presentation.cls, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => spreadStar_row r (P.obj i))

/-- Two presentations give the same germ at every label. -/
theorem germ_eq (P P' : Presentation X) (r : Λ) : germ r P.cls = germ r P'.cls := by
  have hmod : toModP (Br r.val) (∑ i, rvClass (row r (P.obj i))) =
      toModP (Br r.val) (∑ i, rvClass (row r (P'.obj i))) :=
    toModP_eq_of_presentations_Br r.val (P.fibre r) (P'.fibre r)
  have hzero := spreadStar_zero_of_modP r
    ((∑ i, rvClass (row r (P.obj i))) - ∑ i, rvClass (row r (P'.obj i)))
    (by rw [map_sub, hmod, sub_self])
  simpa only [map_sub, spreadStar_sum_rows, sub_eq_zero] using hzero

/-- The class of a labelled VF presentation is independent of the presentation. -/
theorem presentation_independent (P P' : Presentation X) : P.cls = P'.cls := by
  apply sub_eq_zero.mp
  apply germ_detects_zero
  intro r
  rw [map_sub, germ_eq P P' r, sub_self]

/-- The integral of a labelled VF object is the class of a chosen presentation. -/
def integral (X : LabelledVFObject Λ) : KLabelledRVModP Λ :=
  (Classical.choice (presentation_exists X)).cls

/-- Every presentation of a labelled VF object computes its integral. -/
theorem integral_eq (P : Presentation X) : integral X = P.cls :=
  presentation_independent _ P

private def Presentation.pullback {Y : LabelledVFObject Λ} (f : LabelledVFIso X Y)
    (P : Presentation Y) : Presentation X where
  N := P.N
  deg := P.deg
  obj := P.obj
  p_finite := P.p_finite
  part i := f.bij.inverseImage (P.part i)
  part_subset i := f.bij.inverseImage_subset (P.part i)
  disjoint i j hij := by
    refine Set.disjoint_left.mpr ?_
    intro x hxi hxj
    obtain ⟨a, ha, hi⟩ := hxi
    obtain ⟨b, hb, hj⟩ := hxj
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    exact Set.disjoint_left.mp (P.disjoint i j hij) hi (hab.symm ▸ hj)
  cover := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩
      exact f.bij.inverseImage_subset (P.part i) hx
    · intro hx
      have hy : (f.bij.map ⟨x, hx⟩).val ∈ ⋃ i, (P.part i).carrier :=
        P.cover.symm ▸ (f.bij.map ⟨x, hx⟩).property
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      exact ⟨i, ⟨⟨x, hx⟩, rfl, hi⟩⟩
  bij i := (P.bij i).comp (f.bij.restrictTarget (P.part i) (P.part_subset i))
  label i x := by
    let y := (f.bij.restrictTarget (P.part i) (P.part_subset i)).map x
    exact (P.label i y).trans (f.map_label ⟨x.val, f.bij.inverseImage_subset (P.part i) x.property⟩)

/-- A label-preserving definable bijection preserves the integral. -/
theorem integral_iso {Y : LabelledVFObject Λ} (f : LabelledVFIso X Y) :
    integral X = integral Y := by
  let P := Classical.choice (presentation_exists Y)
  rw [integral_eq (P.pullback f), integral_eq P]
  rfl

/-- Restrict a labelled VF object to a definable subset of its domain. -/
def LabelledVFObject.restrict (X : LabelledVFObject Λ)
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity))
    (hD : D.carrier ⊆ X.A.domain.carrier) : LabelledVFObject Λ where
  A := X.A.restrict D hD
  h := X.h.restrict hD

private structure PresentationPiece (X : LabelledVFObject Λ) where
  degree : ℕ
  obj : LabelledRVObject Λ degree
  finite : IsTotallyFinite obj
  part : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity)
  subset : part.carrier ⊆ X.A.domain.carrier
  bij : GammaGroundBijection part (labelledLift obj)
  label : ∀ x : part,
    obj.label (labelledLiftProjection obj (bij.map x)) = X.h ⟨x.val, subset x.property⟩

private def Presentation.onSubset
    {D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity)}
    {hD : D.carrier ⊆ X.A.domain.carrier}
    (P : Presentation (X.restrict D hD)) (i : Fin P.N) : PresentationPiece X where
  degree := P.deg i
  obj := P.obj i
  finite := P.p_finite i
  part := P.part i
  subset := (P.part_subset i).trans hD
  bij := P.bij i
  label := P.label i

private def Presentation.glue
    {D E : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity)}
    {hD : D.carrier ⊆ X.A.domain.carrier} {hE : E.carrier ⊆ X.A.domain.carrier}
    (P : Presentation (X.restrict D hD)) (Q : Presentation (X.restrict E hE))
    (hdisj : Disjoint D.carrier E.carrier)
    (hcover : D.carrier ∪ E.carrier = X.A.domain.carrier) : Presentation X := by
  let piece := Fin.append P.onSubset Q.onSubset
  refine
    { N := P.N + Q.N
      deg := fun i => (piece i).degree
      obj := fun i => (piece i).obj
      p_finite := fun i => (piece i).finite
      part := fun i => (piece i).part
      part_subset := fun i => (piece i).subset
      disjoint := ?_
      cover := ?_
      bij := fun i => (piece i).bij
      label := fun i => (piece i).label }
  · intro i j hij
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [piece, Fin.append_left, Fin.append_right, Presentation.onSubset]
    · exact P.disjoint _ _ (fun he => hij (congrArg (Fin.castAdd Q.N) he))
    · exact hdisj.mono (P.part_subset _) (Q.part_subset _)
    · exact hdisj.symm.mono (Q.part_subset _) (P.part_subset _)
    · exact Q.disjoint _ _ (fun he => hij (congrArg (Fin.natAdd P.N) he))
  · have hP : (⋃ i, (P.part i).carrier) = D.carrier := P.cover
    have hQ : (⋃ i, (Q.part i).carrier) = E.carrier := Q.cover
    rw [← hcover, ← hP, ← hQ]
    let index : Fin P.N ⊕ Fin Q.N ≃ Fin (P.N + Q.N) := finSumFinEquiv
    rw [← index.surjective.iUnion_comp (fun i => (piece i).part.carrier), Set.iUnion_sum]
    simp only [index, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, piece,
      Fin.append_left, Fin.append_right, Presentation.onSubset]

/-- The integral is additive over a definable subset and its complement. -/
theorem integral_scissors (X : LabelledVFObject Λ)
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity))
    (hD : D.carrier ⊆ X.A.domain.carrier) :
    integral X = integral (X.restrict D hD) +
      integral (X.restrict (X.A.domain.sdiff D) (fun _ h => h.1)) := by
  let E := X.A.domain.sdiff D
  let hE : E.carrier ⊆ X.A.domain.carrier := fun _ h => h.1
  let P := Classical.choice (presentation_exists (X.restrict D hD))
  let Q := Classical.choice (presentation_exists (X.restrict E hE))
  let R := P.glue Q Set.disjoint_sdiff_right (Set.union_sdiff_cancel hD)
  rw [integral_eq R, integral_eq P, integral_eq Q]
  simp only [Presentation.cls, R, Presentation.glue, Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ =>
      congrArg (fun p : PresentationPiece X => labelledClass p.obj)
        (Fin.append_left P.onSubset Q.onSubset i))
  · exact Finset.sum_congr rfl (fun i _ =>
      congrArg (fun p : PresentationPiece X => labelledClass p.obj)
        (Fin.append_right P.onSubset Q.onSubset i))

/-- The empty finite-fibre VF object with labels in `Λ`. -/
def LabelledVFObject.empty (Λ : Labels e) : LabelledVFObject Λ where
  A := GammaGroundFiniteVFObject.empty ambient.hc S_base
  h := GammaGroundMap.emptyTo Λ

/-- The integral vanishes when the VF domain is empty. -/
theorem integral_eq_zero_of_empty (X : LabelledVFObject Λ) (hX : X.A.domain.carrier = ∅) :
    integral X = 0 := by
  let P : Presentation X :=
    { N := 0
      deg := Fin.elim0
      obj i := i.elim0
      p_finite i := i.elim0
      part := Fin.elim0
      part_subset i := i.elim0
      disjoint i := i.elim0
      cover := by simpa using hX.symm
      bij i := i.elim0
      label i := i.elim0 }
  rw [integral_eq P]
  simp [Presentation.cls, P]

/-- The empty labelled VF object has integral zero. -/
theorem integral_empty (Λ : Labels e) : integral (LabelledVFObject.empty Λ) = 0 :=
  integral_eq_zero_of_empty _ rfl

end MotivicDuality.Section2.Labelled
