import MotivicDualitySection2.ResidueChartOps
import MotivicDualitySection2.ConstructibleBases
import MotivicDualitySection2.LabelledVolume
import MotivicDualitySection2.LabelledVolumeLaws
import «section 3».BoundedCompletedInputs
import FubiniTheorems.Prerequisites.Grothendieck.GammaGroundEqualizers

/-! # Grothendieck groups of VF objects over a residue chart -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory Topology TopologicalSpace FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Closed (ambient)
open EquivariantVariety Labelled

open scoped BigOperators

attribute [local instance] ImmersedPresentation.finite

/-- The relations of label-preserving isomorphism, scissors, and the empty object. -/
inductive LabelledVFRelation {e : ℕ} (Λ : Labels e) :
    FreeAbelianGroup (LabelledVFObject Λ) → Prop where
  | iso (X Y : LabelledVFObject Λ) (h : LabelledVFIso X Y) :
      LabelledVFRelation Λ (FreeAbelianGroup.of X - FreeAbelianGroup.of Y)
  | scissor (X : LabelledVFObject Λ)
      (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity))
      (hD : D.carrier ⊆ X.A.domain.carrier) :
      LabelledVFRelation Λ (FreeAbelianGroup.of X -
        (FreeAbelianGroup.of (X.restrict D hD) +
          FreeAbelianGroup.of (X.restrict (X.A.domain.sdiff D) (fun _ hx => hx.1))))
  | empty : LabelledVFRelation Λ (FreeAbelianGroup.of (LabelledVFObject.empty Λ))

/-- The Grothendieck group of finite-fibre VF objects with labels in a fixed definable set. -/
def KLabelledVF {e : ℕ} (Λ : Labels e) : Type :=
  FreeAbelianGroup (LabelledVFObject Λ) ⧸ AddSubgroup.closure {x | LabelledVFRelation Λ x}

/-- Labelled classes inherit the additive group structure of the quotient. -/
instance {e : ℕ} (Λ : Labels e) : AddCommGroup (KLabelledVF Λ) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

namespace KLabelledVF

variable {e : ℕ} {Λ : Labels e}

/-- The Grothendieck class of a labelled VF object. -/
def cls (X : LabelledVFObject Λ) : KLabelledVF Λ := QuotientAddGroup.mk (FreeAbelianGroup.of X)

private theorem relation_zero {x : FreeAbelianGroup (LabelledVFObject Λ)}
    (h : LabelledVFRelation Λ x) :
    (QuotientAddGroup.mk x : KLabelledVF Λ) = 0 :=
  (QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.subset_closure h)

/-- Label-preserving isomorphisms induce equal classes. -/
theorem cls_iso {X Y : LabelledVFObject Λ} (h : LabelledVFIso X Y) : cls X = cls Y := by
  have he := relation_zero (.iso X Y h)
  change QuotientAddGroup.mk' _ (FreeAbelianGroup.of X - FreeAbelianGroup.of Y) = 0 at he
  rw [map_sub] at he
  exact sub_eq_zero.mp he

/-- A definable subset and its complement give an additive decomposition of a class. -/
theorem cls_scissor (X : LabelledVFObject Λ)
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity))
    (hD : D.carrier ⊆ X.A.domain.carrier) :
    cls X = cls (X.restrict D hD) +
      cls (X.restrict (X.A.domain.sdiff D) (fun _ hx => hx.1)) := by
  have he := relation_zero (.scissor X D hD)
  change QuotientAddGroup.mk' _ (FreeAbelianGroup.of X -
    (FreeAbelianGroup.of (X.restrict D hD) +
      FreeAbelianGroup.of (X.restrict (X.A.domain.sdiff D) (fun _ hx => hx.1)))) = 0 at he
  rw [map_sub, map_add] at he
  exact sub_eq_zero.mp he

/-- The empty object has zero class. -/
@[simp] theorem cls_empty (Λ : Labels e) : cls (LabelledVFObject.empty Λ) = 0 :=
  relation_zero .empty

/-- Any labelled object with empty carrier has zero class. -/
theorem cls_eq_zero_of_carrier_empty (X : LabelledVFObject Λ)
    (hX : X.A.domain.carrier = ∅) : cls X = 0 := by
  rw [cls_iso (Y := LabelledVFObject.empty Λ)
    ⟨GammaGroundBijection.ofEmpty hX rfl, fun x => by
      exact (Set.eq_empty_iff_forall_notMem.mp hX x.val x.property).elim⟩, cls_empty]

/-- A function on labelled objects respecting the defining relations extends additively. -/
def lift {A : Type*} [AddCommGroup A] (f : LabelledVFObject Λ → A)
    (hiso : ∀ {X Y}, LabelledVFIso X Y → f X = f Y)
    (hscissor : ∀ (X : LabelledVFObject Λ)
      (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity))
      (hD : D.carrier ⊆ X.A.domain.carrier),
      f X = f (X.restrict D hD) + f (X.restrict (X.A.domain.sdiff D) (fun _ hx => hx.1)))
    (hempty : f (LabelledVFObject.empty Λ) = 0) : KLabelledVF Λ →+ A :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) <| (AddSubgroup.closure_le _).mpr (by
    intro x hx
    change LabelledVFRelation Λ x at hx
    change FreeAbelianGroup.lift f x = 0
    cases hx with
    | iso X Y h => simp [hiso h]
    | scissor X D hD => simp only [map_sub, map_add, FreeAbelianGroup.lift_apply_of,
        sub_eq_zero, hscissor X D hD]
    | empty => simpa using hempty)

/-- The additive extension agrees with its defining function on classes. -/
@[simp] theorem lift_cls {A : Type*} [AddCommGroup A] (f : LabelledVFObject Λ → A)
    (hiso hscissor hempty) (X : LabelledVFObject Λ) :
    lift f hiso hscissor hempty (cls X) = f X :=
  FreeAbelianGroup.lift_apply_of f X

/-- Additive maps out of the presentation are determined on object classes. -/
theorem hom_ext {A : Type*} [AddCommGroup A] {f g : KLabelledVF Λ →+ A}
    (h : ∀ X, f (cls X) = g (cls X)) : f = g := by
  ext x
  refine QuotientAddGroup.induction_on x fun a => ?_
  refine FreeAbelianGroup.induction_on (motive := fun b =>
    f (QuotientAddGroup.mk' _ b) = g (QuotientAddGroup.mk' _ b)) a ?_ h ?_ ?_
  · simp
  · intro X _
    rw [map_neg, map_neg, map_neg, neg_inj]
    exact h X
  · intro a b ha hb
    simp only [map_add, ha, hb]

private theorem cls_two_parts (X : LabelledVFObject Λ)
    (D E : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity))
    (hD : D.carrier ⊆ X.A.domain.carrier) (hE : E.carrier ⊆ X.A.domain.carrier)
    (hd : Disjoint D.carrier E.carrier) (hc : (D.union E).carrier = X.A.domain.carrier) :
    cls X = cls (X.restrict D hD) + cls (X.restrict E hE) := by
  have h : (X.A.domain.sdiff D).carrier = E.carrier := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      exact (show x ∈ (D.union E).carrier from hc.symm ▸ hx).resolve_left hn
    · intro hx
      exact ⟨hE hx, fun h => Set.disjoint_left.mp hd h hx⟩
  rw [cls_scissor X D hD]
  congr 1
  exact cls_iso ⟨GammaGroundBijection.ofCarrierEq h, fun _ => rfl⟩

/-- The class of an object is the sum of its restrictions to a finite definable partition. -/
theorem cls_partition (X : LabelledVFObject Λ) {ι : Type} [Fintype ι]
    (D : ι → GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity))
    (hD : ∀ i, (D i).carrier ⊆ X.A.domain.carrier)
    (hd : Pairwise fun i j => Disjoint (D i).carrier (D j).carrier)
    (hc : (⋃ i, (D i).carrier) = X.A.domain.carrier) :
    cls X = ∑ i, cls (X.restrict (D i) (hD i)) := by
  classical
  let W (I : Finset ι) := X.restrict (gammaGroundDefSetFiniteUnion I D)
    (by rintro x ⟨i, _, hx⟩; exact hD i hx)
  have hs (I : Finset ι) : cls (W I) = ∑ i ∈ I, cls (X.restrict (D i) (hD i)) := by
    induction I using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      apply cls_eq_zero_of_carrier_empty
      ext x
      change (∃ i ∈ (∅ : Finset ι), x ∈ (D i).carrier) ↔ x ∈ (∅ : Set _)
      simp
    | @insert i I hi ih =>
      have hp : (D i).carrier ⊆ (W (insert i I)).A.domain.carrier :=
        fun x hx => ⟨i, Finset.mem_insert_self i I, hx⟩
      have hq : (W I).A.domain.carrier ⊆ (W (insert i I)).A.domain.carrier := by
        rintro x ⟨j, hj, hx⟩
        exact ⟨j, Finset.mem_insert_of_mem hj, hx⟩
      have hdis : Disjoint (D i).carrier (W I).A.domain.carrier := by
        refine Set.disjoint_left.mpr ?_
        rintro x hx ⟨j, hj, hy⟩
        exact Set.disjoint_left.mp (hd (fun h : i = j => hi (h ▸ hj))) hx hy
      have hcov : ((D i).union (W I).A.domain).carrier = (W (insert i I)).A.domain.carrier := by
        ext x
        change (x ∈ (D i).carrier ∨ ∃ j ∈ I, x ∈ (D j).carrier) ↔
          ∃ j ∈ insert i I, x ∈ (D j).carrier
        simp only [Finset.mem_insert, exists_eq_or_imp]
      have h := cls_two_parts (W (insert i I)) (D i) (W I).A.domain hp hq hdis hcov
      change cls (W (insert i I)) = cls (X.restrict (D i) (hD i)) + cls (W I) at h
      rw [h, ih, Finset.sum_insert hi]
  have hW : X.A.domain.carrier = (W Finset.univ).A.domain.carrier := by
    rw [← hc]
    ext x
    change (x ∈ ⋃ i, (D i).carrier) ↔ ∃ i ∈ (Finset.univ : Finset ι), x ∈ (D i).carrier
    simp
  exact (cls_iso (X := X) (Y := W Finset.univ) ⟨GammaGroundBijection.ofCarrierEq hW, fun _ => rfl⟩).trans
    (hs Finset.univ)

end KLabelledVF

/-- An object over a variety, with a definable label map on each residue chart piece. -/
structure SVF (S : Object) (c : ResidueChart S) where
  /-- The labelled object on a chart piece. -/
  piece : ∀ j, LabelledVFObject (c.labels j).toGammaGroundDefSet

namespace SVF

variable {S : Object} {c : ResidueChart S}

/-- An isomorphism consists of label-preserving definable bijections on the pieces. -/
structure Iso (X Y : SVF S c) where
  /-- The isomorphism on a chart piece. -/
  piece : ∀ j, LabelledVFIso (X.piece j) (Y.piece j)

/-- The object with empty domain on every piece. -/
def empty (c : ResidueChart S) : SVF S c :=
  ⟨fun j => LabelledVFObject.empty (c.labels j).toGammaGroundDefSet⟩

end SVF

/-- The Grothendieck group over a variety with respect to a residue chart. -/
abbrev KVF (S : Object) (c : ResidueChart S) : Type :=
  ∀ j, KLabelledVF (c.labels j).toGammaGroundDefSet

namespace KVF

variable {S : Object} {c : ResidueChart S}

/-- Take the Grothendieck class on each residue chart piece. -/
def cls (X : SVF S c) : KVF S c := fun j => KLabelledVF.cls (X.piece j)

/-- Isomorphic objects over the chart have equal classes. -/
theorem cls_iso {X Y : SVF S c} (h : SVF.Iso X Y) : cls X = cls Y :=
  funext fun j => KLabelledVF.cls_iso (h.piece j)

/-- Scissors on each VF domain give the sum of the two resulting classes. -/
theorem cls_scissor (X : SVF S c)
    (D : ∀ j, GammaGroundDefSet ambient.hc S_base
      (rawMixedSpace (M := 𝕌) (X.piece j).A.vfArity (X.piece j).A.rvArity))
    (hD : ∀ j, (D j).carrier ⊆ (X.piece j).A.domain.carrier) :
    cls X = cls ⟨fun j => (X.piece j).restrict (D j) (hD j)⟩ +
      cls ⟨fun j => (X.piece j).restrict ((X.piece j).A.domain.sdiff (D j)) (fun _ hx => hx.1)⟩ :=
  funext fun j => KLabelledVF.cls_scissor (X.piece j) (D j) (hD j)

/-- The object that is empty on every chart piece has zero class. -/
@[simp] theorem cls_empty (c : ResidueChart S) : cls (SVF.empty c) = 0 :=
  funext fun _ => KLabelledVF.cls_empty _

/-- Include the class of a single piece in the group over the chart. -/
def single (j : c.pres.index) : KLabelledVF (c.labels j).toGammaGroundDefSet →+ KVF S c :=
  AddMonoidHom.single (fun i => KLabelledVF (c.labels i).toGammaGroundDefSet) j

/-- A single-piece class has its given value on that piece. -/
@[simp] theorem single_apply_same (j : c.pres.index)
    (x : KLabelledVF (c.labels j).toGammaGroundDefSet) : single (c := c) j x j = x := by
  simp [single]

/-- A single-piece class vanishes on every other piece. -/
@[simp] theorem single_apply_ne {j k : c.pres.index} (h : k ≠ j)
    (x : KLabelledVF (c.labels j).toGammaGroundDefSet) : single (c := c) j x k = 0 := by
  simp [single, Pi.single, h]

/-- A class is the sum of the inclusions of its piecewise values. -/
theorem sum_single (x : KVF S c) : (∑ j, single (c := c) j (x j)) = x := by
  classical
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ h
    exact single_apply_ne h.symm (x k)
  · simp

/-- Additive maps out of the chart group are determined on representatives. -/
theorem hom_ext {A : Type*} [AddCommGroup A] {f g : KVF S c →+ A}
    (h : ∀ X : SVF S c, f (cls X) = g (cls X)) : f = g := by
  classical
  have hs (j : c.pres.index) : f.comp (single j) = g.comp (single j) :=
    KLabelledVF.hom_ext fun X => by
      let Y : SVF S c := ⟨Function.update (SVF.empty c).piece j X⟩
      have hy : cls Y = single j (KLabelledVF.cls X) := by
        funext k
        by_cases he : k = j
        · subst k
          simp [Y, cls]
        · simp [Y, cls, he, SVF.empty]
      simpa only [AddMonoidHom.comp_apply, ← hy] using h Y
  apply AddMonoidHom.ext
  intro x
  rw [← sum_single (c := c) x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun (hs j) (x j)

end KVF

/-! ## Transfers between chart pieces -/

namespace ResidueChart

section Relabel

variable {S T : Object} (g : PiecewiseMorphism S T Set.univ) (c : ResidueChart S)
  (d : ResidueChart T) (j : c.pres.index) (k : d.pres.index)

private abbrev relabelSource (p : g.index) :=
  pullbackObject (c.pres.inclusion j) (g.inclusion p)

private abbrev relabelToTarget (p : g.index) : Morphism (relabelSource g c j p) T :=
  (g.map p).comp (pullbackSnd (c.pres.inclusion j) (g.inclusion p))

private abbrev relabelPiece (p : g.index) :=
  pullbackObject (relabelToTarget g c j p) (d.pres.inclusion k)

private abbrev relabelToSource (p : g.index) :
    Morphism (relabelPiece g c d j k p) (c.pres.piece j) :=
  (pullbackFst (c.pres.inclusion j) (g.inclusion p)).comp
    (pullbackFst (relabelToTarget g c j p) (d.pres.inclusion k))

private abbrev relabelToPiece (p : g.index) :
    Morphism (relabelPiece g c d j k p) (d.pres.piece k) :=
  pullbackSnd (relabelToTarget g c j p) (d.pres.inclusion k)

private theorem relabel_source_comm (p : g.index) (x : (relabelSource g c j p).scheme) :
    (c.pres.inclusion j).hom ((pullbackFst (c.pres.inclusion j) (g.inclusion p)).hom x) =
      (g.inclusion p).hom ((pullbackSnd (c.pres.inclusion j) (g.inclusion p)).hom x) :=
  congrArg (fun f : (relabelSource g c j p).scheme ⟶ S.scheme => f x)
    (pullback_comm (c.pres.inclusion j) (g.inclusion p))

private theorem relabel_target_comm (p : g.index) (x : (relabelPiece g c d j k p).scheme) :
    g.pointMap ⟨(c.pres.inclusion j).hom ((relabelToSource g c d j k p).hom x), Set.mem_univ _⟩ =
      (d.pres.inclusion k).hom ((relabelToPiece g c d j k p).hom x) := by
  let z := (pullbackFst (relabelToTarget g c j p) (d.pres.inclusion k)).hom x
  let w := (pullbackSnd (c.pres.inclusion j) (g.inclusion p)).hom z
  have hsrc : (⟨(c.pres.inclusion j).hom ((relabelToSource g c d j k p).hom x),
      Set.mem_univ _⟩ : (Set.univ : Set S.scheme)) =
      ⟨(g.inclusion p).hom w, g.contained p (Set.mem_range_self w)⟩ :=
    Subtype.ext (relabel_source_comm g c j p z)
  rw [hsrc, g.pointMap_inclusion]
  exact congrArg (fun f : (relabelPiece g c d j k p).scheme ⟶ T.scheme => f x)
    (pullback_comm (relabelToTarget g c j p) (d.pres.inclusion k))

private abbrev relabelLeft (p : g.index) :
    Morphism (relabelPiece g c d j k p) (labelSpace (c.dim j)) :=
  (c.emb j).comp (relabelToSource g c d j k p)

private abbrev relabelRight (p : g.index) :
    Morphism (relabelPiece g c d j k p) (labelSpace (d.dim k)) :=
  (d.emb k).comp (relabelToPiece g c d j k p)

private theorem relabelLeft_immersion (p : g.index) :
    IsImmersion (relabelLeft g c d j k p).hom := by
  let := g.immersion p
  let := d.pres.immersion k
  let := c.emb_immersion j
  let : IsImmersion (pullbackFst (c.pres.inclusion j) (g.inclusion p)).hom :=
    reducedPullbackFst_immersion _ _
  let : IsImmersion (pullbackFst (relabelToTarget g c j p) (d.pres.inclusion k)).hom :=
    reducedPullbackFst_immersion _ _
  let : IsImmersion (relabelToSource g c d j k p).hom := Morphism.comp_immersion _ _
  exact Morphism.comp_immersion _ _

/-- The labels in the source piece that a piecewise map sends to the target piece. -/
def relabelLocus : Set (labelSpace (c.dim j)).scheme :=
  ⋃ p : g.index, Set.range (relabelLeft g c d j k p).hom

/-- The domain of label transfer is constructible. -/
theorem relabelLocus_constructible : IsConstructible (relabelLocus g c d j k) := by
  let := g.finite
  let := (labelSpace (c.dim j)).noetherian
  apply IsConstructible.iUnion
  intro p
  let := relabelLeft_immersion g c d j k p
  exact locallyClosed_constructible_of_noetherian
    (relabelLeft g c d j k p).hom.isLocallyClosed_range

/-- The domain of transfer is contained in the source label image. -/
theorem relabelLocus_subset : relabelLocus g c d j k ⊆ c.image j := by
  rintro a ha
  obtain ⟨p, x, rfl⟩ := Set.mem_iUnion.mp ha
  exact ⟨(relabelToSource g c d j k p).hom x, rfl⟩

private theorem relabelLeft_unique {p q : g.index} {x : (relabelPiece g c d j k p).scheme}
    {y : (relabelPiece g c d j k q).scheme}
    (h : (relabelLeft g c d j k p).hom x = (relabelLeft g c d j k q).hom y) : p = q := by
  let := c.emb_immersion j
  have hs : (relabelToSource g c d j k p).hom x = (relabelToSource g c d j k q).hom y :=
    (c.emb j).hom.isEmbedding.injective h
  have hp := relabel_source_comm g c j p
    ((pullbackFst (relabelToTarget g c j p) (d.pres.inclusion k)).hom x)
  have hq := relabel_source_comm g c j q
    ((pullbackFst (relabelToTarget g c j q) (d.pres.inclusion k)).hom y)
  have he : _ = _ := hp.symm.trans ((congrArg (c.pres.inclusion j).hom hs).trans hq)
  by_contra hn
  exact Set.disjoint_left.mp (g.range_disjoint hn) (Set.mem_range_self _) ⟨_, he.symm⟩

/-- The piecewise map from source labels to target labels on their common domain. -/
def relabelMap : PiecewiseMorphism (labelSpace (c.dim j)) (labelSpace (d.dim k))
    (relabelLocus g c d j k) where
  toImmersedPresentation :=
    { index := g.index
      finite := g.finite
      piece := relabelPiece g c d j k
      inclusion := relabelLeft g c d j k
      immersion := relabelLeft_immersion g c d j k
      contained := fun p x hx => Set.mem_iUnion.mpr ⟨p, hx⟩
      partition := by
        intro x
        constructor
        · intro hx
          obtain ⟨p, y, hy⟩ := Set.mem_iUnion.mp hx
          exact ⟨p, ⟨y, hy⟩, fun q ⟨z, hz⟩ =>
            relabelLeft_unique g c d j k (hz.trans hy.symm)⟩
        · rintro ⟨p, hp, _⟩
          exact Set.mem_iUnion.mpr ⟨p, hp⟩ }
  map := relabelRight g c d j k

/-- The piecewise label map lands in the label image of the target piece. -/
theorem relabelMap_mem (x : relabelLocus g c d j k) :
    (relabelMap g c d j k).pointMap x ∈ d.image k := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨p, y, rfl⟩ := Set.mem_iUnion.mp hx
  have he : (relabelMap g c d j k).pointMap ⟨(relabelLeft g c d j k p).hom y, hx⟩ =
      (relabelRight g c d j k p).hom y := (relabelMap g c d j k).pointMap_inclusion p y
  rw [he]
  exact ⟨(relabelToPiece g c d j k p).hom y, rfl⟩

private theorem relabel_lift (x : (c.pres.piece j).scheme) (y : (d.pres.piece k).scheme)
    (h : g.pointMap ⟨(c.pres.inclusion j).hom x, Set.mem_univ _⟩ = (d.pres.inclusion k).hom y) :
    ∃ (p : g.index) (z : (relabelPiece g c d j k p).scheme),
      (relabelToSource g c d j k p).hom z = x ∧ (relabelToPiece g c d j k p).hom z = y := by
  obtain ⟨p, ⟨w, hw⟩, _⟩ := (g.partition _).mp (Set.mem_univ ((c.pres.inclusion j).hom x))
  let a := pullbackFst (c.pres.inclusion j) (g.inclusion p)
  let b := pullbackSnd (c.pres.inclusion j) (g.inclusion p)
  have hx : x ∈ Set.range a.hom := by
    change x ∈ Set.range (reducedPullbackFst _ _)
    rw [reducedPullbackFst_range]
    exact ⟨w, hw⟩
  obtain ⟨v, hv⟩ := hx
  have hvw : b.hom v = w := by
    let := g.immersion p
    apply (g.inclusion p).hom.isEmbedding.injective
    exact ((relabel_source_comm g c j p v).symm.trans (congrArg (c.pres.inclusion j).hom hv)).trans hw.symm
  let a' := pullbackFst (relabelToTarget g c j p) (d.pres.inclusion k)
  have hv' : v ∈ Set.range a'.hom := by
    change v ∈ Set.range (reducedPullbackFst _ _)
    rw [reducedPullbackFst_range]
    refine ⟨y, ?_⟩
    change (d.pres.inclusion k).hom y = (g.map p).hom (b.hom v)
    rw [hvw]
    exact h.symm.trans ((congrArg g.pointMap (Subtype.ext hw.symm)).trans
      (g.pointMap_inclusion p w))
  obtain ⟨z, hz⟩ := hv'
  refine ⟨p, z, (congrArg a.hom hz).trans hv, ?_⟩
  let := d.pres.immersion k
  apply (d.pres.inclusion k).hom.isEmbedding.injective
  rw [← relabel_target_comm g c d j k p, ← h]
  exact congrArg g.pointMap (Subtype.ext (congrArg (c.pres.inclusion j).hom
    ((congrArg a.hom hz).trans hv)))

/-- The graph of chart transfer is the image of the given map in the two label coordinates. -/
theorem relabelMap_graph (a : (labelSpace (c.dim j)).scheme) (b : (labelSpace (d.dim k)).scheme) :
    (∃ ha : a ∈ relabelLocus g c d j k, (relabelMap g c d j k).pointMap ⟨a, ha⟩ = b) ↔
      ∃ (x : (c.pres.piece j).scheme) (y : (d.pres.piece k).scheme),
        (c.emb j).hom x = a ∧ (d.emb k).hom y = b ∧
          g.pointMap ⟨(c.pres.inclusion j).hom x, Set.mem_univ _⟩ = (d.pres.inclusion k).hom y := by
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨p, z, rfl⟩ := Set.mem_iUnion.mp ha
    have he : (relabelMap g c d j k).pointMap ⟨(relabelLeft g c d j k p).hom z, ha⟩ =
        (relabelRight g c d j k p).hom z := (relabelMap g c d j k).pointMap_inclusion p z
    rw [he] at hb
    exact ⟨(relabelToSource g c d j k p).hom z, (relabelToPiece g c d j k p).hom z, rfl,
      hb, relabel_target_comm g c d j k p z⟩
  · rintro ⟨x, y, rfl, rfl, h⟩
    obtain ⟨p, z, hz, hz'⟩ := relabel_lift g c d j k x y h
    subst x
    subst y
    refine ⟨Set.mem_iUnion.mpr ⟨p, Set.mem_range_self z⟩, ?_⟩
    exact (relabelMap g c d j k).pointMap_inclusion p z

end Relabel

end ResidueChart

namespace Labelled.LabelledVFObject

variable {e e' : ℕ} {L C : Labels e} {L' : Labels e'}

/-- Keep the VF points with labels in the specified subset and map those labels to a new space. -/
def partialRelabel (X : LabelledVFObject L) (f : GammaGroundMap C L') :
    LabelledVFObject L' :=
  let Y := X.cutObject C
  let h := Y.h.corestrict (fun x => by
    obtain ⟨a, ha, h⟩ := x.property
    have he : (⟨x.val, X.h.preimage_subset C x.property⟩ : X.A.domain) = a :=
      Subtype.ext ha.symm
    change (X.h ⟨x.val, X.h.preimage_subset C x.property⟩).val ∈ C.carrier
    rwa [he])
  let Z : LabelledVFObject C := ⟨Y.A, h⟩
  Z.relabel f

/-- The carrier after partial relabelling is the preimage of its label domain. -/
theorem partialRelabel_carrier (X : LabelledVFObject L) (f : GammaGroundMap C L') :
    (X.partialRelabel f).A.domain.carrier = (X.h.preimage C).carrier := rfl

/-- The new label is the image of the old label under the specified partial map. -/
theorem partialRelabel_label (X : LabelledVFObject L) (f : GammaGroundMap C L')
    (z : (X.partialRelabel f).A.domain) (x : X.A.domain) (hx : x.val = z.val)
    (a : C) (ha : a.val = (X.h x).val) :
    ((X.partialRelabel f).h z).val = (f a).val := by
  have hdom : z.val ∈ (X.h.preimage C).carrier := z.property
  have he : (⟨z.val, X.h.preimage_subset C hdom⟩ : X.A.domain) = x := Subtype.ext hx.symm
  exact congrArg (fun r : C => (f r).val) (Subtype.ext
    ((congrArg (fun r : X.A.domain => (X.h r).val) he).trans ha.symm))

private def partialRelabel_iso {X Y : LabelledVFObject L} (g : LabelledVFIso X Y)
    (f : GammaGroundMap C L') : LabelledVFIso (X.partialRelabel f) (Y.partialRelabel f) := by
  let D := Y.h.preimage C
  have he : (X.h.preimage C).carrier = (g.bij.inverseImage D).carrier := by
    ext a
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact ⟨x, rfl, g.bij.map x, rfl, by simpa only [g.map_label x] using hx⟩
    · rintro ⟨x, rfl, y, hy, h⟩
      have hxy : y = g.bij.map x := Subtype.ext hy
      subst y
      exact ⟨x, rfl, by simpa only [g.map_label x] using h⟩
  refine ⟨(g.bij.restrictTarget D (Y.h.preimage_subset C)).comp
    (GammaGroundBijection.ofCarrierEq he), ?_⟩
  intro x
  change (Y.partialRelabel f).h ((g.bij.restrictTarget D (Y.h.preimage_subset C)).map
    ((GammaGroundBijection.ofCarrierEq he).map x)) = (X.partialRelabel f).h x
  obtain ⟨u, hu, h⟩ := (show x.val ∈ (X.h.preimage C).carrier from x.property)
  let a : C := ⟨(X.h u).val, h⟩
  apply Subtype.ext
  rw [partialRelabel_label X f x u hu a rfl]
  refine partialRelabel_label Y f _ (g.bij.map u) ?_ a ?_
  · have hu' : (⟨x.val, (g.bij.inverseImage_subset D) (he ▸ x.property)⟩ : X.A.domain) = u :=
      Subtype.ext hu.symm
    exact congrArg (fun v : X.A.domain => (g.bij.map v).val) hu'.symm
  · exact (congrArg (fun v : L => v.val) (g.map_label u)).symm

private theorem partialRelabel_restrict_cls (X : LabelledVFObject L) (f : GammaGroundMap C L')
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity))
    (hD : D.carrier ⊆ X.A.domain.carrier)
    (E : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) X.A.vfArity X.A.rvArity))
    (hE : E.carrier ⊆ (X.partialRelabel f).A.domain.carrier)
    (h : E.carrier = D.carrier ∩ (X.h.preimage C).carrier) :
    KLabelledVF.cls ((X.restrict D hD).partialRelabel f) =
      KLabelledVF.cls ((X.partialRelabel f).restrict E hE) := by
  have hc : ((X.restrict D hD).partialRelabel f).A.domain.carrier = E.carrier := by
    rw [h]
    ext x
    change (∃ a : D, a.val = x ∧ (X.h ⟨a.val, hD a.property⟩).val ∈ C.carrier) ↔ _
    constructor
    · rintro ⟨a, rfl, ha⟩
      exact ⟨a.property, ⟨⟨a.val, hD a.property⟩, rfl, ha⟩⟩
    · rintro ⟨hx, a, rfl, ha⟩
      exact ⟨⟨a.val, hx⟩, rfl, ha⟩
  apply KLabelledVF.cls_iso
  refine ⟨GammaGroundBijection.ofCarrierEq hc, ?_⟩
  intro z
  obtain ⟨a, ha, hm⟩ := (show z.val ∈ ((X.restrict D hD).h.preimage C).carrier from z.property)
  let b : C := ⟨((X.restrict D hD).h a).val, hm⟩
  apply Subtype.ext
  rw [partialRelabel_label (X.restrict D hD) f z a ha b rfl]
  let y : (X.partialRelabel f).A.domain := ⟨z.val, hE (hc ▸ z.property)⟩
  change ((X.partialRelabel f).h y).val = (f b).val
  exact partialRelabel_label X f y ⟨a.val, hD a.property⟩ ha b rfl

end Labelled.LabelledVFObject

namespace KLabelledVF

variable {e e' : ℕ} {L C : Labels e} {L' : Labels e'}

/-- Keep the part over a definable subset of the labels and transport its labels by a definable map. -/
def partialRelabel (f : GammaGroundMap C L') : KLabelledVF L →+ KLabelledVF L' :=
  lift (fun X => cls (X.partialRelabel f))
    (fun g => cls_iso (LabelledVFObject.partialRelabel_iso g f))
    (fun X D hD => by
      let Y := X.partialRelabel f
      let E := D.inter Y.A.domain
      have hE : E.carrier ⊆ Y.A.domain.carrier := Set.inter_subset_right
      calc
        cls Y = cls (Y.restrict E hE) + cls (Y.restrict (Y.A.domain.sdiff E) (fun _ h => h.1)) :=
          cls_scissor Y E hE
        _ = _ := by
          congr 1
          · exact (LabelledVFObject.partialRelabel_restrict_cls X f D hD E hE rfl).symm
          · symm
            apply LabelledVFObject.partialRelabel_restrict_cls
            ext a
            change (a ∈ Y.A.domain.carrier ∧ ¬ (a ∈ D.carrier ∧ a ∈ Y.A.domain.carrier)) ↔
              (a ∈ X.A.domain.carrier ∧ a ∉ D.carrier) ∧ a ∈ Y.A.domain.carrier
            exact ⟨fun ⟨ha, hna⟩ => ⟨⟨X.h.preimage_subset C ha, fun hd => hna ⟨hd, ha⟩⟩, ha⟩,
              fun ⟨⟨_, hna⟩, ha⟩ => ⟨ha, fun h => hna h.1⟩⟩)
    (by
      apply cls_eq_zero_of_carrier_empty
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨x, _, _⟩
      exact x.property)

/-- Partial relabelling of a class is given by restricting and relabelling its representative. -/
@[simp] theorem partialRelabel_cls (f : GammaGroundMap C L') (X : LabelledVFObject L) :
    partialRelabel f (cls X) = cls (X.partialRelabel f) :=
  lift_cls _ _ _ _ X

end KLabelledVF

namespace KLabelledVF

variable {e e' : ℕ} {C I : Set (labelSpace e).scheme} {D : Set (labelSpace e').scheme}
  (hC : IsConstructible C) (hI : IsConstructible I) (hCI : C ⊆ I)
  (hIT : I ⊆ torusLocus e) (hD : IsConstructible D) (hDT : D ⊆ torusLocus e')
  (f : PiecewiseMorphism (labelSpace e) (labelSpace e') C) (hf : ∀ x : C, f.pointMap x ∈ D)

/-- Transfer classes on a constructible part of the source labels to a target label locus. -/
def transfer : KLabelledVF (resPoints I hI hIT).toGammaGroundDefSet →+
    KLabelledVF (resPoints D hD hDT).toGammaGroundDefSet :=
  partialRelabel (resMap hC (hCI.trans hIT) hD hDT f hf)

/-- A transfer discards points outside the source locus and relabels the remaining points. -/
@[simp] theorem transfer_cls (X : LabelledVFObject (resPoints I hI hIT).toGammaGroundDefSet) :
    transfer hC hI hCI hIT hD hDT f hf (cls X) =
      cls (X.partialRelabel (resMap hC (hCI.trans hIT) hD hDT f hf)) :=
  partialRelabel_cls _ X

end KLabelledVF

namespace ResidueChart

variable {S T : Object} (g : PiecewiseMorphism S T Set.univ) (c : ResidueChart S)
  (d : ResidueChart T) (j : c.pres.index) (k : d.pres.index)

/-- The definable source labels for transfer from one chart piece to another. -/
def relabelDomain : ResidueLabels (c.dim j) :=
  resPoints (relabelLocus g c d j k) (relabelLocus_constructible g c d j k)
    ((relabelLocus_subset g c d j k).trans (c.image_subset_torusLocus j))

/-- The definable map on residue labels of a transfer between chart pieces. -/
def relabelLabels : GammaGroundMap (relabelDomain g c d j k).toGammaGroundDefSet
    (d.labels k).toGammaGroundDefSet :=
  resMap (relabelLocus_constructible g c d j k)
    ((relabelLocus_subset g c d j k).trans (c.image_subset_torusLocus j))
    (d.image_constructible k) (d.image_subset_torusLocus k)
    (relabelMap g c d j k) (relabelMap_mem g c d j k)

end ResidueChart

namespace KVF

variable {S T : Object} (g : PiecewiseMorphism S T Set.univ) (c : ResidueChart S)
  (d : ResidueChart T)

/-- Transfer classes from one source chart piece to one target chart piece. -/
def relabelEntry (j : c.pres.index) (k : d.pres.index) :
    KLabelledVF (c.labels j).toGammaGroundDefSet →+ KLabelledVF (d.labels k).toGammaGroundDefSet :=
  KLabelledVF.partialRelabel (ResidueChart.relabelLabels g c d j k)

/-- An entry of piecewise relabelling applied to an object class. -/
@[simp] theorem relabelEntry_cls (j : c.pres.index) (k : d.pres.index)
    (X : LabelledVFObject (c.labels j).toGammaGroundDefSet) :
    relabelEntry g c d j k (KLabelledVF.cls X) =
      KLabelledVF.cls (X.partialRelabel (ResidueChart.relabelLabels g c d j k)) :=
  KLabelledVF.partialRelabel_cls _ X

/-- Push labels forward piecewise and add the classes landing on each target chart piece. -/
def relabelPiecewise : KVF S c →+ KVF T d where
  toFun x k := ∑ j, relabelEntry g c d j k (x j)
  map_zero' := by
    funext k
    simp
  map_add' x y := by
    funext k
    change (∑ j, relabelEntry g c d j k (x j + y j)) =
      (∑ j, relabelEntry g c d j k (x j)) + (∑ j, relabelEntry g c d j k (y j))
    simp only [map_add, Finset.sum_add_distrib]

/-- Each target value is the sum of the transfers from all source pieces. -/
theorem relabelPiecewise_apply (x : KVF S c) (k : d.pres.index) :
    relabelPiecewise g c d x k = ∑ j, relabelEntry g c d j k (x j) := rfl

/-- Piecewise relabelling on an object class sums the classes of the restricted representatives. -/
theorem relabelPiecewise_cls (X : SVF S c) (k : d.pres.index) :
    relabelPiecewise g c d (cls X) k =
      ∑ j, KLabelledVF.cls ((X.piece j).partialRelabel (ResidueChart.relabelLabels g c d j k)) := by
  simp only [relabelPiecewise_apply, cls, relabelEntry_cls]

/-- Push labels forward along a morphism of base varieties. -/
def relabel (f : Morphism S T) (c : ResidueChart S) (d : ResidueChart T) : KVF S c →+ KVF T d :=
  relabelPiecewise (PiecewiseMorphism.ofMorphism f) c d

/-- Piecewise relabelling for a presentation of a morphism gives ordinary relabelling. -/
@[simp] theorem relabelPiecewise_ofMorphism (f : Morphism S T) :
    relabelPiecewise (PiecewiseMorphism.ofMorphism f) c d = relabel f c d := rfl

/-- Relabelling an object class transfers its representatives to every target chart piece. -/
theorem relabel_cls (f : Morphism S T) (X : SVF S c) (k : d.pres.index) :
    relabel f c d (cls X) k =
      ∑ j, KLabelledVF.cls ((X.piece j).partialRelabel
        (ResidueChart.relabelLabels (PiecewiseMorphism.ofMorphism f) c d j k)) :=
  relabelPiecewise_cls _ c d X k

end KVF

section RelabelFunctoriality

open private ambientRV_eq_of_complex_trace residueGraphLocus_exists from MotivicDualitySection2.ResiduePoints

local instance baseClassesCarrierStructure : LRV.Structure Carrier := canonicalInterpret

private abbrev labelTrace {e : ℕ} (x : Fin e → ℂ) : Fin e → RV0U :=
  elementaryRVMap ambient.e ∘ (rvTag ∘ residueLift ∘ x)

private theorem labelTrace_append {e e' : ℕ} (x : Fin e → ℂ) (y : Fin e' → ℂ) :
    Fin.append (labelTrace x) (labelTrace y) = labelTrace (Fin.append x y) := by
  funext i
  induction i using Fin.addCases <;> simp only [Function.comp_apply, Fin.append_left, Fin.append_right]

private theorem residue_eq_trace {e : ℕ} (A B : ResidueLabels e)
    (h : ∀ x : Fin e → ℂ, labelTrace x ∈ A.carrier ↔ labelTrace x ∈ B.carrier) :
    A.carrier = B.carrier :=
  ambientRV_eq_of_complex_trace A.toGammaGroundDefSet B.toGammaGroundDefSet A.value_one B.value_one h

private theorem residue_le_trace {e : ℕ} (A B : ResidueLabels e)
    (h : ∀ x : Fin e → ℂ, labelTrace x ∈ A.carrier → labelTrace x ∈ B.carrier) :
    A.carrier ⊆ B.carrier := by
  let D : ResidueLabels e :=
    ⟨A.toGammaGroundDefSet.inter B.toGammaGroundDefSet, fun r hr => A.value_one r hr.1⟩
  have he : D.carrier = A.carrier := residue_eq_trace D A fun x =>
    ⟨fun hx => hx.1, fun hx => ⟨hx, h x hx⟩⟩
  rw [← he]
  exact Set.inter_subset_right

private theorem residue_empty_trace {e : ℕ} (A : ResidueLabels e)
    (h : ∀ x : Fin e → ℂ, labelTrace x ∉ A.carrier) : A.carrier = ∅ := by
  let D : ResidueLabels e := ⟨GammaGroundDefSet.empty ambient.hc S_base
    (rawRVSpace (M := 𝕌) e), fun _ h => h.elim⟩
  exact residue_eq_trace A D fun x => iff_of_false (h x) id

private theorem residue_disjoint_trace {e : ℕ} (A B : ResidueLabels e)
    (h : ∀ x : Fin e → ℂ, labelTrace x ∈ A.carrier → labelTrace x ∉ B.carrier) :
    Disjoint A.carrier B.carrier := by
  rw [Set.disjoint_iff_inter_eq_empty]
  let D : ResidueLabels e :=
    ⟨A.toGammaGroundDefSet.inter B.toGammaGroundDefSet, fun r hr => A.value_one r hr.1⟩
  exact residue_empty_trace D fun x hx => h x hx.1 hx.2

private theorem residue_maps_eq_trace {e e' : ℕ} {A : ResidueLabels e}
    {B : Labels e'} (f g : GammaGroundMap A.toGammaGroundDefSet B)
    (h : ∀ (x : Fin e → ℂ) (hx : labelTrace x ∈ A.carrier), f ⟨labelTrace x, hx⟩ = g ⟨labelTrace x, hx⟩) :
    ∀ a : A.toGammaGroundDefSet, f a = g a := by
  let D : ResidueLabels e :=
    ⟨f.equalizer g, fun r hr => A.value_one r (f.equalizer_subset g hr)⟩
  have hs : A.carrier ⊆ D.carrier := residue_le_trace A D fun x hx =>
    ⟨⟨labelTrace x, hx⟩, rfl, congrArg Subtype.val (h x hx)⟩
  intro a
  obtain ⟨u, hu, hv⟩ := hs a.property
  have he : u = a := Subtype.ext hu
  exact Subtype.ext (he ▸ hv)

namespace ResidueChart

variable {S T : Object} (g : PiecewiseMorphism S T Set.univ) (c : ResidueChart S)
  (d : ResidueChart T) (j : c.pres.index) (k : d.pres.index)

private theorem mem_relabelDomain_trace (a : Fin (c.dim j) → ℂ) :
    labelTrace a ∈ (relabelDomain g c d j k).carrier ↔
      complexTupleSpectrumPoint a ∈ relabelLocus g c d j k :=
  mem_resPoints_trace _ _ _ a

private theorem relabelLabels_trace_graph (a : Fin (c.dim j) → ℂ) (b : Fin (d.dim k) → ℂ)
    (ha : labelTrace a ∈ (relabelDomain g c d j k).carrier) :
    (relabelLabels g c d j k ⟨labelTrace a, ha⟩).val = labelTrace b ↔
      ∃ ha' : complexTupleSpectrumPoint a ∈ relabelLocus g c d j k,
        (relabelMap g c d j k).pointMap ⟨complexTupleSpectrumPoint a, ha'⟩ = complexTupleSpectrumPoint b := by
  change (resMap _ _ _ _ (relabelMap g c d j k) _ ⟨labelTrace a, ha⟩).val = _ ↔ _
  rw [resMap_graph_iff, labelTrace_append]
  exact (mem_resPoints_trace _ _ _ (Fin.append a b)).trans (residueGraphLocus_iff _ a b)

private theorem relabelLabels_trace_exists (a : Fin (c.dim j) → ℂ)
    (ha : labelTrace a ∈ (relabelDomain g c d j k).carrier) :
    ∃ b : Fin (d.dim k) → ℂ, (relabelLabels g c d j k ⟨labelTrace a, ha⟩).val = labelTrace b := by
  obtain ⟨b, hb⟩ := residueGraphLocus_exists (relabelMap g c d j k) a
    ((mem_relabelDomain_trace g c d j k a).mp ha)
  exact ⟨b, (relabelLabels_trace_graph g c d j k a b ha).mpr
    ((residueGraphLocus_iff _ _ _).mp hb)⟩

private theorem relabelLabels_trace_iff (a : Fin (c.dim j) → ℂ) (b : Fin (d.dim k) → ℂ) :
    (∃ ha : labelTrace a ∈ (relabelDomain g c d j k).carrier,
      (relabelLabels g c d j k ⟨labelTrace a, ha⟩).val = labelTrace b) ↔
      ∃ (x : (c.pres.piece j).scheme) (y : (d.pres.piece k).scheme),
        (c.emb j).hom x = complexTupleSpectrumPoint a ∧
        (d.emb k).hom y = complexTupleSpectrumPoint b ∧
        g.pointMap ⟨(c.pres.inclusion j).hom x, Set.mem_univ _⟩ = (d.pres.inclusion k).hom y := by
  rw [← relabelMap_graph]
  exact ⟨fun ⟨ha, h⟩ => (relabelLabels_trace_graph g c d j k a b ha).mp h,
    fun ⟨ha, h⟩ => ⟨(mem_relabelDomain_trace g c d j k a).mpr ha,
      (relabelLabels_trace_graph g c d j k a b ((mem_relabelDomain_trace g c d j k a).mpr ha)).mpr
        ⟨ha, h⟩⟩⟩

end ResidueChart

namespace ResidueChart

variable {S : Object} (c : ResidueChart S) (j k : c.pres.index)

private theorem relabelLocus_id_same :
    relabelLocus (.ofMorphism (.id S)) c c j j = c.image j := by
  refine Set.Subset.antisymm (relabelLocus_subset _ c c j j) ?_
  rintro a ⟨x, rfl⟩
  obtain ⟨ha, _⟩ := (relabelMap_graph (.ofMorphism (.id S)) c c j j ((c.emb j).hom x) ((c.emb j).hom x)).mpr
    ⟨x, x, rfl, rfl, by simp [PiecewiseMorphism.pointMap_ofMorphism, Morphism.id]⟩
  exact ha

private theorem relabelLocus_id_ne (h : j ≠ k) :
    relabelLocus (.ofMorphism (.id S)) c c j k = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  let m := relabelMap (.ofMorphism (.id S)) c c j k
  obtain ⟨x, y, _, _, hm⟩ :=
    (relabelMap_graph (.ofMorphism (.id S)) c c j k a (m.pointMap ⟨a, ha⟩)).mp ⟨ha, rfl⟩
  obtain ⟨_, _, huniq⟩ := (c.pres.partition ((c.pres.inclusion j).hom x)).mp (Set.mem_univ _)
  have he : (c.pres.inclusion j).hom x = (c.pres.inclusion k).hom y := by
    simpa [PiecewiseMorphism.pointMap_ofMorphism, Morphism.id] using hm
  exact h ((huniq j (Set.mem_range_self _)).trans (huniq k ⟨y, he.symm⟩).symm)

private theorem relabelDomain_id_same :
    (relabelDomain (.ofMorphism (.id S)) c c j j).carrier = (c.labels j).carrier := by
  apply residue_eq_trace
  intro x
  rw [mem_relabelDomain_trace]
  rw [relabelLocus_id_same]
  exact (mem_resPoints_trace (c.image j) _ _ x).symm

private theorem relabelDomain_id_ne (h : j ≠ k) :
    (relabelDomain (.ofMorphism (.id S)) c c j k).carrier = ∅ :=
  residue_empty_trace _ fun x hx => by
    have h' := (mem_relabelDomain_trace _ c c j k x).mp hx
    rw [relabelLocus_id_ne c j k h] at h'
    exact h'

private theorem relabelLabels_id (x : (relabelDomain (.ofMorphism (.id S)) c c j j).toGammaGroundDefSet) :
    (relabelLabels (.ofMorphism (.id S)) c c j j x).val = x.val := by
  let g := PiecewiseMorphism.ofMorphism (Morphism.id S)
  have h := residue_maps_eq_trace (relabelLabels g c c j j)
    (GammaGroundMap.inclusion (relabelDomain_id_same c j).le) ?_ x
  · exact congrArg Subtype.val h
  · intro a ha
    apply Subtype.ext
    change (relabelLabels g c c j j ⟨labelTrace a, ha⟩).val = labelTrace a
    apply (relabelLabels_trace_graph g c c j j a a ha).mpr
    apply (relabelMap_graph g c c j j _ _).mpr
    have ha' := (mem_relabelDomain_trace g c c j j a).mp ha
    rw [relabelLocus_id_same c j] at ha'
    obtain ⟨z, hz⟩ := ha'
    exact ⟨z, z, hz, hz, by simp [g, PiecewiseMorphism.pointMap_ofMorphism, Morphism.id]⟩

end ResidueChart

namespace KVF

variable {S : Object} (c : ResidueChart S) (j k : c.pres.index)

/-- Relabelling by the identity keeps the class on its original piece. -/
theorem relabelEntry_id_same (x : KLabelledVF (c.labels j).toGammaGroundDefSet) :
    relabelEntry (.ofMorphism (.id S)) c c j j x = x := by
  have he : relabelEntry (.ofMorphism (.id S)) c c j j = AddMonoidHom.id _ := by
    apply KLabelledVF.hom_ext
    intro X
    rw [relabelEntry_cls]
    change _ = KLabelledVF.cls X
    let f := ResidueChart.relabelLabels (.ofMorphism (.id S)) c c j j
    change KLabelledVF.cls (X.partialRelabel f) = KLabelledVF.cls X
    have hd : (X.partialRelabel f).A.domain.carrier = X.A.domain.carrier := by
      rw [LabelledVFObject.partialRelabel_carrier]
      refine Set.Subset.antisymm (X.h.preimage_subset _) ?_
      intro a ha
      exact ⟨⟨a, ha⟩, rfl, (ResidueChart.relabelDomain_id_same c j).symm ▸ (X.h ⟨a, ha⟩).property⟩
    apply KLabelledVF.cls_iso
    refine ⟨GammaGroundBijection.ofCarrierEq hd, ?_⟩
    intro z
    let a : X.A.domain := ⟨z.val, hd.le z.property⟩
    let b := X.h a
    let b' : (ResidueChart.relabelDomain (.ofMorphism (.id S)) c c j j).toGammaGroundDefSet :=
      ⟨b.val, (ResidueChart.relabelDomain_id_same c j).symm ▸ b.property⟩
    apply Subtype.ext
    change b.val = ((X.partialRelabel f).h z).val
    rw [LabelledVFObject.partialRelabel_label X f z a rfl b' rfl]
    exact (ResidueChart.relabelLabels_id c j b').symm
  exact DFunLike.congr_fun he x

/-- Relabelling by the identity contributes zero to every other piece. -/
theorem relabelEntry_id_ne (h : j ≠ k) (x : KLabelledVF (c.labels j).toGammaGroundDefSet) :
    relabelEntry (.ofMorphism (.id S)) c c j k x = 0 := by
  have he : relabelEntry (.ofMorphism (.id S)) c c j k = 0 := by
    apply KLabelledVF.hom_ext
    intro X
    rw [relabelEntry_cls, AddMonoidHom.zero_apply]
    apply KLabelledVF.cls_eq_zero_of_carrier_empty
    rw [LabelledVFObject.partialRelabel_carrier]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro a ⟨z, _, hz⟩
    rw [ResidueChart.relabelDomain_id_ne c j k h] at hz
    exact hz
  exact DFunLike.congr_fun he x

end KVF

namespace ResidueChart

variable {S T U : Object} (f : Morphism S T) (g : Morphism T U) (c : ResidueChart S)
  (d : ResidueChart T) (e : ResidueChart U) (j : c.pres.index) (k : d.pres.index) (l : e.pres.index)

private abbrev firstMap := relabelLabels (.ofMorphism f) c d j k
private abbrev nextMap := relabelLabels (.ofMorphism g) d e k l
private abbrev directMap := relabelLabels (.ofMorphism (g.comp f)) c e j l

private def compDomain : ResidueLabels (c.dim j) :=
  ⟨(firstMap f c d j k).preimage (relabelDomain (.ofMorphism g) d e k l).toGammaGroundDefSet,
    fun x hx => (relabelDomain (.ofMorphism f) c d j k).value_one x
      ((firstMap f c d j k).preimage_subset _ hx)⟩

private def compToMiddle :
    GammaGroundMap (compDomain f g c d e j k l).toGammaGroundDefSet
      (relabelDomain (.ofMorphism g) d e k l).toGammaGroundDefSet :=
  ((firstMap f c d j k).restrict ((firstMap f c d j k).preimage_subset _)).corestrict (fun a => by
    obtain ⟨x, hx, hm⟩ := a.property
    have he : (⟨a.val, (firstMap f c d j k).preimage_subset _ a.property⟩ :
        (relabelDomain (.ofMorphism f) c d j k).toGammaGroundDefSet) = x :=
      Subtype.ext hx.symm
    change (firstMap f c d j k ⟨a.val, _⟩).val ∈ (relabelDomain (.ofMorphism g) d e k l).carrier
    rw [he]
    exact hm)

private abbrev compMap :=
  (nextMap g d e k l).comp (compToMiddle f g c d e j k l)

private theorem compGraphScheme (a : Fin (c.dim j) → ℂ) (b : Fin (e.dim l) → ℂ) :
    (∃ ha : labelTrace a ∈ (compDomain f g c d e j k l).carrier,
      (compMap f g c d e j k l ⟨labelTrace a, ha⟩).val = labelTrace b) ↔
    ∃ (x : (c.pres.piece j).scheme) (y : (d.pres.piece k).scheme) (z : (e.pres.piece l).scheme),
      (c.emb j).hom x = complexTupleSpectrumPoint a ∧ (e.emb l).hom z = complexTupleSpectrumPoint b ∧
      f.hom ((c.pres.inclusion j).hom x) = (d.pres.inclusion k).hom y ∧
      g.hom ((d.pres.inclusion k).hom y) = (e.pres.inclusion l).hom z := by
  constructor
  · rintro ⟨ha, hb⟩
    let F := PiecewiseMorphism.ofMorphism f
    let G := PiecewiseMorphism.ofMorphism g
    let ha' := (firstMap f c d j k).preimage_subset _ ha
    obtain ⟨r, hr⟩ := relabelLabels_trace_exists F c d j k a ha'
    have hm : (compToMiddle f g c d e j k l ⟨labelTrace a, ha⟩).val = labelTrace r := hr
    have hmid : labelTrace r ∈ (relabelDomain G d e k l).carrier :=
      hm ▸ (compToMiddle f g c d e j k l ⟨labelTrace a, ha⟩).property
    have hme : compToMiddle f g c d e j k l ⟨labelTrace a, ha⟩ = ⟨labelTrace r, hmid⟩ :=
      Subtype.ext hm
    have hb' : (nextMap g d e k l ⟨labelTrace r, hmid⟩).val = labelTrace b := by
      rw [← hme]
      exact hb
    obtain ⟨x, y, hx, hy, hxy⟩ := (relabelLabels_trace_iff F c d j k a r).mp ⟨ha', hr⟩
    obtain ⟨y', z, hy', hz, hyz⟩ := (relabelLabels_trace_iff G d e k l r b).mp ⟨hmid, hb'⟩
    let := d.emb_immersion k
    have he : y' = y := (d.emb k).hom.isEmbedding.injective (hy'.trans hy.symm)
    subst y'
    exact ⟨x, y, z, hx, hz, (PiecewiseMorphism.pointMap_ofMorphism f _).symm.trans hxy,
      (PiecewiseMorphism.pointMap_ofMorphism g _).symm.trans hyz⟩
  · rintro ⟨x, y, z, hx, hz, hxy, hyz⟩
    let F := PiecewiseMorphism.ofMorphism f
    let G := PiecewiseMorphism.ofMorphism g
    have hL : complexTupleSpectrumPoint a ∈ relabelLocus F c d j k := by
      obtain ⟨p, v, hv, _⟩ := relabel_lift F c d j k x y
        ((PiecewiseMorphism.pointMap_ofMorphism f _).trans hxy)
      refine Set.mem_iUnion.mpr ⟨p, v, ?_⟩
      change (c.emb j).hom ((relabelToSource F c d j k p).hom v) = complexTupleSpectrumPoint a
      rw [hv, hx]
    have ha := (mem_relabelDomain_trace F c d j k a).mpr hL
    obtain ⟨r, hr⟩ := relabelLabels_trace_exists F c d j k a ha
    obtain ⟨x', y', hx', hy', hxy'⟩ := (relabelLabels_trace_iff F c d j k a r).mp ⟨ha, hr⟩
    let := c.emb_immersion j
    have hxx : x' = x := (c.emb j).hom.isEmbedding.injective (hx'.trans hx.symm)
    subst x'
    let := d.pres.immersion k
    have hyy : y' = y := (d.pres.inclusion k).hom.isEmbedding.injective
      (hxy'.symm.trans ((PiecewiseMorphism.pointMap_ofMorphism f _).trans hxy))
    subst y'
    obtain ⟨hm, hmap⟩ := (relabelLabels_trace_iff G d e k l r b).mpr
      ⟨y, z, hy', hz, (PiecewiseMorphism.pointMap_ofMorphism g _).trans hyz⟩
    have hdom : labelTrace a ∈ (compDomain f g c d e j k l).carrier :=
      ⟨⟨labelTrace a, ha⟩, rfl, hr.symm ▸ hm⟩
    refine ⟨hdom, ?_⟩
    have he : compToMiddle f g c d e j k l ⟨labelTrace a, hdom⟩ = ⟨labelTrace r, hm⟩ :=
      Subtype.ext hr
    change (nextMap g d e k l (compToMiddle f g c d e j k l ⟨labelTrace a, hdom⟩)).val = _
    rwa [he]

private theorem compDomain_cover_trace (a : Fin (c.dim j) → ℂ) :
    labelTrace a ∈ (relabelDomain (.ofMorphism (g.comp f)) c e j l).carrier ↔
      ∃ k, labelTrace a ∈ (compDomain f g c d e j k l).carrier := by
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := relabelLabels_trace_exists (.ofMorphism (g.comp f)) c e j l a ha
    obtain ⟨x, z, hx, hz, h⟩ := (relabelLabels_trace_iff (.ofMorphism (g.comp f)) c e j l a b).mp ⟨ha, hb⟩
    obtain ⟨k, ⟨y, hy⟩, _⟩ := (d.pres.partition _).mp (Set.mem_univ (f.hom ((c.pres.inclusion j).hom x)))
    have h' : g.hom ((d.pres.inclusion k).hom y) = (e.pres.inclusion l).hom z :=
      (congrArg g.hom hy).trans ((PiecewiseMorphism.pointMap_ofMorphism (g.comp f) _).symm.trans h)
    obtain ⟨hm, _⟩ := (compGraphScheme f g c d e j k l a b).mpr ⟨x, y, z, hx, hz, hy.symm, h'⟩
    exact ⟨k, hm⟩
  · rintro ⟨k, ha⟩
    let hm := compToMiddle f g c d e j k l ⟨labelTrace a, ha⟩
    have hf : labelTrace a ∈ (relabelDomain (.ofMorphism f) c d j k).carrier :=
      (firstMap f c d j k).preimage_subset _ ha
    obtain ⟨r, hr⟩ := relabelLabels_trace_exists (.ofMorphism f) c d j k a hf
    have hr' : hm.val = labelTrace r := hr
    have hmem := hr' ▸ hm.property
    obtain ⟨b, hb⟩ := relabelLabels_trace_exists (.ofMorphism g) d e k l r hmem
    have he : hm = ⟨labelTrace r, hmem⟩ := Subtype.ext hr'
    have hb' : (compMap f g c d e j k l ⟨labelTrace a, ha⟩).val = labelTrace b := by
      change (nextMap g d e k l hm).val = _
      rwa [he]
    obtain ⟨x, y, z, hx, hz, hxy, hyz⟩ := (compGraphScheme f g c d e j k l a b).mp ⟨ha, hb'⟩
    obtain ⟨ha', _⟩ := (relabelLabels_trace_iff (.ofMorphism (g.comp f)) c e j l a b).mpr
      ⟨x, z, hx, hz, (PiecewiseMorphism.pointMap_ofMorphism (g.comp f) _).trans
        ((congrArg g.hom hxy).trans hyz)⟩
    exact ha'

private theorem compDomain_subset :
    (compDomain f g c d e j k l).carrier ⊆ (relabelDomain (.ofMorphism (g.comp f)) c e j l).carrier :=
  residue_le_trace _ _ fun a ha => (compDomain_cover_trace f g c d e j l a).mpr ⟨k, ha⟩

private theorem compDomain_pairwise :
    Pairwise fun k k' => Disjoint (compDomain f g c d e j k l).carrier (compDomain f g c d e j k' l).carrier := by
  intro k k' hkk
  apply residue_disjoint_trace
  intro a ha ha'
  have hf : labelTrace a ∈ (relabelDomain (.ofMorphism f) c d j k).carrier :=
    (firstMap f c d j k).preimage_subset _ ha
  have hf' : labelTrace a ∈ (relabelDomain (.ofMorphism f) c d j k').carrier :=
    (firstMap f c d j k').preimage_subset _ ha'
  obtain ⟨r, hr⟩ := relabelLabels_trace_exists (.ofMorphism f) c d j k a hf
  obtain ⟨r', hr'⟩ := relabelLabels_trace_exists (.ofMorphism f) c d j k' a hf'
  obtain ⟨x, y, hx, _, hxy⟩ := (relabelLabels_trace_iff (.ofMorphism f) c d j k a r).mp ⟨hf, hr⟩
  obtain ⟨x', y', hx', _, hxy'⟩ := (relabelLabels_trace_iff (.ofMorphism f) c d j k' a r').mp ⟨hf', hr'⟩
  let := c.emb_immersion j
  have hxx : x' = x := (c.emb j).hom.isEmbedding.injective (hx'.trans hx.symm)
  subst x'
  let t := (PiecewiseMorphism.ofMorphism f).pointMap ⟨(c.pres.inclusion j).hom x, Set.mem_univ _⟩
  obtain ⟨_, _, hu⟩ := (d.pres.partition t).mp (Set.mem_univ t)
  exact hkk ((hu k ⟨y, hxy.symm⟩).trans (hu k' ⟨y', hxy'.symm⟩).symm)

private theorem compDomain_cover :
    (⋃ k, (compDomain f g c d e j k l).carrier) = (relabelDomain (.ofMorphism (g.comp f)) c e j l).carrier := by
  let E (k : d.pres.index) := compDomain f g c d e j k l
  let D : ResidueLabels (c.dim j) :=
    ⟨⟨⋃ k, (E k).carrier, GammaGroundDefinable.iUnion (fun k => (E k).definable)⟩, fun a ha => by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ha
      exact (E k).value_one a hk⟩
  exact residue_eq_trace D _ fun a => (Set.mem_iUnion.trans (compDomain_cover_trace f g c d e j l a).symm)

private theorem compMap_agrees (a : (compDomain f g c d e j k l).toGammaGroundDefSet) :
    compMap f g c d e j k l a =
      directMap f g c e j l ⟨a.val, compDomain_subset f g c d e j k l a.property⟩ := by
  apply residue_maps_eq_trace (compMap f g c d e j k l)
    ((directMap f g c e j l).restrict (compDomain_subset f g c d e j k l)) ?_ a
  intro x hx
  let ha := compDomain_subset f g c d e j k l hx
  obtain ⟨b, hb⟩ := relabelLabels_trace_exists (.ofMorphism (g.comp f)) c e j l x ha
  obtain ⟨u, w, hu, hw, h⟩ := (relabelLabels_trace_iff (.ofMorphism (g.comp f)) c e j l x b).mp ⟨ha, hb⟩
  have hfirst : labelTrace x ∈ (relabelDomain (.ofMorphism f) c d j k).carrier :=
    (firstMap f c d j k).preimage_subset _ hx
  obtain ⟨r, hr⟩ := relabelLabels_trace_exists (.ofMorphism f) c d j k x hfirst
  obtain ⟨u', v, hu', _, huv⟩ := (relabelLabels_trace_iff (.ofMorphism f) c d j k x r).mp ⟨hfirst, hr⟩
  let := c.emb_immersion j
  have he : u' = u := (c.emb j).hom.isEmbedding.injective (hu'.trans hu.symm)
  subst u'
  have hgv : g.hom ((d.pres.inclusion k).hom v) = (e.pres.inclusion l).hom w :=
    (congrArg g.hom (huv.symm.trans (PiecewiseMorphism.pointMap_ofMorphism f _))).trans
      ((PiecewiseMorphism.pointMap_ofMorphism (g.comp f) _).symm.trans h)
  obtain ⟨hx', hb'⟩ := (compGraphScheme f g c d e j k l x b).mpr
    ⟨u, v, w, hu, hw, (PiecewiseMorphism.pointMap_ofMorphism f _).symm.trans huv, hgv⟩
  exact Subtype.ext (hb'.trans hb.symm)

end ResidueChart

namespace Labelled.LabelledVFObject

variable {e e' e'' : ℕ} {L C : Labels e} {L' D : Labels e'} {L'' : Labels e''}

/-- Composing partial relabellings keeps exactly the preimage of the second label domain. -/
private theorem partialRelabel_comp_cls (X : LabelledVFObject L) (f : GammaGroundMap C L')
    (g : GammaGroundMap D L'') (u : GammaGroundMap (f.preimage D) D)
    (hu : ∀ a, (u a).val = (f ⟨a.val, f.preimage_subset D a.property⟩).val) :
    KLabelledVF.cls ((X.partialRelabel f).partialRelabel g) =
      KLabelledVF.cls (X.partialRelabel (g.comp u)) := by
  have hc : ((X.partialRelabel f).partialRelabel g).A.domain.carrier =
      (X.partialRelabel (g.comp u)).A.domain.carrier := by
    rw [partialRelabel_carrier, partialRelabel_carrier]
    ext p
    constructor
    · rintro ⟨y, hy, hD⟩
      obtain ⟨x, hx, hC⟩ := (show y.val ∈ (X.h.preimage C).carrier from y.property)
      let a : C := ⟨(X.h x).val, hC⟩
      have hfa := partialRelabel_label X f y x hx a rfl
      exact ⟨x, hx.trans hy, a, rfl, hfa ▸ hD⟩
    · rintro ⟨x, rfl, a, ha, hD⟩
      let y : (X.partialRelabel f).A.domain := ⟨x.val, ⟨x, rfl, ha ▸ a.property⟩⟩
      have hfa := partialRelabel_label X f y x rfl a ha
      exact ⟨y, rfl, hfa.symm ▸ hD⟩
  apply KLabelledVF.cls_iso
  refine ⟨GammaGroundBijection.ofCarrierEq hc, ?_⟩
  intro z
  let w := (GammaGroundBijection.ofCarrierEq hc).map z
  obtain ⟨y, hy, hD⟩ := (show z.val ∈ ((X.partialRelabel f).h.preimage D).carrier from z.property)
  obtain ⟨x, hx, hC⟩ := (show y.val ∈ (X.h.preimage C).carrier from y.property)
  let a : C := ⟨(X.h x).val, hC⟩
  let b : D := ⟨((X.partialRelabel f).h y).val, hD⟩
  have hfa := partialRelabel_label X f y x hx a rfl
  let q : f.preimage D := ⟨(X.h x).val, ⟨a, rfl, hfa ▸ hD⟩⟩
  change (X.partialRelabel (g.comp u)).h w = ((X.partialRelabel f).partialRelabel g).h z
  apply Subtype.ext
  rw [partialRelabel_label (X.partialRelabel f) g z y hy b rfl,
    partialRelabel_label X (g.comp u) w x (hx.trans hy) q rfl]
  change (g (u q)).val = (g b).val
  exact congrArg (fun t : D => (g t).val) (Subtype.ext ((hu q).trans hfa.symm))

end Labelled.LabelledVFObject

namespace KVF

open ResidueChart

variable {S T U : Object} (f : Morphism S T) (g : Morphism T U) (c : ResidueChart S)
  (d : ResidueChart T) (e : ResidueChart U) (j : c.pres.index) (l : e.pres.index)

private theorem relabelEntry_comp_cls (X : LabelledVFObject (c.labels j).toGammaGroundDefSet) :
    relabelEntry (.ofMorphism (g.comp f)) c e j l (KLabelledVF.cls X) =
      ∑ k, relabelEntry (.ofMorphism g) d e k l
        (relabelEntry (.ofMorphism f) c d j k (KLabelledVF.cls X)) := by
  simp only [relabelEntry_cls]
  let H := directMap f g c e j l
  let Y := X.partialRelabel H
  let D (k : d.pres.index) := X.h.preimage (compDomain f g c d e j k l).toGammaGroundDefSet
  have hs (k : d.pres.index) : (D k).carrier ⊆ Y.A.domain.carrier := by
    rintro a ⟨x, hx, h⟩
    exact ⟨x, hx, compDomain_subset f g c d e j k l h⟩
  have hd : Pairwise fun k k' => Disjoint (D k).carrier (D k').carrier := by
    intro k k' hk
    apply Set.disjoint_left.mpr
    rintro a ⟨x, hx, h⟩ ⟨x', hx', h'⟩
    have he : x' = x := Subtype.ext (hx'.trans hx.symm)
    subst x'
    exact Set.disjoint_left.mp (compDomain_pairwise f g c d e j l hk) h h'
  have hc : (⋃ k, (D k).carrier) = Y.A.domain.carrier := by
    refine Set.Subset.antisymm (Set.iUnion_subset hs) ?_
    rintro a ⟨x, hx, h⟩
    have hm : (X.h x).val ∈ ⋃ k, (compDomain f g c d e j k l).carrier :=
      (compDomain_cover f g c d e j l).symm ▸ h
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hm
    exact Set.mem_iUnion.mpr ⟨k, x, hx, hk⟩
  change KLabelledVF.cls Y = _
  calc
    KLabelledVF.cls Y = ∑ k, KLabelledVF.cls (Y.restrict (D k) (hs k)) :=
      KLabelledVF.cls_partition Y D hs hd hc
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      let F := firstMap f c d j k
      let G := nextMap g d e k l
      let M := compToMiddle f g c d e j k l
      let I := compMap f g c d e j k l
      have he : KLabelledVF.cls (Y.restrict (D k) (hs k)) = KLabelledVF.cls (X.partialRelabel I) := by
        apply KLabelledVF.cls_iso
        refine ⟨GammaGroundBijection.ofCarrierEq rfl, ?_⟩
        intro z
        obtain ⟨x, hx, h⟩ := (show z.val ∈ (D k).carrier from z.property)
        let a : (compDomain f g c d e j k l).toGammaGroundDefSet := ⟨(X.h x).val, h⟩
        let b : (relabelDomain (.ofMorphism (g.comp f)) c e j l).toGammaGroundDefSet :=
          ⟨a.val, compDomain_subset f g c d e j k l a.property⟩
        let u : Y.A.domain := ⟨z.val, hs k z.property⟩
        let v : (X.partialRelabel I).A.domain := ⟨z.val, z.property⟩
        apply Subtype.ext
        change ((X.partialRelabel I).h v).val = (Y.h u).val
        rw [LabelledVFObject.partialRelabel_label X I v x hx a rfl,
          LabelledVFObject.partialRelabel_label X H u x hx b rfl]
        exact congrArg Subtype.val (compMap_agrees f g c d e j k l a)
      change KLabelledVF.cls (Y.restrict (D k) (hs k)) =
        KLabelledVF.cls ((X.partialRelabel F).partialRelabel G)
      rw [he]
      exact (LabelledVFObject.partialRelabel_comp_cls X F G M (fun _ => rfl)).symm

/-- A direct transfer is the sum of the iterated transfers through the intermediate pieces. -/
theorem relabelEntry_comp (x : KLabelledVF (c.labels j).toGammaGroundDefSet) :
    relabelEntry (.ofMorphism (g.comp f)) c e j l x =
      ∑ k, relabelEntry (.ofMorphism g) d e k l (relabelEntry (.ofMorphism f) c d j k x) := by
  let H := ∑ k, (relabelEntry (.ofMorphism g) d e k l).comp (relabelEntry (.ofMorphism f) c d j k)
  have he : relabelEntry (.ofMorphism (g.comp f)) c e j l = H := by
    apply KLabelledVF.hom_ext
    intro X
    simpa only [H, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply] using
      relabelEntry_comp_cls f g c d e j l X
  simpa only [H, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply] using DFunLike.congr_fun he x

end KVF

namespace KVF

variable {S T U : Object}

/-- Relabelling along the identity with the same chart fixes every class. -/
theorem relabel_id (c : ResidueChart S) :
    relabel (Morphism.id S) c c = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  funext k
  change relabelPiecewise (PiecewiseMorphism.ofMorphism (Morphism.id S)) c c x k = x k
  rw [relabelPiecewise_apply, Finset.sum_eq_single k]
  · exact relabelEntry_id_same c k (x k)
  · intro j _ h
    exact relabelEntry_id_ne c j k h (x j)
  · simp

/-- Relabelling commutes with composition of morphisms, through any intermediate chart. -/
theorem relabel_comp (f : Morphism S T) (g : Morphism T U)
    (c : ResidueChart S) (d : ResidueChart T) (e : ResidueChart U) :
    relabel (g.comp f) c e = (relabel g d e).comp (relabel f c d) := by
  apply AddMonoidHom.ext
  intro x
  funext l
  change relabelPiecewise (PiecewiseMorphism.ofMorphism (g.comp f)) c e x l =
    relabelPiecewise (PiecewiseMorphism.ofMorphism g) d e
      (relabelPiecewise (PiecewiseMorphism.ofMorphism f) c d x) l
  simp only [relabelPiecewise_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => relabelEntry_comp f g c d e j l (x j)

private theorem id_comp_id (S : Object) : (Morphism.id S).comp (Morphism.id S) = Morphism.id S := by
  have extHom {f g : Morphism S S} (h : f.hom = g.hom) : f = g := by
    cases f
    cases g
    simp only at h
    subst h
    rfl
  exact extHom (Category.id_comp _)

/-- Relabelling along the identity gives an additive equivalence between any two charts. -/
def chartEquiv (c d : ResidueChart S) : KVF S c ≃+ KVF S d where
  toFun := relabel (Morphism.id S) c d
  invFun := relabel (Morphism.id S) d c
  left_inv x := by
    have h := relabel_comp (Morphism.id S) (Morphism.id S) c d c
    rw [id_comp_id, relabel_id] at h
    exact (DFunLike.congr_fun h x).symm
  right_inv x := by
    have h := relabel_comp (Morphism.id S) (Morphism.id S) d c d
    rw [id_comp_id, relabel_id] at h
    exact (DFunLike.congr_fun h x).symm
  map_add' := (relabel (Morphism.id S) c d).map_add

end KVF

end RelabelFunctoriality

/-! ## Restriction along an immersion -/

namespace ResidueChart

section RestrictLabels

variable {S C : Object} (c : ResidueChart S) (i : Morphism C S) [IsImmersion i.hom]
  (hC : TrivialAction C) (k : (c.restrict i hC).pres.index)

private abbrev restrictLabelLeft :
    Morphism ((c.restrict i hC).pres.piece k) (labelSpace (c.dim (c.restrictParent i hC k))) :=
  (c.emb (c.restrictParent i hC k)).comp (c.restrictToParent i hC k)

private theorem restrictLabelLeft_immersion : IsImmersion (restrictLabelLeft c i hC k).hom := by
  let := c.restrictToParent_immersion i hC k
  let := c.emb_immersion (c.restrictParent i hC k)
  exact Morphism.comp_immersion _ _

/-- The image of a restriction piece in its parent piece's label space. -/
def restrictLabelLocus : Set (labelSpace (c.dim (c.restrictParent i hC k))).scheme :=
  Set.range (restrictLabelLeft c i hC k).hom

/-- The image of a restriction piece in the old label space is constructible. -/
theorem restrictLabelLocus_constructible : IsConstructible (c.restrictLabelLocus i hC k) := by
  let := (labelSpace (c.dim (c.restrictParent i hC k))).noetherian
  let := restrictLabelLeft_immersion c i hC k
  exact locallyClosed_constructible_of_noetherian (restrictLabelLeft c i hC k).hom.isLocallyClosed_range

/-- Every label on the restriction piece lies in its old label image. -/
theorem restrictLabelLocus_subset : c.restrictLabelLocus i hC k ⊆ c.image (c.restrictParent i hC k) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(c.restrictToParent i hC k).hom x, rfl⟩

private def restrictLabelPiecewise :
    PiecewiseMorphism (labelSpace (c.dim (c.restrictParent i hC k)))
      (labelSpace ((c.restrict i hC).dim k)) (c.restrictLabelLocus i hC k) where
  toImmersedPresentation :=
    { index := PUnit
      finite := inferInstance
      piece := fun _ => (c.restrict i hC).pres.piece k
      inclusion := fun _ => restrictLabelLeft c i hC k
      immersion := fun _ => restrictLabelLeft_immersion c i hC k
      contained := fun _ => Set.Subset.rfl
      partition := by
        intro x
        constructor
        · intro hx
          exact ⟨PUnit.unit, hx, fun _ _ => Subsingleton.elim _ _⟩
        · rintro ⟨_, hx, _⟩
          exact hx }
  map := fun _ => (c.restrict i hC).emb k

private theorem restrictLabelPiecewise_mem (x : c.restrictLabelLocus i hC k) :
    (restrictLabelPiecewise c i hC k).pointMap x ∈ (c.restrict i hC).image k := by
  obtain ⟨x, y, hy⟩ := x
  subst x
  rw [show (restrictLabelPiecewise c i hC k).pointMap
    ⟨(restrictLabelLeft c i hC k).hom y, Set.mem_range_self y⟩ =
      ((c.restrict i hC).emb k).hom y from
        (restrictLabelPiecewise c i hC k).pointMap_inclusion PUnit.unit y]
  exact Set.mem_range_self y

/-- Transport the old residue labels belonging to a restriction piece to its new label coordinates. -/
def restrictLabelMap :
    GammaGroundMap
      (resPoints (c.restrictLabelLocus i hC k) (c.restrictLabelLocus_constructible i hC k)
        ((c.restrictLabelLocus_subset i hC k).trans
          (c.image_subset_torusLocus (c.restrictParent i hC k)))).toGammaGroundDefSet
      ((c.restrict i hC).labels k).toGammaGroundDefSet :=
  resMap _ _ _ _ (restrictLabelPiecewise c i hC k) (restrictLabelPiecewise_mem c i hC k)

end RestrictLabels

end ResidueChart

namespace KVF

variable {S C : Object}

/-- Restrict labels to an immersed subvariety and express them in the induced chart. -/
def restrictLabel (i : Morphism C S) [IsImmersion i.hom] (c : ResidueChart S)
    (hC : TrivialAction C) : KVF S c →+ KVF C (c.restrict i hC) where
  toFun x k := KLabelledVF.partialRelabel (c.restrictLabelMap i hC k)
    (x (c.restrictParent i hC k))
  map_zero' := funext fun k => (KLabelledVF.partialRelabel (c.restrictLabelMap i hC k)).map_zero
  map_add' x y := funext fun k => (KLabelledVF.partialRelabel (c.restrictLabelMap i hC k)).map_add
    (x (c.restrictParent i hC k)) (y (c.restrictParent i hC k))

/-- On a representative, restrict each parent object to the new piece and transport its labels. -/
theorem restrictLabel_cls (i : Morphism C S) [IsImmersion i.hom] (c : ResidueChart S)
    (hC : TrivialAction C) (X : SVF S c) :
    restrictLabel i c hC (cls X) = cls
      ⟨fun k => (X.piece (c.restrictParent i hC k)).partialRelabel (c.restrictLabelMap i hC k)⟩ :=
  funext fun k => KLabelledVF.partialRelabel_cls (c.restrictLabelMap i hC k) _

end KVF

/-! ## Products and scaling -/

section VFProducts

private abbrev VFDomain (n r : ℕ) :=
  GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n r)

private def vfPack {n r m s : ℕ} (A : VFDomain n r) (B : VFDomain m s) :
    GammaGroundBijection (A.prod B) (gammaGroundMixedProductDomain A B) :=
  ⟨(gammaGroundMixedPack A B).toImage,
    (gammaGroundMixedPack A B).toImage_bijective (gammaGroundMixedPack_injective A B)⟩

private theorem vfUnpack_pack {n r m s : ℕ} (A : VFDomain n r) (B : VFDomain m s)
    (ab : A.prod B) : gammaGroundMixedUnpack A B ((vfPack A B).map ab) = ab :=
  (vfPack A B).map.inverse_apply (vfPack A B).bijective ab

private theorem vfUnpack_fst {n r m s : ℕ} (A : VFDomain n r) (B : VFDomain m s)
    (ab : gammaGroundMixedProductDomain A B) :
    (gammaGroundMixedUnpack A B ab).val.1 =
      (ab.val.1 ∘ Fin.castAdd m, ab.val.2 ∘ Fin.castAdd s) :=
  congrArg Prod.fst (gammaMixedUnpack_value A B ab)

private theorem vfUnpack_snd {n r m s : ℕ} (A : VFDomain n r) (B : VFDomain m s)
    (ab : gammaGroundMixedProductDomain A B) :
    (gammaGroundMixedUnpack A B ab).val.2 =
      (ab.val.1 ∘ Fin.natAdd n, ab.val.2 ∘ Fin.natAdd r) :=
  congrArg Prod.snd (gammaMixedUnpack_value A B ab)

variable {e e' : ℕ} {L : Labels e} {L' : Labels e'}

private theorem vfProduct_label (X : LabelledVFObject L) (Y : LabelledVFObject L')
    (ab : (X.product Y).A.domain) :
    (X.product Y).h ab =
      gammaGroundRVPackPair L L'
        (X.h ⟨(gammaGroundMixedUnpack X.A.domain Y.A.domain ab).val.1,
          (gammaGroundMixedUnpack X.A.domain Y.A.domain ab).property.1⟩)
        (Y.h ⟨(gammaGroundMixedUnpack X.A.domain Y.A.domain ab).val.2,
          (gammaGroundMixedUnpack X.A.domain Y.A.domain ab).property.2⟩) :=
  rfl

private theorem vfProduct_label_pack (X : LabelledVFObject L) (Y : LabelledVFObject L')
    (ab : X.A.domain.prod Y.A.domain) :
    (X.product Y).h ((vfPack X.A.domain Y.A.domain).map ab) =
      gammaGroundRVPackPair L L'
        (X.h ⟨ab.val.1, ab.property.1⟩) (Y.h ⟨ab.val.2, ab.property.2⟩) := by
  rw [vfProduct_label, vfUnpack_pack]

private def vfIdentityIso (X : LabelledVFObject L) : LabelledVFIso X X :=
  ⟨GammaGroundBijection.id _, fun _ => rfl⟩

private def vfProductIso {X X' : LabelledVFObject L} {Y Y' : LabelledVFObject L'}
    (f : LabelledVFIso X X') (g : LabelledVFIso Y Y') :
    LabelledVFIso (X.product Y) (X'.product Y') where
  bij := (vfPack X'.A.domain Y'.A.domain).comp
    ((f.bij.prodMap g.bij).comp (vfPack X.A.domain Y.A.domain).symm)
  map_label ab := by
    let p := gammaGroundMixedUnpack X.A.domain Y.A.domain ab
    change (X'.product Y').h ((vfPack X'.A.domain Y'.A.domain).map
      ((f.bij.prodMap g.bij).map p)) = _
    rw [vfProduct_label_pack, vfProduct_label]
    exact congrArg₂ (gammaGroundRVPackPair L L') (f.map_label _) (g.map_label _)

private theorem vfProduct_subset {n r m s : ℕ}
    {A D : VFDomain n r} {B E : VFDomain m s}
    (hA : A.carrier ⊆ D.carrier) (hB : B.carrier ⊆ E.carrier) :
    (gammaGroundMixedProductDomain A B).carrier ⊆ (gammaGroundMixedProductDomain D E).carrier := by
  intro ab hab
  rw [mem_gammaGroundMixedProductDomain] at hab ⊢
  exact ⟨hA hab.1, hB hab.2⟩

private theorem vfProduct_empty_left {n r m s : ℕ} (A : VFDomain n r) (B : VFDomain m s)
    (h : A.carrier = ∅) : (gammaGroundMixedProductDomain A B).carrier = ∅ := by
  ext ab
  simp [mem_gammaGroundMixedProductDomain, h]

private theorem vfProduct_empty_right {n r m s : ℕ} (A : VFDomain n r) (B : VFDomain m s)
    (h : B.carrier = ∅) : (gammaGroundMixedProductDomain A B).carrier = ∅ := by
  ext ab
  simp [mem_gammaGroundMixedProductDomain, h]

private theorem vfProduct_sdiff_left {n r m s : ℕ} (A D : VFDomain n r) (B : VFDomain m s) :
    ((gammaGroundMixedProductDomain A B).sdiff (gammaGroundMixedProductDomain D B)).carrier =
      (gammaGroundMixedProductDomain (A.sdiff D) B).carrier := by
  ext ab
  change (ab ∈ (gammaGroundMixedProductDomain A B).carrier ∧
    ab ∉ (gammaGroundMixedProductDomain D B).carrier) ↔ _
  simp only [mem_gammaGroundMixedProductDomain]
  change (_ ∧ _) ∧ ¬ (_ ∧ _) ↔ (_ ∧ ¬ _) ∧ _
  tauto

private theorem vfProduct_sdiff_right {n r m s : ℕ} (A : VFDomain n r) (B E : VFDomain m s) :
    ((gammaGroundMixedProductDomain A B).sdiff (gammaGroundMixedProductDomain A E)).carrier =
      (gammaGroundMixedProductDomain A (B.sdiff E)).carrier := by
  ext ab
  change (ab ∈ (gammaGroundMixedProductDomain A B).carrier ∧
    ab ∉ (gammaGroundMixedProductDomain A E).carrier) ↔ _
  simp only [mem_gammaGroundMixedProductDomain]
  change (_ ∧ _) ∧ ¬ (_ ∧ _) ↔ _ ∧ (_ ∧ ¬ _)
  tauto

private def vfProductRestrictIso
    (X : LabelledVFObject L) (Y : LabelledVFObject L')
    (D : VFDomain X.A.vfArity X.A.rvArity) (hD : D.carrier ⊆ X.A.domain.carrier)
    (E : VFDomain Y.A.vfArity Y.A.rvArity) (hE : E.carrier ⊆ Y.A.domain.carrier)
    (P : VFDomain (X.A.vfArity + Y.A.vfArity) (X.A.rvArity + Y.A.rvArity))
    (hP : P.carrier ⊆ (X.product Y).A.domain.carrier)
    (heq : (gammaGroundMixedProductDomain D E).carrier = P.carrier) :
    LabelledVFIso ((X.restrict D hD).product (Y.restrict E hE))
      ((X.product Y).restrict P hP) where
  bij := GammaGroundBijection.ofCarrierEq heq
  map_label ab := by
    let ab' : (X.product Y).A.domain := ⟨ab.val, hP (heq ▸ ab.property)⟩
    change (X.product Y).h ab' = ((X.restrict D hD).product (Y.restrict E hE)).h ab
    rw [vfProduct_label, vfProduct_label]
    apply congrArg₂ (gammaGroundRVPackPair L L')
    · apply congrArg X.h
      exact Subtype.ext ((vfUnpack_fst _ _ ab').trans (vfUnpack_fst D E ab).symm)
    · apply congrArg Y.h
      exact Subtype.ext ((vfUnpack_snd _ _ ab').trans (vfUnpack_snd D E ab).symm)

private def vfRestrictSelf (X : LabelledVFObject L) :
    LabelledVFIso (X.restrict X.A.domain Set.Subset.rfl) X :=
  ⟨GammaGroundBijection.id _, fun _ => rfl⟩

open private labelTrivially discardTrivialLabel from MotivicDualitySection2.LabelledIntegralOps

private theorem vfScale_label (A : VFStarObject S_base) (X : LabelledVFObject L)
    (ab : (X.scale A).A.domain) :
    (X.scale A).h ab =
      X.h ⟨(gammaGroundMixedUnpack A.domain X.A.domain ab).val.2,
        (gammaGroundMixedUnpack A.domain X.A.domain ab).property.2⟩ := by
  change discardTrivialLabel L (((labelTrivially A).product X).h ab) = _
  rw [vfProduct_label]
  change (GammaGroundMap.prodSnd _ L)
    (gammaGroundRVUnpack _ L (gammaGroundRVPackPair _ L _ _)) = _
  rw [gammaGroundRVUnpack_pair]
  rfl

private theorem vfScale_label_pack (A : VFStarObject S_base) (X : LabelledVFObject L)
    (ab : A.domain.prod X.A.domain) :
    (X.scale A).h ((vfPack A.domain X.A.domain).map ab) = X.h ⟨ab.val.2, ab.property.2⟩ := by
  rw [vfScale_label, vfUnpack_pack]

private def vfScaleIso {A B : VFStarObject S_base} {X Y : LabelledVFObject L}
    (f : GammaGroundBijection A.domain B.domain) (g : LabelledVFIso X Y) :
    LabelledVFIso (X.scale A) (Y.scale B) where
  bij := (vfPack B.domain Y.A.domain).comp
    ((f.prodMap g.bij).comp (vfPack A.domain X.A.domain).symm)
  map_label ab := by
    let p := gammaGroundMixedUnpack A.domain X.A.domain ab
    change (Y.scale B).h ((vfPack B.domain Y.A.domain).map
      ((f.prodMap g.bij).map p)) = _
    rw [vfScale_label_pack, vfScale_label]
    exact g.map_label _

private def vfScaleRestrictIso
    (A : VFStarObject S_base) (X : LabelledVFObject L)
    (D : VFDomain A.vfArity A.rvArity) (hD : D.carrier ⊆ A.domain.carrier)
    (E : VFDomain X.A.vfArity X.A.rvArity) (hE : E.carrier ⊆ X.A.domain.carrier)
    (P : VFDomain (A.vfArity + X.A.vfArity) (A.rvArity + X.A.rvArity))
    (hP : P.carrier ⊆ (X.scale A).A.domain.carrier)
    (heq : (gammaGroundMixedProductDomain D E).carrier = P.carrier) :
    LabelledVFIso ((X.restrict E hE).scale (A.restrict D hD))
      ((X.scale A).restrict P hP) where
  bij := GammaGroundBijection.ofCarrierEq heq
  map_label ab := by
    let ab' : (X.scale A).A.domain := ⟨ab.val, hP (heq ▸ ab.property)⟩
    change (X.scale A).h ab' = ((X.restrict E hE).scale (A.restrict D hD)).h ab
    rw [vfScale_label, vfScale_label]
    apply congrArg X.h
    exact Subtype.ext ((vfUnpack_snd _ _ ab').trans (vfUnpack_snd D E ab).symm)

private def vfLabelledIsoTrans {X Y Z : LabelledVFObject L}
    (f : LabelledVFIso X Y) (g : LabelledVFIso Y Z) : LabelledVFIso X Z :=
  ⟨g.bij.comp f.bij, fun a => (g.map_label _).trans (f.map_label a)⟩

private def vfLabelledIsoSymm {X Y : LabelledVFObject L} (f : LabelledVFIso X Y) :
    LabelledVFIso Y X where
  bij := f.bij.symm
  map_label y := (f.map_label (f.bij.symm.map y)).symm.trans
    (congrArg Y.h (f.bij.map.apply_inverse f.bij.bijective y))

end VFProducts

section VFProducts

open Algebra.GrothendieckAddGroup

variable {e e' : ℕ} {L : Labels e} {L' : Labels e'}

private theorem vfClass_product_scissor_left (X : LabelledVFObject L) (Y : LabelledVFObject L')
    (D : VFDomain X.A.vfArity X.A.rvArity) (hD : D.carrier ⊆ X.A.domain.carrier) :
    KLabelledVF.cls (X.product Y) = KLabelledVF.cls ((X.restrict D hD).product Y) +
      KLabelledVF.cls ((X.restrict (X.A.domain.sdiff D) (fun _ hx => hx.1)).product Y) := by
  let P := gammaGroundMixedProductDomain D Y.A.domain
  have hP : P.carrier ⊆ (X.product Y).A.domain.carrier := vfProduct_subset hD Set.Subset.rfl
  rw [KLabelledVF.cls_scissor (X.product Y) P hP]
  congr 1
  · exact KLabelledVF.cls_iso (vfLabelledIsoTrans
      (vfLabelledIsoSymm (vfProductRestrictIso X Y D hD Y.A.domain Set.Subset.rfl P hP rfl))
      (vfProductIso (vfIdentityIso _) (vfRestrictSelf Y)))
  · exact KLabelledVF.cls_iso (vfLabelledIsoTrans
      (vfLabelledIsoSymm (vfProductRestrictIso X Y (X.A.domain.sdiff D) (fun _ hx => hx.1)
        Y.A.domain Set.Subset.rfl _ _ (vfProduct_sdiff_left _ _ _).symm))
      (vfProductIso (vfIdentityIso _) (vfRestrictSelf Y)))

private theorem vfClass_product_scissor_right (X : LabelledVFObject L) (Y : LabelledVFObject L')
    (E : VFDomain Y.A.vfArity Y.A.rvArity) (hE : E.carrier ⊆ Y.A.domain.carrier) :
    KLabelledVF.cls (X.product Y) = KLabelledVF.cls (X.product (Y.restrict E hE)) +
      KLabelledVF.cls (X.product (Y.restrict (Y.A.domain.sdiff E) (fun _ hx => hx.1))) := by
  let P := gammaGroundMixedProductDomain X.A.domain E
  have hP : P.carrier ⊆ (X.product Y).A.domain.carrier := vfProduct_subset Set.Subset.rfl hE
  rw [KLabelledVF.cls_scissor (X.product Y) P hP]
  congr 1
  · exact KLabelledVF.cls_iso (vfLabelledIsoTrans
      (vfLabelledIsoSymm (vfProductRestrictIso X Y X.A.domain Set.Subset.rfl E hE P hP rfl))
      (vfProductIso (vfRestrictSelf X) (vfIdentityIso _)))
  · exact KLabelledVF.cls_iso (vfLabelledIsoTrans
      (vfLabelledIsoSymm (vfProductRestrictIso X Y X.A.domain Set.Subset.rfl
        (Y.A.domain.sdiff E) (fun _ hx => hx.1) _ _ (vfProduct_sdiff_right _ _ _).symm))
      (vfProductIso (vfRestrictSelf X) (vfIdentityIso _)))

private theorem vfClass_scale_scissor_left (A : VFStarObject S_base) (X : LabelledVFObject L)
    (D : VFDomain A.vfArity A.rvArity) (hD : D.carrier ⊆ A.domain.carrier) :
    KLabelledVF.cls (X.scale A) = KLabelledVF.cls (X.scale (A.restrict D hD)) +
      KLabelledVF.cls (X.scale (A.restrict (A.domain.sdiff D) (fun _ hx => hx.1))) := by
  let P := gammaGroundMixedProductDomain D X.A.domain
  have hP : P.carrier ⊆ (X.scale A).A.domain.carrier := vfProduct_subset hD Set.Subset.rfl
  rw [KLabelledVF.cls_scissor (X.scale A) P hP]
  congr 1
  · exact KLabelledVF.cls_iso (vfLabelledIsoTrans
      (vfLabelledIsoSymm (vfScaleRestrictIso A X D hD X.A.domain Set.Subset.rfl P hP rfl))
      (vfScaleIso (GammaGroundBijection.id _) (vfRestrictSelf X)))
  · exact KLabelledVF.cls_iso (vfLabelledIsoTrans
      (vfLabelledIsoSymm (vfScaleRestrictIso A X (A.domain.sdiff D) (fun _ hx => hx.1)
        X.A.domain Set.Subset.rfl _ _ (vfProduct_sdiff_left _ _ _).symm))
      (vfScaleIso (GammaGroundBijection.id _) (vfRestrictSelf X)))

private theorem vfClass_scale_scissor_right (A : VFStarObject S_base) (X : LabelledVFObject L)
    (E : VFDomain X.A.vfArity X.A.rvArity) (hE : E.carrier ⊆ X.A.domain.carrier) :
    KLabelledVF.cls (X.scale A) = KLabelledVF.cls ((X.restrict E hE).scale A) +
      KLabelledVF.cls ((X.restrict (X.A.domain.sdiff E) (fun _ hx => hx.1)).scale A) := by
  let P := gammaGroundMixedProductDomain A.domain E
  have hP : P.carrier ⊆ (X.scale A).A.domain.carrier := vfProduct_subset Set.Subset.rfl hE
  rw [KLabelledVF.cls_scissor (X.scale A) P hP]
  congr 1
  · exact KLabelledVF.cls_iso (vfLabelledIsoTrans
      (vfLabelledIsoSymm (vfScaleRestrictIso A X A.domain Set.Subset.rfl E hE P hP rfl))
      (vfScaleIso (GammaGroundBijection.id _) (vfIdentityIso _)))
  · exact KLabelledVF.cls_iso (vfLabelledIsoTrans
      (vfLabelledIsoSymm (vfScaleRestrictIso A X A.domain Set.Subset.rfl
        (X.A.domain.sdiff E) (fun _ hx => hx.1) _ _ (vfProduct_sdiff_right _ _ _).symm))
      (vfScaleIso (GammaGroundBijection.id _) (vfIdentityIso _)))

private def vfProductWithLeft (X : LabelledVFObject L) :
    KLabelledVF L' →+ KLabelledVF (labelProduct L L') :=
  KLabelledVF.lift (fun Y => KLabelledVF.cls (X.product Y))
    (fun h => KLabelledVF.cls_iso (vfProductIso (vfIdentityIso X) h))
    (fun Y E hE => vfClass_product_scissor_right X Y E hE)
    (KLabelledVF.cls_eq_zero_of_carrier_empty _ (vfProduct_empty_right _ _ rfl))

private theorem vfProductWithLeft_cls (X : LabelledVFObject L) (Y : LabelledVFObject L') :
    vfProductWithLeft X (KLabelledVF.cls Y) = KLabelledVF.cls (X.product Y) :=
  KLabelledVF.lift_cls _ _ _ _ _

/-- The external product of finite-fibre VF classes packs the two label tuples. -/
def KLabelledVF.prod (L : Labels e) (L' : Labels e') :
    KLabelledVF L →+ KLabelledVF L' →+ KLabelledVF (labelProduct L L') :=
  KLabelledVF.lift (vfProductWithLeft (L' := L'))
    (fun h => KLabelledVF.hom_ext fun Y => by
      simp only [vfProductWithLeft_cls]
      exact KLabelledVF.cls_iso (vfProductIso h (vfIdentityIso Y)))
    (fun X D hD => KLabelledVF.hom_ext fun Y => by
      simp only [AddMonoidHom.add_apply, vfProductWithLeft_cls]
      exact vfClass_product_scissor_left X Y D hD)
    (KLabelledVF.hom_ext fun Y => by
      simp only [AddMonoidHom.zero_apply, vfProductWithLeft_cls]
      exact KLabelledVF.cls_eq_zero_of_carrier_empty _ (vfProduct_empty_left _ _ rfl))

/-- The product of object classes is represented by the labelled product object. -/
@[simp] theorem KLabelledVF.prod_cls (X : LabelledVFObject L) (Y : LabelledVFObject L') :
    KLabelledVF.prod L L' (KLabelledVF.cls X) (KLabelledVF.cls Y) =
      KLabelledVF.cls (X.product Y) := by
  simp only [KLabelledVF.prod, KLabelledVF.lift_cls, vfProductWithLeft_cls]

private def vfScaleEnd (L : Labels e) (A : VFStarObject S_base) : (KLabelledVF L →+ KLabelledVF L) :=
  KLabelledVF.lift (fun X => KLabelledVF.cls (X.scale A))
    (fun h => KLabelledVF.cls_iso (vfScaleIso (GammaGroundBijection.id _) h))
    (vfClass_scale_scissor_right A)
    (KLabelledVF.cls_eq_zero_of_carrier_empty _ (vfProduct_empty_right _ _ rfl))

private theorem vfScaleEnd_cls (A : VFStarObject S_base) (X : LabelledVFObject L) :
    vfScaleEnd L A (KLabelledVF.cls X) = KLabelledVF.cls (X.scale A) :=
  KLabelledVF.lift_cls _ _ _ _ _

private def vfPositiveComparison :
    GammaGroundFiniteVFKPlus ambient.hc S_base ≃+ GammaGroundVFPositiveSemiring ambient.hc S_base :=
  gammaGroundFiniteVFSemiringAddEquiv (completed18GroundLiftInput ambient.G ambient.hc)
    (completedGammaGroundBoundedLiftInput ambient.G ambient.hc DiamondIntegral.Section8.Closed.compatible)

private theorem vfPositiveComparison_cls (A : VFStarObject S_base) :
    vfPositiveComparison (gammaGroundFiniteVFClass A) = gammaGroundVFSemiringClass A :=
  gammaGroundFiniteVFKPlusToSemiring_class A

private def vfScalePositive (L : Labels e) : GammaGroundFiniteVFKPlus ambient.hc S_base →+
    (KLabelledVF L →+ KLabelledVF L) :=
  PositiveAdditiveGrothendieck.lift (gammaGroundFiniteVFPresentation ambient.hc S_base)
    { toFun := vfScaleEnd L
      iso := fun h => by
        obtain ⟨f⟩ := h
        exact KLabelledVF.hom_ext fun X => by
          simp only [vfScaleEnd_cls]
          exact KLabelledVF.cls_iso (vfScaleIso f.hom (vfIdentityIso X))
      empty := KLabelledVF.hom_ext fun X => by
        change vfScaleEnd L _ (KLabelledVF.cls X) = 0
        rw [vfScaleEnd_cls]
        exact KLabelledVF.cls_eq_zero_of_carrier_empty _ (vfProduct_empty_left _ _ rfl)
      scissor := fun {a b c d} h => by
        obtain ⟨A, D, hD, ha, hb, hc, hd⟩ := h
        subst a b c d
        exact KLabelledVF.hom_ext fun X => by
          change vfScaleEnd L (A.restrict D hD) (KLabelledVF.cls X) +
            vfScaleEnd L (A.restrict (A.domain.sdiff D) (fun _ hx => hx.1)) (KLabelledVF.cls X) =
            vfScaleEnd L A (KLabelledVF.cls X) +
            vfScaleEnd L (GammaGroundFiniteVFObject.empty ambient.hc S_base) (KLabelledVF.cls X)
          simp only [vfScaleEnd_cls]
          rw [KLabelledVF.cls_eq_zero_of_carrier_empty
            (X.scale (GammaGroundFiniteVFObject.empty ambient.hc S_base))
            (vfProduct_empty_left _ _ rfl), add_zero]
          exact (vfClass_scale_scissor_left A X D hD).symm }

private theorem vfScalePositive_cls (L : Labels e) (A : VFStarObject S_base) :
    vfScalePositive L (gammaGroundFiniteVFClass A) = vfScaleEnd L A :=
  PositiveAdditiveGrothendieck.lift_of _ _ A

/-- Absolute VF classes act on classes with fixed labels by taking products. -/
def KLabelledVF.smul (L : Labels e) : KVFStar S_base →+ KLabelledVF L →+ KLabelledVF L :=
  Algebra.GrothendieckAddGroup.lift ((vfScalePositive L).comp vfPositiveComparison.symm.toAddMonoidHom)

/-- Scaling by an absolute object retains the label of the labelled factor. -/
@[simp] theorem KLabelledVF.smul_cls (A : VFStarObject S_base) (X : LabelledVFObject L) :
    KLabelledVF.smul L (vfClass A) (KLabelledVF.cls X) = KLabelledVF.cls (X.scale A) := by
  simp only [KLabelledVF.smul, vfClass, lift_apply_of]
  change vfScalePositive L (vfPositiveComparison.symm (gammaGroundVFSemiringClass A))
    (KLabelledVF.cls X) = _
  rw [← vfPositiveComparison_cls, AddEquiv.symm_apply_apply, vfScalePositive_cls, vfScaleEnd_cls]

private theorem vfAbsolute_hom_ext {G : Type*} [AddCommGroup G] {f g : KVFStar S_base →+ G}
    (h : ∀ A : VFStarObject S_base, f (vfClass A) = g (vfClass A)) : f = g := by
  apply Algebra.GrothendieckAddGroup.addHom_ext
  intro a
  obtain ⟨A, hA⟩ := gammaGroundFiniteVFClass_surjective (vfPositiveComparison.symm a)
  have he : gammaGroundVFSemiringClass A = a := by
    rw [← vfPositiveComparison_cls, hA, AddEquiv.apply_symm_apply]
  exact he ▸ h A

end VFProducts

section VFProductLaws

variable {e e' : ℕ} {L : Labels e} {L' : Labels e'}

private def vfProductScaleLeft (A : VFStarObject S_base)
    (X : LabelledVFObject L) (Y : LabelledVFObject L') :
    LabelledVFIso ((X.scale A).product Y) ((X.product Y).scale A) where
  bij := (vfPack A.domain (X.product Y).A.domain).comp
    (((GammaGroundBijection.id A.domain).prodMap (vfPack X.A.domain Y.A.domain)).comp
      ((GammaGroundBijection.prodAssoc A.domain X.A.domain Y.A.domain).comp
        (((vfPack A.domain X.A.domain).symm.prodMap (GammaGroundBijection.id Y.A.domain)).comp
          (vfPack (X.scale A).A.domain Y.A.domain).symm)))
  map_label w := by
    let u := gammaGroundMixedUnpack (X.scale A).A.domain Y.A.domain w
    let v := gammaGroundMixedUnpack A.domain X.A.domain ⟨u.val.1, u.property.1⟩
    let xy : X.A.domain.prod Y.A.domain := ⟨(v.val.2, u.val.2), v.property.2, u.property.2⟩
    let p := (vfPack X.A.domain Y.A.domain).map xy
    let ap : A.domain.prod (X.product Y).A.domain := ⟨(v.val.1, p.val), v.property.1, p.property⟩
    change ((X.product Y).scale A).h ((vfPack A.domain (X.product Y).A.domain).map ap) = _
    rw [vfScale_label_pack]
    change (X.product Y).h ((vfPack X.A.domain Y.A.domain).map xy) = _
    rw [vfProduct_label_pack]
    simp only [vfProduct_label, vfScale_label]
    rfl

private def vfProductScaleRight (A : VFStarObject S_base)
    (X : LabelledVFObject L) (Y : LabelledVFObject L') :
    LabelledVFIso (X.product (Y.scale A)) ((X.product Y).scale A) where
  bij := (vfPack A.domain (X.product Y).A.domain).comp
    (((GammaGroundBijection.id A.domain).prodMap (vfPack X.A.domain Y.A.domain)).comp
      (((GammaGroundBijection.id A.domain).prodMap
        (GammaGroundBijection.prodSwap Y.A.domain X.A.domain)).comp
        ((GammaGroundBijection.prodAssoc A.domain Y.A.domain X.A.domain).comp
          ((GammaGroundBijection.prodSwap X.A.domain (A.domain.prod Y.A.domain)).comp
            (((GammaGroundBijection.id X.A.domain).prodMap (vfPack A.domain Y.A.domain).symm).comp
              (vfPack X.A.domain (Y.scale A).A.domain).symm)))))
  map_label w := by
    let u := gammaGroundMixedUnpack X.A.domain (Y.scale A).A.domain w
    let v := gammaGroundMixedUnpack A.domain Y.A.domain ⟨u.val.2, u.property.2⟩
    let xy : X.A.domain.prod Y.A.domain := ⟨(u.val.1, v.val.2), u.property.1, v.property.2⟩
    let p := (vfPack X.A.domain Y.A.domain).map xy
    let ap : A.domain.prod (X.product Y).A.domain := ⟨(v.val.1, p.val), v.property.1, p.property⟩
    change ((X.product Y).scale A).h ((vfPack A.domain (X.product Y).A.domain).map ap) = _
    rw [vfScale_label_pack]
    change (X.product Y).h ((vfPack X.A.domain Y.A.domain).map xy) = _
    rw [vfProduct_label_pack]
    simp only [vfProduct_label, vfScale_label]
    rfl

/-- Multiplying the first factor by an absolute class scales the external product. -/
theorem KLabelledVF.prod_smul_left (r : KVFStar S_base) (x : KLabelledVF L) (y : KLabelledVF L') :
    KLabelledVF.prod L L' (KLabelledVF.smul L r x) y =
      KLabelledVF.smul (labelProduct L L') r (KLabelledVF.prod L L' x y) := by
  let P := KLabelledVF.prod L L'
  let Sx := KLabelledVF.smul L
  let Sp := KLabelledVF.smul (labelProduct L L')
  have h₁ (A : VFStarObject S_base) (X : LabelledVFObject L) :
      P (Sx (vfClass A) (KLabelledVF.cls X)) =
        (Sp (vfClass A)).comp (P (KLabelledVF.cls X)) := by
    apply KLabelledVF.hom_ext
    intro Y
    change KLabelledVF.prod L L' (KLabelledVF.smul L (vfClass A) (KLabelledVF.cls X))
      (KLabelledVF.cls Y) = KLabelledVF.smul (labelProduct L L') (vfClass A)
      (KLabelledVF.prod L L' (KLabelledVF.cls X) (KLabelledVF.cls Y))
    simp only [KLabelledVF.prod_cls, KLabelledVF.smul_cls]
    exact KLabelledVF.cls_iso (vfProductScaleLeft A X Y)
  have h₂ (A : VFStarObject S_base) :
      (P.flip y).comp (Sx (vfClass A)) = (Sp (vfClass A)).comp (P.flip y) := by
    apply KLabelledVF.hom_ext
    intro X
    exact DFunLike.congr_fun (h₁ A X) y
  have h₃ : ((P.flip y).comp ((Sx.flip) x)) =
      (Sp.flip (P x y)) := by
    apply vfAbsolute_hom_ext
    intro A
    exact DFunLike.congr_fun (h₂ A) x
  exact DFunLike.congr_fun h₃ r

/-- Multiplying the second factor by an absolute class scales the external product. -/
theorem KLabelledVF.prod_smul_right (r : KVFStar S_base) (x : KLabelledVF L) (y : KLabelledVF L') :
    KLabelledVF.prod L L' x (KLabelledVF.smul L' r y) =
      KLabelledVF.smul (labelProduct L L') r (KLabelledVF.prod L L' x y) := by
  let P := KLabelledVF.prod L L'
  let Sy := KLabelledVF.smul L'
  let Sp := KLabelledVF.smul (labelProduct L L')
  have h₁ (A : VFStarObject S_base) (Y : LabelledVFObject L') :
      P.flip (Sy (vfClass A) (KLabelledVF.cls Y)) =
        (Sp (vfClass A)).comp (P.flip (KLabelledVF.cls Y)) := by
    apply KLabelledVF.hom_ext
    intro X
    change KLabelledVF.prod L L' (KLabelledVF.cls X)
      (KLabelledVF.smul L' (vfClass A) (KLabelledVF.cls Y)) =
      KLabelledVF.smul (labelProduct L L') (vfClass A)
      (KLabelledVF.prod L L' (KLabelledVF.cls X) (KLabelledVF.cls Y))
    simp only [KLabelledVF.prod_cls, KLabelledVF.smul_cls]
    exact KLabelledVF.cls_iso (vfProductScaleRight A X Y)
  have h₂ (A : VFStarObject S_base) :
      (P x).comp (Sy (vfClass A)) = (Sp (vfClass A)).comp (P x) := by
    apply KLabelledVF.hom_ext
    intro Y
    exact DFunLike.congr_fun (h₁ A Y) x
  have h₃ : ((P x).comp ((Sy.flip) y)) =
      (Sp.flip (P x y)) := by
    apply vfAbsolute_hom_ext
    intro A
    exact DFunLike.congr_fun (h₂ A) y
  exact DFunLike.congr_fun h₃ r

end VFProductLaws

section ChartProducts

variable {S T : Object} (c : ResidueChart S) (d : ResidueChart T)

private def vfCastHom {e : ℕ} {L L' : Labels e} (h : L = L') :
    KLabelledVF L →+ KLabelledVF L' := by
  subst L'
  exact AddMonoidHom.id _

private theorem vfCastHom_cls {e : ℕ} {L L' : Labels e} (h : L = L')
    (X : LabelledVFObject L) :
    vfCastHom h (KLabelledVF.cls X) = KLabelledVF.cls (h ▸ X) := by
  subst L'
  rfl

private theorem vfCastHom_smul {e : ℕ} {L L' : Labels e} (h : L = L')
    (r : KVFStar S_base) (x : KLabelledVF L) :
    vfCastHom h (KLabelledVF.smul L r x) = KLabelledVF.smul L' r (vfCastHom h x) := by
  subst L'
  rfl

private theorem chartProductLabels (p : c.pres.index × d.pres.index) :
    labelProduct (c.labels p.1).toGammaGroundDefSet (d.labels p.2).toGammaGroundDefSet =
      ((c.prod d).labels p).toGammaGroundDefSet :=
  congrArg ResidueLabels.toGammaGroundDefSet (c.prod_labels d p).symm

/-- The labelled product on the product chart pairs the two object labels on each piece. -/
def SVF.prod (X : SVF S c) (Y : SVF T d) : SVF (prodObj S T) (c.prod d) :=
  ⟨fun p => chartProductLabels c d p ▸ (X.piece p.1).product (Y.piece p.2)⟩

/-- The external product over the product chart is additive in both factors. -/
def KVF.prod : KVF S c →+ KVF T d →+ KVF (prodObj S T) (c.prod d) where
  toFun x := AddMonoidHom.pi fun p =>
    ((vfCastHom (chartProductLabels c d p)).comp
      (KLabelledVF.prod _ _ (x p.1))).comp (Pi.evalAddMonoidHom _ p.2)
  map_zero' := by
    ext y p
    simp
  map_add' := by
    intro x x'
    ext y p
    simp

private theorem chartProduct_apply (x : KVF S c) (y : KVF T d)
    (p : c.pres.index × d.pres.index) :
    KVF.prod c d x y p =
      vfCastHom (chartProductLabels c d p) (KLabelledVF.prod _ _ (x p.1) (y p.2)) :=
  rfl

/-- The product of two object classes is represented on the product chart by their external product. -/
@[simp] theorem KVF.prod_cls (X : SVF S c) (Y : SVF T d) :
    KVF.prod c d (KVF.cls X) (KVF.cls Y) = KVF.cls (SVF.prod c d X Y) := by
  funext p
  rw [chartProduct_apply, KVF.cls, KVF.cls, KLabelledVF.prod_cls, vfCastHom_cls]
  rfl

/-- Multiplication by an absolute VF object keeps the labels on each chart piece. -/
def SVF.scale (A : VFStarObject S_base) (X : SVF S c) : SVF S c :=
  ⟨fun p => (X.piece p).scale A⟩

/-- Absolute VF classes act additively by taking the product on every chart piece. -/
def KVF.smul : KVFStar S_base →+ KVF S c →+ KVF S c where
  toFun r := AddMonoidHom.pi fun p =>
    (KLabelledVF.smul _ r).comp (Pi.evalAddMonoidHom _ p)
  map_zero' := by
    ext x p
    simp
  map_add' := by
    intro r s
    ext x p
    simp

/-- Multiplication by an absolute object is represented by the objectwise product. -/
@[simp] theorem KVF.smul_cls (A : VFStarObject S_base) (X : SVF S c) :
    KVF.smul c (vfClass A) (KVF.cls X) = KVF.cls (SVF.scale c A X) := by
  funext p
  exact KLabelledVF.smul_cls A (X.piece p)

/-- Evaluation on a chart piece commutes with the action of absolute classes. -/
theorem KVF.smul_apply (r : KVFStar S_base) (x : KVF S c) (p : c.pres.index) :
    KVF.smul c r x p = KLabelledVF.smul _ r (x p) :=
  rfl

/-- Scaling the first factor scales the product by the same absolute VF class. -/
theorem KVF.prod_smul_left (r : KVFStar S_base) (x : KVF S c) (y : KVF T d) :
    KVF.prod c d (KVF.smul c r x) y = KVF.smul (c.prod d) r (KVF.prod c d x y) := by
  funext p
  rw [chartProduct_apply, KVF.smul_apply, KLabelledVF.prod_smul_left, vfCastHom_smul,
    KVF.smul_apply, chartProduct_apply]

/-- Scaling the second factor scales the product by the same absolute VF class. -/
theorem KVF.prod_smul_right (r : KVFStar S_base) (x : KVF S c) (y : KVF T d) :
    KVF.prod c d x (KVF.smul d r y) = KVF.smul (c.prod d) r (KVF.prod c d x y) := by
  funext p
  rw [chartProduct_apply, KVF.smul_apply, KLabelledVF.prod_smul_right, vfCastHom_smul,
    KVF.smul_apply, chartProduct_apply]

end ChartProducts

section ScaleTransfer

variable {e e' : ℕ} {L D : Labels e} {L' : Labels e'}

private def vfPartialRelabelScaleIso (A : VFStarObject S_base) (X : LabelledVFObject L)
    (f : GammaGroundMap D L') :
    LabelledVFIso ((X.partialRelabel f).scale A) ((X.scale A).partialRelabel f) := by
  let Y := X.partialRelabel f
  let Z := X.scale A
  have hsub : (Y.scale A).A.domain.carrier ⊆ Z.A.domain.carrier :=
    vfProduct_subset Set.Subset.rfl (X.h.preimage_subset D)
  have hr (p : (Y.scale A).A.domain) :
      (gammaGroundMixedUnpack A.domain Y.A.domain p).val.2 =
        (gammaGroundMixedUnpack A.domain X.A.domain ⟨p.val, hsub p.property⟩).val.2 :=
    (vfUnpack_snd _ _ p).trans (vfUnpack_snd A.domain X.A.domain ⟨p.val, hsub p.property⟩).symm
  have hc : (Y.scale A).A.domain.carrier = (Z.partialRelabel f).A.domain.carrier := by
    ext p
    constructor
    · intro hp
      let z : Z.A.domain := ⟨p, hsub hp⟩
      let q := gammaGroundMixedUnpack A.domain Y.A.domain ⟨p, hp⟩
      obtain ⟨x, hx, hxD⟩ := q.property.2
      have he : (⟨(gammaGroundMixedUnpack A.domain X.A.domain z).val.2,
          (gammaGroundMixedUnpack A.domain X.A.domain z).property.2⟩ : X.A.domain) = x :=
        Subtype.ext ((hr ⟨p, hp⟩).symm.trans hx.symm)
      exact ⟨z, rfl, by rw [vfScale_label, he]; exact hxD⟩
    · rintro ⟨z, rfl, hz⟩
      let q := gammaGroundMixedUnpack A.domain X.A.domain z
      change ((X.scale A).h z).val ∈ D.carrier at hz
      have hq : q.val.2 ∈ Y.A.domain.carrier :=
        ⟨⟨q.val.2, q.property.2⟩, rfl, by simpa only [vfScale_label] using hz⟩
      apply (mem_gammaGroundMixedProductDomain A.domain Y.A.domain z.val).mpr
      exact ⟨vfUnpack_fst A.domain X.A.domain z ▸ q.property.1,
        vfUnpack_snd A.domain X.A.domain z ▸ hq⟩
  refine ⟨GammaGroundBijection.ofCarrierEq hc, ?_⟩
  intro p
  let z : Z.A.domain := ⟨p.val, hsub p.property⟩
  let y : Y.A.domain := ⟨(gammaGroundMixedUnpack A.domain Y.A.domain p).val.2,
    (gammaGroundMixedUnpack A.domain Y.A.domain p).property.2⟩
  obtain ⟨x, hx, hD⟩ := y.property
  let a : D := ⟨(X.h x).val, hD⟩
  apply Subtype.ext
  rw [vfScale_label]
  refine (LabelledVFObject.partialRelabel_label Z f _ z rfl a ?_).trans
    (LabelledVFObject.partialRelabel_label X f y x hx a rfl).symm
  rw [vfScale_label]
  exact congrArg (fun x : X.A.domain => (X.h x).val)
    (Subtype.ext (hx.trans (hr p)))

/-- Partial relabelling commutes with the action of absolute VF classes. -/
theorem KLabelledVF.partialRelabel_smul (f : GammaGroundMap D L')
    (a : KVFStar S_base) (x : KLabelledVF L) :
    partialRelabel f (smul L a x) = smul L' a (partialRelabel f x) := by
  let p : KVFStar S_base →+ KLabelledVF L →+ KLabelledVF L' :=
    (smul L).compr₂ (partialRelabel f)
  let q : KVFStar S_base →+ KLabelledVF L →+ KLabelledVF L' :=
    (AddMonoidHom.compHom' (partialRelabel f)).comp (smul L')
  have hp : p = q := vfAbsolute_hom_ext fun A => KLabelledVF.hom_ext fun X => by
    change partialRelabel f (smul L (vfClass A) (cls X)) =
      smul L' (vfClass A) (partialRelabel f (cls X))
    simp only [smul_cls, partialRelabel_cls]
    exact (cls_iso (vfPartialRelabelScaleIso A X f)).symm
  exact DFunLike.congr_fun (DFunLike.congr_fun hp a) x

end ScaleTransfer

namespace KVF

variable {S T C : Object}

/-- Scaling with absolute VF classes commutes with piecewise relabelling. -/
theorem relabelPiecewise_smul (g : PiecewiseMorphism S T Set.univ)
    (c : ResidueChart S) (d : ResidueChart T) (a : KVFStar S_base) (x : KVF S c) :
    relabelPiecewise g c d (smul c a x) = smul d a (relabelPiecewise g c d x) := by
  funext k
  rw [relabelPiecewise_apply, smul_apply, relabelPiecewise_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply]
  exact KLabelledVF.partialRelabel_smul (ResidueChart.relabelLabels g c d j k) a (x j)

/-- Scaling with absolute VF classes commutes with relabelling along a morphism. -/
theorem relabel_smul (g : Morphism S T) (c : ResidueChart S) (d : ResidueChart T)
    (a : KVFStar S_base) (x : KVF S c) :
    relabel g c d (smul c a x) = smul d a (relabel g c d x) :=
  relabelPiecewise_smul (PiecewiseMorphism.ofMorphism g) c d a x

/-- Scaling with absolute VF classes commutes with restriction along an immersion. -/
theorem restrictLabel_smul (i : Morphism C S) [IsImmersion i.hom] (c : ResidueChart S)
    (hC : TrivialAction C) (a : KVFStar S_base) (x : KVF S c) :
    restrictLabel i c hC (smul c a x) = smul (c.restrict i hC) a (restrictLabel i c hC x) := by
  funext k
  exact KLabelledVF.partialRelabel_smul
    (c.restrictLabelMap i hC k) a (x (c.restrictParent i hC k))

end KVF

end MotivicDuality.Section2
