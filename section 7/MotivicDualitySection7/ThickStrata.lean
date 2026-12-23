import MotivicDualitySection7.CyclicTube
import MotivicDualitySection7.UniformLift
import MotivicDualitySection4.LogTensor

/-! # Strata of the thickened tube and their refined volumes -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section7

open Classical AlgebraicGeometry CategoryTheory
open FirstOrder FirstOrder.Language
open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open MotivicDuality.Section3 MotivicDuality.Section4
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section3 DiamondIntegral.Section5 EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Hm
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4
open scoped BigOperators

open private nearbyTubeCentres_constructible nearbyStratumPoint nearbyStratumProjection
  nearbyStratumProjection_value nearbyStratumProjection_injective from MotivicDualitySection2.NearbyTube
open private leadingTermMap from MotivicDualitySection2.ResidueCharts

section Partition

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a) {d : ℕ}
variable (j : c.pres.index) (T : NearbyTubeStratification hX f a c hc d j) (m : ℕ+)

local notation "i" => nearbyTubeChart hX f a c hc j
local notation "n" => a.n i
local notation "I" => NearbyTubeStratumIndex hX f a c hc d j

private abbrev thickPiece := (thickTubeSet hX f a c hc m).piece j

local notation "B" => thickPiece hX f a c hc j m

private abbrev centreDomain (k : I) := a.integralReductionPoints i (T.centres k) (T.constructible k)

private def thickSourceDomain (k : I) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (n + 1) 0) :=
  (B).A.domain.inter ⟨_, (centreDomain hX f a c hc j T k).definable.preimage
    (universalMixedCoordinateMap S_base.real Fin.castSucc id)⟩

private abbrev thickSource (k : I) : LabelledVFObject (c.labels j).toGammaGroundDefSet :=
  (B).restrict (thickSourceDomain hX f a c hc j T m k) (fun _ hz => hz.1)

private theorem thickSourceDomain_disjoint :
    Pairwise fun k l : I => Disjoint (thickSourceDomain hX f a c hc j T m k).carrier
      (thickSourceDomain hX f a c hc j T m l).carrier := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro z hz hw
  have hk := hz.2.2
  have hl := hw.2.2
  obtain ⟨b, _, hb⟩ := (T.partition _).mp (T.subset k hk).1.1
  exact hkl ((hb k hk).trans (hb l hl).symm)

private theorem thickSourceDomain_cover :
    (⋃ k : I, (thickSourceDomain hX f a c hc j T m k).carrier) = (B).A.domain.carrier := by
  ext z
  constructor
  · intro hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    exact hk.1
  · intro hz
    obtain ⟨x, hx, hC, _, _, hcoords⟩ := (thickTubeSet_mem_iff hX f a c hc m j z).mp hz
    obtain ⟨k, hk, _⟩ := (T.partition _).mp hC
    refine Set.mem_iUnion.mpr ⟨k, hz, ?_⟩
    change tubeBaseTuple z ∈ (centreDomain hX f a c hc j T k).carrier
    rw [← hcoords]
    exact (a.integralPointsEquiv_mem_integralReductionPoints i _ _ ⟨x, hx⟩).mpr hk

private theorem mem_thickSourceDomain (k : I) (z : (rawMixedSpace (M := 𝕌) (n + 1) 0).Carrier) :
    z ∈ (thickSourceDomain hX f a c hc j T m k).carrier ↔
      tubeBaseTuple z ∈ (centreDomain hX f a c hc j T k).carrier ∧ z.1 (Fin.last n) ≠ 0 ∧
      rv 𝕌 (MvPolynomial.aeval (tubeBaseTuple z).1 (chartFunction f a i) : VFU) =
        rv 𝕌 (twistUniformizer * z.1 (Fin.last n) ^ (m : ℕ)) := by
  change (_ ∧ z.1 (Fin.last n) ≠ 0 ∧ _) ∧
    tubeBaseTuple z ∈ (centreDomain hX f a c hc j T k).carrier ↔ _
  constructor
  · rintro ⟨⟨_, hw, hf⟩, hq⟩
    exact ⟨hq, hw, hf⟩
  · rintro ⟨hq, hw, hf⟩
    exact ⟨⟨⟨hq.1, (T.subset k hq.2).1.1⟩, hw, hf⟩, hq⟩

variable (k : NearbyTubeStratumIndex hX f a c hc d j)

local notation "s" => stratumLabels hX f a c hc j T k

private def stratumRV (q : (rawMixedSpace (M := 𝕌) n 0).Carrier) : Fin s → RV0U :=
  Fin.append (fun l => rv 𝕌 (q.1 (T.centreIndices k l).val))
    (fun l => rv 𝕌 (MvPolynomial.aeval q.1 (nearbyTubePolynomials hX f a c hc j l)))

/-- A code comes from an integral chart tuple with the prescribed centre and function leading term. -/
private theorem mem_stratumCodes_iff_integralTuple (τ : VFU) (p : (rawMixedSpace (M := 𝕌) d s).Carrier) :
    Sum.elim (fun _ => τ.val) (mixedValues p) ∈ stratumCodes hX f a c hc j T k ↔
      ∃ q : centreDomain hX f a c hc j T k,
        rv 𝕌 (MvPolynomial.aeval q.val.1 (chartFunction f a i) : VFU) = rv 𝕌 τ ∧
        (q.val.1 ∘ k.1, stratumRV hX f a c hc j T k q.val) = p := by
  constructor
  · rintro ⟨z, hz, hf, hy, hcentre, hlabel⟩
    obtain ⟨q, hq, rfl⟩ := (DiamondIntegral.Section8.Remark815.mem_preimage_iff ambient _ z).mp hz
    refine ⟨⟨q, hq⟩, ?_, Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      rw [rv_val, rv_val, ← polyCode_eq Sum.inl _ (mixedValues q) q.1 (fun _ => rfl)]
      exact hf
    · funext e
      exact Subtype.ext (hy e).symm
    · funext l
      apply Subtype.ext
      refine Fin.addCases (fun l => ?_) (fun l => ?_) l
      · dsimp only [Prod.snd]
        rw [stratumRV, Fin.append_left]
        exact (hcentre l).symm
      · dsimp only [Prod.snd]
        rw [stratumRV, Fin.append_right, rv_val,
          ← polyCode_eq Sum.inl _ (mixedValues q) q.1 (fun _ => rfl)]
        exact (hlabel l).symm
  · rintro ⟨⟨q, hq⟩, hf, rfl⟩
    refine ⟨mixedValues q, (DiamondIntegral.Section8.Remark815.mem_preimage_iff ambient _ _).mpr
      ⟨q, hq, rfl⟩, ?_, fun e => rfl, fun l => ?_, fun l => ?_⟩
    · change iRv (polyCode Sum.inl _ (mixedValues q)) = iRv τ.val
      rw [polyCode_eq Sum.inl _ (mixedValues q) q.1 (fun _ => rfl)]
      exact congrArg Subtype.val hf
    · change (stratumRV hX f a c hc j T k q (Fin.castAdd _ l)).val = _
      rw [stratumRV, Fin.append_left]
      rfl
    · change (stratumRV hX f a c hc j T k q (Fin.natAdd _ l)).val = _
      rw [stratumRV, Fin.append_right, rv_val, polyCode_eq Sum.inl _ (mixedValues q) q.1 (fun _ => rfl)]

private def thickTuple (z : (rawMixedSpace (M := 𝕌) (n + 1) 0).Carrier) :
    (rawMixedSpace (M := 𝕌) (d + 1) s).Carrier :=
  (Fin.snoc (α := fun _ => VFU) ((tubeBaseTuple z).1 ∘ k.1) (z.1 (Fin.last n)),
    stratumRV hX f a c hc j T k (tubeBaseTuple z))

private theorem thickTuple_mem (z : thickSourceDomain hX f a c hc j T m k) :
    thickTuple hX f a c hc j T k z.val ∈ (thickStratum hX f a c hc j T k m).A.domain.carrier := by
  obtain ⟨hq, hw, hf⟩ := (mem_thickSourceDomain hX f a c hc j T m k z.val).mp z.property
  rw [mem_thickStratum, mem_stratumCodes_iff_integralTuple]
  refine ⟨?_, ⟨tubeBaseTuple z.val, hq⟩, ?_, ?_⟩
  · simpa only [thickTuple, Fin.snoc_last] using hw
  · simpa only [thickTuple, Fin.snoc_last] using hf
  · simp only [thickTuple, Fin.init_snoc]

private theorem thickTuple_surjective (p : (thickStratum hX f a c hc j T k m).A.domain) :
    ∃ z : thickSourceDomain hX f a c hc j T m k, thickTuple hX f a c hc j T k z.val = p.val := by
  have hp := (mem_thickStratum hX f a c hc j T k m p.val).mp p.property
  obtain ⟨q, hf, hcoords⟩ := (mem_stratumCodes_iff_integralTuple hX f a c hc j T k _ _).mp hp.2
  let z : (rawMixedSpace (M := 𝕌) (n + 1) 0).Carrier :=
    (Fin.snoc (α := fun _ => VFU) q.val.1 (p.val.1 (Fin.last d)), q.val.2)
  have hbase : tubeBaseTuple z = q.val := by
    apply Prod.ext
    · exact Fin.init_snoc (α := fun _ : Fin (n + 1) => VFU) (p.val.1 (Fin.last d)) q.val.1
    · rfl
  have hlast : z.1 (Fin.last n) = p.val.1 (Fin.last d) :=
    Fin.snoc_last (α := fun _ : Fin (n + 1) => VFU) (p.val.1 (Fin.last d)) q.val.1
  refine ⟨⟨z, (mem_thickSourceDomain hX f a c hc j T m k z).mpr ?_⟩, ?_⟩
  · rw [hbase, hlast]
    exact ⟨q.property, hp.1, hf⟩
  · change thickTuple hX f a c hc j T k z = p.val
    rw [thickTuple, hbase, hlast]
    apply Prod.ext
    · have hy : q.val.1 ∘ k.1 = Fin.init p.val.1 := congrArg Prod.fst hcoords
      change Fin.snoc (α := fun _ => VFU) (q.val.1 ∘ k.1) (p.val.1 (Fin.last d)) = p.val.1
      rw [hy, Fin.snoc_init_self]
    · exact congrArg (fun t : (rawMixedSpace (M := 𝕌) d s).Carrier => t.2) hcoords

/-- The selected field coordinates and centre leading terms recover the integral chart tuple. -/
private theorem thickTuple_injective :
    Function.Injective (fun z : thickSourceDomain hX f a c hc j T m k =>
      thickTuple hX f a c hc j T k z.val) := by
  intro x y hxy
  let q (z : thickSourceDomain hX f a c hc j T m k) : centreDomain hX f a c hc j T k :=
    ⟨tubeBaseTuple z.val, z.property.2⟩
  have hbase : q x = q y := by
    let D := centreDomain hX f a c hc j T k
    have hD : D.carrier ⊆ (a.integralPoints i).carrier := fun _ hz => hz.1
    apply nearbyStratumProjection_injective a i k.1 k.2 D hD
      (fun z => (T.subset k z.property.2).1.2) (fun z => (T.subset k z.property.2).2)
    apply Subtype.ext
    rw [nearbyStratumProjection_value, nearbyStratumProjection_value]
    apply Prod.ext
    · have h := congrArg (fun p => Fin.init p.1) hxy
      simpa only [thickTuple, Fin.init_snoc] using h
    · change (fun l => rv 𝕌 ((tubeBaseTuple x.val).1 (T.centreIndices k l).val)) =
        (fun l => rv 𝕌 ((tubeBaseTuple y.val).1 (T.centreIndices k l).val))
      funext l
      have hl := congrFun (congrArg Prod.snd hxy) (Fin.castAdd (c.dim j) l)
      simpa only [thickTuple, stratumRV, Fin.append_left] using hl
  have hlast := congrArg (fun p => p.1 (Fin.last d)) hxy
  simp only [thickTuple, Fin.snoc_last] at hlast
  apply Subtype.ext
  apply Prod.ext
  · calc
      x.val.1 = Fin.snoc (tubeBaseTuple x.val).1 (x.val.1 (Fin.last n)) := (Fin.snoc_init_self _).symm
      _ = Fin.snoc (tubeBaseTuple y.val).1 (y.val.1 (Fin.last n)) := by
        rw [show (tubeBaseTuple x.val).1 = (tubeBaseTuple y.val).1 from congrArg (fun z => z.val.1) hbase,
          hlast]
      _ = y.val.1 := Fin.snoc_init_self _
  · exact congrArg (fun z => z.val.2) hbase

local notation "D" => thickSourceDomain hX f a c hc j T m k
local notation "A" => thickSource hX f a c hc j T m k
local notation "Y" => thickStratum hX f a c hc j T k m

private def thickProjection : GammaGroundMap D
    (GammaGroundDefSet.univ ambient.hc S_base (rawMixedSpace (M := 𝕌) (d + 1) s)) := by
  let vf := (GammaGroundMap.ofGlobal _ (GammaGroundDefSet.univ ambient.hc S_base
      (rawVFSpace (M := 𝕌) (d + 1)))
      (universalProductFst (rawVFSpace (M := 𝕌) (d + 1)) (rawRVSpace 0) S_base.real)
      (fun _ => Set.mem_univ _)).comp
    (nativeMixedCoordinateMap D (Fin.snoc (fun e => (k.1 e).castSucc) (Fin.last n)) Fin.elim0)
  let centre := (leadingTermMap _).comp (nativeMixedCoordinateMap D
    (fun l => (T.centreIndices k l).val.castSucc) Fin.elim0)
  let labels := centre.pair (A).h
  let append := GammaGroundMap.ofGlobal labels.image
    (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) s))
    (rvAppendMap S_base.real (T.graph k).A.rvArity (c.dim j)) (fun _ => Set.mem_univ _)
  exact (vf.pair (append.comp labels.toImage)).corestrict (fun _ => Set.mem_univ _)

private theorem thickProjection_apply (z : D) :
    (thickProjection hX f a c hc j T m k z).val = thickTuple hX f a c hc j T k z.val := by
  apply Prod.ext
  · change z.val.1 ∘ Fin.snoc (fun e => (k.1 e).castSucc) (Fin.last n) = _
    exact Fin.comp_snoc _ _ _
  · change Fin.append (fun l => rv 𝕌 ((tubeBaseTuple z.val).1 (T.centreIndices k l).val))
      ((B).h ⟨z.val, z.property.1⟩).val = stratumRV hX f a c hc j T k (tubeBaseTuple z.val)
    rw [thickTubeSet_label, stratumRV]

/-- The étale coordinates, thickening parameter, and leading terms identify each labelled stratum. -/
private def thickStratumIso : LabelledVFIso (A) (Y) := by
  let P : GammaGroundMap D (Y).A.domain := (thickProjection hX f a c hc j T m k).corestrict (fun z => by
    rw [thickProjection_apply]
    exact thickTuple_mem hX f a c hc j T m k z)
  refine ⟨⟨P, ?_, ?_⟩, ?_⟩
  · intro x y h
    apply thickTuple_injective hX f a c hc j T m k
    have he : (thickProjection hX f a c hc j T m k x).val =
        (thickProjection hX f a c hc j T m k y).val := congrArg (fun t : (Y).A.domain => t.val) h
    simpa only [thickProjection_apply] using he
  · intro p
    obtain ⟨z, hz⟩ := thickTuple_surjective hX f a c hc j T m k p
    refine ⟨z, Subtype.ext ?_⟩
    change (thickProjection hX f a c hc j T m k z).val = p.val
    rw [thickProjection_apply, hz]
  · intro z
    apply Subtype.ext
    rw [thickStratum_label]
    change (thickProjection hX f a c hc j T m k z).val.2 ∘ _ = ((B).h ⟨z.val, z.property.1⟩).val
    rw [thickProjection_apply, thickTuple, stratumRV, thickTubeSet_label]
    funext l
    simp only [Function.comp_apply, Fin.append_right]

end Partition

local instance thickStrataChartFintype {S : Object} (c : ResidueChart S) :
    Fintype c.pres.index := c.pres.finite

local instance thickStrataEmbImmersion {S : Object} (c : ResidueChart S) (j : c.pres.index) :
    IsImmersion (c.emb j).hom := c.emb_immersion j

local instance thickStrataPresentationImmersion {S : Object} {P : Set S.scheme}
    (p : ImmersedPresentation S P) (j : p.index) :
    IsImmersion (p.inclusion j).hom := p.immersion j

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a) {d : ℕ}
variable (m : ℕ+) (T : ∀ j, NearbyTubeStratification hX f a c hc d j)

/-- The piece `j` of `B_m` is the sum of its strata. -/
theorem cls_thickTubeSet_piece (j : c.pres.index) :
    KVF.cls (thickTubeSet hX f a c hc m) j =
      ∑ k, KLabelledVF.cls (thickStratum hX f a c hc j (T j) k m) := by
  refine (KLabelledVF.cls_partition ((thickTubeSet hX f a c hc m).piece j)
    (thickSourceDomain hX f a c hc j (T j) m) (fun _ _ hz => hz.1)
    (thickSourceDomain_disjoint hX f a c hc j (T j) m)
    (thickSourceDomain_cover hX f a c hc j (T j) m)).trans ?_
  exact Finset.sum_congr rfl fun k _ => KLabelledVF.cls_iso (thickStratumIso hX f a c hc j (T j) m k)

private theorem logEval_integral_eq_sum {e : ℕ} (Λ : ResidueLabels e) {ι : Type}
    [indexFintype : Fintype ι] (A : LabelledVFObject Λ.toGammaGroundDefSet)
    (B : ι → LabelledVFObject Λ.toGammaGroundDefSet)
    (h : KLabelledVF.cls A = ∑ i, KLabelledVF.cls (B i)) :
    logEval Λ (integral A) = ∑ i, logEval Λ (integral (B i)) := by
  let F := KLabelledVF.lift integral (fun g => integral_iso g) integral_scissors
    (integral_empty Λ.toGammaGroundDefSet)
  have hF := congrArg F h
  simp only [map_sum, F, KLabelledVF.lift_cls] at hF
  rw [hF, map_sum]

/-- The refined volume of `B_m` from the joint objects of its strata. -/
theorem volLog_thickTubeSet_strata :
    volLog c (KVF.cls (thickTubeSet hX f a c hc m)) =
      ∑ j, RefinedModule.map (RS.push (c.pres.inclusion j) ∘ₗ RS.restrict (c.emb j))
        (∑ k, logEval (c.labels j) (labelledClass (jointObject hX f a c hc j (T j) k m))) := by
  rw [volLog_cls]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [logEval_integral_eq_sum (c.labels j) ((thickTubeSet hX f a c hc m).piece j)
    (fun k => thickStratum hX f a c hc j (T j) k m) (cls_thickTubeSet_piece hX f a c hc m T j)]
  simp only [integral_thickStratum]

/-- The refined volume of `A_t` from the base objects of its strata. -/
theorem volLog_nearbyTube_strata :
    volLog c (KVF.cls (nearbyTube hX f a c hc)) =
      ∑ j, RefinedModule.map (RS.push (c.pres.inclusion j) ∘ₗ RS.restrict (c.emb j))
        (∑ k, logEval (c.labels j) (labelledClass (baseObject hX f a c hc j (T j) k))) := by
  rw [volLog_cls]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [logEval_integral_eq_sum (c.labels j) ((nearbyTube hX f a c hc).piece j)
    (T j).graph (T j).sum_cls.symm]
  simp only [integral_graph]

end MotivicDuality.Section7
