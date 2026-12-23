import MotivicDualitySection7.UniformLift
import MotivicDualitySection7.RVBase
import MotivicDualitySection7.AngleInvariance
import MotivicDualitySection7.ConeEuler
import MotivicDualitySection7.ConeWeight
import MotivicDualitySection4.LogTensor
import «section 6».RVScalarArithmeticMaps

/-!
# Joint relative product presentations of the uniform RV families

A single relative decomposition at the uniformizer gives families of product pieces over
the complex constants. After clearing the residue slopes, the joint object uses the same
labelled residue factors with the corresponding value-group cones.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section7

open Classical AlgebraicGeometry CategoryTheory
open FirstOrder FirstOrder.Language
open MotivicDuality.Section2 MotivicDuality.Section2.Labelled MotivicDuality.Section4
open DiamondIntegral.Section2 (rv)
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section4.Section3RVCodeBridge
open GammaRVChartPresentation
open DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section6
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Milnor (piV tN)
open DiamondIntegral.Section8.PuiseuxValues (one_lt_uniformizerValue)
open DiamondIntegral.Section8.Remark815 (EE EE_value CC_mem)
open DiamondIntegral.Section8.GammaCells
open GammaOrderLogic GammaDefinableEuler EulerFunction
open DiamondIntegral.Section8.Hm (Lunit)
open DiamondIntegral.Section8.SameType
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4

open scoped PNat

/-- The support of a value-group piece in its Euler chart. -/
abbrev jointGammaSupport {n : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base n) :
    Set (Fin n → GammaU) :=
  (Section3GammaChartBridge.chart I).support

/-- Computing the Euler characteristic in any equal presentation of the support. -/
theorem jointGammaEuler_eq_chi {n l : ℕ} (I : GammaGroundGammaPiece ambient.hc S_base n)
    (h : n = l) {A : Set (Fin l → GammaU)} (hA : GammaDefinable S_base A)
    (hs : h ▸ jointGammaSupport I = A) (kind : EulerKind) :
    gammaEuler small_S kind I = χ kind l A hA := by
  subst l
  change jointGammaSupport I = A at hs
  subst A
  rfl

section Transport

private abbrev uniformizerRV : RV0U := rv 𝕌 (tN ambient)

private def rvFibre {I : Type} (A : Set (Unit ⊕ I → 𝕌)) (u : RV0U) :
    Set (I → 𝕌) :=
  fibre A (fun _ => u.val)

private def PositiveRV (u : RV0U) : Prop :=
  ∃ τ : VFU, τ ≠ 0 ∧ 1 < Values.vfValueHom τ ∧ rv 𝕌 τ = u

private theorem constants_mem_EE :
    ∀ c ∈ CCs, ∃ h : iVF c, (⟨c, h⟩ : VFU) ∈ EE ambient :=
  fun c hc => ⟨S0s_vf c (CCs_sub_S0s hc), CC_mem ambient c hc _⟩

private theorem transferRV {D : Set (Unit → 𝕌)}
    (hD : CCs.Definable LRV D) (ht : (fun _ => uniformizerRV.val) ∈ D)
    {u : RV0U} (hu : PositiveRV u) : (fun _ => u.val) ∈ D := by
  open DiamondIntegral.Section8.Remark815 in
  obtain ⟨τ, hτ0, hτ, rfl⟩ := hu
  have h0 : tN ambient ≠ 0 := fun h =>
    DiamondIntegral.Section8.Remark815.rvt_ne_zero ambient
      ((CanonicalRV.encodedRv_zero_iff _).mpr h)
  have hD' : CCs.Definable₁ LRV {x : 𝕌 | (fun _ => iRv x) ∈ D} :=
    hD.preimage_map (fun _ => rvCoord_definableFun CCs (0 : Fin 1))
  exact (positive_type_set (DiamondIntegral.Section8.Remark815.EE ambient)
    (DiamondIntegral.Section8.Remark815.EE_value ambient) ambient.hc
    constants_mem_EE
    _ hD' (tN ambient) τ h0 hτ0 (DiamondIntegral.Section8.Remark815.one_lt_tN ambient) hτ).mp ht

private theorem definable_sortedRV {I : Type} [finiteI : Finite I] (C : Set 𝕌) :
    C.Definable LRV {z : I → 𝕌 | ∀ i, iRV (z i)} := by
  have h (i : I) : C.Definable LRV {z : I → 𝕌 | iRV (z i)} :=
    ((definableAt_sort C .rv).raw_definable).preimage_comp (fun _ : Fin 1 => i)
  convert Set.definable_iInter_of_finite h using 1
  ext z
  simp

private theorem fieldToRVFamily {I : Type} [finiteI : Finite I]
    {A : Set (Unit ⊕ I → 𝕌)} (hA : CCs.Definable LRV A) :
    CCs.Definable LRV {w : Unit ⊕ I → 𝕌 | (∀ i : I, iRV (w (.inr i))) ∧
      ∃ τ : VFU, iRv τ.val = w (.inl ()) ∧
        Sum.elim (fun _ : Unit => τ.val) (w ∘ Sum.inr) ∈ A} := by
  let J := Unit ⊕ I
  let q : J → J ⊕ Unit := Sum.elim (fun _ => .inr ()) (fun i => .inl (.inr i))
  have hs := (definable_sortedRV (I := I) CCs).preimage_comp (Sum.inr : I → J)
  have hvf : CCs.Definable LRV {z : J ⊕ Unit → 𝕌 | iVF (z (.inr ()))} :=
    ((definableAt_sort CCs .vf).raw_definable).preimage_comp (fun _ : Fin 1 => Sum.inr ())
  have heq : CCs.Definable LRV {z : J ⊕ Unit → 𝕌 | iRv (z (.inr ())) = z (.inl (.inl ()))} :=
    (rvCoord_definableFun CCs _).ofPred_eq (Set.DefinableFun.proj LRV)
  have h := hs.inter ((hvf.inter (heq.inter (hA.preimage_comp q))).exists_of_finite)
  convert h using 1
  ext w
  constructor
  · rintro ⟨hw, τ, hτ, hτA⟩
    refine ⟨hw, fun _ => τ.val, τ.property, hτ, ?_⟩
    have he : Sum.elim w (fun _ : Unit => τ.val) ∘ q =
        Sum.elim (fun _ : Unit => τ.val) (w ∘ Sum.inr) := by
      funext i
      cases i <;> rfl
    rwa [Set.mem_preimage, he]
  · rintro ⟨hw, τ, hτ, hτr, hτA⟩
    refine ⟨hw, ⟨τ (), hτ⟩, hτr, ?_⟩
    have he : Sum.elim w τ ∘ q =
        Sum.elim (fun _ : Unit => τ ()) (w ∘ Sum.inr) := by
      funext i
      cases i <;> rfl
    exact he ▸ hτA

/-- A family of RV tuples over the constants with prescribed fibre at the uniformizer. -/
private structure RVFamily {I : Type} (A : Set (I → 𝕌)) where
  set : Set (Unit ⊕ I → 𝕌)
  definable : CCs.Definable LRV set
  base : rvFibre set uniformizerRV = A
  sorted : ∀ u x, x ∈ rvFibre set u → ∀ i, iRV (x i)

private def extractRVFamily {I : Type} [finiteI : Finite I] {A : Set (I → 𝕌)}
    (hA : S0s.Definable LRV A) (hs : ∀ x ∈ A, ∀ i, iRV (x i)) : RVFamily A := by
  let F := Classical.choose (definable_extract_param
    (DiamondIntegral.Section8.Remark815.S0_insert ambient) hA)
  have hF := Classical.choose_spec (definable_extract_param
    (DiamondIntegral.Section8.Remark815.S0_insert ambient) hA)
  refine ⟨{w | (∀ i : I, iRV (w (.inr i))) ∧ ∃ τ : VFU, iRv τ.val = w (.inl ()) ∧
      Sum.elim (fun _ : Unit => τ.val) (w ∘ Sum.inr) ∈ F},
    fieldToRVFamily hF.1, ?_, fun _ _ h => h.1⟩
  ext x
  constructor
  · rintro ⟨hx, τ, hτ, hτF⟩
    have hr : rv 𝕌 (tN ambient) = rv 𝕌 τ := Subtype.ext hτ.symm
    exact (hF.2 x).mpr ((same_type_sum (DiamondIntegral.Section8.Remark815.EE ambient)
      (DiamondIntegral.Section8.Remark815.EE_value ambient) ambient.hc
      (DiamondIntegral.Section8.Remark815.CC_mem ambient) F hF.1
      (DiamondIntegral.Section8.Remark815.one_lt_tN ambient) hr x hx).mpr hτF)
  · intro hx
    exact ⟨hs x hx, tN ambient, rfl, (hF.2 x).mp hx⟩

private theorem groundSorted_definable_S0 {I : Type} [finiteI : Finite I] {A : Set (I → 𝕌)}
    (hA : GammaGroundRawDefinable ambient.hc S_base A)
    (hs : ∀ x ∈ A, ∀ i, iRV (x i)) : S0s.Definable LRV A := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have hs' : ∀ x ∈ {z : Fin n → 𝕌 | z ∘ e ∈ A}, ∀ i : Fin n, iRV (x i) :=
    fun x hx i => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hs _ hx (e.symm i)
  have hd := rvDefinable_S0 _ ((gammaGroundRawDefinable_iff_sortedBase
    (sn := fun _ : Fin n => .rv) hs').mp (hA.preimage_comp e))
  convert hd.preimage_comp e.symm using 1
  ext x
  simp [Function.comp_def]

private theorem rawDomain_sorted {n : ℕ} (A : Labels n) :
    ∀ x ∈ rawDomain A, ∀ i, iRV (x i) := by
  rintro _ ⟨x, hx, rfl⟩ i
  exact (x i).property

private def domainRVFamily {n : ℕ} (A : Labels n) : RVFamily (rawDomain A) :=
  extractRVFamily (gammaGround_rv_definable_S0 A) (rawDomain_sorted A)

private def gammaRVFamily {n : ℕ} (A : GammaGroundGammaPiece ambient.hc S_base n) :
    RVFamily (GammaRVChartPresentation.sharp A.carrier) :=
  extractRVFamily (gammaGround_gamma_definable_S0 A)
    (Section3GammaRVCodeBridge.rawDomain_codeLift A ▸
      rawDomain_sorted (gammaGroundGammaRVCodeLift A).domain)

section GraphCodes

variable {a b c : ℕ}
variable {A : Labels a} {B : Labels b} {C : Labels c}

private def labelGraphCodes (f : GammaGroundMap A B) : Set (Fin a ⊕ Fin b → 𝕌) :=
  {w | ∃ x : A, w = Sum.elim (rvValues x.val) (rvValues (f x).val)}

private def productGraphCodes (f : GammaGroundMap A (B.prod C)) :
    Set (Fin a ⊕ (Fin b ⊕ Fin c) → 𝕌) :=
  {w | ∃ x : A, w = Sum.elim (rvValues x.val)
    (Sum.elim (rvValues (f x).val.1) (rvValues (f x).val.2))}

private theorem labelGraphCodes_definable (f : GammaGroundMap A B) :
    GammaGroundRawDefinable ambient.hc S_base (labelGraphCodes f) := by
  apply f.raw_graph_definable.congr
  intro w
  constructor
  · rintro ⟨hx, hy, x, he₁, he₂⟩
    have h₁ : rvValues x.val = w ∘ Sum.inl := by rw [he₁, SpecialTransformations.Section4.rvValues_decode]
    have h₂ : rvValues (f x).val = w ∘ Sum.inr := by rw [he₂, SpecialTransformations.Section4.rvValues_decode]
    exact ⟨x, by rw [h₁, h₂, Sum.elim_comp_inl_inr]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Set.mem_range_self x.val, Set.mem_range_self (f x).val, x, ?_, ?_⟩
    · apply rvValues_injective
      rw [SpecialTransformations.Section4.rvValues_decode]
      rfl
    · apply rvValues_injective
      rw [SpecialTransformations.Section4.rvValues_decode]
      rfl

private theorem productGraphCodes_definable (f : GammaGroundMap A (B.prod C)) :
    GammaGroundRawDefinable ambient.hc S_base (productGraphCodes f) := by
  apply f.raw_graph_definable.congr
  intro w
  constructor
  · rintro ⟨hx, ⟨hy, hz⟩, x, he₁, he₂⟩
    have h₁ : rvValues x.val = w ∘ Sum.inl := by rw [he₁, SpecialTransformations.Section4.rvValues_decode]
    have h₂ : rvValues (f x).val.1 = (w ∘ Sum.inr) ∘ Sum.inl := by
      rw [he₂]
      exact SpecialTransformations.Section4.rvValues_decode _
    have h₃ : rvValues (f x).val.2 = (w ∘ Sum.inr) ∘ Sum.inr := by
      rw [he₂]
      exact SpecialTransformations.Section4.rvValues_decode _
    exact ⟨x, by rw [h₁, h₂, h₃, Sum.elim_comp_inl_inr, Sum.elim_comp_inl_inr]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨Set.mem_range_self x.val, ⟨Set.mem_range_self (f x).val.1,
      Set.mem_range_self (f x).val.2⟩, x, ?_, Prod.ext ?_ ?_⟩
    · apply rvValues_injective
      rw [SpecialTransformations.Section4.rvValues_decode]
      rfl
    · change (f x).val.1 = (rawRVSpace b).decode
        ⟨rvValues (f x).val.1, Set.mem_range_self _⟩
      apply rvValues_injective
      rw [SpecialTransformations.Section4.rvValues_decode]
    · change (f x).val.2 = (rawRVSpace c).decode
        ⟨rvValues (f x).val.2, Set.mem_range_self _⟩
      apply rvValues_injective
      rw [SpecialTransformations.Section4.rvValues_decode]

private def labelRVFamily (f : GammaGroundMap A B) : RVFamily (labelGraphCodes f) :=
  extractRVFamily (groundSorted_definable_S0 (labelGraphCodes_definable f) (by
    rintro _ ⟨x, rfl⟩ (i | i)
    · exact (x.val i).property
    · exact ((f x).val i).property)) (by
    rintro _ ⟨x, rfl⟩ (i | i)
    · exact (x.val i).property
    · exact ((f x).val i).property)

private def productRVFamily (f : GammaGroundMap A (B.prod C)) : RVFamily (productGraphCodes f) :=
  extractRVFamily (groundSorted_definable_S0 (productGraphCodes_definable f) (by
    rintro _ ⟨x, rfl⟩ (i | (i | i))
    · exact (x.val i).property
    · exact ((f x).val.1 i).property
    · exact ((f x).val.2 i).property)) (by
    rintro _ ⟨x, rfl⟩ (i | (i | i))
    · exact (x.val i).property
    · exact ((f x).val.1 i).property
    · exact ((f x).val.2 i).property)

end GraphCodes

section PieceFamily

variable {e d : ℕ} {Λ : Labels e} {X : LabelledRVObject Λ d}

/-- Families of the source, factors and maps of a relative product piece. -/
private structure PieceFamily (P : RelativeProductPiece X) where
  source : RVFamily (rawDomain P.source)
  residue : RVFamily (rawDomain P.residue.obj.domain)
  gamma : RVFamily (GammaRVChartPresentation.sharp P.gamma.carrier)
  bijection : RVFamily (productGraphCodes P.bij.map)
  label : RVFamily (labelGraphCodes P.label)

private def pieceFamily (P : RelativeProductPiece X) : PieceFamily P :=
  ⟨domainRVFamily P.source, domainRVFamily P.residue.obj.domain, gammaRVFamily P.gamma,
    productRVFamily P.bij.map, labelRVFamily P.label⟩

variable {P : RelativeProductPiece X}

private abbrev PieceFamily.src (Q : PieceFamily P) := Q.source.set
private abbrev PieceFamily.res (Q : PieceFamily P) := Q.residue.set
private abbrev PieceFamily.gam (Q : PieceFamily P) := Q.gamma.set
private abbrev PieceFamily.bij (Q : PieceFamily P) := Q.bijection.set
private abbrev PieceFamily.lab (Q : PieceFamily P) := Q.label.set

end PieceFamily

private theorem labelGraphCodes_mem {a b : ℕ} {A : Labels a} {B : Labels b}
    (f : GammaGroundMap A B) (x : Fin a → 𝕌) (y : Fin b → 𝕌) :
    Sum.elim x y ∈ labelGraphCodes f ↔
      ∃ w : A, rvValues w.val = x ∧ rvValues (f w).val = y := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_, ?_⟩
    · exact congrArg (fun p => p ∘ Sum.inl) hw.symm
    · exact congrArg (fun p => p ∘ Sum.inr) hw.symm
  · rintro ⟨w, rfl, rfl⟩
    exact ⟨w, rfl⟩

private theorem productGraphCodes_mem {a b c : ℕ} {A : Labels a} {B : Labels b} {C : Labels c}
    (f : GammaGroundMap A (B.prod C)) (x : Fin a → 𝕌) (y : Fin b ⊕ Fin c → 𝕌) :
    Sum.elim x y ∈ productGraphCodes f ↔
      ∃ w : A, rvValues w.val = x ∧
        Sum.elim (rvValues (f w).val.1) (rvValues (f w).val.2) = y := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_, ?_⟩
    · exact congrArg (fun p => p ∘ Sum.inl) hw.symm
    · exact congrArg (fun p => p ∘ Sum.inr) hw.symm
  · rintro ⟨w, rfl, rfl⟩
    exact ⟨w, rfl⟩

private theorem raw_product_bijGraph {a b c : ℕ} {A : Labels a} {B : Labels b} {C : Labels c}
    (f : GammaGroundBijection A (B.prod C)) :
    BijGraph (rawDomain A) {z | z ∘ Sum.inl ∈ rawDomain B ∧ z ∘ Sum.inr ∈ rawDomain C}
      (productGraphCodes f.map) := by
  rw [bijGraph_iff]
  simp only [productGraphCodes_mem]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro x z ⟨w, rfl, rfl⟩
    exact ⟨⟨w.val, w.property, rfl⟩,
      ⟨(f.map w).val.1, (f.map w).property.1, rfl⟩, ⟨(f.map w).val.2, (f.map w).property.2, rfl⟩⟩
  · rintro x ⟨w, hw, rfl⟩
    let v : A := ⟨w, hw⟩
    exact ⟨_, v, rfl, rfl⟩
  · rintro x z z' ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
    have he : w = w' := Subtype.ext (rvValues_injective (hw.trans hw'.symm))
    rw [he]
  · rintro z ⟨⟨y₁, hy₁, he₁⟩, ⟨y₂, hy₂, he₂⟩⟩
    obtain ⟨w, hw⟩ := f.bijective.2 ⟨(y₁, y₂), hy₁, hy₂⟩
    refine ⟨_, w, rfl, ?_⟩
    have he : (f.map w).val = (y₁, y₂) := congrArg Subtype.val hw
    rw [he]
    change Sum.elim (rvValues y₁) (rvValues y₂) = z
    rw [he₁, he₂, Sum.elim_comp_inl_inr]
  · rintro x x' z ⟨w, rfl, hw⟩ ⟨w', rfl, hw'⟩
    have he := hw.trans hw'.symm
    have hf : (f.map w).val = (f.map w').val := Prod.ext
      (rvValues_injective (congrArg (fun p => p ∘ Sum.inl) he))
      (rvValues_injective (congrArg (fun p => p ∘ Sum.inr) he))
    rw [f.bijective.1 (Subtype.ext hf)]

private theorem fibre_reindex_definable {I J : Type} {A : Set (Unit ⊕ I → 𝕌)}
    (hA : CCs.Definable LRV A) (q : I → J) :
    CCs.Definable LRV {w : Unit ⊕ J → 𝕌 | (w ∘ Sum.inr) ∘ q ∈ fibre A (w ∘ Sum.inl)} := by
  convert hA.preimage_comp (Sum.map id q) using 1
  ext w
  change Sum.elim (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ q) ∈ A ↔ w ∘ Sum.map id q ∈ A
  have he : Sum.elim (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ q) = w ∘ Sum.map id q := by
    funext i
    cases i <;> rfl
  rw [he]

private def productFamily {I J : Type} (A : Set (Unit ⊕ I → 𝕌))
    (B : Set (Unit ⊕ J → 𝕌)) : Set (Unit ⊕ (I ⊕ J) → 𝕌) :=
  {w | (w ∘ Sum.inr) ∘ Sum.inl ∈ fibre A (w ∘ Sum.inl) ∧
    (w ∘ Sum.inr) ∘ Sum.inr ∈ fibre B (w ∘ Sum.inl)}

private theorem productFamily_definable {I J : Type} {A : Set (Unit ⊕ I → 𝕌)}
    {B : Set (Unit ⊕ J → 𝕌)} (hA : CCs.Definable LRV A) (hB : CCs.Definable LRV B) :
    CCs.Definable LRV (productFamily A B) :=
  (fibre_reindex_definable hA (Sum.inl : I → I ⊕ J)).inter
    (fibre_reindex_definable hB (Sum.inr : J → I ⊕ J))

private theorem fibre_productFamily {I J : Type} (A : Set (Unit ⊕ I → 𝕌))
    (B : Set (Unit ⊕ J → 𝕌)) (u : Unit → 𝕌) :
    fibre (productFamily A B) u =
      {z | z ∘ Sum.inl ∈ fibre A u ∧ z ∘ Sum.inr ∈ fibre B u} := by
  ext z
  have h₁ : Sum.elim u z ∘ Sum.inl = u := rfl
  have h₂ : Sum.elim u z ∘ Sum.inr = z := rfl
  change (((Sum.elim u z ∘ Sum.inr) ∘ Sum.inl ∈ fibre A (Sum.elim u z ∘ Sum.inl)) ∧
    ((Sum.elim u z ∘ Sum.inr) ∘ Sum.inr ∈ fibre B (Sum.elim u z ∘ Sum.inl))) ↔ _
  rw [h₁, h₂]
  rfl

section TransportPieces

variable {e d : ℕ} {Λ : Labels e} {X : LabelledRVObject Λ d} {P : RelativeProductPiece X}

private theorem transport_bij (Q : PieceFamily P) {u : RV0U} (hu : PositiveRV u) :
    BijGraph (rvFibre Q.src u)
      {z | z ∘ Sum.inl ∈ rvFibre Q.res u ∧ z ∘ Sum.inr ∈ rvFibre Q.gam u} (rvFibre Q.bij u) := by
  have h := bijGraph_definable Q.source.definable
    (productFamily_definable Q.residue.definable Q.gamma.definable) Q.bijection.definable
  have ht : (fun _ => uniformizerRV.val) ∈
      {v | BijGraph (fibre Q.src v) (fibre (productFamily Q.res Q.gam) v) (fibre Q.bij v)} := by
    change BijGraph (rvFibre Q.src uniformizerRV)
      (fibre (productFamily Q.res Q.gam) (fun _ => uniformizerRV.val))
      (rvFibre Q.bij uniformizerRV)
    rw [fibre_productFamily]
    change BijGraph (rvFibre Q.src uniformizerRV)
      {z | z ∘ Sum.inl ∈ rvFibre Q.res uniformizerRV ∧
        z ∘ Sum.inr ∈ rvFibre Q.gam uniformizerRV} (rvFibre Q.bij uniformizerRV)
    rw [Q.source.base, Q.residue.base, Q.gamma.base, Q.bijection.base, ←
      Section3GammaRVCodeBridge.rawDomain_codeLift]
    exact raw_product_bijGraph P.bij
  have hz := transferRV h ht hu
  change BijGraph (rvFibre Q.src u)
    (fibre (productFamily Q.res Q.gam) (fun _ => u.val)) (rvFibre Q.bij u) at hz
  rw [fibre_productFamily] at hz
  exact hz

private theorem transport_label {block : Fin e → Fin X.arity} (Q : PieceFamily P)
    (hblock : ∀ x : X.domain, (X.label x).val = x.val ∘ block)
    {u : RV0U} (hu : PositiveRV u) {x : Fin X.arity → 𝕌}
    {y : Fin P.residue.obj.arity → 𝕌} {z : Fin P.freeArity → 𝕌}
    (h : Sum.elim x (Sum.elim y z) ∈ rvFibre Q.bij u) :
    Sum.elim y (x ∘ block) ∈ rvFibre Q.lab u := by
  let I := Fin X.arity ⊕ (Fin P.residue.obj.arity ⊕ Fin P.freeArity)
  let q : Fin P.residue.obj.arity ⊕ Fin e → I :=
    Sum.elim (fun i => .inr (.inl i)) (fun i => .inl (block i))
  have hq (p : Unit → 𝕌) (x' : Fin X.arity → 𝕌)
      (y' : Fin P.residue.obj.arity → 𝕌) (z' : Fin P.freeArity → 𝕌) :
      Sum.elim p (Sum.elim x' (Sum.elim y' z')) ∘ (Sum.map id q : Unit ⊕ _ → Unit ⊕ I) =
        Sum.elim p (Sum.elim y' (x' ∘ block)) := by
    funext i
    rcases i with _ | (_ | _) <;> rfl
  have hL := Q.label.definable.preimage_comp (Sum.map id q : Unit ⊕ _ → Unit ⊕ I)
  have hpred := (definable_imp Q.bijection.definable hL).forall_of_finite
  have ht : (fun _ => uniformizerRV.val) ∈
      {v : Unit → 𝕌 | ∀ w : I → 𝕌, Sum.elim v w ∈ Q.bij →
        Sum.elim v w ∘ Sum.map id q ∈ Q.lab} := by
    intro w hw
    change w ∈ rvFibre Q.bij uniformizerRV at hw
    rw [Q.bijection.base] at hw
    obtain ⟨v, rfl⟩ := hw
    let a : P.residue.obj.domain := ⟨(P.bij.map v).val.1, (P.bij.map v).property.1⟩
    have hval : (P.label a).val = v.val ∘ block := by
      exact (congrArg Subtype.val (P.map_label v)).trans
        (hblock ⟨v.val, P.source_subset v.property⟩)
    rw [hq]
    change Sum.elim (rvValues a.val) (rvValues v.val ∘ block) ∈ rvFibre Q.lab uniformizerRV
    rw [Q.label.base]
    apply (labelGraphCodes_mem _ _ _).mpr
    exact ⟨a, rfl, congrArg rvValues hval⟩
  have ht' := transferRV hpred ht hu
  have he := ht' (Sum.elim x (Sum.elim y z)) h
  rw [Set.mem_preimage, hq] at he
  exact he

end TransportPieces

section DomainTransport

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a) {d : ℕ}
variable (j : c.pres.index) (T : NearbyTubeStratification hX f a c hc d j)
variable (k : NearbyTubeStratumIndex hX f a c hc d j)

local notation "U" => baseObject hX f a c hc j T k

private theorem transport_cover (D : RelativeDecomposition U)
    (Q : ∀ i, PieceFamily (D.pieces i)) {u : RV0U} (hu : PositiveRV u)
    (x : Fin (LiftArity hX f a c hc j T k) → RV0U) :
    rvValues x ∈ rvFibre (domainFamily hX f a c hc j T k) u ↔
      ∃ i, rvValues x ∈ rvFibre (Q i).src u := by
  let r := LiftArity hX f a c hc j T k
  let S := ⋃ i, (Q i).src
  let A := domainFamily hX f a c hc j T k
  have hS : CCs.Definable LRV S :=
    Set.definable_iUnion_of_finite (fun i => (Q i).source.definable)
  have hA := domainFamily_definable hX f a c hc j T k
  have hP : CCs.Definable LRV {v : Unit → 𝕌 | ∀ w : Fin r → 𝕌,
      Sum.elim v w ∈ A ↔ Sum.elim v w ∈ S} := by
    convert ((definable_imp hA hS).inter (definable_imp hS hA)).forall_of_finite using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact forall_congr' (fun _ => iff_def)
  have ht : (fun _ => uniformizerRV.val) ∈
      {v : Unit → 𝕌 | ∀ w : Fin r → 𝕌, Sum.elim v w ∈ A ↔ Sum.elim v w ∈ S} := by
    intro w
    change w ∈ rvFibre A uniformizerRV ↔ _ ∈ ⋃ i, (Q i).src
    simp only [Set.mem_iUnion]
    constructor
    · intro hw
      obtain ⟨x, hx, rfl⟩ := (domainFamily_t_codes hX f a c hc j T k w).mp hw
      obtain ⟨i, hi⟩ := (D.cover x).mp ((mem_baseObject hX f a c hc j T k x).mpr hw)
      refine ⟨i, ?_⟩
      change rvValues x ∈ rvFibre (Q i).src uniformizerRV
      rw [(Q i).source.base]
      exact (rvValues_mem_rawDomain_iff _ _).mpr hi
    · rintro ⟨i, hi⟩
      change w ∈ rvFibre (Q i).src uniformizerRV at hi
      rw [(Q i).source.base] at hi
      obtain ⟨x, hx, rfl⟩ := hi
      exact (mem_baseObject hX f a c hc j T k x).mp ((D.pieces i).source_subset hx)
  have hz := transferRV hP ht hu
  exact (hz (rvValues x)).trans Set.mem_iUnion

private theorem transport_disjoint (D : RelativeDecomposition U)
    (Q : ∀ i, PieceFamily (D.pieces i)) {u : RV0U} (hu : PositiveRV u)
    {i i' : Fin D.size} (hne : i ≠ i') :
    Disjoint (rvFibre (Q i).src u) (rvFibre (Q i').src u) := by
  have hD := (definable_imp (Q i).source.definable (Q i').source.definable.compl).forall_of_finite
  have ht : (fun _ => uniformizerRV.val) ∈ {v : Unit → 𝕌 | ∀ x : Fin (U).arity → 𝕌,
      Sum.elim v x ∈ (Q i).src → Sum.elim v x ∈ ((Q i').src)ᶜ} := by
    intro x hx hx'
    change x ∈ rvFibre (Q i).src uniformizerRV at hx
    change x ∈ rvFibre (Q i').src uniformizerRV at hx'
    rw [(Q i).source.base] at hx
    rw [(Q i').source.base] at hx'
    obtain ⟨v, hv, rfl⟩ := hx
    exact (Set.disjoint_left.mp (D.disjoint i i' hne)) hv ((rvValues_mem_rawDomain_iff _ _).mp hx')
  have h := transferRV hD ht hu
  exact Set.disjoint_left.mpr fun x hx hy => h x hx hy

end DomainTransport

end Transport

section TransportedRVMaps

open private slice_definable relationFromCodes_definable fieldValuedFamily
  fieldValuedFamily_definable transportFiniteRows from MotivicDualitySection7.UniformLift

private def rvDefSetAt {n : ℕ} (S : Set (Unit ⊕ Fin n → 𝕌))
    (hS : CCs.Definable LRV S) (τ : VFU) :
    DefSet (rawRVSpace (M := 𝕌) n) (insert τ.val CCs) :=
  ⟨rvValues ⁻¹' rvFibre S (rv 𝕌 τ),
    rvValues_preimage_definable _
      (slice_definable hS τ
        (rvFun_definableFun (LRV.definableFun_const _ (Set.mem_insert _ _))))⟩

private def rvDomainAt {n : ℕ} (A : Labels n) (τ : VFU) :
    DefSet (rawRVSpace (M := 𝕌) n) (insert τ.val CCs) :=
  rvDefSetAt (domainRVFamily A).set (domainRVFamily A).definable τ

variable {n m : ℕ} {A : Labels n} {B : Labels m}
variable (f : GammaGroundMap A B)

private theorem transportRVMap_valid {u : RV0U} (hu : PositiveRV u) :
    ∀ x y, Sum.elim x y ∈ rvFibre (labelRVFamily f).set u →
      x ∈ rvFibre (domainRVFamily A).set u ∧ y ∈ rvFibre (domainRVFamily B).set u := by
  let G := labelRVFamily f
  let S := domainRVFamily A
  let T := domainRVFamily B
  have hd := (definable_imp G.definable
    ((fibre_reindex_definable S.definable (Sum.inl : Fin n → Fin n ⊕ Fin m)).inter
     (fibre_reindex_definable T.definable (Sum.inr : Fin m → Fin n ⊕ Fin m)))).forall_of_finite
  have ht : (fun _ : Unit => uniformizerRV.val) ∈
      {p : Unit → 𝕌 | ∀ w : Fin n ⊕ Fin m → 𝕌, Sum.elim p w ∈ G.set →
        w ∘ Sum.inl ∈ fibre S.set p ∧ w ∘ Sum.inr ∈ fibre T.set p} := by
    intro w hw
    change w ∈ rvFibre G.set uniformizerRV at hw
    change w ∘ Sum.inl ∈ rvFibre S.set uniformizerRV ∧ w ∘ Sum.inr ∈ rvFibre T.set uniformizerRV
    rw [G.base] at hw
    rw [S.base, T.base]
    obtain ⟨x, rfl⟩ := hw
    exact ⟨⟨x.val, x.property, rfl⟩, ⟨(f x).val, (f x).property, rfl⟩⟩
  exact fun x y h => transferRV hd ht hu (Sum.elim x y) h

private theorem transportRVMap_total {u : RV0U} (hu : PositiveRV u) :
    ∀ x ∈ rvFibre (domainRVFamily A).set u, ∃! y, Sum.elim x y ∈ rvFibre (labelRVFamily f).set u := by
  let G := labelRVFamily f
  let S := domainRVFamily A
  let I := Fin n ⊕ (Fin n ⊕ Fin m)
  let H : Set (Unit ⊕ I → 𝕌) := {w |
    (w ∘ Sum.inr) ∘ Sum.inr ∈ fibre G.set (w ∘ Sum.inl) ∧
      ∀ i : Fin n, w (.inr (.inl i)) = w (.inr (.inr (.inl i)))}
  have hdH : CCs.Definable LRV H := by
    apply (fibre_reindex_definable G.definable (Sum.inr : Fin n ⊕ Fin m → I)).inter
    convert Set.definable_iInter_of_finite (fun i : Fin n =>
      definable_coord_eq (L := LRV) CCs (.inr (.inl i) : Unit ⊕ I) (.inr (.inr (.inl i)))) using 1
    ext w
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  have hH (v : RV0U) (x : Fin n → 𝕌) (p : Fin n ⊕ Fin m → 𝕌) :
      Sum.elim x p ∈ rvFibre H v ↔ p ∈ rvFibre G.set v ∧ x = p ∘ Sum.inl :=
    and_congr Iff.rfl funext_iff.symm
  have hd := bijGraph_definable S.definable G.definable hdH
  have ht : (fun _ : Unit => uniformizerRV.val) ∈ {v : Unit → 𝕌 |
      BijGraph (fibre S.set v) (fibre G.set v) (fibre H v)} := by
    change BijGraph (rvFibre S.set uniformizerRV) (rvFibre G.set uniformizerRV)
      (rvFibre H uniformizerRV)
    rw [bijGraph_iff]
    simp only [hH, G.base, S.base]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro x p ⟨⟨v, rfl⟩, rfl⟩
      exact ⟨⟨v.val, v.property, rfl⟩, ⟨v, rfl⟩⟩
    · rintro x ⟨v, hv, rfl⟩
      let w : A := ⟨v, hv⟩
      exact ⟨_, ⟨w, rfl⟩, rfl⟩
    · rintro x p q ⟨⟨v, rfl⟩, hp⟩ ⟨⟨w, rfl⟩, hq⟩
      have hw : w = v := Subtype.ext (rvValues_injective (hq.symm.trans hp))
      rw [hw]
    · intro p hp
      exact ⟨p ∘ Sum.inl, hp, rfl⟩
    · rintro _ _ _ ⟨_, rfl⟩ ⟨_, rfl⟩
      rfl
  have h := bijGraph_iff.mp (transferRV hd ht hu)
  intro x hx
  obtain ⟨p, hp⟩ := h.2.1 x hx
  obtain ⟨hG, he⟩ := (hH u x p).mp hp
  refine ⟨p ∘ Sum.inr, ?_, ?_⟩
  · change Sum.elim x (p ∘ Sum.inr) ∈ rvFibre G.set u
    rwa [he, Sum.elim_comp_inl_inr]
  · intro y hy
    have he' := h.2.2.1 x (Sum.elim x y) p ((hH u x _).mpr ⟨hy, rfl⟩) hp
    exact congrArg (fun z => z ∘ Sum.inr) he'

variable (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ)

private def transportedRVMapGraph (x : Fin n → RV0U) (y : Fin m → RV0U) : Prop :=
  Sum.elim (rvValues x) (rvValues y) ∈ rvFibre (labelRVFamily f).set (rv 𝕌 τ)

private theorem transportedRVMapGraph_definable :
    (rawRVSpace (M := 𝕌) n).RelationDefinable (rawRVSpace m) (insert τ.val CCs)
      (transportedRVMapGraph f τ) :=
  relationFromCodes_definable (rawRVSpace n) (rawRVSpace m) rvValues rvValues
    SpecialTransformations.Section4.rvValues_decode SpecialTransformations.Section4.rvValues_decode
    (slice_definable (labelRVFamily f).definable τ
      (rvFun_definableFun (LRV.definableFun_const _ (Set.mem_insert _ _))))

include hτ0 hτ in
private theorem transportedRVMapGraph_valid (x : Fin n → RV0U) (y : Fin m → RV0U)
    (h : transportedRVMapGraph f τ x y) : x ∈ (rvDomainAt A τ).carrier ∧ y ∈ (rvDomainAt B τ).carrier :=
  transportRVMap_valid f ⟨τ, hτ0, hτ, rfl⟩ (rvValues x) (rvValues y) h

include hτ0 hτ in
private theorem transportedRVMapGraph_existsUnique (x : rvDomainAt A τ) :
    ∃! y, transportedRVMapGraph f τ x.val y := by
  obtain ⟨q, hq, hu⟩ := transportRVMap_total f ⟨τ, hτ0, hτ, rfl⟩ (rvValues x.val) x.property
  let y (i : Fin m) : RV0U := ⟨q i, (labelRVFamily f).sorted _ _ hq (.inr i)⟩
  exact ⟨y, hq, fun y' hy' => rvValues_injective (hu (rvValues y') hy')⟩

private def transportedRVMap : Map (rvDomainAt A τ) (rvDomainAt B τ) :=
  Map.ofFunctionalRelation (transportedRVMapGraph_definable f τ)
    (transportedRVMapGraph_valid f τ hτ0 hτ)
    (fun x => (transportedRVMapGraph_existsUnique f τ hτ0 hτ x).exists)
    (fun x _ _ h h' => (transportedRVMapGraph_existsUnique f τ hτ0 hτ
      ⟨x, (transportedRVMapGraph_valid f τ hτ0 hτ _ _ h).1⟩).unique h h')

private theorem transportedRVMap_value_iff (x : rvDomainAt A τ) (y : Fin m → RV0U) :
    ((transportedRVMap f τ hτ0 hτ) x).val = y ↔ transportedRVMapGraph f τ x.val y := by
  have hg : transportedRVMapGraph f τ x.val ((transportedRVMap f τ hτ0 hτ) x).val :=
    Map.ofFunctionalRelation_graph (transportedRVMapGraph_definable f τ)
      (transportedRVMapGraph_valid f τ hτ0 hτ)
      (fun x => (transportedRVMapGraph_existsUnique f τ hτ0 hτ x).exists)
      (fun x _ _ h h' => (transportedRVMapGraph_existsUnique f τ hτ0 hτ
        ⟨x, (transportedRVMapGraph_valid f τ hτ0 hτ _ _ h).1⟩).unique h h') x
  exact ⟨fun he => he ▸ hg, (transportedRVMapGraph_existsUnique f τ hτ0 hτ x).unique hg⟩

private theorem transportedRVMap_finite (hf : f.FiniteFibres) :
    (transportedRVMap f τ hτ0 hτ).FiniteFibres := by
  let G := labelRVFamily f
  let Q := (fun w : Unit ⊕ (Fin m ⊕ Fin n) → 𝕌 =>
    w ∘ Sum.map id (Equiv.sumComm (Fin n) (Fin m))) ⁻¹' fieldValuedFamily G.set
  have hQ : CCs.Definable LRV Q :=
    (fieldValuedFamily_definable G.definable).preimage_comp _
  have hQmem (σ : VFU) (y : Fin m → 𝕌) (x : Fin n → 𝕌) :
      Sum.elim (fun _ => σ.val) (Sum.elim y x) ∈ Q ↔
        Sum.elim x y ∈ rvFibre G.set (rv 𝕌 σ) := by
    have he : Sum.elim (fun _ : Unit => σ.val) (Sum.elim y x) ∘
        Sum.map id (Equiv.sumComm (Fin n) (Fin m)) =
          Sum.elim (fun _ : Unit => σ.val) (Sum.elim x y) := by
      funext i
      rcases i with i | i | i <;> rfl
    change _ ∘ _ ∈ fieldValuedFamily G.set ↔ _
    rw [he]
    rfl
  have hfin (y : Fin m → 𝕌) :
      {x : Fin n → 𝕌 | Sum.elim (fun _ => (tN ambient).val) (Sum.elim y x) ∈ Q}.Finite := by
    let E := {x : Fin n → 𝕌 | Sum.elim (fun _ => (tN ambient).val) (Sum.elim y x) ∈ Q}
    by_cases hE : E.Nonempty
    · obtain ⟨x, hx⟩ := hE
      have hx' := (hQmem (tN ambient) y x).mp hx
      rw [G.base] at hx'
      obtain ⟨w, _, hw⟩ := (labelGraphCodes_mem f x y).mp hx'
      apply ((hf (f w)).image (fun x : A => rvValues x.val)).subset
      intro x' hx'
      have hx'' := (hQmem (tN ambient) y x').mp hx'
      rw [G.base] at hx''
      obtain ⟨v, hvx, hvy⟩ := (labelGraphCodes_mem f x' y).mp hx''
      exact ⟨v, Subtype.ext (rvValues_injective (hvy.trans hw.symm)), hvx⟩
    · change E.Finite
      rw [Set.not_nonempty_iff_eq_empty.mp hE]
      exact Set.finite_empty
  obtain ⟨_, hN⟩ := transportFiniteRows hQ hfin
  intro y
  refine (((hN τ hτ0 hτ (rvValues y.val)).1).preimage
    (rvValues_injective.comp Subtype.val_injective).injOn).subset ?_
  intro x hx
  exact (hQmem τ _ _).mpr ((transportedRVMap_value_iff f τ hτ0 hτ x y.val).mp (congrArg Subtype.val hx))

private theorem rvDomainAt_uniformizer {n : ℕ} (A : Labels n) :
    (rvDomainAt A (tN ambient)).carrier = A.carrier := by
  ext x
  change rvValues x ∈ rvFibre (domainRVFamily A).set uniformizerRV ↔ x ∈ A.carrier
  rw [(domainRVFamily A).base]
  exact rvValues_mem_rawDomain_iff A x

private theorem transportedRVMap_uniformizer {n m : ℕ} {A : Labels n} {B : Labels m}
    (f : GammaGroundMap A B) (ht0 : tN ambient ≠ 0)
    (ht : 1 < Values.vfValueHom (tN ambient)) (x : rvDomainAt A (tN ambient)) :
    (transportedRVMap f (tN ambient) ht0 ht x).val =
      (f ⟨x.val, (rvDomainAt_uniformizer A).le x.property⟩).val := by
  apply (transportedRVMap_value_iff f (tN ambient) ht0 ht _ _).mpr
  change _ ∈ rvFibre (labelRVFamily f).set uniformizerRV
  rw [(labelRVFamily f).base]
  exact ⟨⟨x.val, (rvDomainAt_uniformizer A).le x.property⟩, rfl⟩

private theorem transportedRVMap_toUniv_finite {n m : ℕ} {A : Labels n} {B : Labels m}
    (f : GammaGroundMap A B) (hf : f.FiniteFibres)
    (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ) :
    (transportedRVMap f τ hτ0 hτ).toUniv.FiniteFibres := by
  let inc : Map (rvDomainAt B τ) (DefSet.univ (rawRVSpace m) (insert τ.val CCs)) :=
    Map.inclusion (Set.subset_univ _)
  have hi : Function.Injective inc := by
    intro x y h
    apply Subtype.ext
    change (inc x).val = (inc y).val
    rw [h]
  exact (Map.finiteFibres_of_injective hi).comp (transportedRVMap_finite f τ hτ0 hτ hf)

section TransportedResidue

variable {e d : ℕ} {Λ : Labels e} {X : LabelledRVObject Λ d}
variable (P : RelativeProductPiece X) (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ)

private def transportedResidueObject :
    SpecialTransformations.Section4.RVObject (M := 𝕌) (insert τ.val CCs) (d - P.freeArity) where
  arity := P.residue.obj.arity
  domain := rvDomainAt P.residue.obj.domain τ
  volume := (transportedRVMap P.residue.obj.volume τ hτ0 hτ).toUniv

private theorem transportedResidueObject_finite :
    (transportedResidueObject P τ hτ0 hτ).volume.FiniteFibres :=
  transportedRVMap_toUniv_finite P.residue.obj.volume P.residue.obj.finite τ hτ0 hτ

end TransportedResidue

private theorem transportedResidueObject_nonzero {e d : ℕ} {Λ : Labels e}
    {X : LabelledRVObject Λ d} (P : RelativeProductPiece X)
    (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ)
    (x : (transportedResidueObject P τ hτ0 hτ).domain) (i : Fin (d - P.freeArity)) :
    ((transportedResidueObject P τ hτ0 hτ).value x i).val ≠ iRVZero := by
  let f := P.residue.obj.volume
  let G := labelRVFamily f
  let I := Unit ⊕ (Fin P.residue.obj.arity ⊕ Fin (d - P.freeArity))
  have hd := (definable_imp G.definable
    ((GammaParameters.nonzero_rv_definable CCs).preimage_comp
      (fun _ : Fin 1 => (.inr (.inr i) : I)))).forall_of_finite
  have ht : (fun _ : Unit => uniformizerRV.val) ∈ {p : Unit → 𝕌 |
      ∀ w : Fin P.residue.obj.arity ⊕ Fin (d - P.freeArity) → 𝕌, Sum.elim p w ∈ G.set →
        iRV (w (.inr i)) ∧ w (.inr i) ≠ iRVZero} := by
    intro w hw
    change w ∈ rvFibre G.set uniformizerRV at hw
    rw [G.base] at hw
    obtain ⟨v, rfl⟩ := hw
    exact ⟨((f v).val i).property, P.residue.obj.nonzero v i⟩
  let y := transportedRVMap f τ hτ0 hτ x
  have hy : transportedRVMapGraph f τ x.val y.val :=
    (transportedRVMap_value_iff f τ hτ0 hτ x y.val).mp rfl
  exact (transferRV hd ht ⟨τ, hτ0, hτ, rfl⟩ (Sum.elim (rvValues x.val) (rvValues y.val)) hy).2

end TransportedRVMaps

section ValueGroup

private theorem codeValue_val {a : 𝕌} (ha : NonzeroRV a) :
    (codeValue a).val = Values.vrv (⟨a, ha.1⟩ : RV0U) := by
  rw [codeValue, dite_eq_left ha]
  rfl

private theorem same_iff_codeValues {n : ℕ} {z w : Fin n → 𝕌} :
    Same z w ↔ Proper z ∧ Proper w ∧ codeValues z = codeValues w := by
  constructor
  · intro h
    exact ⟨h.proper_left, h.proper_right, funext fun i => (h i).codeValue_eq⟩
  · rintro ⟨hz, hw, he⟩ i
    have hi : Values.vrv (⟨z i, (hz i).1⟩ : RV0U) = Values.vrv (⟨w i, (hw i).1⟩ : RV0U) := by
      rw [← codeValue_val (hz i), ← codeValue_val (hw i)]
      exact congrArg Subtype.val (congrFun he i)
    exact ⟨hz i, hw i, (Values.vrv_le_iff _ _).mp hi.le, (Values.vrv_le_iff _ _).mp hi.ge⟩

private theorem nonzeroRV_iff_ne_zero (u : RV0U) : NonzeroRV u.val ↔ u ≠ 0 :=
  ⟨fun h he => h.2 (congrArg Subtype.val he |>.trans RVOperations.zero_val),
    fun h => ⟨u.property, fun he => h (Subtype.ext (he.trans RVOperations.zero_val.symm))⟩⟩

private theorem codeValues_cons {n : ℕ} (a : 𝕌) (z : Fin n → 𝕌) :
    codeValues (Fin.cons a z) = Fin.cons (codeValue a) (codeValues z) := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

private theorem codeValues_tail {n : ℕ} (w : Fin (n + 1) → 𝕌) :
    codeValues (Fin.tail w) = Fin.tail (codeValues w) := rfl

private def gammaTailSaturation {ℓ : ℕ} (U : Set (Unit ⊕ Fin ℓ → 𝕌)) (x : 𝕌)
    (z : Fin ℓ → 𝕌) : Prop :=
  ∃ w, Same z w ∧ Sum.elim (fun _ => x) w ∈ U

private theorem gammaTailSaturation_definable {ℓ : ℕ} {U : Set (Unit ⊕ Fin ℓ → 𝕌)}
    (hU : CCs.Definable LRV U) :
    CCs.Definable LRV {v : Unit ⊕ Fin ℓ → 𝕌 | gammaTailSaturation U (v (.inl ())) (v ∘ Sum.inr)} := by
  let I := Unit ⊕ Fin ℓ
  let q : I → I ⊕ Fin ℓ := Sum.elim (fun _ => .inl (.inl ())) Sum.inr
  let p : Fin ℓ ⊕ Fin ℓ → I ⊕ Fin ℓ := Sum.elim (fun i => .inl (.inr i)) Sum.inr
  have h := ((same_definable CCs).preimage_comp p |>.inter (hU.preimage_comp q)).exists_of_finite
  convert h using 1
  ext v
  change (∃ w, Same (v ∘ Sum.inr) w ∧ _) ↔ ∃ w, Same _ _ ∧ _
  have he (w : Fin ℓ → 𝕌) : Sum.elim v w ∘ q = Sum.elim (fun _ => v (.inl ())) w := by
    funext i
    cases i <;> rfl
  apply exists_congr
  intro w
  change (Same (v ∘ Sum.inr) w ∧ _) ↔ Same (v ∘ Sum.inr) w ∧ (Sum.elim v w ∘ q) ∈ U
  rw [he]

private theorem gammaTailSaturation_congr {ℓ : ℕ} {U : Set (Unit ⊕ Fin ℓ → 𝕌)}
    (x : 𝕌) {z z' : Fin ℓ → 𝕌} (hz : ∀ i, iRV (z i)) (hz' : ∀ i, iRV (z' i))
    (he : ∀ i, Values.vrv (⟨z i, hz i⟩ : RV0U) = Values.vrv (⟨z' i, hz' i⟩ : RV0U)) :
    gammaTailSaturation U x z ↔ gammaTailSaturation U x z' := by
  have hp : Proper z ↔ Proper z' := by
    constructor
    · intro h i
      exact ⟨hz' i, fun h0 => (h i).2 ((Values.vrv_eq_infinity_iff _).mp
        ((he i).trans ((Values.vrv_eq_infinity_iff _).mpr h0)))⟩
    · intro h i
      exact ⟨hz i, fun h0 => (h i).2 ((Values.vrv_eq_infinity_iff _).mp
        ((he i).symm.trans ((Values.vrv_eq_infinity_iff _).mpr h0)))⟩
  have hcode (h : Proper z) (h' : Proper z') : codeValues z = codeValues z' := by
    funext i
    apply Subtype.ext
    change (codeValue (z i)).val = (codeValue (z' i)).val
    rw [codeValue_val (h i), codeValue_val (h' i)]
    exact he i
  unfold gammaTailSaturation
  apply exists_congr
  intro w
  rw [same_iff_codeValues, same_iff_codeValues]
  apply and_congr_left
  intro _
  exact ⟨fun ⟨h, hw, e⟩ => ⟨hp.mp h, hw, (hcode h (hp.mp h)).symm.trans e⟩,
    fun ⟨h', hw, e⟩ => ⟨hp.mpr h', hw, (hcode (hp.mpr h') h').trans e⟩⟩

private theorem gammaTailSaturation_angle {ℓ : ℕ} {U : Set (Unit ⊕ Fin ℓ → 𝕌)}
    (hU : CCs.Definable LRV U) (x x' : RV0U) (hx : x ≠ 0)
    (hp : 1 < Values.vrv x) (he : Values.vrv x = Values.vrv x')
    (z : Fin ℓ → 𝕌) (hz : ∀ i, iRV (z i)) :
    gammaTailSaturation U x.val z ↔ gammaTailSaturation U x'.val z := by
  let q : Unit ⊕ Fin ℓ → Unit ⊕ (Fin 0 ⊕ Fin ℓ) := Sum.map id Sum.inr
  let S : Set (Unit ⊕ (Fin 0 ⊕ Fin ℓ) → 𝕌) :=
    (fun v => v ∘ q) ⁻¹' {v : Unit ⊕ Fin ℓ → 𝕌 | gammaTailSaturation U (v (.inl ())) (v ∘ Sum.inr)}
  have hS : CCs.Definable LRV S := (gammaTailSaturation_definable hU).preimage_comp q
  refine angle_invariance (EE ambient) (EE_value ambient) ambient.hc constants_mem_EE S hS
    (fun w _ z z' hz hz' he => gammaTailSaturation_congr w hz hz' he) x x' hx
    (ne_of_gt hp) he Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) z hz

/-- The values of the positive leading term and the free coordinates of a family. -/
private def gammaFamily {ℓ : ℕ} (U : Set (Unit ⊕ Fin ℓ → 𝕌)) :
    Set (Fin (ℓ + 1) → GammaU) :=
  {γ | 1 < γ 0 ∧ ∃ w : Fin (ℓ + 1) → 𝕌, Proper w ∧ codeValues w = γ ∧
    Sum.elim (fun _ => w 0) (Fin.tail w) ∈ U}

private theorem gammaFamily_pos {ℓ : ℕ} (U : Set (Unit ⊕ Fin ℓ → 𝕌)) :
    ∀ γ ∈ gammaFamily U, 1 < γ 0 :=
  fun _ h => h.1

private theorem gammaFamily_mem_iff {ℓ : ℕ} {U : Set (Unit ⊕ Fin ℓ → 𝕌)}
    (hU : CCs.Definable LRV U) (w : Fin (ℓ + 1) → 𝕌) (hw : Proper w) :
    codeValues w ∈ gammaFamily U ↔
      1 < codeValue (w 0) ∧ gammaTailSaturation U (w 0) (Fin.tail w) := by
  constructor
  · rintro ⟨hpos, z, hz, he, hmem⟩
    have ht : Same (Fin.tail w) (Fin.tail z) := by
      rw [same_iff_codeValues, codeValues_tail, codeValues_tail, he]
      exact ⟨fun i => hw i.succ, fun i => hz i.succ, rfl⟩
    have hv : Values.vrv (⟨z 0, (hz 0).1⟩ : RV0U) = Values.vrv (⟨w 0, (hw 0).1⟩ : RV0U) := by
      rw [← codeValue_val (hz 0), ← codeValue_val (hw 0)]
      exact congrArg Subtype.val (congrFun he 0)
    have hpos' : 1 < Values.vrv (⟨w 0, (hw 0).1⟩ : RV0U) := by
      rw [← codeValue_val (hw 0)]
      exact hpos
    refine ⟨hpos, (gammaTailSaturation_angle hU ⟨z 0, (hz 0).1⟩ ⟨w 0, (hw 0).1⟩
      ((nonzeroRV_iff_ne_zero _).mp (hz 0)) (hv ▸ hpos') hv _ (fun i => (hw i.succ).1)).mp
      ⟨Fin.tail z, ht, hmem⟩⟩
  · rintro ⟨hpos, z, hz, hu⟩
    refine ⟨hpos, Fin.cons (w 0) z, fun i => Fin.cases (hw 0) (fun j => hz.proper_right j) i, ?_, hu⟩
    rw [codeValues_cons, ← (same_iff_codeValues.mp hz).2.2, codeValues_tail]
    exact Fin.cons_self_tail (codeValues w)

private theorem gammaFamily_definable {ℓ : ℕ} {U : Set (Unit ⊕ Fin ℓ → 𝕌)}
    (hU : CCs.Definable LRV U) : GammaDefinable baseC (gammaFamily U) := by
  apply (emptyGamma_sorted_definable_iff ambient.hc CCs _ _).mpr
  refine ⟨?_, fun _ hw i => (hw.1 i).1⟩
  let I := Fin (ℓ + 1)
  have hproper : CCs.Definable LRV {w : I → 𝕌 | Proper w} := by
    change CCs.Definable LRV {w : I → 𝕌 | ∀ i, NonzeroRV (w i)}
    rw [Set.ofPred_forall]
    exact Set.definable_iInter_of_finite fun i =>
      (nonzero_rv_definable CCs).preimage_comp (fun _ : Fin 1 => i)
  have h1 : CCs.DefinableFun LRV (fun _ : I → 𝕌 => iRVOne) :=
    SpecialTransformations.DefinableConstants.constant (SpecialTransformations.DefinableConstants.function_symbol (L := LRV) Fn.rvOne Fin.elim0
      (fun i => i.elim0))
  have hpos : CCs.Definable LRV {w : I → 𝕌 | ¬ iLe (w 0) iRVOne} :=
    ((raw_le_definable CCs).preimage_map (show CCs.DefinableMap LRV (fun w : I → 𝕌 => ![w 0, iRVOne]) from
      by intro i; fin_cases i; exacts [Set.DefinableFun.proj LRV, h1])).compl
  have hsat := (gammaTailSaturation_definable hU).preimage_comp (Sum.elim (fun _ : Unit => (0 : I)) Fin.succ)
  convert hproper.inter (hpos.inter hsat) using 1
  ext w
  change (Proper w ∧ codeValues w ∈ gammaFamily U) ↔
    Proper w ∧ ¬ iLe (w 0) iRVOne ∧ gammaTailSaturation U (w 0) (Fin.tail w)
  apply and_congr_right
  intro hw
  rw [gammaFamily_mem_iff hU _ hw]
  apply and_congr_left
  intro _
  change 1 < (codeValue (w 0)).val ↔ _
  rw [codeValue_val (hw 0), ← RVOperations.one_val, ← Values.vrv_le_iff (⟨w 0, (hw 0).1⟩ : RV0U) 1,
    RVOperations.vrv_one, not_le]

private def coneGammaPiece {ℓ : ℕ} (F : Set (Fin (ℓ + 1) → GammaU))
    (hF : GammaDefinable baseC F) (hpos : ∀ z ∈ F, 1 < z 0) (m : ℕ+) :
    GammaGroundGammaPiece ambient.hc S_base (ℓ + 1) :=
  Section3GammaCodeBridge.native ambient.hc (coneSet F m)
    (Classical.choose (cone_euler F hF hpos m m.2))

private theorem coneGammaPiece_support {ℓ : ℕ} (F : Set (Fin (ℓ + 1) → GammaU))
    (hF : GammaDefinable baseC F) (hpos : ∀ z ∈ F, 1 < z 0) (m : ℕ+) :
    (Section3GammaChartBridge.chart (coneGammaPiece F hF hpos m)).support = coneSet F m := rfl


private theorem uniformizerRV_nonzero_gamma : uniformizerRV ≠ 0 := by
  intro h
  exact DiamondIntegral.Section8.Remark815.rvt_ne_zero ambient
    ((congrArg Subtype.val h).trans RVOperations.zero_val)

private theorem codeValue_uniformizerRV : codeValue uniformizerRV.val = piV ambient := by
  apply Subtype.ext
  rw [codeValue_val ((nonzeroRV_iff_ne_zero _).mpr uniformizerRV_nonzero_gamma)]
  exact DiamondIntegral.Section8.Milnor.value_tN ambient

private theorem gammaTailSaturation_base {ℓ : ℕ} {U : Set (Unit ⊕ Fin ℓ → 𝕌)}
    (I : GammaGroundGammaPiece ambient.hc S_base ℓ)
    (hbase : rvFibre U uniformizerRV = sharp I.carrier) (z : Fin ℓ → 𝕌) :
    gammaTailSaturation U uniformizerRV.val z ↔ z ∈ sharp I.carrier := by
  constructor
  · rintro ⟨w, hSame, hw⟩
    change w ∈ rvFibre U uniformizerRV at hw
    rw [hbase] at hw
    change Proper z ∧ codeValues z ∈ I.carrier
    exact ⟨hSame.proper_left, ((same_iff_codeValues.mp hSame).2.2).symm ▸ hw.2⟩
  · intro hz
    refine ⟨z, same_refl _ hz.1, ?_⟩
    change z ∈ rvFibre U uniformizerRV
    rwa [hbase]

private theorem gammaTailSaturation_transport {ℓ : ℕ} {U : Set (Unit ⊕ Fin ℓ → 𝕌)}
    (hU : CCs.Definable LRV U) (I : GammaGroundGammaPiece ambient.hc S_base ℓ)
    (hbase : rvFibre U uniformizerRV = sharp I.carrier) {u : RV0U} (hu : PositiveRV u)
    (z : Fin ℓ → 𝕌) :
    gammaTailSaturation U u.val z ↔ z ∈ rvFibre U u := by
  let S : Set (Unit ⊕ Fin ℓ → 𝕌) :=
    {v | gammaTailSaturation U (v (.inl ())) (v ∘ Sum.inr)}
  have hS : CCs.Definable LRV S := gammaTailSaturation_definable hU
  let P : Set (Unit → 𝕌) :=
    {x | ∀ w : Fin ℓ → 𝕌, Sum.elim x w ∈ S ↔ Sum.elim x w ∈ U}
  have hP : CCs.Definable LRV P := by
    convert ((definable_imp hS hU).inter (definable_imp hU hS)).forall_of_finite using 1
    ext x
    exact forall_congr' fun w => iff_def
  have hT : (fun _ => uniformizerRV.val) ∈ P := by
    intro w
    change gammaTailSaturation U uniformizerRV.val w ↔ w ∈ rvFibre U uniformizerRV
    rw [hbase]
    exact gammaTailSaturation_base I hbase w
  exact transferRV hP hT hu z

private theorem gammaFamily_base {ℓ : ℕ} {U : Set (Unit ⊕ Fin ℓ → 𝕌)}
    (hU : CCs.Definable LRV U) (I : GammaGroundGammaPiece ambient.hc S_base ℓ)
    (hbase : rvFibre U uniformizerRV = sharp I.carrier) :
    (Section3GammaChartBridge.chart I).support = gammaFibre (gammaFamily U) (piV ambient) := by
  ext η
  change η ∈ I.carrier ↔ Fin.cons (piV ambient) η ∈ gammaFamily U
  choose z hz he using fun i => EndpointLogic.codeValue_surjective (η i)
  have hcode : codeValues z = η := funext he
  have ht : Proper (Fin.cons uniformizerRV.val z) := by
    intro i
    exact Fin.cases ((nonzeroRV_iff_ne_zero _).mpr uniformizerRV_nonzero_gamma) hz i
  have hmem := gammaFamily_mem_iff hU _ ht
  rw [codeValues_cons, codeValue_uniformizerRV, hcode] at hmem
  rw [hmem, Fin.cons_zero, codeValue_uniformizerRV, and_iff_right (one_lt_uniformizerValue ambient),
    Fin.tail_cons, gammaTailSaturation_base I hbase]
  change η ∈ I.carrier ↔ Proper z ∧ codeValues z ∈ I.carrier
  rw [hcode]
  exact ⟨fun h => ⟨hz, h⟩, And.right⟩

private theorem gammaFamily_fibre {ℓ : ℕ} {U : Set (Unit ⊕ Fin ℓ → 𝕌)}
    (hU : CCs.Definable LRV U) (I : GammaGroundGammaPiece ambient.hc S_base ℓ)
    (hbase : rvFibre U uniformizerRV = sharp I.carrier)
    (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ) (z : Fin ℓ → 𝕌) :
    z ∈ rvFibre U (rv 𝕌 τ) ↔
      z ∈ sharp (gammaFibre (gammaFamily U) (DiamondIntegral.Section2.finiteValue τ hτ0)) := by
  let u := rv 𝕌 τ
  have hu : PositiveRV u := ⟨τ, hτ0, hτ, rfl⟩
  have hu0 := (nonzeroRV_iff_ne_zero u).mpr ((RVOperations.rv_ne_zero τ).mpr hτ0)
  have hv : codeValue u.val = DiamondIntegral.Section2.finiteValue τ hτ0 :=
    Subtype.ext (codeValue_val hu0)
  have hτ' : 1 < DiamondIntegral.Section2.finiteValue τ hτ0 := hτ
  have he (hz : Proper z) : codeValues (Fin.cons u.val z) ∈ gammaFamily U ↔
      gammaTailSaturation U u.val z := by
    have hp : Proper (Fin.cons u.val z) := fun i => Fin.cases hu0 hz i
    have hm := gammaFamily_mem_iff hU _ hp
    rw [codeValues_cons, hv]
    rwa [codeValues_cons, Fin.cons_zero, Fin.tail_cons, hv, and_iff_right hτ'] at hm
  have hs := gammaTailSaturation_transport hU I hbase hu z
  constructor
  · intro hz
    have hsat := hs.mpr hz
    have hz' := hsat.choose_spec.1.proper_left
    refine ⟨hz', ?_⟩
    change Fin.cons (DiamondIntegral.Section2.finiteValue τ hτ0) (codeValues z) ∈ gammaFamily U
    rw [← hv, ← codeValues_cons]
    exact (he hz').mpr hsat
  · rintro ⟨hz, hm⟩
    apply hs.mp ((he hz).mp ?_)
    rw [codeValues_cons, hv]
    exact hm

private theorem positiveRV_of_vrv {u : RV0U} (hu0 : u ≠ 0)
    (hu : 1 < Values.vrv u) : PositiveRV u := by
  obtain ⟨x, rfl⟩ := DiamondIntegral.Section2.rv_surjective u
  exact ⟨x, (RVOperations.rv_ne_zero _).mp hu0, hu, rfl⟩

private theorem positiveRV_jointParameter (m : ℕ+) {r : RV0U} (hr : r ∈ Rm m) :
    PositiveRV (uniformizerRV * r ^ (m : ℕ)) := by
  apply positiveRV_of_vrv (mul_ne_zero uniformizerRV_nonzero_gamma (pow_ne_zero _ hr.1))
  change 1 < RVOperations.vrvHom (uniformizerRV * r ^ (m : ℕ))
  rw [map_mul, map_pow]
  exact hr.2

private theorem gammaCone_lift_mem {ℓ : ℕ} {U : Set (Unit ⊕ Fin ℓ → 𝕌)}
    (hU : CCs.Definable LRV U) (I : GammaGroundGammaPiece ambient.hc S_base ℓ)
    (hbase : rvFibre U uniformizerRV = sharp I.carrier) (m : ℕ+) (r : RV0U) (z : Fin ℓ → RV0U) :
    Fin.cons r z ∈ (gammaGroundGammaRVCodeLift
      (coneGammaPiece (gammaFamily U) (gammaFamily_definable hU) (gammaFamily_pos U) m)).domain.carrier ↔
      r ∈ Rm m ∧ rvValues z ∈ rvFibre U (uniformizerRV * r ^ (m : ℕ)) := by
  let u := uniformizerRV * r ^ (m : ℕ)
  rw [← rvValues_mem_rawDomain_iff,
    Section3GammaRVCodeBridge.rawDomain_codeLift]
  change rvValues (Fin.cons r z) ∈ sharp (coneSet (gammaFamily U) m) ↔ _
  have he : rvValues (Fin.cons r z) = Fin.cons r.val (rvValues z) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have huval : Values.vrv u = (piV ambient).val * Values.vrv r ^ (m : ℕ) := by
    change RVOperations.vrvHom (uniformizerRV * r ^ (m : ℕ)) = _
    rw [map_mul, map_pow]
    rfl
  have hrpos (hr : r ≠ 0) : r ∈ Rm m ↔ 1 < Values.vrv u := by
    change (r ≠ 0 ∧ 1 < _) ↔ _
    rw [huval, and_iff_right hr]
  have hu0 (hr : r ≠ 0) : u ≠ 0 :=
    mul_ne_zero uniformizerRV_nonzero_gamma (pow_ne_zero _ hr)
  have hval (hr : r ≠ 0) : codeValue u.val = piV ambient * codeValue r.val ^ (m : ℕ) := by
    apply Subtype.ext
    change (codeValue u.val).val = (piV ambient).val * (codeValue r.val).val ^ (m : ℕ)
    rw [codeValue_val ((nonzeroRV_iff_ne_zero _).mpr (hu0 hr)),
      codeValue_val ((nonzeroRV_iff_ne_zero _).mpr hr), huval]
  rw [he]
  show (Proper (Fin.cons r.val (rvValues z)) ∧
    codeValues (Fin.cons r.val (rvValues z)) ∈ coneSet (gammaFamily U) m) ↔ _
  rw [codeValues_cons]
  change (Proper (Fin.cons r.val (rvValues z)) ∧
    Fin.cons (piV ambient * codeValue r.val ^ (m : ℕ)) (codeValues (rvValues z)) ∈ gammaFamily U) ↔ _
  constructor
  · rintro ⟨hp, hF⟩
    have hr := (nonzeroRV_iff_ne_zero r).mp (hp 0)
    have hp' : Proper (Fin.cons u.val (rvValues z)) := by
      intro i
      exact Fin.cases ((nonzeroRV_iff_ne_zero _).mpr (hu0 hr)) (fun j => hp j.succ) i
    have hh := gammaFamily_mem_iff hU _ hp'
    rw [codeValues_cons, Fin.cons_zero, Fin.tail_cons, hval hr] at hh
    obtain ⟨hpos, hs⟩ := hh.mp hF
    have hup : 1 < Values.vrv u := by
      rw [← codeValue_val ((nonzeroRV_iff_ne_zero _).mpr (hu0 hr))]
      change 1 < codeValue u.val
      rwa [hval hr]
    exact ⟨(hrpos hr).mpr hup,
      (gammaTailSaturation_transport hU I hbase (positiveRV_of_vrv (hu0 hr) hup) _).mp hs⟩
  · rintro ⟨hr, hz⟩
    have hr0 : r ≠ 0 := hr.1
    have hup := (hrpos hr0).mp hr
    have hs := (gammaTailSaturation_transport hU I hbase (positiveRV_of_vrv (hu0 hr0) hup) _).mpr hz
    have hzProper := hs.choose_spec.1.proper_left
    have hp : Proper (Fin.cons r.val (rvValues z)) := by
      intro i
      exact Fin.cases ((nonzeroRV_iff_ne_zero _).mpr hr0) hzProper i
    have hp' : Proper (Fin.cons u.val (rvValues z)) := by
      intro i
      exact Fin.cases ((nonzeroRV_iff_ne_zero _).mpr (hu0 hr0)) hzProper i
    have hh := gammaFamily_mem_iff hU _ hp'
    rw [codeValues_cons, Fin.cons_zero, Fin.tail_cons, hval hr0] at hh
    refine ⟨hp, hh.mpr ⟨?_, hs⟩⟩
    rw [← hval hr0]
    change 1 < (codeValue u.val).val
    rwa [codeValue_val ((nonzeroRV_iff_ne_zero _).mpr (hu0 hr0))]

open DiamondIntegral.Section2 (finiteValue RVValueDoublyBounded)
open DiamondIntegral.Section2.GammaStable
open DiamondIntegral.Section8.Milnor (value_tN)
open DiamondIntegral.Section8.Remark815 (CC_sub_real)
open private rvFibre_doublyBounded_transport from MotivicDualitySection7.UniformLift

private theorem gammaCodeFibre_bounded_iff {ℓ : ℕ} {F : Set (Fin (ℓ + 1) → GammaU)}
    {u : RV0U} (hu : NonzeroRV u.val) :
    RVValueDoublyBounded
        {z : Fin ℓ → RV0U | Fin.cons u.val (rvValues z) ∈ codeSet F} ↔
      GammaBoundedProducts.DomainBounded (gammaFibre F (codeValue u.val)) := by
  have hmem (z : Fin ℓ → RV0U) :
      Fin.cons u.val (rvValues z) ∈ codeSet F ↔
        Proper (rvValues z) ∧ (fun j => codeValue ((z j).val)) ∈ gammaFibre F (codeValue u.val) := by
    have he : (fun i => codeValue ((Fin.cons u.val (rvValues z) : Fin (ℓ + 1) → 𝕌) i)) =
        Fin.cons (codeValue u.val) (fun j => codeValue ((z j).val)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    change (Proper (Fin.cons u.val (rvValues z)) ∧
      (fun i => codeValue ((Fin.cons u.val (rvValues z) : Fin (ℓ + 1) → 𝕌) i)) ∈ F) ↔ _
    rw [he]
    exact and_congr_left fun _ => ⟨fun h j => h j.succ, fun h i => Fin.cases hu h i⟩
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨β, fun γ hγ i => ?_⟩
    obtain ⟨w, hw, hwe⟩ := exists_code_tuple γ
    let z := properCode hw
    have hz : rvValues z = w := rfl
    have hb := hβ z ((hmem z).mpr ⟨by rwa [hz], by change GammaSyntax.decode w ∈ _; rwa [hwe]⟩) i
    change (β⁻¹).val ≤ (γ i).val ∧ (γ i).val ≤ β.val
    rw [← hwe, decode_val hw]
    exact hb
  · rintro ⟨β, hβ⟩
    refine ⟨β, fun z hz i => ?_⟩
    obtain ⟨hn, hm⟩ := (hmem z).mp hz
    have hb := hβ _ hm i
    change (β⁻¹).val ≤ (codeValue (z i).val).val ∧ (codeValue (z i).val).val ≤ β.val at hb
    have hc : (codeValue (z i).val).val = Values.vrv (z i) := codeValue_val (hn i)
    rwa [hc] at hb

/-- A value-group family over the constants with a bounded fibre at the uniformizer
has bounded fibres at every nonzero parameter of positive valuation. -/
theorem gammaFibre_bounded_at {ℓ : ℕ} {F : Set (Fin (ℓ + 1) → GammaU)}
    (hF : GammaDefinable baseC F)
    (hB : GammaBoundedProducts.DomainBounded (gammaFibre F (piV ambient)))
    (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ) :
    GammaBoundedProducts.DomainBounded (gammaFibre F (finiteValue τ hτ0)) := by
  let q : Fin (ℓ + 1) → Unit ⊕ Fin ℓ := Fin.cases (.inl ()) Sum.inr
  have hd := (codeSet_definable ambient.hc CCs hF).preimage_comp q
  have hq (u : RV0U) (z : Fin ℓ → RV0U) :
      Sum.elim (fun _ : Unit => u.val) (rvValues z) ∘ q = Fin.cons u.val (rvValues z) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  let t := tN ambient
  have ht : NonzeroRV (rv 𝕌 t).val := (nonzeroRV_iff_ne_zero _).mpr
    (fun h => DiamondIntegral.Section8.Remark815.rvt_ne_zero ambient
      ((congrArg Subtype.val h).trans RVOperations.zero_val))
  have htv : codeValue (rv 𝕌 t).val = piV ambient := Subtype.ext
    ((codeValue_val ht).trans (value_tN ambient))
  have htB := (gammaCodeFibre_bounded_iff (F := F) ht).mpr (htv.symm ▸ hB)
  have heq (u : RV0U) :
      {z : Fin ℓ → RV0U | Sum.elim (fun _ : Unit => u.val) (rvValues z) ∈
        (fun w => w ∘ q) ⁻¹' codeSet F} =
      {z : Fin ℓ → RV0U | Fin.cons u.val (rvValues z) ∈ codeSet F} :=
    Set.ext fun z => by simp only [Set.mem_ofPred_eq, Set.mem_preimage, hq]
  have hh := rvFibre_doublyBounded_transport hd ((heq (rv 𝕌 t)).symm ▸ htB) τ hτ0 hτ
  rw [heq] at hh
  have hn := (nonzeroRV_iff_ne_zero (rv 𝕌 τ)).mpr ((RVOperations.rv_ne_zero τ).mpr hτ0)
  have hv : codeValue (rv 𝕌 τ).val = finiteValue τ hτ0 := Subtype.ext (codeValue_val hn)
  exact hv ▸ (gammaCodeFibre_bounded_iff hn).mp hh

private theorem complexSubstructure_values :
    substructureValues (Substructure.closure LRV CCs) ⊆ ({1} : Set GammaU) := by
  rintro δ ⟨c, hc, hc0, hcδ⟩
  have hCC : CCs ⊆ (vfFieldSubstructure ambient.hc (EE ambient) : Set 𝕌) := by
    intro x hx
    have h := S0s_vf x (CCs_sub_S0s hx)
    exact Or.inl ⟨⟨x, h⟩, CC_mem ambient x hx h, rfl⟩
  have hc' := (Substructure.closure_le.mpr hCC) hc
  obtain ⟨x, hx, hxc⟩ := (vfFieldCarrier_rv _ c).mp hc'
  have hx0 : x ≠ 0 := fun h =>
    hc0 (hxc.symm.trans (Subtype.ext
      (((CanonicalRV.encodedRv_zero_iff x).mpr h).trans RVOperations.zero_val.symm)))
  apply Set.mem_singleton_iff.mpr
  apply Subtype.ext
  rw [← hcδ, ← hxc]
  exact EE_value ambient x hx hx0

/-- Finite Boolean combinations of inequalities with integer monomials in the fibre
coordinates and integer powers of the parameter as bounds. -/
inductive GammaFibreFormula (ℓ : ℕ) where
  | halfspace (exponents : Fin ℓ → ℤ) (power : ℤ)
  | compl (P : GammaFibreFormula ℓ)
  | inter (P Q : GammaFibreFormula ℓ)
  | univ

/-- The interpretation of a fixed formula at the chosen value-group parameter. -/
def GammaFibreFormula.fibre {ℓ : ℕ} (γ : GammaU) : GammaFibreFormula ℓ → Set (Fin ℓ → GammaU)
  | .halfspace m b => {z | ∏ i, z i ^ m i ≤ γ ^ b}
  | .compl P => (P.fibre γ)ᶜ
  | .inter P Q => P.fibre γ ∩ Q.fibre γ
  | .univ => Set.univ

/-- A family over the complex constants is given by one formula in which the value-group
parameter supplies the scale for every halfspace. -/
theorem gammaFibre_formula {ℓ : ℕ} {F : Set (Fin (ℓ + 1) → GammaU)}
    (hF : GammaDefinable baseC F) :
    ∃ P : GammaFibreFormula ℓ, ∀ γ : GammaU, gammaFibre F γ = P.fibre γ := by
  have hsmall := (Cardinal.mk_le_mk_of_subset (CC_sub_real ambient)).trans_lt ambient.G.small_real
  have h := gamma_stably_embedded ambient.hc ambient.G.uncountable ambient.G.saturated
    ambient.G.homogeneous CCs hsmall _ (codeSet_definable ambient.hc CCs hF)
  clear hF
  induction h with
  | halfspace m δ hδ =>
    have hδ' := Set.mem_singleton_iff.mp (complexSubstructure_values hδ)
    refine ⟨.halfspace (m ∘ Fin.succ) (-m 0), fun γ => Set.ext fun z => ?_⟩
    change (∏ i, (Fin.cons γ z : Fin (ℓ + 1) → GammaU) i ^ m i) ≤ δ ↔
      (∏ i, z i ^ m i.succ) ≤ γ ^ (-m 0)
    rw [hδ', Fin.prod_univ_succ, Fin.cons_zero, ← le_div_iff_mul_le', one_div, ← zpow_neg]
    rfl
  | compl _ ih =>
    obtain ⟨P, hP⟩ := ih
    exact ⟨P.compl, fun γ => congrArg Set.compl (hP γ)⟩
  | inter _ _ ihP ihQ =>
    obtain ⟨P, hP⟩ := ihP
    obtain ⟨Q, hQ⟩ := ihQ
    exact ⟨P.inter Q, fun γ => congrArg₂ (· ∩ ·) (hP γ) (hQ γ)⟩
  | univ => exact ⟨.univ, fun _ => rfl⟩

end ValueGroup

section ResidueNormalization

open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Milnor (piV tN)
open DiamondIntegral.Section8.PuiseuxValues
open DiamondIntegral.Section8.ValueMaps
open DiamondIntegral.Section8.Hm (inLattice_qpow_of_dvd)
open DiamondIntegral.Section8.Remark815 (CC_sub_real)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.DefinableGeometry SpecialTransformations.Section3
open SpecialTransformations.Section3.GammaParameters SpecialTransformations.Section4
open RVOperations
open private rvCodePow rvCodePow_definable rvCodePow_eq nullary_definable from MotivicDualitySection7.UniformLift

private theorem residueExponents {k : ℕ} (U : GammaGroundRESObject ambient.hc S_base k) :
    ∃ N : ℕ, 0 < N ∧ ∃ E : Fin U.obj.arity → Finset ℤ,
      ∀ y ∈ U.obj.domain.carrier, ∀ i, ∃ e ∈ E i,
        y i = 0 ∨ Values.vrv (y i) ^ N = (piV ambient).val ^ e := by
  let A := rawDomain U.obj.domain
  let C (i : Fin U.obj.arity) := (fun y : Fin U.obj.arity → 𝕌 => codeValue (y i)) '' A
  have hA : DefinableOverBase (base ambient) (fun _ : Fin U.obj.arity => .rv) A :=
    (realGammaGround_definable_iff S_base ambient.hγ _ _).mp (rawDomain_definable U.obj.domain)
  have hCd (i : Fin U.obj.arity) : GammaDefinableOverBase (base ambient) (C i) :=
    image_definable _ (coord_volume_definable _ hA i)
  have hCf (i : Fin U.obj.arity) : (C i).Finite := by
    refine ((U.property.image (fun z => RVMeasuredBounds.finiteValue (z i)))).subset ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, RVMeasuredBounds.finiteValue_vrv (y i)⟩
  have hq (i : Fin U.obj.arity) (g : ↥(C i)) :
      ∃ q : ℚ, g.val = DiamondIntegral.Section8.GammaCells.qpow (piV ambient) q := by
    exact definable_point_rational ambient ((gamma_algebraic_iff_definable_base _ _).mp
      ⟨C i, hCd i, hCf i, g.property⟩)
  choose q hq using hq
  let I := Σ i : Fin U.obj.arity, ↥(C i)
  let finiteResidueValues (i : Fin U.obj.arity) : Fintype ↥(C i) := (hCf i).fintype
  let N := ∏ i : I, (q i.1 i.2).den
  have hN : 0 < N := Finset.prod_pos fun i _ => (q i.1 i.2).den_pos
  have hZ (i : Fin U.obj.arity) (g : ↥(C i)) : ∃ e : ℤ, g.val ^ N = (piV ambient) ^ e := by
    rw [hq i g]
    exact inLattice_qpow_of_dvd ambient (q i g)
      (Finset.dvd_prod_of_mem (fun z : I => (q z.1 z.2).den)
        (Finset.mem_univ (⟨i, g⟩ : I)))
  choose z hz using hZ
  refine ⟨N, hN, fun i => insert 0 (Finset.univ.image (z i)), fun y hy i => ?_⟩
  by_cases h0 : y i = 0
  · exact ⟨0, Finset.mem_insert_self _ _, Or.inl h0⟩
  · let g : ↥(C i) := ⟨codeValue ((y i).val), ⟨rvValues y, ⟨y, hy, rfl⟩, rfl⟩⟩
    refine ⟨z i g, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ g)), Or.inr ?_⟩
    have hv := congrArg Subtype.val (hz i g)
    change (Values.gammaValHom (M := 𝕌)) (g.val ^ N) =
      (Values.gammaValHom (M := 𝕌)) ((piV ambient) ^ z i g) at hv
    rw [map_pow, map_zpow] at hv
    change g.val.val ^ N = (piV ambient).val ^ z i g at hv
    rwa [show g.val.val = Values.vrv (y i) from DiamondIntegral.Section2.nonzero_rv_codeValue_val _ (fun h => h0 (h.trans (Subtype.ext RVOperations.zero_val.symm)))] at hv

private def normalizationZPowCode (x : 𝕌) : ℤ → 𝕌
  | .ofNat n => rvCodePow x n
  | .negSucc n => iRVInvFn (rvCodePow x (n + 1))

private theorem normalizationZPowCode_definable {I : Type} {S : Set 𝕌} {f : (I → 𝕌) → 𝕌}
    (hf : S.DefinableFun LRV f) (e : ℤ) :
    S.DefinableFun LRV (fun w => normalizationZPowCode (f w) e) := by
  cases e with
  | ofNat n => exact rvCodePow_definable hf n
  | negSucc n => exact scalarRVInvCode_definable (rvCodePow_definable hf (n + 1))

private theorem normalizationZPowCode_eq (x : RV0U) (e : ℤ) :
    normalizationZPowCode x.val e = (x ^ e).val := by
  cases e with
  | ofNat n =>
    change rvCodePow x.val n = (x ^ (n : ℤ)).val
    rw [zpow_natCast, rvCodePow_eq]
  | negSucc n => rw [normalizationZPowCode, zpow_negSucc, inv_val, rvCodePow_eq]

private def normalizationSlope (N : ℕ) (u x : RV0U) (e : ℤ) : Prop :=
  x = 0 ∨ Values.vrv x ^ N = Values.vrv u ^ e

private def normalizationSlopeCode (N : ℕ) (u x : 𝕌) (e : ℤ) : Prop :=
  x = iRVZero ∨ (iLe (rvCodePow x N) (normalizationZPowCode u e) ∧
    iLe (normalizationZPowCode u e) (rvCodePow x N))

private theorem normalizationSlopeCode_definable {I : Type} {S : Set 𝕌}
    {u x : (I → 𝕌) → 𝕌} (hu : S.DefinableFun LRV u) (hx : S.DefinableFun LRV x)
    (N : ℕ) (e : ℤ) :
    S.Definable LRV {w | normalizationSlopeCode N (u w) (x w) e} := by
  let h0 := nullary_definable (ι := I) S Fn.rvZero
  let hp := rvCodePow_definable hx N
  let hz := normalizationZPowCode_definable hu e
  have hle {f g : (I → 𝕌) → 𝕌} (hf : S.DefinableFun LRV f) (hg : S.DefinableFun LRV g) :
      S.Definable LRV {w | iLe (f w) (g w)} :=
    (raw_le_definable S).preimage_map (show S.DefinableMap LRV (fun w => ![f w, g w]) from
      fun i => by fin_cases i; exact hf; exact hg)
  exact (hx.ofPred_eq h0).union ((hle hp hz).inter (hle hz hp))

private theorem normalizationSlopeCode_iff (N : ℕ) (u x : RV0U) (e : ℤ) :
    normalizationSlopeCode N u.val x.val e ↔ normalizationSlope N u x e := by
  rw [normalizationSlopeCode, normalizationSlope, rvCodePow_eq, normalizationZPowCode_eq,
    ← RVOperations.zero_val, ← Subtype.ext_iff, ← Values.vrv_le_iff, ← Values.vrv_le_iff]
  have he : Values.vrv (x ^ N) ≤ Values.vrv (u ^ e) ∧ Values.vrv (u ^ e) ≤ Values.vrv (x ^ N) ↔
      Values.vrv x ^ N = Values.vrv u ^ e := by
    rw [← le_antisymm_iff]
    change vrvHom (x ^ N) = vrvHom (u ^ e) ↔ vrvHom x ^ N = vrvHom u ^ e
    rw [map_pow, map_zpow₀]
  exact or_congr Iff.rfl he


private def normalizationFibre {I : Type} (A : Set (Unit ⊕ I → 𝕌)) (u : RV0U)
    (x : I → RV0U) : Prop :=
  Sum.elim (fun _ => u.val) (fun i => (x i).val) ∈ A

private theorem normalizationRv_eq (x : VFU) : CanonicalRV.encodedRv x = rv 𝕌 x := rfl

private abbrev normalizationBase : RV0U := rv 𝕌 (tN ambient)

private abbrev normalizationParam (m : ℕ+) (r : RV0U) : RV0U :=
  normalizationBase * r ^ (m : ℕ)

private def normRel {n : ℕ} (N : ℕ) (E : Fin n → Finset ℤ) (m : ℕ+) (l : ℕ)
    (r : RV0U) (y y₀ : Fin n → RV0U) : Prop :=
  ∀ i, ∃ e ∈ E i,
    normalizationSlope N normalizationBase (y₀ i) e ∧
    normalizationSlope N (normalizationParam m r) (y i) e ∧
    y i = y₀ i * r ^ ((l : ℤ) * e)

open private jointParameterCode jointParameterCode_definable jointParameterCode_eq
  from MotivicDualitySection7.UniformLift

private def normRelCodes {n : ℕ} (N : ℕ) (E : Fin n → Finset ℤ) (m : ℕ+) (l : ℕ) :
    Set (Unit ⊕ (Fin n ⊕ Fin n) → 𝕌) :=
  {w | ∀ i, ∃ e ∈ E i,
    normalizationSlopeCode N normalizationBase.val (w (.inr (.inr i))) e ∧
    normalizationSlopeCode N (jointParameterCode m (w (.inl ()))) (w (.inr (.inl i))) e ∧
    w (.inr (.inl i)) = iRVMul (w (.inr (.inr i))) (normalizationZPowCode (w (.inl ())) ((l : ℤ) * e))}

private theorem normRel_definable {n : ℕ} (N : ℕ) (E : Fin n → Finset ℤ) (m : ℕ+) (l : ℕ) :
    S_base.real.Definable LRV (normRelCodes N E m l) := by
  let I := Unit ⊕ (Fin n ⊕ Fin n)
  have hr : S_base.real.DefinableFun LRV (fun w : I → 𝕌 => w (.inl ())) :=
    Set.DefinableFun.proj LRV
  have ht : S_base.real.DefinableFun LRV (fun _ : I → 𝕌 => normalizationBase.val) :=
    rvFun_definableFun (LRV.definableFun_const _ (DiamondIntegral.Section8.Milnor.tN_mem ambient))
  have hb i : S_base.real.DefinableFun LRV (fun w : I → 𝕌 => w (.inr (.inr i))) :=
    Set.DefinableFun.proj LRV
  have ha i : S_base.real.DefinableFun LRV (fun w : I → 𝕌 => w (.inr (.inl i))) :=
    Set.DefinableFun.proj LRV
  have h (i : Fin n) (e : ↥(E i)) :=
    (normalizationSlopeCode_definable ht (hb i) N e).inter
      ((normalizationSlopeCode_definable (jointParameterCode_definable hr m) (ha i) N e).inter
        ((ha i).ofPred_eq (scalarRVMulCode_definable (hb i)
          (normalizationZPowCode_definable hr ((l : ℤ) * e)))))
  convert Set.definable_iInter_of_finite (fun i : Fin n => Set.definable_iUnion_of_finite (h i)) using 1
  ext w
  simp only [normRelCodes, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
    Subtype.exists, exists_prop]
  rfl

private theorem mem_normRelCodes {n : ℕ} (N : ℕ) (E : Fin n → Finset ℤ) (m : ℕ+) (l : ℕ)
    (r : RV0U) (y y₀ : Fin n → RV0U) :
    Sum.elim (fun _ => r.val) (Sum.elim (rvValues y) (rvValues y₀)) ∈ normRelCodes N E m l ↔
      normRel N E m l r y y₀ := by
  simp only [normRelCodes, normRel, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr,
    rvValues, jointParameterCode_eq, normalizationParam, normalizationSlopeCode_iff,
    normalizationZPowCode_eq, ← RVOperations.mul_val, Subtype.val_inj]

private theorem normalizationCover {n : ℕ} {R : Set (Unit ⊕ Fin n → 𝕌)}
    (hR : CCs.Definable LRV R) {N : ℕ} {E : Fin n → Finset ℤ}
    (hbase : ∀ y : Fin n → RV0U, normalizationFibre R normalizationBase y →
      ∀ i, ∃ e ∈ E i, normalizationSlope N normalizationBase (y i) e)
    {τ : VFU} (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ)
    {y : Fin n → RV0U} (hy : normalizationFibre R (rv 𝕌 τ) y) :
    ∀ i, ∃ e ∈ E i, normalizationSlope N (rv 𝕌 τ) (y i) e := by
  let I := Unit ⊕ Fin n
  let U : Set (Unit → 𝕌) := {p | ∀ x : Fin n → 𝕌,
    (∀ i, iRV (x i)) → Sum.elim (fun a => iRv (p a)) x ∈ R →
      ∀ i, ∃ e ∈ E i, normalizationSlopeCode N (iRv (p ())) (x i) e}
  have hp : CCs.DefinableFun LRV (fun w : I → 𝕌 => iRv (w (.inl ()))) :=
    rvFun_definableFun (Set.DefinableFun.proj LRV)
  have hx (i : Fin n) : CCs.DefinableFun LRV (fun w : I → 𝕌 => w (.inr i)) :=
    Set.DefinableFun.proj LRV
  have hmap : CCs.DefinableMap LRV
      (fun w : I → 𝕌 => Sum.elim (fun _ : Unit => iRv (w (.inl ()))) (fun i => w (.inr i))) := by
    intro i
    cases i with
    | inl a => exact hp
    | inr i => exact hx i
  have hsorted : CCs.Definable LRV {w : I → 𝕌 | ∀ i : Fin n, iRV (w (.inr i))} := by
    convert Set.definable_iInter_of_finite
      (fun i : Fin n => (definableAt_sort CCs .rv).raw_definable.preimage_comp
        (fun _ : Fin 1 => (.inr i : I))) using 1
    ext
    simp only [Set.mem_iInter]
    rfl
  have htr : CCs.Definable LRV
      {w : I → 𝕌 | ∀ i : Fin n, ∃ e ∈ E i, normalizationSlopeCode N (iRv (w (.inl ()))) (w (.inr i)) e} := by
    convert Set.definable_iInter_of_finite (fun i : Fin n => Set.definable_iUnion_of_finite
      (fun e : ↥(E i) => normalizationSlopeCode_definable hp (hx i) N e)) using 1
    ext
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Subtype.exists, exists_prop]
  have hU : CCs.Definable LRV U := by
    apply (DiamondIntegral.Section8.SameType.definable_imp hsorted
      (DiamondIntegral.Section8.SameType.definable_imp (hR.preimage_map hmap) htr)).forall_of_finite
  have ht : (fun _ : Unit => (tN ambient).val) ∈ U := by
    intro x hx' hxR i
    obtain ⟨e, he, h⟩ := hbase (fun i => ⟨x i, hx' i⟩) hxR i
    exact ⟨e, he, (normalizationSlopeCode_iff _ _ _ _).mpr h⟩
  have ht0 : tN ambient ≠ (0 : VFU) :=
    (rv_ne_zero (tN ambient)).mp (fun h => DiamondIntegral.Section8.Remark815.rvt_ne_zero ambient
      ((congrArg Subtype.val h).trans zero_val))
  have htp : 1 < Values.vfValueHom (tN ambient) := (one_lt_uniformizerValue ambient)
  have hU' : CCs.Definable₁ LRV {x | (fun _ : Unit => x) ∈ U} :=
    hU.preimage_comp (fun _ : Unit => (0 : Fin 1))
  intro i
  obtain ⟨e, he, hs⟩ := (positive_type_set (EE ambient) (EE_value ambient) ambient.hc constants_mem_EE _
    hU' (tN ambient) τ ht0 hτ0 htp hτ).mp ht (fun i => (y i).val) (fun i => (y i).property) hy i
  exact ⟨e, he, (normalizationSlopeCode_iff _ _ _ _).mp hs⟩


private abbrev normalizationGamma (x : RV0U) (hx : x ≠ 0) : GammaU :=
  ⟨Values.vrv x, fun h => hx (Subtype.ext (((Values.vrv_eq_infinity_iff _).mp h).trans zero_val.symm))⟩

private theorem normalizationSlope_root {N : ℕ} (hN : N ≠ 0) {s x : RV0U}
    (hs : s ≠ 0) (e : ℤ) :
    normalizationSlope N (s ^ N) x e ↔ x = 0 ∨ Values.vrv x = Values.vrv s ^ e := by
  by_cases hx : x = 0
  · simp [normalizationSlope, hx]
  simp only [normalizationSlope, hx, false_or]
  let γ := normalizationGamma s hs
  let δ := normalizationGamma x hx
  change vrvHom x ^ N = vrvHom (s ^ N) ^ e ↔ vrvHom x = vrvHom s ^ e
  rw [map_pow, ← zpow_natCast (vrvHom s) N, ← zpow_mul, mul_comm (N : ℤ), zpow_mul, zpow_natCast]
  change Values.gammaValHom δ ^ N = (Values.gammaValHom γ ^ e) ^ N ↔
    Values.gammaValHom δ = Values.gammaValHom γ ^ e
  rw [← map_zpow, ← map_pow, ← map_pow]
  have hinj : Function.Injective (Values.gammaValHom (M := 𝕌)) := Subtype.val_injective
  rw [hinj.eq_iff, hinj.eq_iff]
  exact (pow_left_strictMono (M := GammaU) hN).injective.eq_iff

private theorem normalizationScale_residue {s x : RV0U} (hs : s ≠ 0) (e : ℤ)
    (h : x = 0 ∨ Values.vrv x = Values.vrv s ^ e) :
    x * (s ^ e)⁻¹ = 0 ∨ Values.vrv (x * (s ^ e)⁻¹) = 1 := by
  rcases h with rfl | h
  · exact Or.inl (zero_mul _)
  right
  change vrvHom x = vrvHom s ^ e at h
  change vrvHom (x * (s ^ e)⁻¹) = 1
  rw [map_mul, h, map_inv₀, map_zpow₀, mul_inv_cancel₀
    (zpow_ne_zero _ ((map_ne_zero vrvHom).mpr hs))]

private theorem normalizationRoots {N l : ℕ} (hN : 0 < N) (m : ℕ+) (hm : (m : ℕ) = N * l)
    {r : RV0U} (hr : r ∈ Rm m) :
    ∃ σ σ' : VFU, σ ≠ 0 ∧ σ' ≠ 0 ∧ 1 < Values.vfValueHom σ ∧ 1 < Values.vfValueHom σ' ∧
      (rv 𝕌 σ) ^ N = normalizationBase ∧ rv 𝕌 σ' = rv 𝕌 σ * r ^ l ∧
      (rv 𝕌 σ') ^ N = normalizationParam m r := by
  let normalizationAlgClosed : IsAlgClosed VFU := VFAlgClosed.isAlgClosed_vfType
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (tN ambient) hN
  obtain ⟨ρ, hρ⟩ := CanonicalRV.encodedRv_surjective r
  have ht0 : tN ambient ≠ (0 : VFU) :=
    (rv_ne_zero (tN ambient)).mp (fun h => DiamondIntegral.Section8.Remark815.rvt_ne_zero ambient
      ((congrArg Subtype.val h).trans zero_val))
  have hσ0 : σ ≠ 0 := fun h => ht0 (by rw [← hσ, h, zero_pow hN.ne'])
  have hρ0 : ρ ≠ 0 := (rv_ne_zero ρ).mp (hρ ▸ hr.1)
  let σ' := σ * ρ ^ l
  have hσ'0 : σ' ≠ 0 := mul_ne_zero hσ0 (pow_ne_zero _ hρ0)
  have hs : (rv 𝕌 σ) ^ N = normalizationBase := (map_pow rvHom σ N).symm.trans (congrArg rvHom hσ)
  have hs' : rv 𝕌 σ' = rv 𝕌 σ * r ^ l := by
    change rvHom (σ * ρ ^ l) = rvHom σ * r ^ l
    rw [map_mul, map_pow, show rvHom ρ = r from hρ]
  have hu' : (rv 𝕌 σ') ^ N = normalizationParam m r := by
    rw [hs', mul_pow, hs, ← pow_mul, mul_comm l N, ← hm]
  have hval (a : VFU) (ha : a ≠ 0) (hapos : 1 < Values.vfValueHom a ^ N) :
      1 < Values.vfValueHom a := by
    let γ := normalizationGamma (rv 𝕌 a) ((rv_ne_zero a).mpr ha)
    have hγ : 1 < γ ^ N := by
      change 1 < Values.gammaValHom γ ^ N at hapos
      rwa [← map_pow] at hapos
    change 1 < γ
    by_contra! hn
    exact (not_lt_of_ge (pow_le_one' hn N)) hγ
  refine ⟨σ, σ', hσ0, hσ'0, hval σ hσ0 ?_, hval σ' hσ'0 ?_, hs, hs', hu'⟩
  · rw [← map_pow, hσ]
    exact one_lt_uniformizerValue ambient
  · change 1 < vrvHom (rv 𝕌 σ') ^ N
    rw [← map_pow, hu']
    change 1 < vrvHom (normalizationBase * r ^ (m : ℕ))
    rw [map_mul, map_pow]
    exact hr.2

private theorem normalizationTransfer {I : Type} [normalizationFinite : Finite I]
    {A : Set (Unit ⊕ I → 𝕌)} (hA : CCs.Definable LRV A) (N : ℕ)
    {σ σ' : VFU} (hσ0 : σ ≠ 0) (hσ'0 : σ' ≠ 0)
    (hσ : 1 < Values.vfValueHom σ) (hσ' : 1 < Values.vfValueHom σ')
    (e : I → ℤ) (w : I → RV0U)
    (hw : ∀ i, w i = 0 ∨ Values.vrv (w i) = 1) :
    normalizationFibre A ((rv 𝕌 σ) ^ N) (fun i => w i * (rv 𝕌 σ) ^ e i) ↔
      normalizationFibre A ((rv 𝕌 σ') ^ N) (fun i => w i * (rv 𝕌 σ') ^ e i) := by
  let f (z : Unit ⊕ I → 𝕌) : Unit ⊕ I → 𝕌 :=
    Sum.elim (fun _ => rvCodePow (iRv (z (.inl ()))) N)
      (fun i => iRVMul (z (.inr i)) (normalizationZPowCode (iRv (z (.inl ()))) (e i)))
  have hparam : CCs.DefinableFun LRV (fun z : Unit ⊕ I → 𝕌 => iRv (z (.inl ()))) :=
    rvFun_definableFun (Set.DefinableFun.proj LRV)
  have hf : CCs.DefinableMap LRV f := by
    intro i
    cases i with
    | inl a => exact rvCodePow_definable hparam N
    | inr i =>
      exact scalarRVMulCode_definable (Set.DefinableFun.proj (M := 𝕌) LRV (i := (Sum.inr i : Unit ⊕ I)))
        (normalizationZPowCode_definable hparam (e i))
  have heq (a : VFU) :
      f (Sum.elim (fun _ => a.val) (fun i => (w i).val)) =
        Sum.elim (fun _ => ((rv 𝕌 a) ^ N).val) (fun i => (w i * (rv 𝕌 a) ^ (e i)).val) := by
    funext i
    cases i with
    | inl a' =>
      change rvCodePow (rv 𝕌 a).val N = ((rv 𝕌 a) ^ N).val
      exact rvCodePow_eq _ _
    | inr i =>
      change iRVMul (w i).val (normalizationZPowCode (rv 𝕌 a).val (e i)) = (w i * (rv 𝕌 a) ^ (e i)).val
      rw [normalizationZPowCode_eq, mul_val]
  have h := positive_type_sum (EE ambient) (EE_value ambient) ambient.hc constants_mem_EE _
    (hA.preimage_map hf) hσ0 hσ'0 hσ hσ'
    (fun i => (w i).val) (fun i => (w i).property)
    (fun i => (hw i).imp (fun hi => (congrArg Subtype.val hi).trans zero_val) id)
  simpa only [normalizationFibre, Set.mem_preimage, heq] using h


private theorem normalizationScale_roundTrip {s : RV0U} (hs : s ≠ 0) (x : RV0U) (e : ℤ) :
    (x * (s ^ e)⁻¹) * s ^ e = x := by
  rw [mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hs), mul_one]

private theorem normalizationScale_value (s w : RV0U) (e : ℤ)
    (h : w = 0 ∨ Values.vrv w = 1) :
    w * s ^ e = 0 ∨ Values.vrv (w * s ^ e) = Values.vrv s ^ e := by
  rcases h with rfl | h
  · exact Or.inl (zero_mul _)
  right
  change vrvHom w = 1 at h
  change vrvHom (w * s ^ e) = vrvHom s ^ e
  rw [map_mul, h, one_mul, map_zpow₀]

private theorem normRel_iff_scaled {n N : ℕ} {E : Fin n → Finset ℤ} {m : ℕ+} {l : ℕ}
    {r s s' : RV0U} {y y₀ : Fin n → RV0U}
    (hN : N ≠ 0) (hs0 : s ≠ 0) (hs'0 : s' ≠ 0)
    (hs : s ^ N = normalizationBase) (hs' : s' ^ N = normalizationParam m r)
    (hprod : s' = s * r ^ l) :
    normRel N E m l r y y₀ ↔
      ∃ (e : Fin n → ℤ) (w : Fin n → RV0U), (∀ i, e i ∈ E i) ∧
        (∀ i, w i = 0 ∨ Values.vrv (w i) = 1) ∧
        y₀ = (fun i => w i * s ^ (e i)) ∧ y = (fun i => w i * s' ^ (e i)) := by
  have hpow (e : ℤ) : s' ^ e = s ^ e * r ^ ((l : ℤ) * e) := by
    rw [hprod, mul_zpow, zpow_mul, zpow_natCast]
  constructor
  · intro h
    choose e he₀ he₁ he₂ he₃ using h
    let w (i : Fin n) := y₀ i * (s ^ (e i))⁻¹
    have hw (i : Fin n) : w i * s ^ (e i) = y₀ i :=
      normalizationScale_roundTrip hs0 _ _
    refine ⟨e, w, he₀, fun i => ?_, (funext hw).symm, funext (fun i => ?_)⟩
    · exact normalizationScale_residue hs0 _
        ((normalizationSlope_root hN hs0 _).mp (hs.symm ▸ he₁ i))
    · rw [hpow, ← mul_assoc, hw, he₃]
  · rintro ⟨e, w, he, hw, rfl, rfl⟩ i
    refine ⟨e i, he i, ?_, ?_, ?_⟩
    · exact hs ▸ (normalizationSlope_root hN hs0 _).mpr (normalizationScale_value s _ _ (hw i))
    · exact hs' ▸ (normalizationSlope_root hN hs'0 _).mpr (normalizationScale_value s' _ _ (hw i))
    · change w i * s' ^ (e i) = (w i * s ^ (e i)) * r ^ ((l : ℤ) * e i)
      rw [hpow, mul_assoc]

private theorem normRel_domain_iff {n N : ℕ} {E : Fin n → Finset ℤ} {m : ℕ+} {l : ℕ}
    {r : RV0U} {y y₀ : Fin n → RV0U} (hN : 0 < N) (hm : (m : ℕ) = N * l) (hr : r ∈ Rm m)
    (hrel : normRel N E m l r y y₀) {R : Set (Unit ⊕ Fin n → 𝕌)} (hR : CCs.Definable LRV R) :
    normalizationFibre R (normalizationParam m r) y ↔ normalizationFibre R normalizationBase y₀ := by
  obtain ⟨σ, σ', h0, h0', hp, hp', hs, hprod, hs'⟩ := normalizationRoots hN m hm hr
  obtain ⟨e, w, he, hw, rfl, rfl⟩ := (normRel_iff_scaled hN.ne'
    ((rv_ne_zero _).mpr h0) ((rv_ne_zero _).mpr h0') hs hs' hprod).mp hrel
  simpa only [hs, hs', normalizationRv_eq] using (normalizationTransfer hR N h0 h0' hp hp' e w hw).symm

private theorem normRel_label_iff {n a N : ℕ} {E : Fin n → Finset ℤ} {m : ℕ+} {l : ℕ}
    {r : RV0U} {y y₀ : Fin n → RV0U} (hN : 0 < N) (hm : (m : ℕ) = N * l) (hr : r ∈ Rm m)
    (hrel : normRel N E m l r y y₀) {L : Set (Unit ⊕ (Fin n ⊕ Fin a) → 𝕌)}
    (hL : CCs.Definable LRV L) (v : Fin a → RV0U) (hv : ∀ i, Values.vrv (v i) = 1) :
    normalizationFibre L (normalizationParam m r) (Sum.elim y v) ↔
      normalizationFibre L normalizationBase (Sum.elim y₀ v) := by
  obtain ⟨σ, σ', h0, h0', hp, hp', hs, hprod, hs'⟩ := normalizationRoots hN m hm hr
  obtain ⟨e, w, he, hw, rfl, rfl⟩ := (normRel_iff_scaled hN.ne'
    ((rv_ne_zero _).mpr h0) ((rv_ne_zero _).mpr h0') hs hs' hprod).mp hrel
  have h (s : RV0U) :
      (fun i => Sum.elim w v i * s ^ (Sum.elim e (fun _ => 0) i)) =
        Sum.elim (fun i => w i * s ^ (e i)) v := by
    funext i
    cases i <;> simp
  have hres (i : Fin n ⊕ Fin a) : Sum.elim w v i = 0 ∨ Values.vrv (Sum.elim w v i) = 1 :=
    Sum.rec hw (fun i => Or.inr (hv i)) i
  simpa only [h, hs, hs', normalizationRv_eq] using
    (normalizationTransfer hL N h0 h0' hp hp' (Sum.elim e (fun _ => 0)) (Sum.elim w v) hres).symm

private theorem normalizationSlope_unique {N : ℕ} {u x : RV0U} (hup : 1 < Values.vrv u)
    (hu0 : u ≠ 0) (hx : x ≠ 0) {e e' : ℤ}
    (he : normalizationSlope N u x e) (he' : normalizationSlope N u x e') : e = e' := by
  let γ := normalizationGamma u hu0
  have heq := (he.resolve_left hx).symm.trans (he'.resolve_left hx)
  change Values.gammaValHom γ ^ e = Values.gammaValHom γ ^ e' at heq
  rw [← map_zpow, ← map_zpow] at heq
  exact (zpow_right_strictMono (show 1 < γ from hup)).injective (Subtype.val_injective heq)

private theorem normalizationParam_positive (m : ℕ+) {r : RV0U} (hr : r ∈ Rm m) :
    1 < Values.vrv (normalizationParam m r) := by
  change 1 < vrvHom (normalizationBase * r ^ (m : ℕ))
  rw [map_mul, map_pow]
  exact hr.2

open private jointParam_witness from MotivicDualitySection7.UniformLift

private theorem normRel_total {n N : ℕ} {E : Fin n → Finset ℤ} {m : ℕ+} {l : ℕ}
    {r : RV0U} {y : Fin n → RV0U} (hN : 0 < N) (hm : (m : ℕ) = N * l) (hr : r ∈ Rm m)
    {R : Set (Unit ⊕ Fin n → 𝕌)} (hR : CCs.Definable LRV R)
    (hbase : ∀ y : Fin n → RV0U, normalizationFibre R normalizationBase y →
      ∀ i, ∃ e ∈ E i, normalizationSlope N normalizationBase (y i) e)
    (hy : normalizationFibre R (normalizationParam m r) y) :
    ∃! y₀, normRel N E m l r y y₀ := by
  obtain ⟨σ, σ', h0, h0', hp, hp', hs, hprod, hs'⟩ := normalizationRoots hN m hm hr
  have hs0 := (rv_ne_zero σ).mpr h0
  have hs'0 := (rv_ne_zero σ').mpr h0'
  obtain ⟨τ, hτ0, hτ, heq⟩ := jointParam_witness m hr
  change rv 𝕌 τ = normalizationParam m r at heq
  have hy' := normalizationCover hR hbase hτ0 hτ (heq.symm ▸ hy)
  rw [heq, ← hs'] at hy'
  choose e he hv using hy'
  let w (i : Fin n) := y i * ((rv 𝕌 σ') ^ e i)⁻¹
  let y₀ (i : Fin n) := w i * (rv 𝕌 σ) ^ e i
  have hw i := normalizationScale_residue hs'0 ((e i)) ((normalizationSlope_root hN.ne' hs'0 _).mp (hv i))
  have hrel := (normRel_iff_scaled hN.ne' hs0 hs'0 hs hs' hprod).mpr
    ⟨e, w, he, hw, rfl, funext (fun i => (normalizationScale_roundTrip hs'0 (y i) (e i)).symm)⟩
  refine ⟨y₀, hrel, fun y₀' hrel' => funext (fun i => ?_)⟩
  obtain ⟨a, _, _, ha, hya⟩ := hrel' i
  obtain ⟨b, _, _, hb, hyb⟩ := hrel i
  have hinv (x : RV0U) (p : ℤ) (h : y i = x * r ^ p) :
      x = y i * (r ^ p)⁻¹ := by
    rw [h, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hr.1), mul_one]
  refine (hinv _ _ hya).trans (Eq.trans ?_ (hinv _ _ hyb).symm)
  by_cases h : y i = 0
  · simp [h]
  have hab := normalizationSlope_unique (normalizationParam_positive m hr)
    (hs' ▸ pow_ne_zero N hs'0) h ha hb
  rw [hab]

private theorem normRel_surj {n N : ℕ} {E : Fin n → Finset ℤ} {m : ℕ+} {l : ℕ}
    {r : RV0U} {y₀ : Fin n → RV0U} (hN : 0 < N) (hm : (m : ℕ) = N * l) (hr : r ∈ Rm m)
    (hy₀ : ∀ i, ∃ e ∈ E i, normalizationSlope N normalizationBase (y₀ i) e) :
    ∃! y, normRel N E m l r y y₀ := by
  obtain ⟨σ, σ', h0, h0', hp, hp', hs, hprod, hs'⟩ := normalizationRoots hN m hm hr
  have hs0 := (rv_ne_zero σ).mpr h0
  have hs'0 := (rv_ne_zero σ').mpr h0'
  rw [← hs] at hy₀
  choose e he hv using hy₀
  let w (i : Fin n) := y₀ i * ((rv 𝕌 σ) ^ e i)⁻¹
  let y (i : Fin n) := w i * (rv 𝕌 σ') ^ e i
  have hw i := normalizationScale_residue hs0 (e i) ((normalizationSlope_root hN.ne' hs0 _).mp (hv i))
  have hrel := (normRel_iff_scaled hN.ne' hs0 hs'0 hs hs' hprod).mpr
    ⟨e, w, he, hw, funext (fun i => (normalizationScale_roundTrip hs0 (y₀ i) (e i)).symm), rfl⟩
  refine ⟨y, hrel, fun y' hrel' => funext (fun i => ?_)⟩
  obtain ⟨a, _, ha, _, hya⟩ := hrel' i
  obtain ⟨b, _, hb, _, hyb⟩ := hrel i
  refine hya.trans (Eq.trans ?_ hyb.symm)
  by_cases h : y₀ i = 0
  · simp [h]
  have hab := normalizationSlope_unique (u := normalizationBase)
    (one_lt_uniformizerValue ambient) (hs ▸ pow_ne_zero N hs0) h ha hb
  rw [hab]

/-- The value vector determined by rational slopes and an RV-zero pattern. -/
def residuePatternValues {n : ℕ} (γ : GammaU) (q : Fin n → Option ℚ) :
    Fin n → Values.GammaTop (M := 𝕌) :=
  fun i => (q i).elim (Values.vrv (0 : RV0U)) (fun a => (qpow γ a).val)

private theorem residuePatternValues_injective {n : ℕ} {γ : GammaU} (hγ : 1 < γ) :
    Function.Injective (residuePatternValues (n := n) γ) := by
  intro q q' he
  funext i
  have h := congrFun he i
  cases hq : q i <;> cases hq' : q' i
  · rfl
  · simp only [residuePatternValues, hq, hq', Option.elim] at h
    exact False.elim ((qpow γ _).property (h.symm.trans ((Values.vrv_eq_infinity_iff _).mpr zero_val)))
  · simp only [residuePatternValues, hq, hq', Option.elim] at h
    exact False.elim ((qpow γ _).property (h.trans ((Values.vrv_eq_infinity_iff _).mpr zero_val)))
  · simp only [residuePatternValues, hq, hq', Option.elim] at h
    exact congrArg some (qpow_injective hγ (Subtype.ext h))

private theorem normalizationSlope_qpow {N : ℕ} (hN : N ≠ 0)
    {τ : VFU} (hτ0 : τ ≠ 0) {y : RV0U} (hy : y ≠ 0) {e : ℤ}
    (h : normalizationSlope N (rv 𝕌 τ) y e) :
    Values.vrv y = (qpow (DiamondIntegral.Section2.finiteValue τ hτ0) ((e : ℚ) / N)).val := by
  let γ := DiamondIntegral.Section2.finiteValue τ hτ0
  let δ := normalizationGamma y hy
  have he : δ ^ N = γ ^ e := by
    apply Subtype.ext
    rw [gamma_val_npow, gamma_val_zpow]
    exact h.resolve_left hy
  exact congrArg Subtype.val ((pow_left_strictMono (M := GammaU) hN).injective
    (he.trans (qpow_div_pow γ e hN).symm))

private theorem transportedResidue_patterns {k : ℕ} (Y : GammaGroundRESObject ambient.hc S_base k)
    (R : RVFamily (rawDomain Y.obj.domain)) :
    ∃ Q : Set (Fin Y.obj.arity → Option ℚ), Q.Finite ∧
      ∀ (τ : VFU) (hτ0 : τ ≠ 0), 1 < Values.vfValueHom τ →
        ∀ y : Fin Y.obj.arity → RV0U, rvValues y ∈ rvFibre R.set (rv 𝕌 τ) →
          (fun i => Values.vrv (y i)) ∈
            residuePatternValues (DiamondIntegral.Section2.finiteValue τ hτ0) '' Q := by
  obtain ⟨N, hN, E, hE⟩ := residueExponents Y
  let exponents (i : Fin Y.obj.arity) := Option ↥(E i)
  let pattern (b : ∀ i, exponents i) : Fin Y.obj.arity → Option ℚ :=
    fun i => (b i).map fun e => (e.val : ℚ) / N
  refine ⟨Set.range pattern, Set.finite_range _, fun τ hτ0 hτ y hy => ?_⟩
  have hbase (x : Fin Y.obj.arity → RV0U) (hx : normalizationFibre R.set normalizationBase x) :
      ∀ i, ∃ e ∈ E i, normalizationSlope N normalizationBase (x i) e := by
    change rvValues x ∈ rvFibre R.set uniformizerRV at hx
    rw [R.base, rvValues_mem_rawDomain_iff] at hx
    exact hE x hx
  have hslopes := normalizationCover R.definable hbase hτ0 hτ hy
  have hcoord (i : Fin Y.obj.arity) : ∃ b : exponents i,
      Values.vrv (y i) = ((b.map fun e => (e.val : ℚ) / N).elim (Values.vrv (0 : RV0U))
        fun a => (qpow (DiamondIntegral.Section2.finiteValue τ hτ0) a).val) := by
    by_cases hzero : y i = 0
    · exact ⟨none, congrArg Values.vrv hzero⟩
    · obtain ⟨e, he, hs⟩ := hslopes i
      exact ⟨some ⟨e, he⟩, normalizationSlope_qpow hN.ne' hτ0 hzero hs⟩
  choose b hb using hcoord
  exact ⟨pattern b, ⟨b, rfl⟩, (funext hb).symm⟩

private def residuePatternCodes {n : ℕ} (q : Fin n → Option ℚ) :
    Set (Unit ⊕ Fin n → 𝕌) :=
  {w | ∀ i, (q i).elim (w (.inr i) = iRVZero)
    (fun a => w (.inr i) ≠ iRVZero ∧
      normalizationSlopeCode a.den (w (.inl ())) (w (.inr i)) a.num)}

private theorem residuePatternCodes_definable {n : ℕ} (q : Fin n → Option ℚ) :
    CCs.Definable LRV (residuePatternCodes q) := by
  let I := Unit ⊕ Fin n
  have hu : CCs.DefinableFun LRV (fun w : I → 𝕌 => w (.inl ())) := Set.DefinableFun.proj LRV
  have h (i : Fin n) : CCs.Definable LRV {w : I → 𝕌 |
      (q i).elim (w (.inr i) = iRVZero) (fun a => w (.inr i) ≠ iRVZero ∧
        normalizationSlopeCode a.den (w (.inl ())) (w (.inr i)) a.num)} := by
    have hx : CCs.DefinableFun LRV (fun w : I → 𝕌 => w (.inr i)) := Set.DefinableFun.proj LRV
    have hz := hx.ofPred_eq (nullary_definable (ι := I) CCs Fn.rvZero)
    cases hq : q i with
    | none => exact hz
    | some a => exact hz.compl.inter (normalizationSlopeCode_definable hu hx a.den a.num)
  convert Set.definable_iInter_of_finite h using 1
  ext w
  simp only [Set.mem_iInter]
  rfl

private theorem mem_residuePatternCodes {n : ℕ} (q : Fin n → Option ℚ)
    {τ : VFU} (hτ0 : τ ≠ 0) (y : Fin n → RV0U) :
    rvValues y ∈ rvFibre (residuePatternCodes q) (rv 𝕌 τ) ↔
      (fun i => Values.vrv (y i)) = residuePatternValues (DiamondIntegral.Section2.finiteValue τ hτ0) q := by
  change (∀ i, (q i).elim ((y i).val = iRVZero)
    (fun a => (y i).val ≠ iRVZero ∧ normalizationSlopeCode a.den (rv 𝕌 τ).val (y i).val a.num)) ↔ _
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [residuePatternValues]
  have hz : (y i).val = iRVZero ↔ y i = 0 := by rw [← zero_val, Subtype.ext_iff]
  cases hq : q i with
  | none =>
    change (y i).val = iRVZero ↔ Values.vrv (y i) = Values.vrv (0 : RV0U)
    rw [hz, (Values.vrv_eq_infinity_iff _).mpr zero_val, Values.vrv_eq_infinity_iff, ← hz]
  | some a =>
    change ((y i).val ≠ iRVZero ∧
      normalizationSlopeCode a.den (rv 𝕌 τ).val (y i).val a.num) ↔
      Values.vrv (y i) = (qpow (DiamondIntegral.Section2.finiteValue τ hτ0) a).val
    constructor
    · rintro ⟨hy, h⟩
      simpa only [Rat.num_div_den] using normalizationSlope_qpow a.den_ne_zero hτ0
        (fun hzero => hy (hz.mpr hzero)) ((normalizationSlopeCode_iff _ _ _ _).mp h)
    · intro h
      refine ⟨fun hy => (qpow (DiamondIntegral.Section2.finiteValue τ hτ0) a).property ?_, (normalizationSlopeCode_iff _ _ _ _).mpr (Or.inr ?_)⟩
      · exact h.symm.trans ((Values.vrv_eq_infinity_iff _).mpr hy)
      · calc
          Values.vrv (y i) ^ a.den = (qpow (DiamondIntegral.Section2.finiteValue τ hτ0) a).val ^ a.den :=
            congrArg (fun z => z ^ a.den) h
          _ = Values.vrv (rv 𝕌 τ) ^ a.num := by
            rw [← gamma_val_npow, qpow_pow_den, gamma_val_zpow]
            rfl

end ResidueNormalization

section JointPieces

open private jointParameterCode jointParameterCode_definable jointParameterCode_eq RmCodes
  RmCodes_definable mem_RmCodes prodCodes_definable from MotivicDualitySection7.UniformLift

private abbrev RVTuple (n : ℕ) := Fin n → RV0U

private abbrev jointRV (m : ℕ+) (r : RV0U) : RV0U :=
  rv 𝕌 (tN ambient) * r ^ (m : ℕ)

/-- A relation giving a bijection between two specified sets. -/
private structure BijectionRelation {A C : Type} (S : Set A) (T : Set C) (G : A → C → Prop) : Prop where
  mem : ∀ {x y}, G x y → x ∈ S ∧ y ∈ T
  total : ∀ x ∈ S, ∃ y, G x y
  surj : ∀ y ∈ T, ∃ x, G x y
  functional : ∀ {x y y'}, G x y → G x y' → y = y'
  injective : ∀ {x x' y}, G x y → G x' y → x = x'

private def BijectionRelation.toGroundBijection {P Q : Space LRV 𝕌}
    (S : GammaGroundDefSet ambient.hc S_base P) (T : GammaGroundDefSet ambient.hc S_base Q)
    {G : P.Carrier → Q.Carrier → Prop}
    (hG : BijectionRelation S.carrier T.carrier G)
    (hdef : GammaGroundDefinable ambient.hc S_base (P.prod Q) {z | G z.1 z.2}) :
    GammaGroundBijection S T := by
  let g (x : S) : T :=
    ⟨(hG.total x.val x.property).choose, (hG.mem (hG.total x.val x.property).choose_spec).2⟩
  have hg (x : S) : G x.val (g x).val := (hG.total x.val x.property).choose_spec
  refine ⟨⟨g, hdef.congr ?_⟩, ?_, ?_⟩
  · rintro ⟨x, y⟩
    constructor
    · intro h
      let a : S := ⟨x, (hG.mem h).1⟩
      exact ⟨a, rfl, hG.functional (hg a) h⟩
    · rintro ⟨a, rfl, rfl⟩
      exact hg a
  · intro x x' he
    change g x = g x' at he
    exact Subtype.ext (hG.injective (hg x) ((congrArg Subtype.val he).symm ▸ hg x'))
  · intro y
    obtain ⟨x, hx⟩ := hG.surj y.val y.property
    let a : S := ⟨x, (hG.mem hx).1⟩
    exact ⟨a, Subtype.ext (hG.functional (hg a) hx)⟩

private theorem BijectionRelation.toGroundBijection_graph {P Q : Space LRV 𝕌}
    (S : GammaGroundDefSet ambient.hc S_base P) (T : GammaGroundDefSet ambient.hc S_base Q)
    {G : P.Carrier → Q.Carrier → Prop}
    (hG : BijectionRelation S.carrier T.carrier G)
    (hdef : GammaGroundDefinable ambient.hc S_base (P.prod Q) {z | G z.1 z.2})
    (x : S) : G x.val ((hG.toGroundBijection S T hdef).map x).val :=
  (hG.total x.val x.property).choose_spec

private theorem BijectionRelation.ofCodes {A C I K : Type} {xCode : A → I → 𝕌}
    {yCode : C → K → 𝕌} (hxCode : Function.Injective xCode) (hyCode : Function.Injective yCode)
    {S : Set (I → 𝕌)} {T : Set (K → 𝕌)} {G : Set (I ⊕ K → 𝕌)}
    (hS : S ⊆ Set.range xCode) (hT : T ⊆ Set.range yCode) (hG : BijGraph S T G) :
    BijectionRelation (xCode ⁻¹' S) (yCode ⁻¹' T)
      (fun x y => Sum.elim (xCode x) (yCode y) ∈ G) := by
  rw [bijGraph_iff] at hG
  refine ⟨fun h => hG.1 _ _ h, ?_, ?_, fun h h' => hyCode (hG.2.2.1 _ _ _ h h'),
    fun h h' => hxCode (hG.2.2.2.2 _ _ _ h h')⟩
  · intro x hx
    obtain ⟨y, hy⟩ := hG.2.1 _ hx
    obtain ⟨y', rfl⟩ := hT (hG.1 _ _ hy).2
    exact ⟨y', hy⟩
  · intro y hy
    obtain ⟨x, hx⟩ := hG.2.2.2.1 _ hy
    obtain ⟨x', rfl⟩ := hS (hG.1 _ _ hx).1
    exact ⟨x', hx⟩

private abbrev rvPairCodes {n l : ℕ} (y : RVTuple n × RVTuple l) : Fin n ⊕ Fin l → 𝕌 :=
  Sum.elim (rvValues y.1) (rvValues y.2)

private theorem rvPairCodes_injective {n l : ℕ} :
    Function.Injective (rvPairCodes (n := n) (l := l)) := by
  intro x y h
  exact Prod.ext (rvValues_injective (congrArg (fun w => w ∘ Sum.inl) h))
    (rvValues_injective (congrArg (fun w => w ∘ Sum.inr) h))

private theorem rvPairCodes_decode {n l : ℕ}
    (q : ((rawRVSpace (M := 𝕌) n).prod (rawRVSpace l)).domain) :
    rvPairCodes (((rawRVSpace (M := 𝕌) n).prod (rawRVSpace l)).decode q) = q.val := by
  funext i
  cases i with
  | inl i => exact congrFun (SpecialTransformations.Section4.rvValues_decode ⟨q.val ∘ Sum.inl, q.property.1⟩) i
  | inr i => exact congrFun (SpecialTransformations.Section4.rvValues_decode ⟨q.val ∘ Sum.inr, q.property.2⟩) i

private theorem rvCodes_mem_range {n : ℕ} {w : Fin n → 𝕌} (hw : ∀ i, iRV (w i)) :
    w ∈ Set.range (rvValues (M := 𝕌) (n := n)) :=
  ⟨fun i => ⟨w i, hw i⟩, rfl⟩

section ProductAtParameter

open private slice_definable relationFromCodes_definable from MotivicDualitySection7.UniformLift

variable {e d : ℕ} {Λ : Labels e} {X : LabelledRVObject Λ d}
variable (P : RelativeProductPiece X) (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ)

local notation "Q" => pieceFamily P
local notation "Src" => rvDomainAt P.source τ
local notation "Res" => rvDomainAt P.residue.obj.domain τ
local notation "Gam" => rvDefSetAt (PieceFamily.gam Q) (RVFamily.definable (PieceFamily.gamma Q)) τ

private def productGraphAt (x : RVTuple X.arity) (y : RVTuple P.residue.obj.arity × RVTuple P.freeArity) :
    Prop :=
  Sum.elim (rvValues x) (rvPairCodes y) ∈ rvFibre (Q).bij (rv 𝕌 τ)

include hτ0 hτ in
private theorem productGraphAt_bijective :
    BijectionRelation (Src).carrier ((Res).prod (Gam)).carrier (productGraphAt P τ) := by
  apply BijectionRelation.ofCodes rvValues_injective rvPairCodes_injective
    (S := rvFibre (Q).src (rv 𝕌 τ))
    (T := {z | z ∘ Sum.inl ∈ rvFibre (Q).res (rv 𝕌 τ) ∧ z ∘ Sum.inr ∈ rvFibre (Q).gam (rv 𝕌 τ)})
  · intro w hw
    exact rvCodes_mem_range ((Q).source.sorted _ _ hw)
  · intro w hw
    have h₁ := (Q).residue.sorted _ _ hw.1
    have h₂ := (Q).gamma.sorted _ _ hw.2
    exact ⟨(fun i => ⟨w (.inl i), h₁ i⟩, fun i => ⟨w (.inr i), h₂ i⟩), Sum.elim_comp_inl_inr w⟩
  · exact transport_bij Q ⟨τ, hτ0, hτ, rfl⟩

private def productMapAt : Map (Src) ((Res).prod (Gam)) :=
  let h := productGraphAt_bijective P τ hτ0 hτ
  Map.ofFunctionalRelation
    (relationFromCodes_definable (rawRVSpace _) ((rawRVSpace _).prod (rawRVSpace _))
      rvValues rvPairCodes SpecialTransformations.Section4.rvValues_decode rvPairCodes_decode
      (slice_definable (Q).bijection.definable τ
        (rvFun_definableFun (LRV.definableFun_const _ (Set.mem_insert _ _)))))
    (fun _ _ => h.mem) (fun x => h.total x.val x.property) (fun _ _ _ => h.functional)

private theorem productMapAt_graph (x : Src) :
    productGraphAt P τ x.val ((productMapAt P τ hτ0 hτ) x).val :=
  (productGraphAt_bijective P τ hτ0 hτ).total x.val x.property |>.choose_spec

private theorem productMapAt_bijective : Function.Bijective (productMapAt P τ hτ0 hτ) := by
  let h := productGraphAt_bijective P τ hτ0 hτ
  constructor
  · intro x y he
    apply Subtype.ext
    exact h.injective (productMapAt_graph P τ hτ0 hτ x) (he.symm ▸ productMapAt_graph P τ hτ0 hτ y)
  · intro y
    obtain ⟨x, hx⟩ := h.surj y.val y.property
    let w : Src := ⟨x, (h.mem hx).1⟩
    exact ⟨w, Subtype.ext (h.functional (productMapAt_graph P τ hτ0 hτ w) hx)⟩

end ProductAtParameter

private def jointSource {b : ℕ} (S : Set (Unit ⊕ Fin b → 𝕌)) (hS : CCs.Definable LRV S)
    (m : ℕ+) : Labels (b + 1) :=
  GammaGroundDefSet.ofReal
    ⟨{x | x (Fin.last b) ∈ Rm m ∧ rvValues (Fin.init x) ∈ rvFibre S (jointRV m (x (Fin.last b)))}, by
    let C : Set (Fin (b + 1) → 𝕌) := {z | (fun _ => z (Fin.last b)) ∈ RmCodes m ∧
      Sum.elim (fun _ => jointParameterCode m (z (Fin.last b))) (Fin.init z) ∈ S}
    have hr := (RmCodes_definable m).preimage_comp (fun _ => Fin.last b)
    have hd := (hS.mono (DiamondIntegral.Section8.Remark815.CC_sub_real ambient)).preimage_map
      (show S_base.real.DefinableMap LRV (fun z : Fin (b + 1) → 𝕌 =>
        (Sum.elim (fun _ : Unit => jointParameterCode m (z (Fin.last b))) (Fin.init z) :
          Unit ⊕ Fin b → 𝕌)) from fun i => by
        rcases i with _ | i
        · exact jointParameterCode_definable (Set.DefinableFun.proj LRV) m
        · exact Set.DefinableFun.proj LRV)
    convert rvValues_preimage_definable C (hr.inter hd) using 1
    ext x
    change _ ↔ (fun _ => (x (Fin.last b)).val) ∈ RmCodes m ∧
      Sum.elim (fun _ => jointParameterCode m (x (Fin.last b)).val) (rvValues (Fin.init x)) ∈ S
    rw [mem_RmCodes, jointParameterCode_eq]
    rfl⟩

private def jointGraph {b n l : ℕ} (m : ℕ+)
    (G : Set (Unit ⊕ (Fin b ⊕ (Fin n ⊕ Fin l)) → 𝕌))
    (Norm : RV0U → RVTuple n → RVTuple n → Prop)
    (x : RVTuple (b + 1)) (v : RVTuple n × RVTuple (l + 1)) : Prop :=
  let r := x (Fin.last b)
  r ∈ Rm m ∧ v.2 0 = r ∧ ∃ y : RVTuple n, Norm r y v.1 ∧
    Sum.elim (rvValues (Fin.init x)) (rvPairCodes (y, Fin.tail v.2)) ∈ rvFibre G (jointRV m r)

private theorem jointGraph_definable {b n l : ℕ} (m : ℕ+)
    (G : Set (Unit ⊕ (Fin b ⊕ (Fin n ⊕ Fin l)) → 𝕌)) (hG : CCs.Definable LRV G)
    (Norm : RV0U → RVTuple n → RVTuple n → Prop)
    (N : Set (Unit ⊕ (Fin n ⊕ Fin n) → 𝕌)) (hN : S_base.real.Definable LRV N)
    (hNorm : ∀ r y y₀, Norm r y y₀ ↔ Sum.elim (fun _ => r.val) (rvPairCodes (y, y₀)) ∈ N) :
    GammaGroundDefinable ambient.hc S_base
      ((rawRVSpace (M := 𝕌) (b + 1)).prod ((rawRVSpace n).prod (rawRVSpace (l + 1))))
      {p | jointGraph m G Norm p.1 p.2} := by
  let I := Fin (b + 1) ⊕ (Fin n ⊕ Fin (l + 1))
  let radial : I := .inl (Fin.last b)
  let out : I := .inr (.inr 0)
  let gCode (w : I ⊕ Fin n → 𝕌) : Unit ⊕ (Fin b ⊕ (Fin n ⊕ Fin l)) → 𝕌 :=
    Sum.elim (fun _ => jointParameterCode m (w (.inl radial)))
      (Sum.elim (fun i => w (.inl (.inl i.castSucc)))
        (Sum.elim (fun i => w (.inr i)) (fun i => w (.inl (.inr (.inr i.succ))))))
  let nCode (w : I ⊕ Fin n → 𝕌) : Unit ⊕ (Fin n ⊕ Fin n) → 𝕌 :=
    Sum.elim (fun _ => w (.inl radial))
      (Sum.elim (fun i => w (.inr i)) (fun i => w (.inl (.inr (.inl i)))))
  let C : Set (I → 𝕌) := {w | (fun _ => w radial) ∈ RmCodes m ∧ w out = w radial ∧
    ∃ y : Fin n → 𝕌, y ∈ (rawRVSpace n).domain ∧
      nCode (Sum.elim w y) ∈ N ∧ gCode (Sum.elim w y) ∈ G}
  have hr : S_base.real.Definable LRV {w : I → 𝕌 | (fun _ => w radial) ∈ RmCodes m} :=
    (RmCodes_definable m).preimage_comp (fun _ => radial)
  have hg := (hG.mono (DiamondIntegral.Section8.Remark815.CC_sub_real ambient)).preimage_map
    (show S_base.real.DefinableMap LRV gCode from fun i => by
      rcases i with _ | i | i | i
      · exact jointParameterCode_definable (Set.DefinableFun.proj LRV) m
      all_goals exact Set.DefinableFun.proj LRV)
  have hn : S_base.real.Definable LRV {w | nCode w ∈ N} :=
    hN.preimage_map (fun i => by
      rcases i with _ | i | i
      all_goals exact Set.DefinableFun.proj LRV)
  have hy := ((rawRVSpace (M := 𝕌) n).definable_domain S_base.real).preimage_comp
    (Sum.inr : Fin n → I ⊕ Fin n)
  have hd : S_base.real.Definable LRV C :=
    hr.inter ((definable_coord_eq S_base.real out radial).inter
      (hy.inter (hn.inter hg)).exists_of_finite)
  apply GammaGroundDefinable.of_real
  convert prodCodes_definable (rawRVSpace (M := 𝕌) (b + 1))
    ((rawRVSpace n).prod (rawRVSpace (l + 1))) S_base.real rvValues rvPairCodes
    SpecialTransformations.Section4.rvValues_decode rvPairCodes_decode C hd using 1
  ext p
  rcases p with ⟨x, v, z⟩
  change (x (Fin.last b) ∈ Rm m ∧ z 0 = x (Fin.last b) ∧
      ∃ y : RVTuple n, Norm (x (Fin.last b)) y v ∧
        _ ∈ rvFibre G (jointRV m (x (Fin.last b)))) ↔
    (fun _ => (x (Fin.last b)).val) ∈ RmCodes m ∧ (z 0).val = (x (Fin.last b)).val ∧
      ∃ y : Fin n → 𝕌, y ∈ (rawRVSpace n).domain ∧
        nCode (Sum.elim (Sum.elim (rvValues x) (rvPairCodes (v, z))) y) ∈ N ∧
        gCode (Sum.elim (Sum.elim (rvValues x) (rvPairCodes (v, z))) y) ∈ G
  rw [mem_RmCodes, Subtype.val_inj]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  have he (y : RVTuple n) :
      gCode (Sum.elim (Sum.elim (rvValues x) (rvPairCodes (v, z))) (rvValues y)) =
        Sum.elim (fun _ => (jointRV m (x (Fin.last b))).val)
          (Sum.elim (rvValues (Fin.init x)) (rvPairCodes (y, Fin.tail z))) := by
    funext i
    rcases i with _ | i | i | i
    · exact jointParameterCode_eq m (x (Fin.last b))
    all_goals rfl
  constructor
  · rintro ⟨y, hn, hg⟩
    refine ⟨rvValues y, ?_, (hNorm _ _ _).mp hn, ?_⟩
    · exact ⟨y, rfl⟩
    · rwa [he]
  · rintro ⟨_, ⟨y, rfl⟩, hn, hg⟩
    rw [he] at hg
    exact ⟨y, (hNorm _ _ _).mpr hn, hg⟩

private theorem jointGraph_bijection {b n l : ℕ} (m : ℕ+)
    (S : Set (Unit ⊕ Fin b → 𝕌)) (hS : CCs.Definable LRV S)
    (G : Set (Unit ⊕ (Fin b ⊕ (Fin n ⊕ Fin l)) → 𝕌))
    (R : RV0U → Set (RVTuple n)) (A : RV0U → Set (RVTuple l))
    (R₀ : Set (RVTuple n)) (A₀ : Set (RVTuple (l + 1)))
    (Norm : RV0U → RVTuple n → RVTuple n → Prop)
    (hP : ∀ r ∈ Rm m, BijectionRelation
      (rvValues ⁻¹' rvFibre S (jointRV m r)) (R r ×ˢ A r)
      (fun x v => Sum.elim (rvValues x) (rvPairCodes v) ∈ rvFibre G (jointRV m r)))
    (hN : ∀ r ∈ Rm m, BijectionRelation (R r) R₀ (fun y y₀ => y ∈ R r ∧ Norm r y y₀))
    (hA : ∀ r z, Fin.cons r z ∈ A₀ ↔ r ∈ Rm m ∧ z ∈ A r) :
    BijectionRelation (jointSource S hS m).carrier (R₀ ×ˢ A₀) (jointGraph m G Norm) := by
  constructor
  · intro x v hv
    obtain ⟨hr, hz, y, hn, hg⟩ := hv
    have hp := (hP _ hr).mem hg
    refine ⟨⟨hr, hp.1⟩, (hN _ hr).mem ⟨hp.2.1, hn⟩ |>.2, ?_⟩
    rw [← Fin.cons_self_tail v.2, hz]
    exact (hA _ _).mpr ⟨hr, hp.2.2⟩
  · intro x hx
    have hr : x (Fin.last b) ∈ Rm m := hx.1
    obtain ⟨⟨y, z⟩, hg⟩ := (hP _ hr).total (Fin.init x) hx.2
    obtain ⟨y₀, -, hn⟩ := (hN _ hr).total y ((hP _ hr).mem hg).2.1
    refine ⟨(y₀, Fin.cons (x (Fin.last b)) z), hr, ?_, y, hn, ?_⟩
    · change Fin.cons (α := fun _ => RV0U) (x (Fin.last b)) z 0 = x (Fin.last b)
      exact Fin.cons_zero (α := fun _ => RV0U) _ _
    · simpa only [Fin.tail_cons] using hg
  · intro v hv
    rcases v with ⟨y₀, z₀⟩
    let r := z₀ 0
    have hz : Fin.cons r (Fin.tail z₀) ∈ A₀ := Fin.cons_self_tail z₀ ▸ hv.2
    obtain ⟨hr, htail⟩ := (hA _ _).mp hz
    obtain ⟨y, hn⟩ := (hN r hr).surj y₀ hv.1
    obtain ⟨x, hg⟩ := (hP r hr).surj (y, Fin.tail z₀) ⟨hn.1, htail⟩
    refine ⟨Fin.snoc x r, ?_⟩
    simpa only [jointGraph, Fin.snoc_last, Fin.init_snoc] using
      (show r ∈ Rm m ∧ z₀ 0 = r ∧ ∃ y : RVTuple n, Norm r y y₀ ∧
        Sum.elim (rvValues x) (rvPairCodes (y, Fin.tail z₀)) ∈ rvFibre G (jointRV m r) from
        ⟨hr, rfl, y, hn.2, hg⟩)
  · intro x v v' hv hv'
    obtain ⟨hr, he, y, hn, hg⟩ := hv
    obtain ⟨-, he', y', hn', hg'⟩ := hv'
    have h := (hP _ hr).functional hg hg'
    have hy : y = y' := congrArg Prod.fst h
    have hz : Fin.tail v.2 = Fin.tail v'.2 := congrArg Prod.snd h
    apply Prod.ext
    · have hmem := ((hP _ hr).mem hg).2.1
      exact (hN _ hr).functional ⟨hmem, hn⟩ ⟨hmem, hy ▸ hn'⟩
    · rw [← Fin.cons_self_tail v.2, ← Fin.cons_self_tail v'.2, he, he', hz]
  · intro x x' v hx hx'
    obtain ⟨hr, he, y, hn, hg⟩ := hx
    obtain ⟨-, he', y', hn', hg'⟩ := hx'
    have hrad : x' (Fin.last b) = x (Fin.last b) := he'.symm.trans he
    rw [hrad] at hn' hg'
    have hy : y = y' := (hN _ hr).injective ⟨((hP _ hr).mem hg).2.1, hn⟩
      ⟨((hP _ hr).mem hg').2.1, hn'⟩
    rw [← hy] at hg'
    have hi := (hP _ hr).injective hg hg'
    rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self x', hi, hrad]

private structure PieceWithFactors {e d k l : ℕ} {Λ : ResidueLabels e}
    (X : LabelledRVObject Λ.toGammaGroundDefSet d) (S : Labels X.arity)
    (Y : GammaGroundRESObject ambient.hc S_base k)
    (G : GammaGroundGammaPiece ambient.hc S_base l)
    (L : GammaGroundMap Y.obj.domain Λ.toGammaGroundDefSet) where
  piece : RelativeProductPiece X
  source_eq : piece.source = S
  arity_eq : piece.freeArity = l
  support_eq : arity_eq ▸ jointGammaSupport piece.gamma = jointGammaSupport G
  residue_eq : HEq piece.residue Y
  label_eq : HEq piece.label L

private def pieceWithFactors {e d k l : ℕ} {Λ : ResidueLabels e}
    (X : LabelledRVObject Λ.toGammaGroundDefSet d) (S : Labels X.arity)
    (hS : S.carrier ⊆ X.domain.carrier) (hl : l ≤ d) (hk : k = d - l)
    (Y : GammaGroundRESObject ambient.hc S_base k) (G : GammaGroundGammaPiece ambient.hc S_base l)
    (L : GammaGroundMap Y.obj.domain Λ.toGammaGroundDefSet)
    (b : GammaGroundBijection S (Y.obj.domain.prod (gammaGroundGammaRVCodeLift G).domain))
    (hL : ∀ x : S, L (GammaGroundMap.prodFst _ _ (b.map x)) = (X.label.restrict hS) x) :
    PieceWithFactors X S Y G L := by
  subst k
  exact ⟨⟨S, hS, l, hl, Y, G, L, b, hL⟩, rfl, rfl, rfl, HEq.rfl, HEq.rfl⟩

end JointPieces

section JointPartition

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a) {d : ℕ}
variable (j : c.pres.index) (T : NearbyTubeStratification hX f a c hc d j)
variable (k : NearbyTubeStratumIndex hX f a c hc d j)

local notation "U₀" => baseObject hX f a c hc j T k
local notation "Uₘ" => jointObject hX f a c hc j T k
local notation "r" => LiftArity hX f a c hc j T k

variable (D : RelativeDecomposition (baseObject hX f a c hc j T k))
variable (Q : ∀ i : Fin D.size, PieceFamily (D.pieces i)) (m : ℕ+)

private abbrev jointTransportSource (i : Fin D.size) : Labels (r + 1) :=
  jointSource ((Q i).source.set) ((Q i).source.definable) m

private theorem jointSource_subset (i : Fin D.size) :
    (jointTransportSource hX f a c hc j T k D Q m i).carrier ⊆ (Uₘ m).domain.carrier := by
  intro x hx
  change x (Fin.last r) ∈ Rm m ∧
    rvValues (Fin.init x) ∈ rvFibre (Q i).src (jointRV m (x (Fin.last r))) at hx
  have hp : PositiveRV (jointRV m (x (Fin.last r))) := positiveRV_jointParameter m hx.1
  exact (mem_jointObject hX f a c hc j T k m x).mpr
    ⟨hx.1, (transport_cover hX f a c hc j T k D Q hp (Fin.init x)).mpr ⟨i, hx.2⟩⟩

private theorem jointSource_disjoint {i i' : Fin D.size} (hne : i ≠ i') :
    Disjoint (jointTransportSource hX f a c hc j T k D Q m i).carrier
      (jointTransportSource hX f a c hc j T k D Q m i').carrier := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  change x (Fin.last r) ∈ Rm m ∧
    rvValues (Fin.init x) ∈ rvFibre (Q i).src (jointRV m (x (Fin.last r))) at hx
  change x (Fin.last r) ∈ Rm m ∧
    rvValues (Fin.init x) ∈ rvFibre (Q i').src (jointRV m (x (Fin.last r))) at hy
  have hp : PositiveRV (jointRV m (x (Fin.last r))) := positiveRV_jointParameter m hx.1
  exact (Set.disjoint_left.mp (transport_disjoint hX f a c hc j T k D Q hp hne)) hx.2 hy.2

private theorem jointSource_cover (x : Fin (r + 1) → RV0U) :
    x ∈ (Uₘ m).domain.carrier ↔
      ∃ i : Fin D.size, x ∈ (jointTransportSource hX f a c hc j T k D Q m i).carrier := by
  constructor
  · intro hx
    obtain ⟨hr, hdom⟩ := (mem_jointObject hX f a c hc j T k m x).mp hx
    have hp : PositiveRV (jointRV m (x (Fin.last r))) := positiveRV_jointParameter m hr
    obtain ⟨i, hi⟩ := (transport_cover hX f a c hc j T k D Q hp (Fin.init x)).mp hdom
    exact ⟨i, hr, hi⟩
  · rintro ⟨i, hi⟩
    exact jointSource_subset hX f a c hc j T k D Q m i hi

end JointPartition

section Presentation

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤)) (a : AffineCoordinates X)
variable (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a) {d : ℕ}
variable (j : c.pres.index) (T : NearbyTubeStratification hX f a c hc d j)
variable (k : NearbyTubeStratumIndex hX f a c hc d j)

local notation "B" => baseObject hX f a c hc j T k
local notation "J" m => jointObject hX f a c hc j T k m

/-- A relative product decomposition at the uniformizer with families of value-group factors. -/
structure BasePresentation where
  D : RelativeDecomposition B
  F : ∀ i : Fin D.size, Set (Fin ((D.pieces i).freeArity + 1) → GammaU)
  F_definable : ∀ i, GammaDefinable baseC (F i)
  F_pos : ∀ i, ∀ z ∈ F i, 1 < z 0
  gamma_base : ∀ i, jointGammaSupport (D.pieces i).gamma = gammaFibre (F i) (piV ambient)

open private weightedPiece_bounded from MotivicDualitySection2.WeightedVolume

/-- A value-group factor with nonempty residue factor is bounded at the uniformizer. -/
theorem BasePresentation.gammaFibre_bounded (P₀ : BasePresentation hX f a c hc j T k)
    (i : Fin P₀.D.size) (hi : (P₀.D.pieces i).residue.obj.domain.carrier.Nonempty) :
    GammaBoundedProducts.DomainBounded (gammaFibre (P₀.F i) (piV ambient)) := by
  rw [← P₀.gamma_base i]
  exact weightedPiece_bounded (P₀.D.pieces i) (baseObject_doublyBounded hX f a c hc j T k) hi

/-- The fixed decomposition at the uniformizer, with the value-group families obtained by transport. -/
def lemma_7_2_base : BasePresentation hX f a c hc j T k := by
  let D := Classical.choice (exists_relativeDecomposition (c.labels j) B
    (baseObject_totallyFinite hX f a c hc j T k))
  let Q (i : Fin D.size) := pieceFamily (D.pieces i)
  exact
    { D := D
      F := fun i => gammaFamily (Q i).gam
      F_definable := fun i => gammaFamily_definable (Q i).gamma.definable
      F_pos := fun i => gammaFamily_pos (Q i).gam
      gamma_base := fun i =>
        gammaFamily_base (Q i).gamma.definable (D.pieces i).gamma (Q i).gamma.base }

variable {hX f a c hc j T k}

section AtParameter

local notation "r" => LiftArity hX f a c hc j T k
local notation "Sτ" τ => insert (Subtype.val τ) CCs
local notation "Dτ" τ => transportedDomain hX f a c hc j T k τ

variable (P₀ : BasePresentation hX f a c hc j T k) (τ : VFU) (hτ0 : τ ≠ 0)

/-- A product piece at a nonzero parameter, with its residue structural map and label. -/
structure PresentationPieceAt (i : Fin P₀.D.size) where
  source : DefSet (rawRVSpace (M := 𝕌) r) (Sτ τ)
  source_subset : source.carrier ⊆ (Dτ τ).carrier
  residue : SpecialTransformations.Section4.RVObject (M := 𝕌) (Sτ τ) (d - (P₀.D.pieces i).freeArity)
  residue_finite : residue.volume.FiniteFibres
  residue_nonzero : ∀ (y : residue.domain) k, (residue.value y k).val ≠ iRVZero
  residue_values_finite : (Set.range fun y : residue.domain => fun j => Values.vrv (y.val j)).Finite
  gamma : DefSet (rawRVSpace (M := 𝕌) (P₀.D.pieces i).freeArity) (Sτ τ)
  gamma_eq : ∀ z, z ∈ gamma.carrier ↔
    rvValues z ∈ sharp (gammaFibre (P₀.F i) (DiamondIntegral.Section2.finiteValue τ hτ0))
  bij : Map source (residue.domain.prod gamma)
  bijective : Function.Bijective bij
  label : Map residue.domain (DefSet.univ (rawRVSpace (M := 𝕌) (c.dim j)) (Sτ τ))
  map_label : ∀ x : source,
    (label ⟨(bij x).val.1, (bij x).property.1⟩).val = x.val ∘ baseLiftLabelBlock hX f a c hc j T k

/-- The fibres of the fixed family of product pieces give a finite disjoint cover of the
transported RV domain. -/
structure PresentationAt where
  piece : ∀ i, PresentationPieceAt P₀ τ hτ0 i
  disjoint : ∀ i j, i ≠ j → Disjoint (piece i).source.carrier (piece j).source.carrier
  cover : ∀ x, x ∈ (Dτ τ).carrier ↔ ∃ i, x ∈ (piece i).source.carrier

variable {P₀ τ hτ0}

section ResidueRefinement

variable {idx : Fin P₀.D.size}

/-- Restrict a product piece to the residue factor with the prescribed value vector. -/
def PresentationPieceAt.refineValues (p : PresentationPieceAt P₀ τ hτ0 idx)
    (q : Fin p.residue.arity → Option ℚ) : PresentationPieceAt P₀ τ hτ0 idx := by
  let R := p.residue.domain.inter (rvDefSetAt (residuePatternCodes q) (residuePatternCodes_definable q) τ)
  have hR : R.carrier ⊆ p.residue.domain.carrier := fun _ h => h.1
  let f := (Map.prodFst p.residue.domain p.gamma).comp p.bij
  let A : DefSet (rawRVSpace (M := 𝕌) r) (Sτ τ) :=
    ⟨{x | ∃ a : p.source, a.val = x ∧ (f a).val ∈ R.carrier},
      f.definable_preimage R.definable⟩
  have hA : A.carrier ⊆ p.source.carrier := by
    rintro _ ⟨a, rfl, _⟩
    exact a.property
  have hmap (x : A) : ((p.bij.restrict hA) x).val ∈ (R.prod p.gamma).carrier := by
    obtain ⟨a, ha, hm⟩ := x.property
    have he : (⟨x.val, hA x.property⟩ : p.source) = a := Subtype.ext ha.symm
    change (p.bij ⟨x.val, hA x.property⟩).val.1 ∈ R.carrier ∧
      (p.bij ⟨x.val, hA x.property⟩).val.2 ∈ p.gamma.carrier
    rw [he]
    exact ⟨hm, (p.bij a).property.2⟩
  refine
    { source := A
      source_subset := hA.trans p.source_subset
      residue := p.residue.restrict R hR
      residue_finite := p.residue.restrict_finite_volume p.residue_finite R hR
      residue_nonzero := fun y k => p.residue_nonzero ⟨y.val, hR y.property⟩ k
      residue_values_finite := (Set.finite_singleton
        (residuePatternValues (DiamondIntegral.Section2.finiteValue τ hτ0) q)).subset ?_
      gamma := p.gamma
      gamma_eq := p.gamma_eq
      bij := (p.bij.restrict hA).corestrict hmap
      bijective := ⟨?_, ?_⟩
      label := p.label.restrict hR
      map_label := fun x => p.map_label ⟨x.val, hA x.property⟩ }
  · rintro _ ⟨y, rfl⟩
    exact Set.mem_singleton_iff.mpr ((mem_residuePatternCodes q hτ0 y.val).mp y.property.2)
  · intro x x' hx
    let into (a : A) : p.source := ⟨a.val, hA a.property⟩
    have he : p.bij (into x) = p.bij (into x') :=
      Subtype.ext (congrArg (fun v : R.prod p.gamma => v.val) hx)
    exact Subtype.ext (congrArg (fun a : p.source => a.val) (p.bijective.injective he))
  · intro y
    let y' : p.residue.domain.prod p.gamma := ⟨y.val, hR y.property.1, y.property.2⟩
    obtain ⟨x, hx⟩ := p.bijective.surjective y'
    have hm : (f x).val ∈ R.carrier := by
      change (p.bij x).val.1 ∈ R.carrier
      exact hx.symm ▸ y.property.1
    exact ⟨⟨x.val, x, rfl, hm⟩,
      Subtype.ext (congrArg (fun v : p.residue.domain.prod p.gamma => v.val) hx)⟩

/-- A refined source is the inverse image of the residue value vector under the product map. -/
theorem PresentationPieceAt.mem_refineValues_source (p : PresentationPieceAt P₀ τ hτ0 idx)
    (q : Fin p.residue.arity → Option ℚ) (x : Fin r → RV0U) :
    x ∈ (p.refineValues q).source.carrier ↔
      ∃ a : p.source, a.val = x ∧
        (fun j => Values.vrv ((p.bij a).val.1 j)) =
          residuePatternValues (DiamondIntegral.Section2.finiteValue τ hτ0) q := by
  constructor
  · rintro ⟨a, ha, _, hv⟩
    exact ⟨a, ha, (mem_residuePatternCodes q hτ0 (p.bij a).val.1).mp hv⟩
  · rintro ⟨a, ha, hv⟩
    exact ⟨a, ha, (p.bij a).property.1, (mem_residuePatternCodes q hτ0 (p.bij a).val.1).mpr hv⟩

/-- All points of a refined residue factor have its prescribed value vector. -/
theorem PresentationPieceAt.refineValues_value (p : PresentationPieceAt P₀ τ hτ0 idx)
    (q : Fin p.residue.arity → Option ℚ) (y : (p.refineValues q).residue.domain) :
    (fun j => Values.vrv (y.val j)) =
      residuePatternValues (DiamondIntegral.Section2.finiteValue τ hτ0) q :=
  (mem_residuePatternCodes q hτ0 y.val).mp y.property.2

/-- The refined sources indexed by distinct rational value patterns are disjoint. -/
theorem PresentationPieceAt.refineValues_disjoint (p : PresentationPieceAt P₀ τ hτ0 idx)
    (hτ : 1 < Values.vfValueHom τ) {q q' : Fin p.residue.arity → Option ℚ} (hqq' : q ≠ q') :
    Disjoint (p.refineValues q).source.carrier (p.refineValues q').source.carrier := by
  refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
  obtain ⟨a, ha, hv⟩ := (p.mem_refineValues_source q x).mp hx
  obtain ⟨a', ha', hv'⟩ := (p.mem_refineValues_source q' x).mp hx'
  have he : a = a' := Subtype.ext (ha.trans ha'.symm)
  have hpos : 1 < DiamondIntegral.Section2.finiteValue τ hτ0 := hτ
  rw [he] at hv
  exact hqq' (residuePatternValues_injective hpos (hv.symm.trans hv'))

end ResidueRefinement

local notation "Aτ" => stratumFibre hX f a c hc j T k τ
local notation "Uτ" hτ => transportedRVObject hX f a c hc j T k τ hτ0 hτ
local notation "Lτ" hτ => transportedLiftMap hX f a c hc j T k τ hτ0 hτ

variable (P : PresentationAt P₀ τ hτ0) (hτ : 1 < Values.vfValueHom τ)

private def stratumRVProjection :
    Map Aτ (DefSet.univ (rawRVSpace (M := 𝕌) r) (Sτ τ)) :=
  (Map.snd (rawVFSpace d) (rawRVSpace r) (Sτ τ) (rvLift (Uτ hτ))).comp (Lτ hτ)

/-- The part of the tube stratum whose lifted RV coordinate belongs to the indicated piece. -/
def PresentationAt.stratumSource (i : Fin P₀.D.size) :=
  let g := stratumRVProjection (T := T) (k := k) (hτ0 := hτ0) hτ
  (⟨{x | ∃ a : Aτ, a.val = x ∧ (g a).val ∈ (P.piece i).source.carrier},
    g.definable_preimage (P.piece i).source.definable⟩ :
    DefSet (rawMixedSpace (M := 𝕌) d (stratumLabels hX f a c hc j T k)) (Sτ τ))

private theorem PresentationAt.stratumSource_subset (i : Fin P₀.D.size) :
    (P.stratumSource hτ i).carrier ⊆ (Aτ).carrier := by
  rintro _ ⟨x, rfl, -⟩
  exact x.property

private def PresentationAt.stratumSourceRV (i : Fin P₀.D.size) :
    Map (P.stratumSource hτ i) (P.piece i).source :=
  ((stratumRVProjection (T := T) (k := k) (hτ0 := hτ0) hτ).restrict
    (P.stratumSource_subset hτ i)).corestrict (by
      rintro ⟨_, x, rfl, hx⟩
      exact hx)

private def PresentationAt.stratumProductMap (i : Fin P₀.D.size) :=
  let lifted := (Lτ hτ).restrict (P.stratumSource_subset hτ i)
  let head := (Map.fst (rawVFSpace d) (rawRVSpace r) (Sτ τ) (rvLift (Uτ hτ))).comp lifted
  head.pair ((P.piece i).bij.comp (P.stratumSourceRV hτ i))

/-- The lifted product with its field coordinates and the two RV factors. -/
def PresentationAt.stratumTarget (i : Fin P₀.D.size) :=
  (P.stratumProductMap hτ i).image

/-- The lift followed by the product bijection, retaining the field coordinates. -/
def PresentationAt.stratumBijection (i : Fin P₀.D.size) :
    Map (P.stratumSource hτ i) (P.stratumTarget hτ i) :=
  (P.stratumProductMap hτ i).toImage

/-- The lifted piece map is bijective onto its image. -/
theorem PresentationAt.stratumBijection_bijective (i : Fin P₀.D.size) :
    Function.Bijective (P.stratumBijection hτ i) := by
  constructor
  · intro x y h
    let into (a : P.stratumSource hτ i) : Aτ := ⟨a.val, by
      obtain ⟨w, hw, -⟩ := a.property
      exact hw ▸ w.property⟩
    have h₁ := congrArg (fun a => a.val.1) h
    have h₂ := congrArg (fun a => a.val.2) h
    have he : ((Lτ hτ) (into x)).val = ((Lτ hτ) (into y)).val := by
      apply Prod.ext
      · exact h₁
      · exact congrArg (fun w : (P.piece i).source => w.val)
          ((P.piece i).bijective.1 (Subtype.ext h₂))
    exact Subtype.ext (congrArg (fun w : Aτ => w.val)
      ((transportedLiftMap_bijective hX f a c hc j T k τ hτ0 hτ).1 (Subtype.ext he)))
  · rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩

/-- The field coordinates of a lifted piece have leading terms given by the transported
structural map on its RV source. -/
theorem PresentationAt.stratumBijection_target (i : Fin P₀.D.size)
    (w : (Fin d → VFU) × (RVTuple (P.piece i).residue.arity × RVTuple (P₀.D.pieces i).freeArity)) :
    w ∈ (P.stratumTarget hτ i).carrier ↔
      ∃ x : (P.piece i).source, ((P.piece i).bij x).val = w.2 ∧
        (Uτ hτ).value ⟨x.val, (P.piece i).source_subset x.property⟩ = tupleRV w.1 := by
  constructor
  · rintro ⟨a, rfl⟩
    let x := P.stratumSourceRV hτ i a
    let b : Aτ := ⟨a.val, P.stratumSource_subset hτ i a.property⟩
    obtain ⟨u, hu, hv⟩ := ((Lτ hτ) b).property
    exact ⟨x, rfl, (congrArg (Uτ hτ).value (Subtype.ext hu)).symm.trans hv⟩
  · rintro ⟨x, hbij, hv⟩
    let w' : rvLift (Uτ hτ) :=
      ⟨(w.1, x.val), ⟨⟨x.val, (P.piece i).source_subset x.property⟩, rfl, hv⟩⟩
    obtain ⟨a, ha⟩ := (transportedLiftMap_bijective hX f a c hc j T k τ hτ0 hτ).2 w'
    have hfield := congrArg (fun z => z.val.1) ha
    have hrv := congrArg (fun z => z.val.2) ha
    have hm : ((Lτ hτ) a).val.2 ∈ (P.piece i).source.carrier := by
      rw [hrv]
      exact x.property
    let y : P.stratumSource hτ i := ⟨a.val, a, rfl, hm⟩
    refine ⟨y, Prod.ext ?_ ?_⟩
    · exact hfield
    · exact (congrArg (fun z : (P.piece i).source => ((P.piece i).bij z).val)
        (Subtype.ext hrv)).trans hbij

/-- The label of the residue factor in the lifted product is the label of the original
tube stratum. -/
theorem PresentationAt.stratumBijection_label (i : Fin P₀.D.size) (x : P.stratumSource hτ i) :
    ((P.piece i).label
      ⟨((P.stratumBijection hτ i) x).val.2.1,
        ((P.stratumProductMap hτ i) x).property.2.1⟩).val =
      x.val.2 ∘ Fin.natAdd (T.graph k).A.rvArity := by
  exact ((P.piece i).map_label (P.stratumSourceRV hτ i x)).trans
    (transportedLiftMap_retains hX f a c hc j T k τ hτ0 hτ
      ⟨x.val, P.stratumSource_subset hτ i x.property⟩)

/-- The lifted sources partition the stratum of the tube. -/
theorem PresentationAt.stratum_partition :
    (∀ x, x ∈ (Aτ).carrier ↔ ∃ i, x ∈ (P.stratumSource hτ i).carrier) ∧
      (∀ i j, i ≠ j → Disjoint (P.stratumSource hτ i).carrier (P.stratumSource hτ j).carrier) := by
  have hm (x : Aτ) : ((Lτ hτ) x).val.2 ∈ (Dτ τ).carrier := by
    obtain ⟨u, hu, -⟩ := ((Lτ hτ) x).property
    exact hu ▸ u.property
  constructor
  · intro x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := (P.cover _).mp (hm ⟨x, hx⟩)
      exact ⟨i, ⟨x, hx⟩, rfl, hi⟩
    · rintro ⟨i, a, rfl, -⟩
      exact a.property
  · intro i i' hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, rfl, hx⟩ ⟨y, hy, hy'⟩
    have he : y = x := Subtype.ext hy
    subst y
    exact Set.disjoint_left.mp (P.disjoint i i' hne) hx hy'

variable (hX f a c hc j T k τ hτ0)

private def makePresentationPieceAt (hτ : 1 < Values.vfValueHom τ)
    (i : Fin (lemma_7_2_base hX f a c hc j T k).D.size) :
    PresentationPieceAt (lemma_7_2_base hX f a c hc j T k) τ hτ0 i := by
  let P₀ := lemma_7_2_base hX f a c hc j T k
  let p := P₀.D.pieces i
  let Q := pieceFamily p
  let V := transportedResidueObject p τ hτ0 hτ
  let b := productMapAt p τ hτ0 hτ
  let l := transportedRVMap p.label τ hτ0 hτ
  have hu : PositiveRV (rv 𝕌 τ) := ⟨τ, hτ0, hτ, rfl⟩
  refine
    { source := rvDomainAt p.source τ
      source_subset := ?_
      residue := V
      residue_finite := transportedResidueObject_finite p τ hτ0 hτ
      residue_nonzero := transportedResidueObject_nonzero p τ hτ0 hτ
      residue_values_finite := ?_
      gamma := rvDefSetAt Q.gam Q.gamma.definable τ
      gamma_eq := fun z => gammaFamily_fibre Q.gamma.definable p.gamma Q.gamma.base τ hτ0 hτ (rvValues z)
      bij := b
      bijective := productMapAt_bijective p τ hτ0 hτ
      label := l.toUniv
      map_label := ?_ }
  · intro x hx
    exact (transport_cover hX f a c hc j T k P₀.D (fun i => pieceFamily (P₀.D.pieces i)) hu x).mpr
      ⟨i, hx⟩
  · obtain ⟨patterns, hf, hc⟩ := transportedResidue_patterns p.residue Q.residue
    apply (hf.image _).subset
    rintro _ ⟨y, rfl⟩
    exact hc τ hτ0 hτ y.val y.property
  · intro x
    have hg := productMapAt_graph p τ hτ0 hτ x
    have hl := transport_label Q (baseObject_label hX f a c hc j T k) hu hg
    exact (transportedRVMap_value_iff p.label τ hτ0 hτ
      ⟨(b x).val.1, (b x).property.1⟩ _).mpr hl

/-- The transported product presentation of the stratum at a positive parameter. -/
def lemma_7_2_presentationAt (hτ : 1 < Values.vfValueHom τ) :
    PresentationAt (lemma_7_2_base hX f a c hc j T k) τ hτ0 := by
  let P₀ := lemma_7_2_base hX f a c hc j T k
  let Q (i : Fin P₀.D.size) := pieceFamily (P₀.D.pieces i)
  have hu : PositiveRV (rv 𝕌 τ) := ⟨τ, hτ0, hτ, rfl⟩
  refine ⟨makePresentationPieceAt hX f a c hc j T k τ hτ0 hτ, ?_, ?_⟩
  · intro i i' hne
    exact Set.disjoint_left.mpr (fun _ hx hy =>
      Set.disjoint_left.mp (transport_disjoint hX f a c hc j T k P₀.D Q hu hne) hx hy)
  · exact transport_cover hX f a c hc j T k P₀.D Q hu

/-- The first display of Lemma 7.2. At each nonzero parameter of positive valuation the RV
object of the stratum is a finite disjoint union of the labelled products of the residue
factors with the full RV inverse images of the value-group fibres. -/
theorem lemma_7_2_at (hτ : 1 < Values.vfValueHom τ) :
    Nonempty (PresentationAt (lemma_7_2_base hX f a c hc j T k) τ hτ0) :=
  ⟨lemma_7_2_presentationAt hX f a c hc j T k τ hτ0 hτ⟩

private theorem presentationUniformizer_ne_zero : tN ambient ≠ 0 :=
  (RVOperations.rv_ne_zero _).mp uniformizerRV_nonzero_gamma

/-- At the uniformizer the three carriers and the product, structural and label maps
recover the fixed base decomposition. -/
theorem lemma_7_2_at_uniformizer (i : Fin (lemma_7_2_base hX f a c hc j T k).D.size) :
    let p := (lemma_7_2_base hX f a c hc j T k).D.pieces i
    let q := (lemma_7_2_presentationAt hX f a c hc j T k (tN ambient)
      presentationUniformizer_ne_zero (DiamondIntegral.Section8.Remark815.one_lt_tN ambient)).piece i
    q.source.carrier = p.source.carrier ∧ q.residue.domain.carrier = p.residue.obj.domain.carrier ∧
      q.gamma.carrier = (gammaGroundGammaRVCodeLift p.gamma).domain.carrier ∧
      (∀ x : q.source, ∃ y : p.source, y.val = x.val ∧ (q.bij x).val = (p.bij.map y).val) ∧
      (∀ x : q.residue.domain, ∃ y : p.residue.obj.domain, y.val = x.val ∧
        q.residue.value x = (p.residue.obj.volume y).val ∧ (q.label x).val = (p.label y).val) := by
  dsimp only
  let p := (lemma_7_2_base hX f a c hc j T k).D.pieces i
  let Q := pieceFamily p
  let ht := DiamondIntegral.Section8.Remark815.one_lt_tN ambient
  let q := (lemma_7_2_presentationAt hX f a c hc j T k (tN ambient) presentationUniformizer_ne_zero ht).piece i
  refine ⟨rvDomainAt_uniformizer p.source, rvDomainAt_uniformizer p.residue.obj.domain, ?_, ?_, ?_⟩
  · ext z
    change rvValues z ∈ rvFibre Q.gam uniformizerRV ↔ z ∈ (gammaGroundGammaRVCodeLift p.gamma).domain.carrier
    rw [Q.gamma.base, ← Section3GammaRVCodeBridge.rawDomain_codeLift]
    exact rvValues_mem_rawDomain_iff _ _
  · intro x
    have hg := productMapAt_graph p (tN ambient) presentationUniformizer_ne_zero ht x
    change Sum.elim (rvValues x.val) (rvPairCodes (q.bij x).val) ∈ rvFibre Q.bij uniformizerRV at hg
    rw [Q.bijection.base] at hg
    obtain ⟨y, hy, hb⟩ := (productGraphCodes_mem p.bij.map _ _).mp hg
    exact ⟨y, rvValues_injective hy, rvPairCodes_injective hb.symm⟩
  · intro x
    refine ⟨⟨x.val, (rvDomainAt_uniformizer p.residue.obj.domain).le x.property⟩, rfl, ?_, ?_⟩
    · exact transportedRVMap_uniformizer p.residue.obj.volume presentationUniformizer_ne_zero ht x
    · exact transportedRVMap_uniformizer p.label presentationUniformizer_ne_zero ht x

/-- Every value-group fibre with a nonempty transported residue factor lies in a bounded box. -/
theorem lemma_7_2_gammaFibre_bounded (hτ : 1 < Values.vfValueHom τ)
    (i : Fin (lemma_7_2_base hX f a c hc j T k).D.size)
    (hi : ((lemma_7_2_presentationAt hX f a c hc j T k τ hτ0 hτ).piece i).residue.domain.carrier.Nonempty) :
    GammaBoundedProducts.DomainBounded
      (gammaFibre ((lemma_7_2_base hX f a c hc j T k).F i) (DiamondIntegral.Section2.finiteValue τ hτ0)) := by
  let P₀ := lemma_7_2_base hX f a c hc j T k
  let R := (pieceFamily (P₀.D.pieces i)).residue
  apply gammaFibre_bounded_at (P₀.F_definable i) _ τ hτ0 hτ
  apply P₀.gammaFibre_bounded hX f a c hc j T k i
  by_contra h
  have ht : (fun _ => uniformizerRV.val) ∉ {p | ∃ w, Sum.elim p w ∈ R.set} := by
    rintro ⟨w, hw⟩
    change w ∈ rvFibre R.set uniformizerRV at hw
    rw [R.base] at hw
    obtain ⟨y, hy, -⟩ := hw
    exact h ⟨y, hy⟩
  obtain ⟨y, hy⟩ := hi
  exact transferRV R.definable.exists_of_finite.compl ht ⟨τ, hτ0, hτ, rfl⟩ ⟨rvValues y, hy⟩

/-- A single finite set of rational value patterns for each base piece refines the
presentation at every positive parameter. -/
theorem lemma_7_2_residue_patterns :
    let P₀ := lemma_7_2_base hX f a c hc j T k
    ∃ Q : ∀ i : Fin P₀.D.size, Set (Fin (P₀.D.pieces i).residue.obj.arity → Option ℚ),
      (∀ i, (Q i).Finite) ∧
      ∀ (τ : VFU) (hτ0 : τ ≠ 0) (hτ : 1 < Values.vfValueHom τ),
        let P := lemma_7_2_presentationAt hX f a c hc j T k τ hτ0 hτ
        (∀ x, x ∈ (Dτ τ).carrier ↔
          ∃ i, ∃ q : Q i, x ∈ ((P.piece i).refineValues q.val).source.carrier) ∧
        Set.PairwiseDisjoint (Set.univ : Set (Σ i, ↥(Q i)))
          (fun iq => ((P.piece iq.1).refineValues iq.2.val).source.carrier) := by
  dsimp only
  let P₀ := lemma_7_2_base hX f a c hc j T k
  have h (i : Fin P₀.D.size) :=
    transportedResidue_patterns (P₀.D.pieces i).residue (pieceFamily (P₀.D.pieces i)).residue
  choose Q hQ hcover using h
  refine ⟨Q, hQ, fun τ hτ0 hτ => ?_⟩
  let P := lemma_7_2_presentationAt hX f a c hc j T k τ hτ0 hτ
  constructor
  · intro x
    constructor
    · intro hx
      obtain ⟨i, hx⟩ := (P.cover x).mp hx
      let a : (P.piece i).source := ⟨x, hx⟩
      let v := (P.piece i).bij a
      obtain ⟨q, hq, hv⟩ := hcover i τ hτ0 hτ v.val.1 v.property.1
      exact ⟨i, ⟨q, hq⟩, ((P.piece i).mem_refineValues_source q x).mpr ⟨a, rfl, hv.symm⟩⟩
    · rintro ⟨i, q, hx⟩
      exact ((P.piece i).refineValues q.val).source_subset hx
  · rintro ⟨i, q⟩ - ⟨i', q'⟩ - hne
    by_cases hi : i = i'
    · subst i'
      exact (P.piece i).refineValues_disjoint hτ (fun he => hne (by
        have hq : q = q' := Subtype.ext he
        subst q'
        rfl))
    · refine (P.disjoint i i' hi).mono ?_ ?_
      · intro x hx
        obtain ⟨a, rfl, -⟩ := ((P.piece i).mem_refineValues_source q.val x).mp hx
        exact a.property
      · intro x hx
        obtain ⟨a, rfl, -⟩ := ((P.piece i').mem_refineValues_source q'.val x).mp hx
        exact a.property

end AtParameter

/-- A relative product decomposition of the joint object with the labelled residue factors
of the base presentation and the cones of its value-group families. -/
structure JointPresentation (P₀ : BasePresentation hX f a c hc j T k) (m : ℕ+) where
  D' : RelativeDecomposition (J m)
  e : Fin P₀.D.size ≃ Fin D'.size
  freeArity : ∀ i, (D'.pieces (e i)).freeArity = (P₀.D.pieces i).freeArity + 1
  gamma_joint : ∀ i, (freeArity i) ▸ jointGammaSupport (D'.pieces (e i)).gamma = coneSet (P₀.F i) m
  residue_eq : ∀ i, HEq (D'.pieces (e i)).residue (P₀.D.pieces i).residue
  label_eq : ∀ i, HEq (D'.pieces (e i)).label (P₀.D.pieces i).label

private theorem residueCls_eq_of_heq {e p q : ℕ} {Λ : ResidueLabels e}
    {Y : GammaGroundRESObject ambient.hc S_base p} {Y' : GammaGroundRESObject ambient.hc S_base q}
    {L : GammaGroundMap Y.obj.domain Λ.toGammaGroundDefSet}
    {L' : GammaGroundMap Y'.obj.domain Λ.toGammaGroundDefSet}
    (hq : q = p) (hY : HEq Y' Y) (hL : HEq L' L) : residueCls Y' L' = residueCls Y L := by
  subst q
  cases eq_of_heq hY
  rw [eq_of_heq hL]

variable {P₀ : BasePresentation hX f a c hc j T k} {m : ℕ+}

/-- The corresponding labelled residue factors have the same Grothendieck class. -/
theorem JointPresentation.residue (P : JointPresentation P₀ m) (i : Fin P₀.D.size) :
    residueCls (P.D'.pieces (P.e i)).residue (P.D'.pieces (P.e i)).label =
      residueCls (P₀.D.pieces i).residue (P₀.D.pieces i).label := by
  have hdegree : (d + 1) - (P.D'.pieces (P.e i)).freeArity = d - (P₀.D.pieces i).freeArity := by
    rw [P.freeArity i, Nat.add_sub_add_right]
  exact residueCls_eq_of_heq hdegree (P.residue_eq i) (P.label_eq i)

/-- The Euler characteristics of the joint factor follow from those of the base factor. -/
theorem JointPresentation.euler (P : JointPresentation P₀ m) (i : Fin P₀.D.size) :
    gammaEuler small_S .bounded (P.D'.pieces (P.e i)).gamma = 0 ∧
    gammaEuler small_S .geometric (P.D'.pieces (P.e i)).gamma =
      -gammaEuler small_S .geometric (P₀.D.pieces i).gamma := by
  obtain ⟨hQ, hP, hb, hg⟩ := lemma_7_3_general (P₀.F i) (P₀.F_definable i) (P₀.F_pos i) m m.pos
  exact ⟨(jointGammaEuler_eq_chi _ (P.freeArity i) hQ (P.gamma_joint i) _).trans hb,
    (jointGammaEuler_eq_chi _ (P.freeArity i) hQ (P.gamma_joint i) _).trans
      (hg.trans (congrArg Neg.neg (jointGammaEuler_eq_chi _ rfl hP (P₀.gamma_base i) _).symm))⟩

/-- The refined evaluation of a joint presentation is the refined evaluation of its base
presentation multiplied by the weight of the radial factor. -/
theorem JointPresentation.logEval (P : JointPresentation P₀ m) :
    logEval (c.labels j) (labelledClass (J m)) =
      (CoeffAlg.a Lunit * CoeffAlg.P Lunit) • logEval (c.labels j) (labelledClass B) := by
  rw [logEval_decomposition (jointObject_totallyFinite hX f a c hc j T k m) P.D',
    logEval_decomposition (baseObject_totallyFinite hX f a c hc j T k) P₀.D, Finset.smul_sum]
  refine (Fintype.sum_equiv P.e.symm _ _ ?_)
  intro i
  let s := P.e.symm i
  have hi : P.e s = i := P.e.apply_symm_apply i
  conv_lhs => rw [← hi]
  rw [P.residue s, (P.euler s).1, (P.euler s).2, P.freeArity s, smul_smul]
  congr 1
  symm
  apply aP_mul_piece
  intro h
  revert h
  generalize (P₀.D.pieces s).gamma = I
  generalize (P₀.D.pieces s).freeArity = l at I ⊢
  intro h
  subst l
  exact gammaEuler_degreeZero I

variable (hX f a c hc j T k)

private abbrev pieceCone {P : RelativeProductPiece B} (Q : PieceFamily P) (m : ℕ+) :=
  coneGammaPiece (gammaFamily Q.gam) (gammaFamily_definable Q.gamma.definable)
    (gammaFamily_pos Q.gam) m

private def makeJointPiece (m : ℕ+) (P : RelativeProductPiece B) (Q : PieceFamily P)
    (hS : (jointSource Q.src Q.source.definable m).carrier ⊆ (J m).domain.carrier)
    (n l : ℕ) (hn : 0 < n) (hm : (m : ℕ) = n * l)
    (E : Fin P.residue.obj.arity → Finset ℤ)
    (hE : ∀ y ∈ P.residue.obj.domain.carrier, ∀ i,
      ∃ e ∈ E i, normalizationSlope n uniformizerRV (y i) e) :
    PieceWithFactors (J m) (jointSource Q.src Q.source.definable m) P.residue
      (pieceCone hX f a c hc j T k Q m) P.label := by
  let S := jointSource Q.src Q.source.definable m
  let I := pieceCone hX f a c hc j T k Q m
  let R := P.residue.obj.domain
  let A := (gammaGroundGammaRVCodeLift I).domain
  let Rr (r : RV0U) : Set (RVTuple P.residue.obj.arity) :=
    rvValues ⁻¹' rvFibre Q.res (jointRV m r)
  let Ar (r : RV0U) : Set (RVTuple P.freeArity) :=
    rvValues ⁻¹' rvFibre Q.gam (jointRV m r)
  let Norm := normRel n E m l
  have hbase (y : RVTuple P.residue.obj.arity) :
      normalizationFibre Q.res uniformizerRV y ↔ y ∈ R.carrier := by
    change rvValues y ∈ rvFibre Q.res uniformizerRV ↔ _
    rw [Q.residue.base, rvValues_mem_rawDomain_iff]
  have hbij (r : RV0U) (hr : r ∈ Rm m) :
      BijectionRelation (rvValues ⁻¹' rvFibre Q.src (jointRV m r)) (Rr r ×ˢ Ar r)
        (fun x v => Sum.elim (rvValues x) (rvPairCodes v) ∈ rvFibre Q.bij (jointRV m r)) := by
    apply BijectionRelation.ofCodes rvValues_injective rvPairCodes_injective
      (S := rvFibre Q.src (jointRV m r))
      (T := {z | z ∘ Sum.inl ∈ rvFibre Q.res (jointRV m r) ∧
        z ∘ Sum.inr ∈ rvFibre Q.gam (jointRV m r)})
    · intro w hw
      exact rvCodes_mem_range (Q.source.sorted _ _ hw)
    · intro w hw
      have h₁ := Q.residue.sorted _ _ hw.1
      have h₂ := Q.gamma.sorted _ _ hw.2
      exact ⟨(fun i => ⟨w (.inl i), h₁ i⟩, fun i => ⟨w (.inr i), h₂ i⟩),
        Sum.elim_comp_inl_inr w⟩
    · exact transport_bij Q (positiveRV_jointParameter m hr)
  have hNorm (r : RV0U) (hr : r ∈ Rm m) :
      BijectionRelation (Rr r) R.carrier (fun y y₀ => y ∈ Rr r ∧ Norm r y y₀) := by
    have hdom {y y₀} (h : Norm r y y₀) : y ∈ Rr r ↔ y₀ ∈ R.carrier :=
      (normRel_domain_iff hn hm hr h Q.residue.definable).trans (hbase y₀)
    have htot {y} (hy : y ∈ Rr r) : ∃! y₀, Norm r y y₀ :=
      normRel_total hn hm hr Q.residue.definable (fun y h => hE y ((hbase y).mp h)) hy
    have hsurj {y₀} (hy₀ : y₀ ∈ R.carrier) : ∃! y, Norm r y y₀ :=
      normRel_surj hn hm hr (hE y₀ hy₀)
    refine ⟨fun h => ⟨h.1, (hdom h.2).mp h.1⟩, ?_, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨y₀, h, -⟩ := htot hy
      exact ⟨y₀, hy, h⟩
    · intro y₀ hy₀
      obtain ⟨y, h, -⟩ := hsurj hy₀
      exact ⟨y, (hdom h).mpr hy₀, h⟩
    · intro y y₀ y₀' h h'
      obtain ⟨v, -, hu⟩ := htot h.1
      exact (hu _ h.2).trans (hu _ h'.2).symm
    · intro y y' y₀ h h'
      obtain ⟨v, -, hu⟩ := hsurj ((hdom h.2).mp h.1)
      exact (hu _ h.2).trans (hu _ h'.2).symm
  have hA (r : RV0U) (z : RVTuple P.freeArity) :
      Fin.cons r z ∈ A.carrier ↔ r ∈ Rm m ∧ z ∈ Ar r :=
    gammaCone_lift_mem Q.gamma.definable P.gamma Q.gamma.base m r z
  have hg := jointGraph_bijection m Q.src Q.source.definable Q.bij Rr Ar R.carrier A.carrier
    Norm hbij hNorm hA
  have hd := jointGraph_definable m Q.bij Q.bijection.definable Norm (normRelCodes n E m l)
    (normRel_definable n E m l) (fun r y y₀ => (mem_normRelCodes n E m l r y y₀).symm)
  let b := hg.toGroundBijection S (R.prod A) hd
  refine pieceWithFactors (J m) S hS (Nat.succ_le_succ P.freeArity_le)
    (Nat.add_sub_add_right d 1 P.freeArity).symm P.residue I P.label b ?_
  intro x
  have hb := hg.toGroundBijection_graph S (R.prod A) hd x
  obtain ⟨hr, -, y, hy, hgraph⟩ := hb
  let xJ : (J m).domain := ⟨x.val, hS x.property⟩
  let v := Fin.init x.val ∘ baseLiftLabelBlock hX f a c hc j T k
  have hv : ((J m).label xJ).val = v := jointObject_label hX f a c hc j T k m xJ
  have hv₁ (i : Fin (c.dim j)) : Values.vrv (v i) = 1 := by
    rw [← hv]
    exact (c.labels j).value_one _ ((J m).label xJ).property i
  have hl := transport_label Q (baseObject_label hX f a c hc j T k)
    (positiveRV_jointParameter m hr) hgraph
  have hcodes (w : RVTuple P.residue.obj.arity) :
      (fun i => (Sum.elim w v i).val) = Sum.elim (rvValues w) (rvValues v) := by
    funext i
    cases i <;> rfl
  have hl' : normalizationFibre Q.lab (jointRV m (x.val (Fin.last _))) (Sum.elim y v) := by
    unfold normalizationFibre
    rw [hcodes]
    exact hl
  have hlabel := (normRel_label_iff hn hm hr hy Q.label.definable v hv₁).mp hl'
  unfold normalizationFibre at hlabel
  rw [hcodes] at hlabel
  change Sum.elim (rvValues (b.map x).val.1) (rvValues v) ∈ rvFibre Q.lab uniformizerRV at hlabel
  rw [Q.label.base, labelGraphCodes_mem] at hlabel
  obtain ⟨w, hw, hwv⟩ := hlabel
  have he : w = GammaGroundMap.prodFst _ _ (b.map x) :=
    Subtype.ext (rvValues_injective hw)
  apply Subtype.ext
  change (P.label (GammaGroundMap.prodFst _ _ (b.map x))).val = ((J m).label xJ).val
  rw [← he, hv]
  exact rvValues_injective hwv

/-- The fixed base presentation gives cone presentations for every multiple of one denominator. -/
theorem lemma_7_2_base_joint : ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ+, N ∣ (m : ℕ) →
    Nonempty (JointPresentation (lemma_7_2_base hX f a c hc j T k) m) := by
  let P₀ := lemma_7_2_base hX f a c hc j T k
  let D := P₀.D
  let Q (i : Fin D.size) := pieceFamily (D.pieces i)
  have hex (i : Fin D.size) := residueExponents (D.pieces i).residue
  choose n hn E hE using hex
  let N := ∏ i : Fin D.size, n i
  have hN : 0 < N := Finset.prod_pos (fun i _ => hn i)
  refine ⟨N, hN, fun m hNm => ?_⟩
  have hdvd (i : Fin D.size) : n i ∣ (m : ℕ) :=
    (Finset.dvd_prod_of_mem n (Finset.mem_univ i)).trans hNm
  choose l hl using hdvd
  let Jp (i : Fin D.size) :=
    makeJointPiece hX f a c hc j T k m (D.pieces i) (Q i)
      (jointSource_subset hX f a c hc j T k D Q m i) (n i) (l i) (hn i) (hl i) (E i) (hE i)
  let D' : RelativeDecomposition (J m) :=
    { size := D.size
      pieces := fun i => (Jp i).piece
      disjoint := by
        intro i i' hne
        rw [(Jp i).source_eq, (Jp i').source_eq]
        exact jointSource_disjoint hX f a c hc j T k D Q m hne
      cover := by
        intro x
        simpa only [(Jp _).source_eq] using jointSource_cover hX f a c hc j T k D Q m x }
  exact ⟨{ D' := D'
           e := Equiv.refl _
           freeArity := fun i => (Jp i).arity_eq
           gamma_joint := fun i => (Jp i).support_eq.trans (coneGammaPiece_support _ _ _ m)
           residue_eq := fun i => (Jp i).residue_eq
           label_eq := fun i => (Jp i).label_eq }⟩

/-- Lemma 7.2 for a stratum. One base presentation gives a common denominator
and the cone presentations for every multiple of that denominator. -/
theorem lemma_7_2 : ∃ (P₀ : BasePresentation hX f a c hc j T k) (N : ℕ),
    0 < N ∧ ∀ m : ℕ+, N ∣ (m : ℕ) → Nonempty (JointPresentation P₀ m) :=
  ⟨lemma_7_2_base hX f a c hc j T k, lemma_7_2_base_joint hX f a c hc j T k⟩

/-- A single denominator works for the base presentations of all strata of a residue piece. -/
theorem lemma_7_2_uniform :
    ∃ (P₀ : ∀ k, BasePresentation hX f a c hc j T k) (N : ℕ),
      0 < N ∧ ∀ k (m : ℕ+), N ∣ (m : ℕ) → Nonempty (JointPresentation (P₀ k) m) := by
  let K := NearbyTubeStratumIndex hX f a c hc d j
  let strataFintype : Fintype K := Fintype.ofFinite K
  have h (i : K) := lemma_7_2 hX f a c hc j T i
  choose P₀ n hn h using h
  let N := ∏ i : K, n i
  have hN : 0 < N := Finset.prod_pos (fun i _ => hn i)
  refine ⟨P₀, N, hN, fun i m hm => h i m ?_⟩
  exact (Finset.dvd_prod_of_mem n (Finset.mem_univ i)).trans hm

/-- For all multiples of the common denominator, the refined joint evaluation is the
base evaluation multiplied by the radial weight. -/
theorem logEval_jointObject : ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ+, N ∣ (m : ℕ) →
    logEval (c.labels j) (labelledClass (J m)) =
      (CoeffAlg.a Lunit * CoeffAlg.P Lunit) • logEval (c.labels j) (labelledClass B) := by
  obtain ⟨P₀, N, hN, h⟩ := lemma_7_2 hX f a c hc j T k
  exact ⟨N, hN, fun m hm => (Classical.choice (h m hm)).logEval⟩

attribute [local instance] ImmersedPresentation.finite in
/-- Lemma 7.2 with one denominator for the fixed base presentations of all residue pieces
and all their strata. -/
theorem lemma_7_2_all (T : ∀ j, NearbyTubeStratification hX f a c hc d j) :
    ∃ (P₀ : ∀ j k, BasePresentation hX f a c hc j (T j) k) (N : ℕ),
      0 < N ∧ ∀ j k (m : ℕ+), N ∣ (m : ℕ) → Nonempty (JointPresentation (P₀ j k) m) := by
  have h (j : c.pres.index) := lemma_7_2_uniform hX f a c hc j (T j)
  choose P₀ n hn h using h
  refine ⟨P₀, ∏ j, n j, Finset.prod_pos (fun j _ => hn j), fun j k m hm => h j k m ?_⟩
  exact (Finset.dvd_prod_of_mem n (Finset.mem_univ j)).trans hm

end Presentation

end MotivicDuality.Section7
