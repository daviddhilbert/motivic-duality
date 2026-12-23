import MotivicDualitySection7.PositiveType
import MotivicDualitySection7.SmallBaseLift
import «section 8».VolComparison
import FubiniTheorems.Prerequisites.Euler.GammaPrefixIntegration
import FubiniTheorems.Prerequisites.Euler.GammaBoundedFamilies
import FubiniTheorems.Prerequisites.Euler.GammaTupleMaps
import HilbertMathlib.Foundation.FiniteCoordinates.FiniteTupleRotation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section7

open Classical
open FirstOrder FirstOrder.Language
open MotivicDuality.Section2.Labelled (𝕌 VFU GammaU S_base)
open DiamondIntegral.Section4
open DiamondIntegral.Section5.PuiseuxOriginal (ambientComplexFieldHom)
open DiamondIntegral.Section6 (gamma_real_codes_iff)
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.Milnor (piV)
open DiamondIntegral.Section8.PuiseuxValues (uniformizerValue_definable one_lt_uniformizerValue)
open DiamondIntegral.Section8.Remark815 (EE EE_value CC_complex CC_mem CC_sub_real)
open DiamondIntegral.Section8.VolComparison (integrateAll_base)
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open GammaOrderLogic GammaIntegerFamilies GammaIndicators GammaIteratedIntegral
open GammaPrefixIntegration GammaCoordinatePullback GammaBlockSlices FiniteTupleBlocks
open GammaParameterExtension (finite_gamma_extension_small)
open GammaDefinableEuler EulerFunction

/-- The base `ℂ`, with no named value-group elements. -/
abbrev baseC : Base (M := 𝕌) := ⟨CCs, ∅⟩

/-- An integer family definable over `ℂ` is constant on positive values. -/
theorem integerFamily_const_pos (f : (Fin 1 → GammaU) → ℤ)
    (hf : GammaFamilyIntegration.IntegerFamilyDefinable baseC f) {γ γ' : GammaU}
    (hγ : 1 < γ) (hγ' : 1 < γ') : f ![γ] = f ![γ'] := by
  let A : Set GammaU := {δ | f ![δ] = f ![γ]}
  have hA : GammaDefinableOverBase baseC A := by
    apply (unary_definable_iff baseC A).mp
    convert hf.2 (f ![γ]) using 1
    ext z
    have hz : ![z 0] = z := by
      funext i
      fin_cases i
      rfl
    simp [A, hz]
  let D : Set 𝕌 := {a | iRv a ∈ Values.gammaPullback A}
  have hD : CCs.Definable₁ LRV D := by
    have hRV := (gamma_real_codes_iff ambient.hc CCs A).mp hA
    exact hRV.preimage_map (fun i => rvCoord_definableFun CCs i)
  have hC : ∀ c ∈ CCs, ∃ h : iVF c, (⟨c, h⟩ : VFU) ∈ EE ambient := by
    rintro _ ⟨c, rfl⟩
    exact ⟨(ambientComplexFieldHom ambient.e c).property, CC_mem ambient _ (CC_complex ambient c) _⟩
  obtain ⟨x, hx⟩ := DiamondIntegral.Section2.vfValue_surjective γ.val
  obtain ⟨y, hy⟩ := DiamondIntegral.Section2.vfValue_surjective γ'.val
  have hx0 : x ≠ 0 := fun h =>
    γ.property (hx.symm.trans ((DiamondIntegral.Section2.vfValue_eq_infinity_iff x).mpr h))
  have hy0 : y ≠ 0 := fun h =>
    γ'.property (hy.symm.trans ((DiamondIntegral.Section2.vfValue_eq_infinity_iff y).mpr h))
  have hxpos : 1 < Values.vfValueHom x := by
    change 1 < DiamondIntegral.Section2.vfValue x
    rw [hx]
    exact hγ
  have hypos : 1 < Values.vfValueHom y := by
    change 1 < DiamondIntegral.Section2.vfValue y
    rw [hy]
    exact hγ'
  have hmem (a : VFU) (ha : a ≠ 0) (δ : GammaU)
      (hδ : DiamondIntegral.Section2.vfValue a = δ.val) : a.val ∈ D ↔ δ ∈ A := by
    have harv := (CanonicalRV.encodedRv a).property
    have hane := fun h => ha ((CanonicalRV.encodedRv_zero_iff a).mp h)
    have he : Values.gammaOf ⟨iRv a.val, harv⟩ hane = δ := Subtype.ext hδ
    change (∃ hRV : iRV (iRv a.val), ∃ h0 : iRv a.val ≠ iRVZero,
      Values.gammaOf ⟨iRv a.val, hRV⟩ h0 ∈ A) ↔ δ ∈ A
    constructor
    · rintro ⟨hRV, h0, h⟩
      rwa [he] at h
    · intro h
      exact ⟨harv, hane, he.symm ▸ h⟩
  have hsame := positive_type_set (EE ambient) (EE_value ambient) ambient.hc hC D hD x y
    hx0 hy0 hxpos hypos
  exact ((hmem y hy0 γ' hy).mp (hsame.mp ((hmem x hx0 γ hx).mpr rfl))).symm

/-- The fibre obtained by fixing the first value-group coordinate. -/
def gammaFibre {ℓ : ℕ} (F : Set (Fin (ℓ + 1) → GammaU)) (γ : GammaU) : Set (Fin ℓ → GammaU) :=
  {η | Fin.cons γ η ∈ F}

/-- The cone of Lemma 7.3, with its radial coordinate first. -/
def coneSet {ℓ : ℕ} (F : Set (Fin (ℓ + 1) → GammaU)) (m : ℕ) : Set (Fin (ℓ + 1) → GammaU) :=
  {z | Fin.cons (piV ambient * z 0 ^ m) (Fin.tail z) ∈ F}

private abbrev eulerIntegral (B : Base (M := 𝕌)) (hr : Cardinal.mk B.real < ambient.G.κ)
    (hg : Cardinal.mk B.gamma < ambient.G.κ) (k : EulerKind) (n : ℕ) :=
  integrateAll ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated B hr hg k n

/-- The Euler characteristic of a definable value-group set over the Laurent series base. -/
abbrev χ (k : EulerKind) (n : ℕ) (R : Set (Fin n → GammaU)) (hR : GammaDefinable S_base R) : ℤ :=
  eulerIntegral S_base ambient.G.small_real ambient.G.small_gamma k n (indicatorFamily S_base R hR)

private theorem piV_definable : GammaDefinableClosureAtBase S_base (piV ambient) :=
  (uniformizerValue_definable ambient).mono Set.Subset.rfl (Set.empty_subset _)

private theorem gammaDefinable_over_ground {n : ℕ} {F : Set (Fin n → GammaU)}
    (hF : GammaDefinable baseC F) : GammaDefinable S_base F :=
  DefinableOverBase.mono hF (CC_sub_real ambient) (Set.empty_subset _)

private theorem baseC_small_real : Cardinal.mk baseC.real < ambient.G.κ :=
  (Cardinal.mk_le_mk_of_subset (CC_sub_real ambient)).trans_lt ambient.G.small_real

private theorem baseC_small_gamma : Cardinal.mk baseC.gamma < ambient.G.κ :=
  (Cardinal.mk_le_mk_of_subset (show baseC.gamma ⊆ S_base.gamma from Set.empty_subset _)).trans_lt
    ambient.G.small_gamma

private theorem gammaFibre_definable {ℓ : ℕ} (F : Set (Fin (ℓ + 1) → GammaU))
    (hF : GammaDefinable S_base F) : GammaDefinable S_base (gammaFibre F (piV ambient)) := by
  apply GammaTupleMaps.preimage_definable S_base F hF (fun z => Fin.cons (piV ambient) z)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact GammaDefinableMaps.constant_definable S_base _ piV_definable
  · exact GammaDefinableMaps.projection_definable S_base j

private theorem coneSet_definable {ℓ : ℕ} (F : Set (Fin (ℓ + 1) → GammaU))
    (hF : GammaDefinable S_base F) (m : ℕ) : GammaDefinable S_base (coneSet F m) := by
  apply GammaTupleMaps.preimage_definable S_base F hF
    (fun z => Fin.cons (piV ambient * z 0 ^ m) (Fin.tail z))
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact GammaDefinableMaps.mul_definable S_base _ _
      (GammaDefinableMaps.constant_definable S_base _ piV_definable)
      (GammaDefinableMaps.nat_power_definable S_base _ (GammaDefinableMaps.projection_definable S_base 0) m)
  · exact GammaDefinableMaps.projection_definable S_base j.succ

/-- Integrate the fibre coordinates, retaining the radial coordinate as a parameter. -/
private def fibreProfile (B : Base (M := 𝕌)) (hr : Cardinal.mk B.real < ambient.G.κ)
    (hg : Cardinal.mk B.gamma < ambient.G.κ) (k : EulerKind)
    {ℓ : ℕ} (R : Set (Fin (ℓ + 1) → GammaU)) (hR : GammaDefinable B R) : familySubgroup B 1 :=
  integratePrefix ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated B hr hg k 1 ℓ
    (pullback B (outputToLast ℓ) (indicatorFamily B R hR))

private theorem fibreProfile_congr {B D : Base (M := 𝕌)}
    (hrB : Cardinal.mk B.real < ambient.G.κ) (hgB : Cardinal.mk B.gamma < ambient.G.κ)
    (hrD : Cardinal.mk D.real < ambient.G.κ) (hgD : Cardinal.mk D.gamma < ambient.G.κ)
    (k : EulerKind) {ℓ : ℕ} (R S : Set (Fin (ℓ + 1) → GammaU))
    (hR : GammaDefinable B R) (hS : GammaDefinable D S)
    (a b : GammaU) (h : ∀ η, Fin.cons a η ∈ R ↔ Fin.cons b η ∈ S) :
    (fibreProfile B hrB hgB k R hR).val ![a] = (fibreProfile D hrD hgD k S hS).val ![b] := by
  unfold fibreProfile
  rw [integratePrefix_fibre, integratePrefix_fibre]
  apply integrateAll_base
  funext η
  change (if (join 1 ℓ η ![a] ∘ outputToLast ℓ) ∈ R then (1 : ℤ) else 0) =
    (if (join 1 ℓ η ![b] ∘ outputToLast ℓ) ∈ S then 1 else 0)
  rw [join_rotate, join_rotate, h η]

private theorem fibreProfile_eq_fibre {B : Base (M := 𝕌)}
    (hr : Cardinal.mk B.real < ambient.G.κ) (hg : Cardinal.mk B.gamma < ambient.G.κ)
    (k : EulerKind) {ℓ : ℕ} (R : Set (Fin (ℓ + 1) → GammaU)) (hR : GammaDefinable B R)
    (a : GammaU) (hP : GammaDefinable S_base (gammaFibre R a)) :
    (fibreProfile B hr hg k R hR).val ![a] = χ k ℓ (gammaFibre R a) hP := by
  unfold fibreProfile χ
  rw [integratePrefix_fibre]
  apply integrateAll_base
  funext η
  change (if (join 1 ℓ η ![a] ∘ outputToLast ℓ) ∈ R then (1 : ℤ) else 0) =
    (if Fin.cons a η ∈ R then 1 else 0)
  rw [join_rotate]

private theorem fibreProfile_eq_zero {B : Base (M := 𝕌)}
    (hr : Cardinal.mk B.real < ambient.G.κ) (hg : Cardinal.mk B.gamma < ambient.G.κ)
    (k : EulerKind) {ℓ : ℕ} (R : Set (Fin (ℓ + 1) → GammaU)) (hR : GammaDefinable B R)
    (a : GammaU) (ha : ∀ η, Fin.cons a η ∉ R) : (fibreProfile B hr hg k R hR).val ![a] = 0 := by
  unfold fibreProfile
  rw [integratePrefix_fibre]
  rw [← map_zero (eulerIntegral (GammaBaseExtension.withGamma B (Set.range ![a])) hr
    (finite_gamma_extension_small ambient.G.uncountable.le B hg ![a]) k ℓ)]
  congr 1
  apply Subtype.ext
  funext η
  change (if (join 1 ℓ η ![a] ∘ outputToLast ℓ) ∈ R then (1 : ℤ) else 0) = 0
  rw [join_rotate]
  simp [ha η]

private theorem fibreProfile_integral (k : EulerKind) {ℓ : ℕ} (R : Set (Fin (ℓ + 1) → GammaU))
    (hR : GammaDefinable S_base R) :
    eulerIntegral S_base ambient.G.small_real ambient.G.small_gamma k 1
      (fibreProfile S_base ambient.G.small_real ambient.G.small_gamma k R hR) = χ k (ℓ + 1) R hR := by
  unfold fibreProfile χ eulerIntegral
  rw [← AddMonoidHom.comp_apply, ← integrateAll_factor]
  exact GammaFubiniPermutation.integrateAll_equiv ambient.G.model00 ambient.G.uncountable.le
    ambient.G.saturated S_base ambient.G.small_real ambient.G.small_gamma k
    DiamondIntegral.Section5.GammaQE.gamma_piecewise_rational_affine
    ambient.G.nontrivial_definable_gamma (ℓ + 1) (1 + ℓ) (outputToLast ℓ) _

private theorem integrate_radial_ray (m : ℕ) (hm : 0 < m) (k : EulerKind)
    (g : familySubgroup S_base 1) (c : ℤ)
    (hg : ∀ ρ : GammaU, g.val ![ρ] = if 1 < piV ambient * ρ ^ m then c else 0) :
    eulerIntegral S_base ambient.G.small_real ambient.G.small_gamma k 1 g = c * k.rayValue := by
  obtain ⟨a, ha⟩ := Values.gamma_pow_surjective m hm.ne' (piV ambient)⁻¹
  change a ^ m = (piV ambient)⁻¹ at ha
  have hI (ρ : GammaU) : 1 < piV ambient * ρ ^ m ↔ a < ρ := by
    calc
      1 < piV ambient * ρ ^ m ↔ piV ambient * a ^ m < piV ambient * ρ ^ m := by
        rw [ha, mul_inv_cancel]
      _ ↔ a ^ m < ρ ^ m := mul_lt_mul_iff_left _
      _ ↔ a < ρ := (pow_left_strictMono hm.ne').lt_iff_lt
  unfold eulerIntegral
  rw [integrateAll_unary_from_euler ambient.G.model00 ambient.G.uncountable.le ambient.G.saturated
    S_base ambient.G.small_real ambient.G.small_gamma k g (c • ray k (toPaperGamma a))]
  · rw [map_zsmul, totalEuler_ray, zsmul_eq_mul]
    rfl
  · intro ρ
    have horder : toPaperGamma a < toPaperGamma ρ ↔ a < ρ := Iff.rfl
    simp only [hg, eval_zsmul, ray_eval, horder, hI]
    split_ifs <;> simp

/-- The Euler characteristics of the cone over a family of fibres definable over `ℂ`: the fibre value times the value of the
open ray, for both kinds. No boundedness is assumed. -/
theorem cone_euler {ℓ : ℕ} (F : Set (Fin (ℓ + 1) → GammaU)) (hF : GammaDefinable baseC F)
    (hpos : ∀ z ∈ F, 1 < z 0) (m : ℕ) (hm : 0 < m) :
    ∃ (hQ : GammaDefinable S_base (coneSet F m))
      (hP : GammaDefinable S_base (gammaFibre F (piV ambient))),
      ∀ k : EulerKind, χ k (ℓ + 1) (coneSet F m) hQ = χ k ℓ (gammaFibre F (piV ambient)) hP * k.rayValue := by
  have hGround := gammaDefinable_over_ground hF
  have hQ := coneSet_definable F hGround m
  have hP := gammaFibre_definable F hGround
  refine ⟨hQ, hP, fun k => ?_⟩
  let f := fibreProfile baseC baseC_small_real baseC_small_gamma k F hF
  let g := fibreProfile S_base ambient.G.small_real ambient.G.small_gamma k (coneSet F m) hQ
  have href : f.val ![piV ambient] = χ k ℓ (gammaFibre F (piV ambient)) hP :=
    fibreProfile_eq_fibre baseC_small_real baseC_small_gamma k F hF (piV ambient) hP
  have hvalues (ρ : GammaU) : g.val ![ρ] =
      if 1 < piV ambient * ρ ^ m then χ k ℓ (gammaFibre F (piV ambient)) hP else 0 := by
    let γ := piV ambient * ρ ^ m
    have hcompare : g.val ![ρ] = f.val ![γ] :=
      fibreProfile_congr ambient.G.small_real ambient.G.small_gamma baseC_small_real
        baseC_small_gamma k (coneSet F m) F hQ hF ρ γ (fun _ => Iff.rfl)
    change g.val ![ρ] = if 1 < γ then _ else 0
    rw [hcompare]
    by_cases hγ : 1 < γ
    · rw [ite_eq_left hγ, ← href]
      exact integerFamily_const_pos f.val f.property hγ (one_lt_uniformizerValue ambient)
    · rw [ite_eq_right hγ]
      exact fibreProfile_eq_zero baseC_small_real baseC_small_gamma k F hF γ
        (fun η hη => hγ (hpos (Fin.cons γ η) hη))
  exact (fibreProfile_integral k (coneSet F m) hQ).symm.trans
    (integrate_radial_ray m hm k g _ hvalues)

/-- Lemma 7.3 without boundedness: the cone has bounded Euler characteristic `0`, and geometric Euler characteristic minus that
of the fibre at the value of `t`. -/
theorem lemma_7_3_general {ℓ : ℕ} (F : Set (Fin (ℓ + 1) → GammaU)) (hF : GammaDefinable baseC F)
    (hpos : ∀ z ∈ F, 1 < z 0) (m : ℕ) (hm : 0 < m) :
    ∃ (hQ : GammaDefinable S_base (coneSet F m))
      (hP : GammaDefinable S_base (gammaFibre F (piV ambient))),
      χ .bounded (ℓ + 1) (coneSet F m) hQ = 0 ∧
      χ .geometric (ℓ + 1) (coneSet F m) hQ = - χ .geometric ℓ (gammaFibre F (piV ambient)) hP := by
  obtain ⟨hQ, hP, h⟩ := cone_euler F hF hpos m hm
  refine ⟨hQ, hP, ?_, ?_⟩
  · rw [h .bounded]
    simp [EulerKind.rayValue]
  · rw [h .geometric]
    simp [EulerKind.rayValue]

/-- Lemma 7.3. -/
theorem lemma_7_3 {ℓ : ℕ} (F : Set (Fin (ℓ + 1) → GammaU)) (hF : GammaDefinable baseC F)
    (hpos : ∀ z ∈ F, 1 < z 0) (m : ℕ) (hm : 0 < m) (β : GammaU)
    (hβ : ∀ η ∈ gammaFibre F (piV ambient), ∀ i, β⁻¹ ≤ η i ∧ η i ≤ β) :
    ∃ (hQ : GammaDefinable S_base (coneSet F m))
      (hP : GammaDefinable S_base (gammaFibre F (piV ambient))),
      χ .bounded (ℓ + 1) (coneSet F m) hQ = 0 ∧
      χ .geometric (ℓ + 1) (coneSet F m) hQ = - χ .bounded ℓ (gammaFibre F (piV ambient)) hP ∧
      χ .geometric ℓ (gammaFibre F (piV ambient)) hP = χ .bounded ℓ (gammaFibre F (piV ambient)) hP := by
  have hGround := gammaDefinable_over_ground hF
  have hQ := coneSet_definable F hGround m
  have hP := gammaFibre_definable F hGround
  have hcone (k : EulerKind) : χ k (ℓ + 1) (coneSet F m) hQ =
      χ k ℓ (gammaFibre F (piV ambient)) hP * k.rayValue := by
    let f := fibreProfile baseC baseC_small_real baseC_small_gamma k F hF
    let g := fibreProfile S_base ambient.G.small_real ambient.G.small_gamma k (coneSet F m) hQ
    have href : f.val ![piV ambient] = χ k ℓ (gammaFibre F (piV ambient)) hP :=
      fibreProfile_eq_fibre baseC_small_real baseC_small_gamma k F hF (piV ambient) hP
    have hvalues (ρ : GammaU) : g.val ![ρ] =
        if 1 < piV ambient * ρ ^ m then χ k ℓ (gammaFibre F (piV ambient)) hP else 0 := by
      let γ := piV ambient * ρ ^ m
      have hcompare : g.val ![ρ] = f.val ![γ] :=
        fibreProfile_congr ambient.G.small_real ambient.G.small_gamma baseC_small_real
          baseC_small_gamma k (coneSet F m) F hQ hF ρ γ (fun _ => Iff.rfl)
      change g.val ![ρ] = if 1 < γ then _ else 0
      rw [hcompare]
      by_cases hγ : 1 < γ
      · rw [ite_eq_left hγ, ← href]
        exact integerFamily_const_pos f.val f.property hγ (one_lt_uniformizerValue ambient)
      · rw [ite_eq_right hγ]
        exact fibreProfile_eq_zero baseC_small_real baseC_small_gamma k F hF γ
          (fun η hη => hγ (hpos (Fin.cons γ η) hη))
    exact (fibreProfile_integral k (coneSet F m) hQ).symm.trans
      (integrate_radial_ray m hm k g _ hvalues)
  have hbox : GammaBoundedFamilies.BoxSupported β⁻¹ β
      (indicatorFamily S_base (gammaFibre F (piV ambient)) hP).val := by
    intro η hη i
    have hmem : η ∈ gammaFibre F (piV ambient) := by
      by_contra h
      exact hη (by simp [indicatorFamily, h])
    exact hβ η hmem i
  have hbounded : χ .geometric ℓ (gammaFibre F (piV ambient)) hP =
      χ .bounded ℓ (gammaFibre F (piV ambient)) hP :=
    GammaBoundedFamilies.integrateAll_bounded_comparison ambient.G.model00 ambient.G.uncountable.le
      ambient.G.saturated S_base ambient.G.small_real ambient.G.small_gamma .geometric .bounded ℓ
      _ β⁻¹ β hbox
  refine ⟨hQ, hP, ?_, ?_, hbounded⟩
  · rw [hcone .bounded]
    simp [EulerKind.rayValue]
  · rw [hcone .geometric, hbounded]
    simp [EulerKind.rayValue]

end MotivicDuality.Section7
