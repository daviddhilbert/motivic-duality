import «section 8».ClosedStatements
import FubiniTheorems.Fubini.Completed18GroundLiftInput
import FubiniTheorems.Prerequisites.Grothendieck.GammaNativeTranslations
import Section3.GammaFullDescent
import Section3.SortedFunctionClosure

/-! # The ground and auxiliary bases for labelled integration -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2.Labelled

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral.Section3 DiamondIntegral.Section4 DiamondIntegral.Section5
open DiamondIntegral.Section8.Closed (ambient)
open DiamondIntegral.Section8.PuiseuxValues
open IntegrationInACVF.Section6

/-- The saturated Puiseux ambient. -/
abbrev 𝕌 : Type := ambient.N

/-- The valued field sort of the ambient. -/
abbrev VFU : Type := DiamondIntegral.Section2.VF 𝕌

/-- The ambient leading-term sort, including zero. -/
abbrev RV0U : Type := DiamondIntegral.Section2.RVInfinity 𝕌

/-- The ambient value group, written multiplicatively. -/
abbrev GammaU : Type := Values.Gamma (M := 𝕌)

/-- The Laurent series ground with its value-group names. -/
abbrev S_base : Base (M := 𝕌) := ambient.G.base

/-- Definable sets in mixed sorts with finite fibers over the VF coordinates. -/
abbrev VFStarObject (B : Base (M := 𝕌)) := GammaGroundFiniteVFObject ambient.hc B

/-- The Grothendieck ring of finite-fiber VF objects over `B`. -/
abbrev KVFStar (B : Base (M := 𝕌)) := GammaGroundVFGrothendieckRing ambient.hc B

/-- The Grothendieck class of a VF object. -/
def vfClass {B : Base (M := 𝕌)} (A : VFStarObject B) : KVFStar B :=
  Algebra.GrothendieckAddGroup.of (gammaGroundVFSemiringClass A)

/-- RV objects of degree `k` over `B`. -/
abbrev RVObjectOver (B : Base (M := 𝕌)) (k : ℕ) := GammaGroundRVObject ambient.hc B k

/-- The VF lift of an RV object along its leading-term map. -/
abbrev liftRV {B : Base (M := 𝕌)} {k : ℕ} (X : RVObjectOver B k) : VFStarObject B :=
  gammaGroundObjectLiftFinite X

/-- The Grothendieck ring of graded RV objects over `B`. -/
abbrev KRVStar (B : Base (M := 𝕌)) := GammaGroundRVGrothendieckRing ambient.hc B

/-- The Grothendieck class of an RV object. -/
def rvClass {B : Base (M := 𝕌)} {k : ℕ} (X : RVObjectOver B k) : KRVStar B :=
  Algebra.GrothendieckAddGroup.of (gammaGroundRVSemiringClass X)

/-- The RV Grothendieck ring with the principal relation `P = 1`. -/
abbrev KRVModP (B : Base (M := 𝕌)) := RVOrdinaryPNormalization.Ring B

/-- The map imposing the principal relation on RV classes. -/
def toModP (B : Base (M := 𝕌)) : KRVStar B →+* KRVModP B :=
  nativeRVChartNormalized ambient.hc B

/-- The class of an RV object modulo the principal relation. -/
def rvModPClass {B : Base (M := 𝕌)} {k : ℕ} (X : RVObjectOver B k) : KRVModP B :=
  toModP B (rvClass X)

/-- Definable spaces over the ground whose RV coordinates all have valuation zero. -/
structure ResidueLabels (e : ℕ) extends
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) e) where
  /-- Each coordinate has the identity value in the multiplicative value group. -/
  value_one : ∀ r ∈ carrier, ∀ i, Values.vrv (r i) = 1

/-- A residue label space coerces to the type of its points. -/
instance {e : ℕ} : CoeSort (ResidueLabels e) Type := ⟨fun Λ => ↥Λ.carrier⟩

/-- The full residue torus in arity `e`. -/
def residueTorus (e : ℕ) : ResidueLabels e where
  carrier := {r | ∀ i, Values.vrv (r i) = 1}
  definable := by
    apply gammaGroundDefinable_iff_rvBase.mpr
    have h := gamma_fibre_tuple_definable_base S_base
      (fun _ : Fin e => (1 : GammaU)) (fun _ => gammaDefinableClosure_one S_base)
    convert h using 1
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩ i
      exact (rv_mem_value_fibre_iff (1 : GammaU) (r i)).mpr (hr i)
    · intro hz
      let r : Fin e → RV0U := fun i => ⟨z i, (hz i).1⟩
      exact ⟨r, fun i => (rv_mem_value_fibre_iff (1 : GammaU) (r i)).mp (hz i), rfl⟩
  value_one := fun _ hr => hr

variable {e : ℕ}

/-- The ground with the coordinates of `r` adjoined as real names. -/
def Br (r : Fin e → RV0U) : Base (M := 𝕌) :=
  ⟨S_base.real ∪ Set.range (rvValues r), S_base.gamma⟩

/-- Both parts of the base have cardinality below the ambient saturation cardinal. -/
def SmallBase (B : Base (M := 𝕌)) : Prop :=
  Cardinal.mk B.real < ambient.G.κ ∧ Cardinal.mk B.gamma < ambient.G.κ

/-- The ground is small. -/
theorem small_S : SmallBase S_base := ⟨ambient.G.small_real, ambient.G.small_gamma⟩

/-- Adjoining a finite RV tuple preserves smallness. -/
theorem small_Br (r : Fin e → RV0U) : SmallBase (Br r) :=
  ⟨small_union_range_carrier ambient.G.uncountable.le _ small_S.1 (rvValues r), small_S.2⟩

end MotivicDuality.Section2.Labelled
