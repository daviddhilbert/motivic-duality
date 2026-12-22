import MotivicDualitySection2.Background

/-! # Bounded contraction for proper invariant sets -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section4
open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section2 DiamondIntegral.Section3 DiamondIntegral.Section4
open DiamondIntegral.Section5 DiamondIntegral.Section6 DiamondIntegral.Section7
open DiamondIntegral.Section8

/-- Equip a proper invariant set with finite RV fibers with the constant form one. -/
def trivialGaugeObject {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
    {S : Set M} {n r : ℕ} (hc : CanonicalStructure.IsCanonical (M := M))
    (carrier : DefSet (rawMixedSpace (M := M) n r) S)
    (proper : ProperInvariant S carrier.carrier)
    (finiteRV : ∀ x : Fin n → VF M, {t | (x, t) ∈ carrier.carrier}.Finite) :
    DiamondCategory.VFObject S n where
  labels := r
  carrier := carrier
  form := gammaOneMap hc carrier
  proper := proper
  formCovariant t := by
    obtain ⟨α, hα, _⟩ := proper.radii t
    exact ⟨α, hα, fun _ _ _ _ _ => rfl⟩
  finiteRV := finiteRV

private abbrev boundedBase := (Closed.ambient.G.real : Set Closed.ambient.N)

/-- A proper invariant set with finite RV fibers admits a definable bijection to the
lift of a doubly bounded RV object of the same degree, with its original labels as a
suffix. This object represents the ordinary integral, and the geometric and bounded
volumes differ by the inverse affine class to the power of the degree. -/
theorem proposition_2_1_paper {n r : ℕ}
    (carrier : DefSet (rawMixedSpace (M := Closed.ambient.N) n r) boundedBase)
    (proper : ProperInvariant boundedBase carrier.carrier)
    (finiteRV : ∀ x : Fin n → VF Closed.ambient.N, {t | (x, t) ∈ carrier.carrier}.Finite) :
    let x := Algebra.GrothendieckAddGroup.of (gammaGroundVFSemiringClass
      (Remark728.forgetVF Closed.ambient.hc Closed.ambient.G
        (trivialGaugeObject Closed.ambient.hc carrier proper finiteRV)))
    ∃ U : DiamondIntegral.Section6.MeasuredRVObject boundedBase n, U.doublyBounded ∧
      (∃ f : Map carrier (SpecialTransformations.Section4.rvLift U.object), Function.Bijective f ∧
        ∃ h : r ≤ U.object.arity,
          ∀ p : carrier, ∀ i : Fin r, (f p).val.2 (rvTailIndex h i) = p.val.2 i) ∧
      nativeVFChartIntegral (completed18GroundLiftInput Closed.ambient.G Closed.ambient.hc) x =
        RVOrdinaryPNormalization.quotient Closed.ambient.G.base
          (RVOrdinaryRing.objectClass
            (BaseExtension.chartExt (Corollary727.transfer Closed.ambient.G)
              (ChartOfMeasured.chartOf Closed.ambient.hc U))) ∧
      vol_g x = algebraMap _ Hm.Rloc (vol_b x) *
        (IsLocalization.Away.invSelf PuiseuxOriginal.modifiedAffineLineClass : Hm.Rloc) ^ n := by
  let A := trivialGaugeObject Closed.ambient.hc carrier proper finiteRV
  obtain ⟨U, hU, hBijection, hIntegral⟩ := proposition_2_1 A
  exact ⟨U, hU, hBijection, hIntegral, eq_2_8_volume A⟩

end MotivicDuality.Section2
