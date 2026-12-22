import MotivicDualitySection6.Axes
import MotivicDualitySection6.NormalBundle

/-!
# The origin of affine space

For `X = 𝔸 ^ r` with `r ≥ 1` and `S = {0}`, a point, the boundary of the class of the identity of `X ∖ S` is the class `[ℙ ^ (r - 1)]` of the ring `R`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section6

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

/-- The value of a polynomial at the origin. -/
noncomputable def evalOrigin (r : ℕ) : MvPolynomial (Fin r) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval fun _ => 0

theorem evalOrigin_surjective (r : ℕ) : Function.Surjective (evalOrigin r) := fun c => ⟨MvPolynomial.C c, MvPolynomial.aeval_C _ _⟩

/-- The inclusion of the origin in `𝔸 ^ r`. -/
noncomputable def affineOrigin (r : ℕ) : Morphism pt (labelSpace r) :=
  trivialMorphism pt_trivial (labelSpace_trivial r) (Spec.map (CommRingCat.ofHom (evalOrigin r).toRingHom)) (by
    change Spec.map (CommRingCat.ofHom (evalOrigin r).toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin r) ℂ))) = pt.toC
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, pt_toC]
    exact (congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (evalOrigin r).comp_algebraMap).trans (Spec.map_id _))

instance affineOrigin_closed (r : ℕ) : IsClosedImmersion (affineOrigin r).hom := IsClosedImmersion.spec_of_surjective _ (evalOrigin_surjective r)

/-- The image of the origin is the common zero locus of the coordinates. -/
theorem range_affineOrigin (r : ℕ) : Set.range (affineOrigin r).hom = PrimeSpectrum.zeroLocus (Set.range MvPolynomial.X : Set (MvPolynomial (Fin r) ℂ)) := by
  have h1 : Set.range (affineOrigin r).hom = PrimeSpectrum.zeroLocus (RingHom.ker (evalOrigin r).toRingHom : Set (MvPolynomial (Fin r) ℂ)) :=
    _root_.range_comap_of_surjective _ (evalOrigin r).toRingHom (evalOrigin_surjective r)
  rw [h1]
  apply subset_antisymm
  · refine PrimeSpectrum.zeroLocus_anti_mono ?_
    rintro _ ⟨j, rfl⟩
    exact MvPolynomial.aeval_X _ j
  · intro p hp f hf
    have h2 : (Ideal.Quotient.mkₐ ℂ p.asIdeal).comp ((Algebra.ofId ℂ (MvPolynomial (Fin r) ℂ)).comp (evalOrigin r)) = Ideal.Quotient.mkₐ ℂ p.asIdeal := by
      refine MvPolynomial.algHom_ext fun j => ?_
      have h3 : (MvPolynomial.X j : MvPolynomial (Fin r) ℂ) ∈ p.asIdeal := hp ⟨j, rfl⟩
      have h4 : evalOrigin r (MvPolynomial.X j) = 0 := MvPolynomial.aeval_X _ j
      rw [AlgHom.comp_apply, AlgHom.comp_apply, h4, map_zero, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr h3).symm
    have h5 := DFunLike.congr_fun h2 f
    have h6 : evalOrigin r f = 0 := hf
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h6, map_zero, map_zero] at h5
    exact Ideal.Quotient.eq_zero_iff_mem.mp h5.symm

/-- The pair of `𝔸 ^ r` and its origin. -/
noncomputable def originPair (r : ℕ) := OpenClosedPair.ofClosed (labelSpace_trivial r) (affineOrigin r)

/-- For `X = 𝔸 ^ r`, `r ≥ 1`, and `S = {0}` the boundary class is `[ℙ ^ (r - 1)]`. -/
theorem originPair_boundary {r : ℕ} (hr : 0 < r) : RS.ptEquiv (ambientBoundary (originPair r)) = rClass (projSpace (r - 1)) := by
  have hpt : SmoothOfRelativeDimension (r - r) pt.toC := by
    rw [Nat.sub_self, pt_toC]
    exact inferInstance
  have h1 : RS.ptEquiv (RS.cls (idRel pt)) = 1 := by
    rw [Rel.eq_toPt (idRel pt)]
    exact RS.ptEquiv_pt
  rw [smoothCenter_boundary (originPair r) (affineSpace_smooth r) hr le_rfl hpt, map_smul, h1, smul_eq_mul, mul_one]

end MotivicDuality.Section6
