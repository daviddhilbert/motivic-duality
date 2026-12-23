import Batteries.Tactic.OpenPrivate
import MotivicDualitySection6.Axes
import MotivicDualitySection7.CyclicCover
import MotivicDualitySection8.Basic
import MotivicDualitySection8.LabelledTubes

/-!
# The three lines through the origin

`S` is the reduced zero locus of `xy(x + y)` in the affine plane. It is the union of the lines `L₁ = {x = 0}`, `L₂ = {y = 0}` and
`L₃ = {x + y = 0}`, which meet in the origin `o`. The lines and the origin are closed immersions into `S`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section8

open Classical AlgebraicGeometry CategoryTheory
open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section5 MotivicDuality.Section6 MotivicDuality.Section7
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal
open DiamondIntegral.Section8.Hm (Rloc Lunit)

/-- The function `xy(x + y)` on the affine plane. -/
abbrev tripleFunction := originCheckFunction triplePoly

/-- The union `S` of the three lines, as the reduced zero locus of `xy(x + y)`. -/
abbrev tripleLocus : Object := nearbyZero (labelSpace_trivial 2) tripleFunction

/-- The affine plane, `S` and its complement. -/
abbrev triplePair := nearbyPair (labelSpace_trivial 2) tripleFunction

/-- The directions of the lines `x = 0`, `y = 0` and `x + y = 0`. -/
def lineDirection : Fin 3 → Fin 2 → ℂ := ![![0, 1], ![1, 0], ![1, -1]]

/-- The equations of the three lines. -/
def lineForm : Fin 3 → MvPolynomial (Fin 2) ℂ := ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1]

theorem triplePoly_eq_prod : triplePoly = ∏ i, lineForm i := by
  simp [Fin.prod_univ_three, lineForm, triplePoly]

/-- The line `L_i`, as the locus of its equation. -/
def lineSet (i : Fin 3) : Set (labelSpace 2).scheme := PrimeSpectrum.zeroLocus {lineForm i}

theorem isClosed_lineSet (i : Fin 3) : IsClosed (lineSet i) := PrimeSpectrum.isClosed_zeroLocus _

theorem mem_lineSet {i : Fin 3} {p : (labelSpace 2).scheme} : p ∈ lineSet i ↔ lineForm i ∈ PrimeSpectrum.asIdeal p :=
  (PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff

/-- The restriction of polynomials to the line `L_i`, parametrized by `t ↦ t v_i`. -/
def lineHom (i : Fin 3) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
  MvPolynomial.aeval fun j => MvPolynomial.C (lineDirection i j) * MvPolynomial.X 0

/-- A section of the restriction to the line. -/
def lineSection (i : Fin 3) : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval fun _ => ![MvPolynomial.X 1, MvPolynomial.X 0, MvPolynomial.X 0] i

theorem lineHom_section (i : Fin 3) : (lineHom i).comp (lineSection i) = AlgHom.id ℂ _ := by
  refine MvPolynomial.algHom_ext fun j => ?_
  rw [Subsingleton.elim j 0, AlgHom.comp_apply, lineSection, MvPolynomial.aeval_X]
  fin_cases i <;> simp [lineHom, lineDirection]

theorem lineHom_surjective (i : Fin 3) : Function.Surjective (lineHom i) := fun f =>
  ⟨lineSection i f, DFunLike.congr_fun (lineHom_section i) f⟩

/-- The parametrization `t ↦ t v_i` of the line `L_i`. -/
def lineInclusion (i : Fin 3) : Morphism (labelSpace 1) (labelSpace 2) := affineMorphism (lineHom i)

instance lineInclusion_closed (i : Fin 3) : IsClosedImmersion (lineInclusion i).hom := affineMorphism_closed _ (lineHom_surjective i)

theorem range_lineInclusion (i : Fin 3) : Set.range (lineInclusion i).hom = lineSet i := by
  have h1 : Set.range (lineInclusion i).hom = PrimeSpectrum.zeroLocus (RingHom.ker (lineHom i).toRingHom : Set (MvPolynomial (Fin 2) ℂ)) :=
    _root_.range_comap_of_surjective _ (lineHom i).toRingHom (lineHom_surjective i)
  rw [h1]
  apply subset_antisymm
  · refine PrimeSpectrum.zeroLocus_anti_mono (Set.singleton_subset_iff.mpr ?_)
    change lineHom i (lineForm i) = 0
    fin_cases i <;> simp [lineHom, lineForm, lineDirection]
  · intro p hp f hf
    have hp' : lineForm i ∈ PrimeSpectrum.asIdeal p := mem_lineSet.mp hp
    have h2 : (Ideal.Quotient.mkₐ ℂ (PrimeSpectrum.asIdeal p)).comp ((lineSection i).comp (lineHom i)) =
        Ideal.Quotient.mkₐ ℂ (PrimeSpectrum.asIdeal p) := by
      refine MvPolynomial.algHom_ext fun j => ?_
      change Ideal.Quotient.mk _ (lineSection i (lineHom i (MvPolynomial.X j))) = Ideal.Quotient.mk _ (MvPolynomial.X j)
      rw [Ideal.Quotient.eq]
      obtain ⟨q, hq⟩ : ∃ q, lineSection i (lineHom i (MvPolynomial.X j)) - MvPolynomial.X j = q * lineForm i := by
        fin_cases i <;> fin_cases j
        · exact ⟨-1, by simp [lineHom, lineForm, lineDirection]⟩
        · exact ⟨0, by simp [lineHom, lineForm, lineDirection, lineSection]⟩
        · exact ⟨0, by simp [lineHom, lineForm, lineDirection, lineSection]⟩
        · exact ⟨-1, by simp [lineHom, lineForm, lineDirection]⟩
        · exact ⟨0, by simp [lineHom, lineForm, lineDirection, lineSection]⟩
        · exact ⟨-1, by simp [lineHom, lineForm, lineDirection, lineSection]; ring⟩
      rw [hq]
      exact Ideal.mul_mem_left _ _ hp'
    have h4 : lineHom i f = 0 := hf
    have h5 := DFunLike.congr_fun h2 f
    change Ideal.Quotient.mk _ (lineSection i (lineHom i f)) = Ideal.Quotient.mk _ f at h5
    rw [h4, map_zero, map_zero] at h5
    exact Ideal.Quotient.eq_zero_iff_mem.mp h5.symm

/-- `S` is the union of the three lines. -/
theorem range_triplePair : Set.range triplePair.i.hom = ⋃ i, lineSet i := by
  have h : Set.range triplePair.i.hom = PrimeSpectrum.zeroLocus {triplePoly} := by
    refine (nearbyZeroInclusion_range (labelSpace_trivial 2) tripleFunction).trans ?_
    rw [show (labelSpace 2).scheme.basicOpen tripleFunction = PrimeSpectrum.basicOpen triplePoly from
      basicOpen_eq_of_affine (R := CommRingCat.of (MvPolynomial (Fin 2) ℂ)) triplePoly]
    ext p
    change ¬ triplePoly ∉ PrimeSpectrum.asIdeal p ↔ _
    rw [not_not]
    exact ((PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff).symm
  rw [h]
  ext p
  rw [Set.mem_iUnion]
  refine ((PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff).trans ?_
  have hp : (PrimeSpectrum.asIdeal p).IsPrime := PrimeSpectrum.isPrime p
  change triplePoly ∈ PrimeSpectrum.asIdeal p ↔ _
  rw [triplePoly_eq_prod, Ideal.IsPrime.prod_mem_iff]
  exact ⟨fun ⟨i, _, hi⟩ => ⟨i, mem_lineSet.mpr hi⟩, fun ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, mem_lineSet.mp hi⟩⟩

theorem line_subset (i : Fin 3) : Set.range (lineInclusion i).hom ⊆ Set.range triplePair.i.hom := by
  rw [range_lineInclusion, range_triplePair]
  exact Set.subset_iUnion lineSet i

/-- The line `L_i ≅ 𝔸¹` as a source over `S`. -/
def lineSource (i : Fin 3) : Rel tripleLocus := closedSource triplePair (lineInclusion i) (line_subset i)

theorem lineSource_isSmoothProper (i : Fin 3) : (lineSource i).IsSmoothProper 1 := closedSource_isSmoothProper _ (affineSpace_smooth 1) _ _

/-- The origin, as the locus where both coordinates vanish. -/
def planeOriginSet : Set (labelSpace 2).scheme := PrimeSpectrum.zeroLocus (Set.range MvPolynomial.X : Set (MvPolynomial (Fin 2) ℂ))

theorem triplePoly_zero : MvPolynomial.aeval (0 : Fin 2 → ℂ) triplePoly = 0 := by
  rw [aeval_triplePoly]
  simp

/-- The origin `o` of `S`. -/
def tripleOrigin : Morphism pt tripleLocus := originCheckOrigin triplePoly triplePoly_zero

instance tripleOrigin_closed : IsClosedImmersion tripleOrigin.hom := nearbyOriginClosedImmersion triplePoly triplePoly_zero

open private nearbyOrigin_hom_fac from MotivicDualitySection2.NearbyOriginCheck

theorem tripleOrigin_fac : tripleOrigin.hom ≫ triplePair.i.hom = (labelSpacePoint (0 : Fin 2 → ℂ)).hom :=
  nearbyOrigin_hom_fac triplePoly triplePoly_zero

/-- The class of `W → o → S`, for a variety `W` with action. -/
def overOrigin (W : Object) : Rel tripleLocus := (Rel.toPt W).push tripleOrigin

/-- Classes over the origin are multiples of the class of the origin. -/
theorem cls_overOrigin (W : Object) : RS.cls (overOrigin W) = rClass W • RS.cls (overOrigin pt) := by
  have h : RS.cls (Rel.toPt W) = rClass W • RS.cls (Rel.toPt pt) := by
    rw [rClass, algebraMap_smul, RS.cls, RS.cls, ← map_smul, ← K0.cls_toPt]
  rw [overOrigin, overOrigin, ← RS.push_cls, ← RS.push_cls, h, map_smul]

end MotivicDuality.Section8
