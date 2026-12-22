import MotivicDualitySection2.EtaleCharts
import Section7.EtaleSections
import Section7.ValuationHenselian
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Henselian lifting along étale coordinate projections -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry TensorProduct
open DiamondIntegral.Section5.EquivariantVariety
open SpecialTransformations.Section3 SpecialTransformations.Section7
open DiamondIntegral.Section8.Closed (ambient ValueGroup)
open MotivicDuality.Section2.Labelled (VFU GammaU)

namespace MotivicDuality.Section2

attribute [local instance] chartAlgebra

variable {X : Object} {R S : Type} [CommRing R] [Algebra ℂ R]
variable [CommRing S] [Algebra ℂ S]

/-- Reduce a local-ring point along the quotient map to its residue field. -/
def reduceLocalPoint [IsLocalRing R] (y : X.Points R) :
    X.Points (IsLocalRing.ResidueField R) :=
  y.baseChange (IsScalarTower.toAlgHom ℂ R (IsLocalRing.ResidueField R))

/-- Reduction preserves the image of the closed point. -/
@[simp] theorem reduceLocalPoint_closedImage [IsLocalRing R] (y : X.Points R) :
    (reduceLocalPoint y).closedImage = y.closedImage := by
  change y.hom (PrimeSpectrum.comap (IsLocalRing.residue R) _) = y.hom _
  rw [IsLocalRing.comap_closedPoint]

namespace AffineCoordinates

variable (a : AffineCoordinates X) (i : Fin a.m)
variable {n : ℕ} (β : Fin n ↪ Fin (a.n i))

private theorem eval_unit_of_closedImage_mem [IsLocalRing R]
    {y : X.Points R} (hy : a.InChart i y) (p : MvPolynomial (Fin (a.n i)) ℂ)
    (hp : y.closedImage ∈ X.scheme.basicOpen (a.polynomialMap i p)) :
    IsUnit (a.eval i y hy (a.polynomialMap i p)) := by
  have hu := (a.closedImage_mem_basicOpen_iff i y hy p).mp hp
  simpa only [a.aeval_coords, AlgHom.comp_apply] using hu

private theorem basicOpenFibreEquiv_baseChange
    (h : Γ(X.scheme, a.U i)) (x : Fin n → R) (φ : R →ₐ[ℂ] S)
    (y : X.Points R) (hy : a.InChart i y) (hu : IsUnit (a.eval i y hy h))
    (hx : a.selectedCoords i β y hy = x) :
    let := a.selectedAlgebra i β
    letI : Algebra (MvPolynomial (Fin n) ℂ) R :=
      (MvPolynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
    let : Algebra R S := φ.toRingHom.toAlgebra
    let y₀ : {z : X.Points R // ∃ hz : a.InChart i z,
        IsUnit (a.eval i z hz h) ∧ a.selectedCoords i β z hz = AlgHom.id ℂ R ∘ x} :=
      ⟨y, hy, hu, hx⟩
    let y₁ : {z : X.Points S // ∃ hz : a.InChart i z,
        IsUnit (a.eval i z hz h) ∧ a.selectedCoords i β z hz = φ ∘ x} :=
      ⟨y.baseChange φ, a.inChart_baseChange i y hy φ,
        by rw [a.eval_baseChange, AlgHom.comp_apply]; exact hu.map φ,
        by
          funext j
          exact (congrFun (a.coords_baseChange i y hy φ) (β j)).trans
            (congrArg φ (congrFun hx j))⟩
    (a.basicOpenFibreEquiv i β h x φ y₁).toRingHom =
      φ.toRingHom.comp (a.basicOpenFibreEquiv i β h x (AlgHom.id ℂ R) y₀).toRingHom := by
  intro _ _ y₀ y₁
  let P := MvPolynomial (Fin n) ℂ
  let L := Localization.Away h
  let : Algebra P R := (MvPolynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  apply Algebra.TensorProduct.ringHom_ext (R := P)
  · apply RingHom.ext
    intro r
    change a.basicOpenFibreEquiv i β h x φ y₁ (r ⊗ₜ[P] (1 : L)) =
      φ (a.basicOpenFibreEquiv i β h x (AlgHom.id ℂ R) y₀ (r ⊗ₜ[P] (1 : L)))
    exact ((a.basicOpenFibreEquiv i β h x φ y₁).commutes r).trans
      (congrArg φ ((a.basicOpenFibreEquiv i β h x (AlgHom.id ℂ R) y₀).commutes r)).symm
  · apply IsLocalization.ringHom_ext (Submonoid.powers h)
    apply RingHom.ext
    intro g
    change a.basicOpenFibreEquiv i β h x φ y₁ (1 ⊗ₜ[P] algebraMap _ L g) =
      φ (a.basicOpenFibreEquiv i β h x (AlgHom.id ℂ R) y₀ (1 ⊗ₜ[P] algebraMap _ L g))
    have h₀ := a.basicOpenFibreEquiv_tmul i β h x (AlgHom.id ℂ R) y₀ 1 g
    have h₁ := a.basicOpenFibreEquiv_tmul i β h x φ y₁ 1 g
    simp only [map_one, one_mul] at h₀ h₁
    exact h₁.trans ((AlgHom.congr_fun (a.eval_baseChange i y hy φ) g).trans
      (congrArg φ h₀).symm)

/-- A point over a local ring in the étale locus is determined by its selected coordinates and reduction. -/
theorem eq_of_selectedCoords_eq_of_reduction_eq [IsLocalRing R]
    {y z : X.Points R} (hy : a.InChart i y) (hz : a.InChart i z)
    (hlocus : y.closedImage ∈ a.etaleLocus i β)
    (hred : reduceLocalPoint y = reduceLocalPoint z)
    (hcoords : a.selectedCoords i β y hy = a.selectedCoords i β z hz) :
    y = z := by
  let := a.selectedAlgebra i β
  obtain ⟨p, hp, _, he⟩ := a.exists_etale_basicOpen i β hlocus
  let h := a.polynomialMap i p
  let x := a.selectedCoords i β y hy
  let κ := IsLocalRing.ResidueField R
  let φ := IsScalarTower.toAlgHom ℂ R κ
  let P := MvPolynomial (Fin n) ℂ
  let : Algebra P R := (MvPolynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  let T := R ⊗[P] Localization.Away h
  have : Algebra.Etale P (Localization.Away h) := he
  have : Algebra.Etale R T := inferInstanceAs (Algebra.Etale R (R ⊗[P] Localization.Away h))
  have hclosed : y.closedImage = z.closedImage := by
    simpa only [reduceLocalPoint_closedImage] using congrArg Object.Points.closedImage hred
  have hUy := a.eval_unit_of_closedImage_mem i hy p hp
  have hUz := a.eval_unit_of_closedImage_mem i hz p (hclosed ▸ hp)
  let e := a.basicOpenFibreEquiv i β h x (AlgHom.id ℂ R)
  let fy : T →ₐ[R] R := e ⟨y, hy, hUy, rfl⟩
  let fz : T →ₐ[R] R := e ⟨z, hz, hUz, hcoords.symm⟩
  have hf : fy = fz := by
    apply etale_residuePoint_injective (R := R) (S := T)
    apply AlgHom.toRingHom_injective
    change φ.toRingHom.comp fy.toRingHom = φ.toRingHom.comp fz.toRingHom
    rw [← a.basicOpenFibreEquiv_baseChange i β h x φ y hy hUy rfl,
      ← a.basicOpenFibreEquiv_baseChange i β h x φ z hz hUz hcoords.symm]
    exact congrArg (fun b => (a.basicOpenFibreEquiv i β h x φ b).toRingHom)
      (Subtype.ext hred)
  exact congrArg Subtype.val (e.injective hf)

/-- Henselian lifting gives the unique point with prescribed selected coordinates and reduction. -/
theorem existsUnique_selectedCoords_reduce [HenselianLocalRing R]
    (x : Fin n → R) (b : X.Points (IsLocalRing.ResidueField R))
    (hb : b.closedImage ∈ a.etaleLocus i β)
    (hcoords : a.selectedCoords i β b
        ((a.inChart_iff_closedImage i b).mpr (a.etaleLocus_le i β hb)) =
      IsScalarTower.toAlgHom ℂ R (IsLocalRing.ResidueField R) ∘ x) :
    ∃! y : X.Points R, ∃ hy : a.InChart i y,
      a.selectedCoords i β y hy = x ∧ reduceLocalPoint y = b := by
  let := a.selectedAlgebra i β
  obtain ⟨p, hp, _, he⟩ := a.exists_etale_basicOpen i β hb
  let h := a.polynomialMap i p
  let κ := IsLocalRing.ResidueField R
  let φ := IsScalarTower.toAlgHom ℂ R κ
  let P := MvPolynomial (Fin n) ℂ
  let : Algebra P R := (MvPolynomial.aeval (R := ℂ) x).toRingHom.toAlgebra
  let T := R ⊗[P] Localization.Away h
  have : Algebra.Etale P (Localization.Away h) := he
  have : Algebra.Etale R T := inferInstanceAs (Algebra.Etale R (R ⊗[P] Localization.Away h))
  have hb' := (a.inChart_iff_closedImage i b).mpr (a.etaleLocus_le i β hb)
  have hUb := a.eval_unit_of_closedImage_mem i hb' p hp
  let ek := a.basicOpenFibreEquiv i β h x φ
  let fk : T →ₐ[R] κ := ek ⟨b, hb', hUb, hcoords⟩
  obtain ⟨f, hf⟩ := (etale_residuePoint_bijective (R := R) (S := T)).surjective fk
  let e := a.basicOpenFibreEquiv i β h x (AlgHom.id ℂ R)
  let y := e.symm f
  obtain ⟨hy, hUy, hxy⟩ := y.property
  have hred : reduceLocalPoint y.val = b := by
    have heq := a.basicOpenFibreEquiv_baseChange i β h x φ y.val hy hUy hxy
    dsimp only at heq
    have hyf : e ⟨y.val, hy, hUy, hxy⟩ = f := e.apply_symm_apply f
    rw [show a.basicOpenFibreEquiv i β h x (AlgHom.id ℂ R) ⟨y.val, hy, hUy, hxy⟩ =
      f from hyf] at heq
    have hfk := congrArg AlgHom.toRingHom hf
    change φ.toRingHom.comp f.toRingHom = fk.toRingHom at hfk
    exact congrArg Subtype.val (ek.injective (AlgHom.toRingHom_injective (heq.trans hfk)))
  refine ⟨y.val, ⟨hy, hxy, hred⟩, ?_⟩
  intro z hz
  obtain ⟨hz, hzx, hzr⟩ := hz
  apply a.eq_of_selectedCoords_eq_of_reduction_eq i β hz hy _ (hzr.trans hred.symm)
    (hzx.trans hxy.symm)
  have hzloc : (reduceLocalPoint z).closedImage ∈ a.etaleLocus i β := hzr.symm ▸ hb
  simpa only [reduceLocalPoint_closedImage] using hzloc

/-- The graph of the selected coordinates and reduction is injective on the étale locus. -/
theorem etaleGraph_injective [IsLocalRing R] :
    Function.Injective (fun y : {y : X.Points R // y.closedImage ∈ a.etaleLocus i β} =>
      (a.selectedCoords i β y.val ((a.inChart_iff_closedImage i y.val).mpr
        (a.etaleLocus_le i β y.property)), reduceLocalPoint y.val)) := by
  intro y z hyz
  apply Subtype.ext
  apply a.eq_of_selectedCoords_eq_of_reduction_eq i β _ _ y.property
  · exact congrArg Prod.snd hyz
  · exact congrArg Prod.fst hyz

/-- Congruent selected coordinates and a common reduction imply congruence of every chart function. -/
theorem eval_sub_mem_of_selectedCoords_sub_mem [IsLocalRing R]
    (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R)
    {y z : X.Points R} (hy : a.InChart i y) (hz : a.InChart i z)
    (hlocus : y.closedImage ∈ a.etaleLocus i β)
    (hred : reduceLocalPoint y = reduceLocalPoint z)
    (hcoords : ∀ j, a.selectedCoords i β y hy j - a.selectedCoords i β z hz j ∈ I)
    (g : Γ(X.scheme, a.U i)) : a.eval i y hy g - a.eval i z hz g ∈ I := by
  let Q := R ⧸ I
  have hI' : I ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top hI
  let : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hI'
  let : IsLocalRing Q := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let q := Ideal.Quotient.mkₐ ℂ I
  have : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsLocalHom q := ⟨fun r hr => IsLocalHom.map_nonunit (f := Ideal.Quotient.mk I) r hr⟩
  let ψ := IsLocalRing.ResidueField.mapAlgHom q
  have hredq : reduceLocalPoint (y.baseChange q) = reduceLocalPoint (z.baseChange q) := by
    change (y.baseChange q).baseChange (IsScalarTower.toAlgHom ℂ Q (IsLocalRing.ResidueField Q)) =
      (z.baseChange q).baseChange (IsScalarTower.toAlgHom ℂ Q (IsLocalRing.ResidueField Q))
    rw [Object.Points.baseChange_comp, Object.Points.baseChange_comp]
    have hcomp : (IsScalarTower.toAlgHom ℂ Q (IsLocalRing.ResidueField Q)).comp q =
        ψ.comp (IsScalarTower.toAlgHom ℂ R (IsLocalRing.ResidueField R)) := rfl
    rw [hcomp, ← Object.Points.baseChange_comp, ← Object.Points.baseChange_comp]
    exact congrArg (fun b : X.Points (IsLocalRing.ResidueField R) => b.baseChange ψ) hred
  have hlocusq : (y.baseChange q).closedImage ∈ a.etaleLocus i β := by
    change y.hom (PrimeSpectrum.comap (Ideal.Quotient.mk I) (IsLocalRing.closedPoint Q)) ∈ _
    rw [IsLocalRing.comap_closedPoint]
    exact hlocus
  have hyq := a.inChart_baseChange i y hy q
  have hzq := a.inChart_baseChange i z hz q
  have hcoordsq : a.selectedCoords i β (y.baseChange q) hyq =
      a.selectedCoords i β (z.baseChange q) hzq := by
    funext j
    change a.coords i (y.baseChange q) hyq (β j) = a.coords i (z.baseChange q) hzq (β j)
    rw [a.coords_baseChange i y hy q, a.coords_baseChange i z hz q]
    exact Ideal.Quotient.eq.mpr (hcoords j)
  have heq := a.eq_of_selectedCoords_eq_of_reduction_eq i β hyq hzq hlocusq hredq hcoordsq
  have heval : a.eval i (y.baseChange q) hyq = a.eval i (z.baseChange q) hzq := by
    revert hyq hzq
    rw [heq]
    intros
    rfl
  rw [a.eval_baseChange i y hy q, a.eval_baseChange i z hz q] at heval
  exact Ideal.Quotient.eq.mp (congrArg (fun f : Γ(X.scheme, a.U i) →ₐ[ℂ] Q => f g) heval)

end AffineCoordinates

/-- The ideal of ambient integral elements with value strictly above a finite threshold. -/
def ambientCongruenceIdeal (γ : GammaU) : Ideal 𝒪U where
  carrier := {z | γ.val < Values.vfValueHom (z : VFU)}
  zero_mem' := by
    change γ.val < Values.vfValueHom (0 : VFU)
    rw [map_zero, ← Values.infinity_eq_zero]
    exact lt_of_le_of_ne (Values.le_infinity _) γ.property
  add_mem' {u v} hu hv := DiamondIntegral.Section8.Milnor.value_add_gt ambient hu hv
  smul_mem' r z hz := by
    change γ.val < Values.vfValueHom ((r : VFU) * (z : VFU))
    rw [map_mul]
    exact lt_of_lt_of_le hz (le_mul_of_one_le_left' ((mem_𝒪U_iff _).mp r.property))

/-- Membership in the ambient congruence ideal is the strict valuation inequality. -/
@[simp] theorem mem_ambientCongruenceIdeal (γ : GammaU) (z : 𝒪U) :
    z ∈ ambientCongruenceIdeal γ ↔ γ.val < Values.vfValueHom (z : VFU) := Iff.rfl

/-- A threshold of at least one gives an ideal contained in the ambient maximal ideal. -/
theorem ambientCongruenceIdeal_le_maximalIdeal (γ : GammaU) (hγ : 1 ≤ γ.val) :
    ambientCongruenceIdeal γ ≤ IsLocalRing.maximalIdeal 𝒪U :=
  fun z hz => (mem_maximalIdeal_𝒪U_iff z).mpr (hγ.trans_lt hz)

namespace AffineCoordinates

variable (a : AffineCoordinates X) (i : Fin a.m)
variable {n : ℕ} (β : Fin n ↪ Fin (a.n i))

/-- Every compatible tuple and residue point in the étale locus has a unique integral lift. -/
theorem existsUnique_integralCoords_reduce
    (x : Fin n → 𝒪U) (b : X.Points (IsLocalRing.ResidueField 𝒪U))
    (hb : b.closedImage ∈ a.etaleLocus i β)
    (hcoords : ∀ j, a.coords i b
        ((a.inChart_iff_closedImage i b).mpr (a.etaleLocus_le i β hb)) (β j) =
      IsLocalRing.residue 𝒪U (x j)) :
    ∃! y : X.Points 𝒪U, ∃ hy : a.InChart i y,
      (∀ j, a.coords i y hy (β j) = x j) ∧ reduceLocalPoint y = b := by
  let : IsAlgClosed VFU := VFAlgClosed.isAlgClosed_vfType
  let : HenselianLocalRing 𝒪U := valuationRing_henselian (Valued.v : Valuation VFU ValueGroup)
  simpa only [selectedCoords, funext_iff] using
    (a.existsUnique_selectedCoords_reduce i β x b hb (funext hcoords))

/-- A common residue point and congruent selected coordinates give congruence of all chart functions. -/
theorem eval_sub_mem_ambientCongruenceIdeal
    (γ : GammaU) (hγ : 1 ≤ γ.val) {y z : X.Points 𝒪U}
    (hy : a.InChart i y) (hz : a.InChart i z) (hlocus : y.closedImage ∈ a.etaleLocus i β)
    (hred : reduceLocalPoint y = reduceLocalPoint z)
    (hcoords : ∀ j, a.coords i y hy (β j) - a.coords i z hz (β j) ∈ ambientCongruenceIdeal γ)
    (g : Γ(X.scheme, a.U i)) :
    a.eval i y hy g - a.eval i z hz g ∈ ambientCongruenceIdeal γ :=
  a.eval_sub_mem_of_selectedCoords_sub_mem i β _ (ambientCongruenceIdeal_le_maximalIdeal γ hγ)
    hy hz hlocus hred hcoords g

/-- Congruence of the selected coordinates implies congruence of every chart coordinate. -/
theorem coords_sub_mem_ambientCongruenceIdeal
    (γ : GammaU) (hγ : 1 ≤ γ.val) {y z : X.Points 𝒪U}
    (hy : a.InChart i y) (hz : a.InChart i z) (hlocus : y.closedImage ∈ a.etaleLocus i β)
    (hred : reduceLocalPoint y = reduceLocalPoint z)
    (hcoords : ∀ j, a.coords i y hy (β j) - a.coords i z hz (β j) ∈ ambientCongruenceIdeal γ)
    (j : Fin (a.n i)) :
    a.coords i y hy j - a.coords i z hz j ∈ ambientCongruenceIdeal γ :=
  a.eval_sub_mem_ambientCongruenceIdeal i β γ hγ hy hz hlocus hred hcoords (a.coord i j)

/-- Integral points in the étale locus are equal when their reductions and selected coordinates agree. -/
theorem eq_of_integralCoords_eq_of_reduction_eq
    {y z : X.Points 𝒪U} (hy : a.InChart i y) (hz : a.InChart i z)
    (hlocus : y.closedImage ∈ a.etaleLocus i β)
    (hred : reduceLocalPoint y = reduceLocalPoint z)
    (hcoords : ∀ j, a.coords i y hy (β j) = a.coords i z hz (β j)) : y = z :=
  a.eq_of_selectedCoords_eq_of_reduction_eq i β hy hz hlocus hred (funext hcoords)

end AffineCoordinates
end MotivicDuality.Section2
