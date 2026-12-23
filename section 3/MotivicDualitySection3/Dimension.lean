import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Basic.Complex.Basic
import Mathlib.Topology.KrullDimension
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Dimension of smooth complex varieties

The Krull dimension of a nonempty smooth complex scheme is its relative dimension, and a closed subset with dense
complement has smaller dimension.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicDuality.Section3

open AlgebraicGeometry CategoryTheory
open Order Set TopologicalSpace Topology

private theorem ringKrullDim_le_of_etale {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (hg : g.Etale) : ringKrullDim S ≤ ringKrullDim R := by
  algebraize [g]
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap g)
  intro p q hpq
  have hle : PrimeSpectrum.comap g p ≤ PrimeSpectrum.comap g q := Ideal.comap_mono hpq.le
  refine lt_of_le_of_ne hle fun heq ↦ hpq.ne (PrimeSpectrum.ext ?_)
  exact Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) p.asIdeal q.asIdeal hpq.le
    (congrArg PrimeSpectrum.asIdeal heq)

private theorem height_maximal_mvPolynomial {k : Type*} [Field k] (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) k)) [P.IsMaximal] : P.height = n := by
  induction n with
  | zero =>
    have h := P.height_le_ringKrullDim_of_isPrime
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field] at h
    exact le_antisymm (WithBot.coe_le_coe.mp (by simpa using h)) zero_le
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    let Q := Ideal.map e P
    have : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let q := Q.under (MvPolynomial (Fin n) k)
    have : q.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    rw [← e.height_map P, Polynomial.height_eq_height_add_one q Q, ih q, Nat.cast_succ]

private theorem le_ringKrullDim_of_polynomial_flat (n : ℕ) (S : Type*) [CommRing S]
    [Nontrivial S] [Algebra (MvPolynomial (Fin n) ℂ) S]
    [Algebra.FiniteType (MvPolynomial (Fin n) ℂ) S] [Module.Flat (MvPolynomial (Fin n) ℂ) S] :
    (n : WithBot ℕ∞) ≤ ringKrullDim S := by
  let R := MvPolynomial (Fin n) ℂ
  obtain ⟨P, hP⟩ := Ideal.exists_maximal S
  let : Field (S ⧸ P) := Ideal.Quotient.field P
  have : Module.Finite R (S ⧸ P) := finite_of_finite_type_of_isJacobsonRing R (S ⧸ P)
  have hp : (P.under R).IsMaximal := by
    have h := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) (S := S ⧸ P) (⊥ : Ideal (S ⧸ P))
    have hbot : (⊥ : Ideal (S ⧸ P)).under S = P := Ideal.mk_ker
    rwa [← Ideal.under_under (B := S), hbot] at h
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  have hh : (P.under R).height ≤ P.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (P.under R) P]
    exact le_self_add
  rw [height_maximal_mvPolynomial n] at hh
  exact (WithBot.coe_le_coe.mpr hh).trans P.height_le_ringKrullDim_of_isPrime

private theorem ringKrullDim_eq_of_polynomial_etale {S : Type*} [CommRing S] [Nontrivial S]
    {n : ℕ} (g : MvPolynomial (Fin n) ℂ →+* S) (hg : g.Etale) : ringKrullDim S = n := by
  refine le_antisymm ((ringKrullDim_le_of_etale g hg).trans ?_) ?_
  · simp [ringKrullDim_eq_zero_of_field]
  · algebraize [g]
    exact le_ringKrullDim_of_polynomial_flat n S

/-- A uniform bound on the Krull dimensions of open neighborhoods bounds the dimension of the space. -/
theorem topologicalKrullDim_le_of_open_neighborhood {X : Type*} [TopologicalSpace X]
    {d : WithBot ℕ∞}
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ topologicalKrullDim U ≤ d) :
    topologicalKrullDim X ≤ d := by
  unfold topologicalKrullDim
  rw [Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z ↦ ?_
  obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
  obtain ⟨U, hxU, hU⟩ := h x
  let embedding := U.isOpen.isOpenEmbedding_subtypeVal
  let iso := IrreducibleCloseds.orderIsoOfIsOpenEmbedding (Subtype.val : U → X) embedding
  let Z' : {V : IrreducibleCloseds X | ((Subtype.val : U → X) ⁻¹' V).Nonempty} :=
    ⟨Z, ⟨⟨x, hxU⟩, hx⟩⟩
  let W := iso.symm Z'
  have hW : IrreducibleCloseds.map (Subtype.val : U → X) embedding.continuous W = Z :=
    congrArg Subtype.val (iso.apply_symm_apply Z')
  have heq : coheight Z = coheight W :=
    (congrArg Order.coheight hW.symm).trans (embedding.coheight_map W)
  calc
    (↑(coheight Z) : WithBot ℕ∞) = ↑(coheight W) := congrArg WithBot.some heq
    _ ≤ d := (Order.coheight_le_krullDim W).trans hU

private theorem exists_etale_chart {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) (n : ℕ)
    [SmoothOfRelativeDimension n f] (x : X) :
    ∃ (V : X.Opens) (_ : IsAffineOpen V), x ∈ V ∧
      ∃ g : MvPolynomial (Fin n) ℂ →+* Γ(X, V), g.Etale := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := f) x
  have hUtop : U = ⊤ := by
    apply top_unique
    intro y _
    rw [Subsingleton.elim y (f x)]
    exact e hx
  subst U
  let baseIso := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv
  have hcomp := (RingHom.IsStandardSmoothOfRelativeDimension.comp hf
    (RingHom.IsStandardSmoothOfRelativeDimension.equiv baseIso))
  rw [Nat.add_zero] at hcomp
  obtain ⟨g, _, hg⟩ := hcomp.exists_etale_mvPolynomial
  exact ⟨V, hV, hx, g, hg⟩

private theorem affine_chart_dimension_eq {X : Scheme.{0}} {V : X.Opens}
    (hV : IsAffineOpen V) : topologicalKrullDim V = ringKrullDim Γ(X, V) :=
  (hV.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)

/-- A nonempty smooth complex scheme of relative dimension `n` has Krull dimension `n`. -/
theorem topologicalKrullDim_of_smooth {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) (n : ℕ)
    [SmoothOfRelativeDimension n f] [Nonempty X] : topologicalKrullDim X = n := by
  have hcharts : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ topologicalKrullDim V = n := by
    intro x
    obtain ⟨V, hV, hx, g, hg⟩ := exists_etale_chart f n x
    have : Nontrivial Γ(X, V) := PrimeSpectrum.nontrivial (hV.isoSpec.hom ⟨x, hx⟩)
    exact ⟨V, hx, (affine_chart_dimension_eq hV).trans (ringKrullDim_eq_of_polynomial_etale g hg)⟩
  refine le_antisymm (topologicalKrullDim_le_of_open_neighborhood fun x ↦ ?_) ?_
  · obtain ⟨V, hx, hdim⟩ := hcharts x
    exact ⟨V, hx, hdim.le⟩
  · obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨V, _, hdim⟩ := hcharts x
    rw [← hdim]
    exact topologicalKrullDim_subspace_le X V

open Order TopologicalSpace TopologicalSpace.IrreducibleCloseds Topology in
/-- A closed subset with dense complement in a Noetherian space of dimension at most `n` has dimension
less than `n`. -/
theorem topologicalKrullDim_lt_of_dense_compl {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] (Z : Set X) (hZ : IsClosed Z) (hd : Dense Zᶜ) {n : ℕ}
    (h : topologicalKrullDim X ≤ n) : topologicalKrullDim Z < n := by
  apply krullDim_lt_coe_iff.mpr
  intro p
  let q := p.map (map (Subtype.val : Z → X) continuous_subtype_val)
    (map_strictMono_of_isInducing IsInducing.subtypeVal)
  obtain ⟨V, hV, hqV⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible _ q.last.isIrreducible
  have hqZ : (q.last : Set X) ⊆ Z := by
    change closure (Subtype.val '' (p.last : Set Z)) ⊆ Z
    exact hZ.closure_subset_iff.mpr (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  obtain ⟨U, hU, hUne, hUV⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent V hV
  obtain ⟨x, hxU, hxZ⟩ := hd.inter_open_nonempty U hU hUne
  let component : IrreducibleCloseds X := ⟨V, hV.1, isClosed_of_mem_irreducibleComponents V hV⟩
  have hlt : q.last < component :=
    lt_of_le_not_ge hqV fun hVq ↦ hxZ (hqZ (hVq (hUV hxU)))
  have hlen : (p.length + 1 : ℕ) ≤ n := by
    have hb := (LTSeries.length_le_krullDim (q.snoc component hlt)).trans h
    simpa [q] using (Nat.cast_le.mp hb)
  exact hlen

end MotivicDuality.Section3
