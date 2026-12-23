import MotivicDualitySection2.SmoothTubeDecomposition
import MotivicDualitySection2.EtaleCharts
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.Topology.KrullDimension
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Unramified.LocalStructure

/-! # Dimension of coordinate strata of an étale chart

On the étale locus of `n` chart coordinates, the locus where `j` of them vanish has dimension at most
`n - j`, and so does every variety immersed into it.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open scoped AlgebraicGeometry
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

namespace MotivicDuality.Section2

attribute [local instance] chartAlgebra

/-- Over an étale algebra, the quotient by an extended ideal has dimension at most that of the
quotient of the base. -/
private theorem stratadim_ringKrullDim_quotient_map_le {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra.Etale R B] (J : Ideal R) :
    ringKrullDim (B ⧸ J.map (algebraMap R B)) ≤ ringKrullDim (R ⧸ J) := by
  have : Algebra.QuasiFinite R B := inferInstance
  let mk := Ideal.Quotient.mk (J.map (algebraMap R B))
  let f : R ⧸ J →+* B ⧸ J.map (algebraMap R B) :=
    Ideal.quotientMap _ (algebraMap R B) Ideal.le_comap_map
  have hcomm : mk.comp (algebraMap R B) = f.comp (Ideal.Quotient.mk J) := by
    ext r
    simp [f, mk, Ideal.quotientMap_mk]
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f)
  intro P Q hPQ
  have hle : PrimeSpectrum.comap f P ≤ PrimeSpectrum.comap f Q := Ideal.comap_mono hPQ.le
  refine lt_of_le_of_ne hle fun heq => hPQ.ne ?_
  have key : P.asIdeal.comap mk = Q.asIdeal.comap mk := by
    apply Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) _ _ (Ideal.comap_mono hPQ.le)
    change Ideal.comap (algebraMap R B) (Ideal.comap mk P.asIdeal) =
      Ideal.comap (algebraMap R B) (Ideal.comap mk Q.asIdeal)
    rw [Ideal.comap_comap, Ideal.comap_comap, hcomm, ← Ideal.comap_comap, ← Ideal.comap_comap]
    exact congrArg (Ideal.comap (Ideal.Quotient.mk J)) (congrArg PrimeSpectrum.asIdeal heq)
  exact PrimeSpectrum.ext (Ideal.comap_injective_of_surjective mk Ideal.Quotient.mk_surjective key)

/-- Killing some variables of a polynomial ring leaves a ring of dimension at most the number of
remaining variables. -/
private theorem stratadim_ringKrullDim_polynomial_quotient_le {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] :
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸
      Ideal.span (Set.range fun k : {k : Fin n // P k} => (MvPolynomial.X k.1 :
        MvPolynomial (Fin n) ℂ))) ≤ ((n - Fintype.card {k : Fin n // P k} : ℕ) : WithBot ℕ∞) := by
  let J : Ideal (MvPolynomial (Fin n) ℂ) :=
    Ideal.span (Set.range fun k : {k : Fin n // P k} => (MvPolynomial.X k.1 :
      MvPolynomial (Fin n) ℂ))
  let φ : MvPolynomial {k : Fin n // ¬ P k} ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ J :=
    MvPolynomial.aeval fun k => Ideal.Quotient.mk J (MvPolynomial.X k.1)
  let ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial {k : Fin n // ¬ P k} ℂ :=
    MvPolynomial.aeval fun k => if hk : P k then 0 else MvPolynomial.X ⟨k, hk⟩
  have hcomp : φ.comp ψ = Ideal.Quotient.mkₐ ℂ J := by
    apply MvPolynomial.algHom_ext
    intro k
    by_cases hk : P k
    · simp only [AlgHom.comp_apply, ψ, MvPolynomial.aeval_X, hk, dite_true, map_zero,
        Ideal.Quotient.mkₐ_eq_mk]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self
        (f := fun k : {k : Fin n // P k} => (MvPolynomial.X k.1 : MvPolynomial (Fin n) ℂ))
        ⟨k, hk⟩))).symm
    · simp [ψ, φ, hk]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨ψ r, DFunLike.congr_fun hcomp r⟩
  calc
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ J)
        ≤ ringKrullDim (MvPolynomial {k : Fin n // ¬ P k} ℂ) :=
      ringKrullDim_le_of_surjective φ.toRingHom hsurj
    _ = ((n - Fintype.card {k : Fin n // P k} : ℕ) : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin]
      simp

/-- A uniform bound on the Krull dimensions of open neighborhoods bounds the dimension of the space. -/
private theorem stratadim_topologicalKrullDim_le_of_open_neighborhood {X : Type*}
    [TopologicalSpace X] {d : WithBot ℕ∞}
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
  have heq : Order.coheight Z = Order.coheight W :=
    (congrArg Order.coheight hW.symm).trans (embedding.coheight_map W)
  calc
    (↑(Order.coheight Z) : WithBot ℕ∞) = ↑(Order.coheight W) := congrArg WithBot.some heq
    _ ≤ d := (Order.coheight_le_krullDim W).trans hU

/-- The local bound: on a principal open with étale coordinate algebra, the part of an immersed
variety lying over the vanishing locus of the listed coordinates has the expected dimension. -/
private theorem stratadim_local {X W : Object} (a : AffineCoordinates X) (i : Fin a.m)
    {n : ℕ} (β : Fin n ↪ Fin (a.n i)) (Z : Finset (Fin (a.n i)))
    (g : Morphism W X) [IsImmersion g.hom] (p : MvPolynomial (Fin (a.n i)) ℂ)
    (hp : letI := a.selectedAlgebra i β
      Algebra.Etale (MvPolynomial (Fin n) ℂ) (Localization.Away (a.polynomialMap i p)))
    (hg : ∀ w : W.scheme, g.hom w ∈ X.scheme.basicOpen (a.polynomialMap i p) →
      ∀ k, β k ∈ Z → g.hom w ∉ X.scheme.basicOpen (a.coord i (β k))) :
    topologicalKrullDim (g.hom ⁻¹ᵁ X.scheme.basicOpen (a.polynomialMap i p)) ≤
      ((n - Fintype.card {k : Fin n // β k ∈ Z} : ℕ) : WithBot ℕ∞) := by
  classical
  let := a.selectedAlgebra i β
  let A := Γ(X.scheme, a.U i)
  let R := MvPolynomial (Fin n) ℂ
  let h : A := a.polynomialMap i p
  let B := Localization.Away h
  have : Algebra.Etale R B := hp
  let J : Ideal R := Ideal.span (Set.range fun k : {k : Fin n // β k ∈ Z} =>
    (MvPolynomial.X k.1 : R))
  let I : Ideal B := J.map (algebraMap R B)
  let U := g.hom ⁻¹ᵁ X.scheme.basicOpen h
  let ι : PrimeSpectrum (B ⧸ I) → X.scheme := fun q =>
    (a.affine i).fromSpec (PrimeSpectrum.comap (algebraMap A B)
      (PrimeSpectrum.comap (Ideal.Quotient.mk I) q))
  have hι : IsEmbedding ι :=
    (a.affine i).fromSpec.isOpenEmbedding.isEmbedding.comp
      ((PrimeSpectrum.localization_away_isOpenEmbedding B h).isEmbedding.comp
        (PrimeSpectrum.isEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective))
  have hrange (u : U) : g.hom u.1 ∈ Set.range ι := by
    have hu : g.hom u.1 ∈ X.scheme.basicOpen h := u.2
    have hu' := hu
    rw [← (a.affine i).fromSpec_image_basicOpen] at hu'
    obtain ⟨q', hq'h, hq'x⟩ := hu'
    have hq'r : q' ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) := by
      rw [PrimeSpectrum.localization_away_comap_range B h]
      exact hq'h
    obtain ⟨q, rfl⟩ := hq'r
    have hIq : I ≤ q.asIdeal := by
      rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      have hk := hg u.1 hu k.1 k.2
      rw [← hq'x] at hk
      have hk' : (PrimeSpectrum.comap (algebraMap A B) q) ∉
          PrimeSpectrum.basicOpen (a.coord i (β k.1)) := by
        intro hmem
        apply hk
        have := (a.affine i).fromSpec_preimage_basicOpen (a.coord i (β k.1))
        change (PrimeSpectrum.comap (algebraMap A B) q) ∈
          (a.affine i).fromSpec ⁻¹ᵁ X.scheme.basicOpen (a.coord i (β k.1))
        rw [this]
        exact hmem
      have hmem : a.coord i (β k.1) ∈ (PrimeSpectrum.comap (algebraMap A B) q).asIdeal := by
        simpa [PrimeSpectrum.mem_basicOpen] using hk'
      change algebraMap R B (MvPolynomial.X k.1) ∈ q.asIdeal
      rw [IsScalarTower.algebraMap_apply R A B]
      have hX : algebraMap R A (MvPolynomial.X k.1) = a.coord i (β k.1) := by
        change a.selectedPolynomialMap i β (MvPolynomial.X k.1) = _
        simp [AffineCoordinates.selectedPolynomialMap]
      rw [hX]
      exact hmem
    have hqr : q ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
        Ideal.mk_ker]
      exact (PrimeSpectrum.mem_zeroLocus _ _).mpr hIq
    obtain ⟨r, rfl⟩ := hqr
    exact ⟨r, hq'x⟩
  let f : U → PrimeSpectrum (B ⧸ I) := fun u => (hrange u).choose
  have hf : ι ∘ f = g.hom ∘ Subtype.val := funext fun u => (hrange u).choose_spec
  have hfi : IsInducing f := by
    rw [← hι.isInducing.of_comp_iff, hf]
    exact g.hom.isEmbedding.isInducing.comp IsInducing.subtypeVal
  calc
    topologicalKrullDim U ≤ topologicalKrullDim (PrimeSpectrum (B ⧸ I)) :=
      hfi.topologicalKrullDim_le
    _ = ringKrullDim (B ⧸ I) := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
    _ ≤ ringKrullDim (R ⧸ J) := stratadim_ringKrullDim_quotient_map_le J
    _ ≤ ((n - Fintype.card {k : Fin n // β k ∈ Z} : ℕ) : WithBot ℕ∞) :=
      stratadim_ringKrullDim_polynomial_quotient_le (fun k => β k ∈ Z)

/-- A variety immersed into the étale locus of `n` chart coordinates, inside the locus where the listed
coordinates vanish, has dimension at most `n` minus the number of selected coordinates that vanish. -/
theorem smoothTube_zeroPattern_dimension {X W : Object} (a : AffineCoordinates X) (i : Fin a.m)
    {n : ℕ} (β : Fin n ↪ Fin (a.n i)) (Z : Finset (Fin (a.n i)))
    (g : Morphism W X) [IsImmersion g.hom]
    (hg : Set.range g.hom ⊆ (a.etaleLocus i β : Set X.scheme) ∩ smoothTubeZeroPattern a i Z) :
    topologicalKrullDim W.scheme ≤ ((n - Fintype.card {k : Fin n // β k ∈ Z} : ℕ) : WithBot ℕ∞) := by
  apply stratadim_topologicalKrullDim_le_of_open_neighborhood
  intro w
  have hw := hg ⟨w, rfl⟩
  obtain ⟨p, hp, -, he⟩ := a.exists_etale_basicOpen i β hw.1
  refine ⟨g.hom ⁻¹ᵁ X.scheme.basicOpen (a.polynomialMap i p), hp,
    stratadim_local a i β Z g p he ?_⟩
  intro w' _ k hk
  exact ((hg ⟨w', rfl⟩).2 (β k)).mp hk

end MotivicDuality.Section2
