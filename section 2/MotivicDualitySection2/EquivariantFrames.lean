import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Equivariant eigenframes of projective modules -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section2

open scoped Pointwise TensorProduct

section FixedSubalgebra

variable {G A : Type*} [Group G] [CommRing A] [Algebra ℂ A]

private abbrev fixedRingAction (ρ : G →* (A ≃ₐ[ℂ] A)) : MulSemiringAction G A :=
  MulSemiringAction.compHom A ρ

private theorem fixedRingAction_comm (ρ : G →* (A ≃ₐ[ℂ] A)) :
    letI := fixedRingAction ρ
    SMulCommClass G ℂ A := by
  let _ := fixedRingAction ρ
  exact ⟨fun g c x => (ρ g).toLinearEquiv.map_smul c x⟩

/-- The complex subalgebra of elements fixed by every group element. -/
def fixedSubalgebra (ρ : G →* (A ≃ₐ[ℂ] A)) : Subalgebra ℂ A :=
  letI := fixedRingAction ρ
  letI := fixedRingAction_comm ρ
  FixedPoints.subalgebra ℂ A G

private theorem fixedSubalgebra_isIntegral [Finite G] (ρ : G →* (A ≃ₐ[ℂ] A)) :
    Algebra.IsIntegral (fixedSubalgebra ρ) A := by
  let _ := fixedRingAction ρ
  let _ := fixedRingAction_comm ρ
  unfold fixedSubalgebra
  exact Algebra.IsInvariant.isIntegral (FixedPoints.subalgebra ℂ A G) A G

private theorem exists_maximal_liesOver_fixed [Finite G] (ρ : G →* (A ≃ₐ[ℂ] A))
    (m : Ideal (fixedSubalgebra ρ)) [m.IsMaximal] :
    ∃ n : Ideal A, n.IsMaximal ∧ n.LiesOver m := by
  let _ := fixedSubalgebra_isIntegral ρ
  exact Ideal.exists_maximal_ideal_liesOver_of_isIntegral m

private theorem exists_fixed_mem_ideal [Finite G] (ρ : G →* (A ≃ₐ[ℂ] A))
    (m : Ideal (fixedSubalgebra ρ)) [m.IsMaximal]
    (n : Ideal A) [n.IsMaximal] [n.LiesOver m]
    (I : Ideal A) (hI : ∀ (g : G) (x : A), x ∈ I → ρ g x ∈ I)
    (hn : ¬ I ≤ n) :
    ∃ f : fixedSubalgebra ρ, f ∉ m ∧ (f : A) ∈ I := by
  let _ := fixedRingAction ρ
  let _ := fixedRingAction_comm ρ
  let _ := fixedSubalgebra_isIntegral ρ
  by_contra h
  have hI' : I.under (fixedSubalgebra ρ) ≤ m := by
    intro x hx
    by_contra hm
    exact h ⟨x, hm, hx⟩
  obtain ⟨q, hIq, _, hqm⟩ := Ideal.exists_ideal_over_prime_of_isIntegral m I hI'
  have hnn : n.under (fixedSubalgebra ρ) = q.under (fixedSubalgebra ρ) :=
    (n.over_def m).symm.trans hqm.symm
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
    (FixedPoints.subalgebra ℂ A G) A G n q hnn
  apply hn
  intro x hx
  have hmem : g • x ∈ q := hIq (hI g x hx)
  rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul] at hmem
  exact hmem

end FixedSubalgebra

section Annihilator

variable {A P : Type*} [CommRing A] [AddCommGroup P] [Module A P] [Module.Finite A P]

private theorem annihilator_not_le_of_fiber_span {ι : Type*}
    (n : Ideal A) [n.IsPrime] (p : ι → P)
    (hp : Submodule.span n.ResidueField
      (Set.range (TensorProduct.mk A n.ResidueField P 1 ∘ p)) = ⊤) :
    ¬ Module.annihilator A (P ⧸ Submodule.span A (Set.range p)) ≤ n := by
  let W := Submodule.span A (Set.range p)
  let q := W.mkQ.baseChange n.ResidueField
  have hq : Function.Surjective q := LinearMap.baseChange_surjective _ W.mkQ_surjective
  have hzero : q = 0 := by
    apply LinearMap.ker_eq_top.mp
    apply top_le_iff.mp
    rw [← hp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change q ((1 : n.ResidueField) ⊗ₜ[A] p i) = 0
    simp only [q, LinearMap.baseChange_tmul, Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span (Set.mem_range_self i)),
      TensorProduct.tmul_zero]
  have htrivial : ¬ Nontrivial (n.Fiber (P ⧸ W)) := by
    rw [not_nontrivial_iff_subsingleton, subsingleton_iff_forall_eq 0]
    intro x
    obtain ⟨y, rfl⟩ := hq x
    simp [hzero]
  exact fun h => htrivial ((Module.mem_support_iff_nontrivial_residueField_tensorProduct
    ⟨n, inferInstance⟩).mp (Module.mem_support_iff_of_finite.mpr h))

private theorem exists_basis_away_of_annihilator [Module.Flat A P] {r : ℕ}
    (p : Fin r → P) (f : A)
    (hf : f ∈ Module.annihilator A (P ⧸ Submodule.span A (Set.range p)))
    (hr : ∀ q : PrimeSpectrum A, Module.rankAtStalk P q = r) :
    ∃ b : Module.Basis (Fin r) (Localization.Away f) (LocalizedModule.Away f P),
      ∀ i, b i = LocalizedModule.mkLinearMap (Submonoid.powers f) P (p i) := by
  classical
  let S := Localization.Away f
  let Q := LocalizedModule.Away f P
  let l : P →ₗ[A] Q := LocalizedModule.mkLinearMap (Submonoid.powers f) P
  have hspan : Submodule.span S (Set.range (l ∘ p)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.localized'_span S (Submonoid.powers f) l]
    apply eq_top_iff.mpr
    rw [← Submodule.localized'_top (S := S) (Submonoid.powers f) l]
    refine Submodule.localized'_le_localized'_of_smul_le S (Submonoid.powers f) l
      (⟨f, Submonoid.mem_powers f⟩ : Submonoid.powers f) ?_
    rintro _ ⟨x, _, rfl⟩
    rw [Submodule.annihilator_quotient, Submodule.mem_colon] at hf
    exact hf x (Set.mem_univ x)
  let φ := Finsupp.linearCombination S (l ∘ p)
  have hsurj : Function.Surjective φ := LinearMap.range_eq_top.mp <| by
    rw [Finsupp.range_linearCombination, hspan]
  let b₀ : Module.Basis (Fin r) S (Fin r →₀ S) := Finsupp.basisSingleOne
  have hbij := Module.bijective_of_surjective_of_rankAtStalk_eq hsurj fun n _ => by
    rw [Module.rankAtStalk_eq_finrank_of_free,
      Module.rankAtStalk_isBaseChange (LocalizedModule.isBaseChange (Submonoid.powers f) P), hr]
    change Module.finrank S (Fin r →₀ S) = r
    let _ : Nontrivial S := (Ideal.Quotient.mk n).domain_nontrivial
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b₀
  refine ⟨b₀.map (LinearEquiv.ofBijective φ hbij), fun i => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.ofBijective_apply]
  change Finsupp.linearCombination S (l ∘ p) (Finsupp.single i 1) = l (p i)
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

end Annihilator

section Eigenvectors

variable {N : ℕ+} {P : Type*} [AddCommGroup P] [Module ℂ P]

/-- A vector has cyclic weight `a` if each root of unity acts on it by its `a`th power. -/
def HasCyclicWeight (σ : Representation ℂ (rootsOfUnity (N : ℕ) ℂ) P)
    (p : P) (a : ℤ) : Prop :=
  ∀ g, σ g p = ((g.val : ℂ) ^ a) • p

open Polynomial in
/-- Vectors with a cyclic weight span every complex representation of the roots of unity. -/
theorem span_cyclicEigenvectors (σ : Representation ℂ (rootsOfUnity (N : ℕ) ℂ) P) :
    Submodule.span ℂ {v : P | ∃ a, HasCyclicWeight σ v a} = ⊤ := by
  let c : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℕ))
  have hc : IsPrimitiveRoot c (N : ℕ) := Complex.isPrimitiveRoot_exp N N.ne_zero
  let z : rootsOfUnity (N : ℕ) ℂ := rootsOfUnity.mkOfPowEq c hc.pow_eq_one
  have hz : z ^ (N : ℕ) = 1 := Subtype.ext z.property
  have hg (g : rootsOfUnity (N : ℕ) ℂ) : ∃ j : ℕ, g = z ^ j := by
    obtain ⟨j, _, hj⟩ := hc.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).mp g.property)
    exact ⟨j, rootsOfUnity.coe_injective hj.symm⟩
  apply top_unique
  intro v _
  -- Each vector lies in a finite-dimensional invariant subspace.
  let W := Submodule.span ℂ (Set.range fun g => σ g v)
  have : Module.Finite ℂ W := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hW (g : rootsOfUnity (N : ℕ) ℂ) : W ≤ W.comap (σ g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨g * h, by simp [map_mul]⟩
  let τ := σ.subrepresentation W hW
  let T : Module.End ℂ W := τ z
  have hT : T ^ (N : ℕ) = 1 := by
    change (τ z) ^ (N : ℕ) = 1
    rw [← map_pow, hz, map_one]
  have hsep : (X ^ (N : ℕ) - C (1 : ℂ)).Separable :=
    separable_X_pow_sub_C 1 (by exact_mod_cast N.ne_zero) one_ne_zero
  have hsemisimple : T.IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree (by simp [hT])
  let U := Submodule.span ℂ {w : P | ∃ a, HasCyclicWeight σ w a}
  suffices (⊤ : Submodule ℂ W) ≤ U.comap W.subtype from
    this (show (⟨v, Submodule.subset_span ⟨1, by simp⟩⟩ : W) ∈ ⊤ from trivial)
  rw [← hsemisimple.iSup_eigenspace_eq_top]
  apply iSup_le
  intro μ w hw
  by_cases hw0 : w = 0
  · rw [hw0]
    exact (U.comap W.subtype).zero_mem
  have he : T.HasEigenvector μ w := ⟨hw, hw0⟩
  have hμ : μ ^ (N : ℕ) = 1 := by
    have h := he.pow_apply (N : ℕ)
    rw [hT] at h
    change w = μ ^ (N : ℕ) • w at h
    have h' : (μ ^ (N : ℕ) - 1) • w = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hw0)
  obtain ⟨a, _, ha⟩ := hc.eq_pow_of_pow_eq_one hμ
  apply Submodule.subset_span
  refine ⟨(a : ℤ), ?_⟩
  intro g
  obtain ⟨j, rfl⟩ := hg g
  have h : (T ^ j) w = μ ^ j • w := he.pow_apply j
  change (τ z ^ j) w = _ at h
  rw [← map_pow] at h
  change σ (z ^ j) (w : P) = _
  have h' : σ (z ^ j) (w : P) = μ ^ j • (w : P) := congrArg (fun x : W => (x : P)) h
  rw [h', ← ha]
  congr 1
  change (c ^ a) ^ j = ((c ^ j) : ℂ) ^ (a : ℤ)
  rw [zpow_natCast, ← pow_mul, ← pow_mul, Nat.mul_comm]

end Eigenvectors

section Fibers

variable {N : ℕ+} {A P : Type*} [CommRing A] [Algebra ℂ A]
  [AddCommGroup P] [Module A P] [Module ℂ P] [IsScalarTower ℂ A P]
  {σ : Representation ℂ (rootsOfUnity (N : ℕ) ℂ) P}

/-- The images of suitable eigenvectors form a basis over the residue field of a prime. -/
theorem exists_eigenbasis_fiber [Module.Finite A P] [Module.Flat A P]
    (n : Ideal A) [n.IsPrime] {r : ℕ} (hr : Module.rankAtStalk P ⟨n, inferInstance⟩ = r) :
    ∃ (a : Fin r → ℤ) (p : Fin r → P), (∀ i, HasCyclicWeight σ (p i) (a i)) ∧
      ∃ b : Module.Basis (Fin r) n.ResidueField (n.Fiber P), ∀ i, b i = 1 ⊗ₜ[A] p i := by
  classical
  let S : Set P := {v | ∃ a, HasCyclicWeight σ v a}
  have hspan : Submodule.span A S = ⊤ := by
    have hle : Submodule.span ℂ S ≤ (Submodule.span A S).restrictScalars ℂ :=
      Submodule.span_le.mpr fun _ hx => Submodule.subset_span hx
    have hσ : Submodule.span ℂ S = ⊤ := span_cyclicEigenvectors σ
    rwa [hσ, top_le_iff, Submodule.restrictScalars_eq_top_iff] at hle
  let toFiber := TensorProduct.mk A n.ResidueField P 1
  have hspanFiber : Submodule.span n.ResidueField (toFiber '' S) = ⊤ := by
    rw [← Submodule.baseChange_span, hspan, Submodule.baseChange_top]
  have hdim : Module.finrank n.ResidueField
      (Submodule.span n.ResidueField (toFiber '' S)) = r := by
    rw [hspanFiber, finrank_top, n.finrank_fiber_eq_rankAtStalk, hr]
  have hex := Submodule.exists_fun_fin_finrank_span_eq n.ResidueField (toFiber '' S)
  rw [hdim] at hex
  obtain ⟨v, hv, hvs, hli⟩ := hex
  choose p hp hpv using hv
  have hweight (i : Fin r) : ∃ a, HasCyclicWeight σ (p i) a := hp i
  choose a ha using hweight
  exact ⟨a, p, ha, Module.Basis.mk hli (hvs.trans hspanFiber).ge, fun i => by
    rw [Module.Basis.mk_apply, ← hpv i]
    rfl⟩

private theorem eigenvector_span_annihilator_stable
    (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A))
    (hσ : ∀ g (x : A) (v : P), σ g (x • v) = ρ g x • σ g v)
    {r : ℕ} {a : Fin r → ℤ} {p : Fin r → P} (hp : ∀ i, HasCyclicWeight σ (p i) (a i))
    (g : rootsOfUnity (N : ℕ) ℂ) {x : A}
    (hx : x ∈ Module.annihilator A (P ⧸ Submodule.span A (Set.range p))) :
    ρ g x ∈ Module.annihilator A (P ⧸ Submodule.span A (Set.range p)) := by
  let W := Submodule.span A (Set.range p)
  have hW (v : P) (hv : v ∈ W) : σ g v ∈ W := by
    change v ∈ Submodule.span A (Set.range p) at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      rw [hp i g, ← algebraMap_smul A]
      exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
    | zero => simp
    | add _ _ _ _ hx hy => exact (map_add (σ g) ..).symm ▸ W.add_mem hx hy
    | smul c v _ hv => exact (hσ g c v).symm ▸ W.smul_mem _ hv
  change x ∈ Module.annihilator A (P ⧸ W) at hx
  change ρ g x ∈ Module.annihilator A (P ⧸ W)
  rw [Submodule.annihilator_quotient, Submodule.mem_colon] at hx ⊢
  intro v _
  have hcancel : σ g (σ g⁻¹ v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  simpa only [hσ, hcancel] using hW _ (hx _ (Set.mem_univ (σ g⁻¹ v)))

/-- A finite projective module of rank `r` at every prime admits an eigenbasis after
inverting an invariant element outside any given maximal ideal of the fixed subalgebra.
The complex-linear group action is semilinear over `A` through `ρ`. -/
theorem exists_eigenframe [Module.Finite A P] [Module.Projective A P]
    (ρ : rootsOfUnity (N : ℕ) ℂ →* (A ≃ₐ[ℂ] A))
    (σ : Representation ℂ (rootsOfUnity (N : ℕ) ℂ) P)
    (hσ : ∀ g (x : A) (v : P), σ g (x • v) = ρ g x • σ g v)
    {r : ℕ} (hr : ∀ n : PrimeSpectrum A, Module.rankAtStalk P n = r)
    (m : Ideal (fixedSubalgebra ρ)) [m.IsMaximal] :
    ∃ f : fixedSubalgebra ρ, f ∉ m ∧
      ∃ (a : Fin r → ℤ) (p : Fin r → P), (∀ i, HasCyclicWeight σ (p i) (a i)) ∧
        ∃ b : Module.Basis (Fin r) (Localization.Away (f : A)) (LocalizedModule.Away (f : A) P),
          ∀ i, b i = LocalizedModule.mkLinearMap (Submonoid.powers (f : A)) P (p i) := by
  obtain ⟨n, _, _⟩ := exists_maximal_liesOver_fixed ρ m
  obtain ⟨a, p, hp, b, hb⟩ := exists_eigenbasis_fiber (σ := σ) n (hr ⟨n, inferInstance⟩)
  let I := Module.annihilator A (P ⧸ Submodule.span A (Set.range p))
  have hSpan : Submodule.span n.ResidueField
      (Set.range (TensorProduct.mk A n.ResidueField P 1 ∘ p)) = ⊤ := by
    have heq : TensorProduct.mk A n.ResidueField P 1 ∘ p = ⇑b := funext fun i => (hb i).symm
    rw [heq, b.span_eq]
  have hnI : ¬ I ≤ n := annihilator_not_le_of_fiber_span n p hSpan
  obtain ⟨f, hfm, hfI⟩ := exists_fixed_mem_ideal ρ m n I
    (fun g _ hx => eigenvector_span_annihilator_stable ρ hσ hp g hx) hnI
  exact ⟨f, hfm, a, p, hp, exists_basis_away_of_annihilator p (f : A) hfI hr⟩

end Fibers

end MotivicDuality.Section2
