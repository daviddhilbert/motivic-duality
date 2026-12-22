import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# The conormal module of an ideal

For an ideal `I` of `A` the conormal module is `I / I ^ 2`, a module over `A / I`. It is functorial, and compatible with localization of `A`.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicDuality.Section6

variable {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A'']

/-- The map of conormal modules of a ring homomorphism `φ` with `φ I ⊆ I'`, linear over `A / I → A' / I'`. -/
def conormalMap (φ : A →+* A') (I : Ideal A) (I' : Ideal A') (h : I ≤ I'.comap φ) : I.Cotangent →ₛₗ[Ideal.quotientMap I' φ h] I'.Cotangent := by
  let φℤ := φ.toIntAlgHom
  have hℤ : I ≤ I'.comap φℤ := h
  refine { (Ideal.mapCotangent I I' φℤ hℤ).toAddMonoidHom with map_smul' := ?_ }
  intro r x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨x, rfl⟩ := I.toCotangent_surjective x
  change Ideal.mapCotangent I I' φℤ hℤ (a • I.toCotangent x) =
    φℤ a • Ideal.mapCotangent I I' φℤ hℤ (I.toCotangent x)
  rw [← I.toCotangent.map_smul, Ideal.mapCotangent_toCotangent,
    Ideal.mapCotangent_toCotangent, ← I'.toCotangent.map_smul]
  exact congrArg I'.toCotangent (Subtype.ext (φℤ.map_mul a (x : A)))

theorem conormalMap_toCotangent (φ : A →+* A') (I : Ideal A) (I' : Ideal A') (h : I ≤ I'.comap φ) (x : I) :
    conormalMap φ I I' h (I.toCotangent x) = I'.toCotangent ⟨φ x, h x.2⟩ := rfl

theorem conormalMap_id (I : Ideal A) (h : I ≤ I.comap (RingHom.id A)) (x : I.Cotangent) : conormalMap (RingHom.id A) I I h x = x := by
  obtain ⟨x, rfl⟩ := I.toCotangent_surjective x
  rw [conormalMap_toCotangent]
  rfl

theorem conormalMap_comp (φ : A →+* A') (ψ : A' →+* A'') (I : Ideal A) (I' : Ideal A') (I'' : Ideal A'') (h : I ≤ I'.comap φ) (h' : I' ≤ I''.comap ψ)
    (h'' : I ≤ I''.comap (ψ.comp φ)) (x : I.Cotangent) : conormalMap (ψ.comp φ) I I'' h'' x = conormalMap ψ I' I'' h' (conormalMap φ I I' h x) := by
  obtain ⟨x, rfl⟩ := I.toCotangent_surjective x
  rw [conormalMap_toCotangent, conormalMap_toCotangent, conormalMap_toCotangent]
  rfl

/-- The quotient of a localization at `f` by the extended ideal is the localization of the quotient. -/
theorem quotientMap_isLocalization (φ : A →+* A') (f : A) (hφ : @IsLocalization.Away A _ f A' _ φ.toAlgebra) (I : Ideal A) (I' : Ideal A')
    (hI : I' = I.map φ) (h : I ≤ I'.comap φ) :
    @IsLocalization.Away (A ⧸ I) _ (Ideal.Quotient.mk I f) (A' ⧸ I') _ (Ideal.quotientMap I' φ h).toAlgebra := by
  let sourceAlgebra := φ.toAlgebra
  let sourceLocalization := hφ
  let quotientAlgebra := (Ideal.quotientMap I' φ h).toAlgebra
  change IsLocalization (Submonoid.powers (Ideal.Quotient.mk I f)) (A' ⧸ I')
  rw [← Submonoid.map_powers (Ideal.Quotient.mk I) f]
  refine IsLocalization.of_surjective (Submonoid.powers f) A'
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective (Ideal.Quotient.mk I') Ideal.Quotient.mk_surjective ?_ ?_
  · exact (Ideal.quotientMap_comp_mk h).symm
  · rw [Ideal.mk_ker, Ideal.mk_ker, hI]
    exact le_rfl

/-- For a localization at `f`, every element of the conormal module of the extended ideal has a multiple by a power of `f` that comes from `I / I ^ 2`. -/
theorem conormalMap_exists_smul (φ : A →+* A') (f : A) (hφ : @IsLocalization.Away A _ f A' _ φ.toAlgebra) (I : Ideal A) (I' : Ideal A')
    (hI : I' = I.map φ) (h : I ≤ I'.comap φ) (y : I'.Cotangent) :
    ∃ (x : I.Cotangent) (k : ℕ), (Ideal.quotientMap I' φ h (Ideal.Quotient.mk I f)) ^ k • y = conormalMap φ I I' h x := by
  let sourceAlgebra : Algebra A A' := φ.toAlgebra
  let sourceLocalization : IsLocalization.Away f A' := hφ
  obtain ⟨b, rfl⟩ := I'.toCotangent_surjective y
  have hb : (b : A') ∈ I.map (algebraMap A A') := hI ▸ b.2
  obtain ⟨⟨a, ⟨s, hs⟩⟩, ha⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) A').mp hb
  obtain ⟨k, rfl⟩ := hs
  change (b : A') * φ (f ^ k) = φ a at ha
  refine ⟨I.toCotangent a, k, ?_⟩
  rw [conormalMap_toCotangent, Ideal.quotientMap_mk, ← map_pow]
  change φ f ^ k • I'.toCotangent b = _
  rw [← I'.toCotangent.map_smul]
  apply congrArg I'.toCotangent
  apply Subtype.ext
  change φ f ^ k * (b : A') = φ a
  simpa only [map_pow, mul_comm] using ha

/-- For a localization at `f`, an element of `I / I ^ 2` that maps to zero is annihilated by a power of `f`. -/
theorem conormalMap_eq_zero (φ : A →+* A') (f : A) (hφ : @IsLocalization.Away A _ f A' _ φ.toAlgebra) (I : Ideal A) (I' : Ideal A')
    (hI : I' = I.map φ) (h : I ≤ I'.comap φ) (x : I.Cotangent) (hx : conormalMap φ I I' h x = 0) :
    ∃ k : ℕ, (Ideal.Quotient.mk I f) ^ k • x = 0 := by
  let sourceAlgebra : Algebra A A' := φ.toAlgebra
  let sourceLocalization : IsLocalization.Away f A' := hφ
  obtain ⟨a, rfl⟩ := I.toCotangent_surjective x
  rw [conormalMap_toCotangent, Ideal.toCotangent_eq_zero] at hx
  have ha : algebraMap A A' (a : A) ∈ (I ^ 2).map (algebraMap A A') := by
    change φ (a : A) ∈ (I ^ 2).map φ
    rwa [Ideal.map_pow, ← hI]
  obtain ⟨s, hs, hsa⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers f) A' (I ^ 2) (a : A)).mp ha
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff s f).mp hs
  refine ⟨k, ?_⟩
  rw [← map_pow]
  change algebraMap A (A ⧸ I) (f ^ k) • I.toCotangent a = 0
  rw [algebraMap_smul, ← I.toCotangent.map_smul, Ideal.toCotangent_eq_zero]
  exact hsa

end MotivicDuality.Section6
