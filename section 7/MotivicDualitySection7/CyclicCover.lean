import MotivicDualitySection7.Reduction
import MotivicDualitySection7.KummerCover
import MotivicDualitySection2.NearbyComparison

/-!
# The cyclic cover `U_m` of the complement of the zero fibre (7.1), (7.2)

Let `X` be smooth of pure dimension `d` with trivial action and `f` a regular function on `X`; put `S = f⁻¹(0)` (reduced) and `U = X ∖ S`.
For `m ≥ 1` the cover `U_m = {(x, z) ∈ U × 𝔾_m : z^m = f(x)}` carries the inverse deck action `ζ·(x, z) = (x, ζ⁻¹ z)`. It is finite étale over
`U` (whatever the critical points of `f` on `U`), so its source is smooth of pure dimension `d` and proper over `U`, and `F_U β_m = a^d β_m`
for `β_m = [U_m → U]`. The part over `S` of the twist `T_X (j_! β_m)` is the cyclic tube `C_m` of (7.3).

The nearby class `ψ_f` is the bounded volume over `S` of the nearby tube `A_f`; by Proposition 2.3 it is the class defined by the limit of the
arc zeta series.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section7

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5 MotivicDuality.Section6
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

variable {X : Object} (hX : TrivialAction X) (f : Γ(X.scheme, ⊤))

/-- The pair `(X, U, S)` with `S = f⁻¹(0)` reduced and `U` its complement. -/
abbrev nearbyPair := OpenClosedPair.ofClosed hX (nearbyZeroInclusion hX f)

/-- The complement `U = X ∖ f⁻¹(0)`. -/
abbrev nearbyOpen : Object :=
  subsetObject X (Set.range (nearbyZeroInclusion hX f).hom)ᶜ
    (nearbyZeroInclusion hX f).hom.isClosedEmbedding.isClosed_range.isOpen_compl.isLocallyClosed (hX.invariant _)

/-- `f` is a unit on `U`. -/
theorem nearbyUnit : IsUnit ((nearbyPair hX f).j.hom.appTop f) :=
  kummerOpen_isUnit (nearbyPair hX f) f (nearbyZeroInclusion_range hX f)

/-- (7.1): the cyclic cover `U_m → U`, with the inverse deck action. -/
def cyclicCover (m : ℕ+) : Object :=
  kummerCover (nearbyPair hX f).trivial_U ((nearbyPair hX f).j.hom.appTop f) (nearbyUnit hX f) m

/-- The projection `U_m → U`. -/
def cyclicMap (m : ℕ+) : Morphism (cyclicCover hX f m) (nearbyOpen hX f) :=
  kummerMap (nearbyPair hX f).trivial_U ((nearbyPair hX f).j.hom.appTop f) (nearbyUnit hX f) m

/-- The class `β_m = [U_m → U]`. -/
def beta (m : ℕ+) : RS (nearbyOpen hX f) := RS.cls ⟨cyclicCover hX f m, cyclicMap hX f m⟩

theorem cyclicMap_etale (m : ℕ+) : Etale (cyclicMap hX f m).hom := kummerMap_etale _ _ _ m

theorem cyclicMap_isFinite (m : ℕ+) : IsFinite (cyclicMap hX f m).hom := kummerMap_isFinite _ _ _ m

instance cyclicMap_isProper (m : ℕ+) : IsProper (cyclicMap hX f m).hom := by
  have := cyclicMap_isFinite hX f m
  infer_instance

variable {d : ℕ} [hXd : SmoothOfRelativeDimension d X.toC]

/-- (7.1): the source of the cover is smooth of pure dimension `d` and proper over `U`. -/
theorem cyclicCover_isSmoothProper (m : ℕ+) :
    (⟨cyclicCover hX f m, cyclicMap hX f m⟩ : Rel (nearbyOpen hX f)).IsSmoothProper d :=
  etaleCover_isSmoothProper (nearbyPair hX f) hXd (cyclicMap_etale hX f m) (cyclicMap_isFinite hX f m)

instance cyclicCover_smooth (m : ℕ+) : SmoothOfRelativeDimension d (cyclicCover hX f m).toC :=
  (cyclicCover_isSmoothProper hX f (d := d) m).smooth

/-- (7.2): `F_U β_m = a^d β_m`. -/
theorem eq_7_2 (m : ℕ+) :
    FS (nearbyPair hX f).trivial_U (RefinedModule.of Lunit (beta hX f m)) =
      CoeffAlg.a Lunit ^ d • RefinedModule.of Lunit (beta hX f m) :=
  FS_smoothProper _ (cyclicMap hX f m) d

/-- The cyclic tube `C_m`: the part over `S` of the twist `T_X (j_! β_m)`, as a labelled class over `S`. Its points are described in (7.3). -/
def cyclicTube (c : ResidueChart X) (m : ℕ+) : KVF (nearbyZero hX f) (c.restrict (nearbyPair hX f).i (nearbyPair hX f).trivial_S) :=
  twistOver (nearbyPair hX f) c (cyclicMap hX f m)

/-! ### The nearby class -/

/-- Some affine coordinates of `X`. -/
def stdCoords : AffineCoordinates X := Classical.choice (exists_affineCoordinates X)

/-- A residue chart of `S` adapted to them. -/
def stdNearbyChart : ResidueChart (nearbyZero hX f) :=
  (exists_nearbyResidueChart hX f (stdCoords (X := X))).choose

theorem stdNearbyChart_cover : (stdNearbyChart hX f).cover = nearbyZeroCoordinates hX f (stdCoords (X := X)) :=
  (exists_nearbyResidueChart hX f (stdCoords (X := X))).choose_spec

/-- The nearby class `ψ_f = Vol_{b,S}(A_f)`, in `R_S`. It does not depend on the coordinates and chart (`nearbyClass_eq`). -/
def nearbyClass : RS (nearbyZero hX f) :=
  RS.ofK0 _ (volB (stdNearbyChart hX f) (KVF.cls (nearbyTube hX f stdCoords (stdNearbyChart hX f) (stdNearbyChart_cover hX f))))

theorem nearbyClass_eq (a : AffineCoordinates X) (c : ResidueChart (nearbyZero hX f)) (hc : c.cover = nearbyZeroCoordinates hX f a) :
    nearbyClass hX f = RS.ofK0 _ (volB c (KVF.cls (nearbyTube hX f a c hc))) := by
  rw [nearbyClass, nearbyTube_volB_indep]

/-- The nearby class is the class `ψ_f = -lim Z_f(T)` defined by the arc zeta series (Proposition 2.3). -/
theorem nearbyClass_eq_psi (P : TubePresentation X) (hP : ∀ α i, P.b α i = 0) (g : ArcPolynomialRepresentatives P f)
    (h : ∃ v, HasLimitM Lunit (zetaCoeff hX P hP f g d) v) :
    psi hX P hP f g d h = nearbyClass hX f := by
  rw [prop23_psi hX P hP f g d stdCoords (stdNearbyChart hX f) (stdNearbyChart_cover hX f) h, nearbyClass]

/-! ### The reduction to the cyclic tube -/

/-- Proposition 7.5, (7.11) and (7.12), for a given `m`, from the value of the refined volume of the cyclic tube: if
`Vol_{log,S}(C_m) = a^d P ψ_f`, then `Λ_F β_m = P ψ_f`, `∂ β_m = ψ_f` and `Λ β_m = (1 - 𝕃) ψ_f`. -/
theorem boundaries_of_cyclicTube (c : ResidueChart X) (m : ℕ+)
    (h : volLog (c.restrict (nearbyPair hX f).i (nearbyPair hX f).trivial_S) (cyclicTube hX f c m) =
      CoeffAlg.a Lunit ^ d • CoeffAlg.P Lunit • RefinedModule.of Lunit (nearbyClass hX f)) :
    (nearbyPair hX f).boundaryF (RefinedModule.of Lunit (beta hX f m)) =
        CoeffAlg.P Lunit • RefinedModule.of Lunit (nearbyClass hX f) ∧
      (nearbyPair hX f).boundary (beta hX f m) = nearbyClass hX f ∧
      (nearbyPair hX f).ordinaryBoundary (beta hX f m) = (1 - (Lunit : Rloc)) • nearbyClass hX f :=
  boundaries_of_volLog (nearbyPair hX f) c (cyclicMap hX f m) d (nearbyClass hX f) h

/-- Theorem 1.1 and `ψ_f ∈ G_{d-1}(S)`, from the value of the refined volume of the cyclic tube for one `m`. -/
theorem theorem_1_1_of_cyclicTube (hC : EquivariantCompactification) (c : ResidueChart X) (m : ℕ+)
    (h : volLog (c.restrict (nearbyPair hX f).i (nearbyPair hX f).trivial_S) (cyclicTube hX f c m) =
      CoeffAlg.a Lunit ^ d • CoeffAlg.P Lunit • RefinedModule.of Lunit (nearbyClass hX f)) :
    relDuality (nearbyPair hX f).trivial_S (nearbyClass hX f) = (↑(Lunit ^ (1 - (d : ℤ))) : Rloc) • nearbyClass hX f ∧
      nearbyClass hX f ∈ geom (nearbyZero hX f) (d - 1) := by
  have hb := (boundaries_of_cyclicTube hX f c m h).2.1
  refine ⟨relDuality_of_volLog (nearbyPair hX f) hC c (cyclicMap hX f m) d (nearbyClass hX f) h, ?_⟩
  rw [← hb]
  exact etaleCover_boundary_mem_geom hC (nearbyPair hX f) hXd (cyclicMap_etale hX f m) (cyclicMap_isFinite hX f m)

end MotivicDuality.Section7
