import MotivicDualitySection6.GeometricBoundary

/-!
# The class of an ambient pair

For `X` smooth of pure dimension `d` and any reduced closed subvariety `S ⊂ X`, the class `α_{X,S} = ∂ [id_{X ∖ S}]` of (6.5) lies in `G_{d-1}(S)`, and `D_S α = 𝕃 ^ (1 - d) α`.
No smoothness, divisorial condition or constant codimension is assumed for `S`. A finite étale cover of `X ∖ S`, with any compatible action, and more generally a proper
family over `X ∖ S` with smooth total space, give further classes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section6

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4 MotivicDuality.Section5
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

variable {X U S : Object}

/-- The identity of a variety, as a source over it. -/
abbrev idRel (B : Object) : Rel B := ⟨B, Morphism.id B⟩

/-- The identity of a smooth variety is a smooth proper source. -/
theorem idRel_isSmoothProper {B : Object} {d : ℕ} (hB : SmoothOfRelativeDimension d B.toC) : (idRel B).IsSmoothProper d where
  smooth := hB
  proper := inferInstanceAs (IsProper (𝟙 B.scheme))

/-- The open part of a pair on a smooth variety is smooth of the same dimension. -/
theorem smooth_openPart (T : OpenClosedPair X U S) {d : ℕ} (hX : SmoothOfRelativeDimension d X.toC) : SmoothOfRelativeDimension d U.toC := by
  rw [← T.j.overC, ← Nat.zero_add d]
  exact inferInstance

/-- The class `α_{X,S} = ∂ [id_{X ∖ S}]` of (6.5). -/
noncomputable def ambientBoundary (T : OpenClosedPair X U S) : RS S := T.boundary (RS.cls (idRel U))

/-- A smooth proper source over the open part has its boundary in `E_{n-1}(S)`. -/
theorem relDuality_boundary_smoothProper (hC : EquivariantCompactification) (T : OpenClosedPair X U S) {n : ℕ} {Y : Rel U} (hY : Y.IsSmoothProper n) :
    relDuality T.trivial_S (T.boundary (RS.cls Y)) = (↑(Lunit ^ (1 - n : ℤ)) : Rloc) • T.boundary (RS.cls Y) := by
  have h := geom_le_eigen T.trivial_S _ (boundary_mem_geom hC T (cls_mem_geom hY))
  rwa [mem_eigen, neg_sub] at h

/-- `α_{X,S}` lies in `G_{d-1}(S)`, for every reduced closed subvariety `S` of a smooth variety `X` of pure dimension `d`. -/
theorem ambientBoundary_mem_geom (hC : EquivariantCompactification) (T : OpenClosedPair X U S) {d : ℕ} (hX : SmoothOfRelativeDimension d X.toC) :
    ambientBoundary T ∈ geom S (d - 1) :=
  boundary_mem_geom hC T (cls_mem_geom (idRel_isSmoothProper (smooth_openPart T hX)))

/-- `D_S α_{X,S} = 𝕃 ^ (1 - d) α_{X,S}`. -/
theorem relDuality_ambientBoundary (hC : EquivariantCompactification) (T : OpenClosedPair X U S) {d : ℕ} (hX : SmoothOfRelativeDimension d X.toC) :
    relDuality T.trivial_S (ambientBoundary T) = (↑(Lunit ^ (1 - d : ℤ)) : Rloc) • ambientBoundary T :=
  relDuality_boundary_smoothProper hC T (idRel_isSmoothProper (smooth_openPart T hX))

/-- Let `X` be smooth of pure dimension `d`. The total space of a proper and smooth family of relative dimension `e` over the open part is a smooth proper source of dimension `d + e`. The
action on the total space is any compatible one. -/
theorem family_isSmoothProper (T : OpenClosedPair X U S) {d e : ℕ} (hX : SmoothOfRelativeDimension d X.toC) {Y : Rel U}
    (hY : SmoothOfRelativeDimension e Y.map.hom) (hp : IsProper Y.map.hom) : Y.IsSmoothProper (d + e) where
  smooth := by
    have := smooth_openPart T hX
    rw [← Y.map.overC, Nat.add_comm d e]
    exact inferInstance
  proper := hp

/-- Let `X` be smooth of pure dimension `d`. A finite étale cover of the open part, with any compatible action, is a smooth proper source of dimension `d`. -/
theorem etaleCover_isSmoothProper (T : OpenClosedPair X U S) {d : ℕ} (hX : SmoothOfRelativeDimension d X.toC) {Y : Rel U}
    (hY : Etale Y.map.hom) (hf : IsFinite Y.map.hom) : Y.IsSmoothProper d :=
  family_isSmoothProper (e := 0) T hX inferInstance inferInstance

/-- Every finite étale cover of `X ∖ S`, with any compatible action, has its boundary in `G_{d-1}(S)`. -/
theorem etaleCover_boundary_mem_geom (hC : EquivariantCompactification) (T : OpenClosedPair X U S) {d : ℕ} (hX : SmoothOfRelativeDimension d X.toC) {Y : Rel U}
    (hY : Etale Y.map.hom) (hf : IsFinite Y.map.hom) : T.boundary (RS.cls Y) ∈ geom S (d - 1) :=
  boundary_mem_geom hC T (cls_mem_geom (etaleCover_isSmoothProper T hX hY hf))

/-- Its boundary satisfies the equation with the same exponent as `α_{X,S}`. -/
theorem relDuality_etaleCover_boundary (hC : EquivariantCompactification) (T : OpenClosedPair X U S) {d : ℕ} (hX : SmoothOfRelativeDimension d X.toC) {Y : Rel U}
    (hY : Etale Y.map.hom) (hf : IsFinite Y.map.hom) :
    relDuality T.trivial_S (T.boundary (RS.cls Y)) = (↑(Lunit ^ (1 - d : ℤ)) : Rloc) • T.boundary (RS.cls Y) :=
  relDuality_boundary_smoothProper hC T (etaleCover_isSmoothProper T hX hY hf)

/-- A proper smooth family of relative dimension `e` over `X ∖ S` has its boundary in `G_{d+e-1}(S)`. -/
theorem family_boundary_mem_geom (hC : EquivariantCompactification) (T : OpenClosedPair X U S) {d e : ℕ} (hX : SmoothOfRelativeDimension d X.toC) {Y : Rel U}
    (hY : SmoothOfRelativeDimension e Y.map.hom) (hp : IsProper Y.map.hom) : T.boundary (RS.cls Y) ∈ geom S (d + e - 1) := by
  have h := boundary_mem_geom hC T (cls_mem_geom (family_isSmoothProper T hX hY hp))
  rwa [Nat.cast_add] at h

end MotivicDuality.Section6
