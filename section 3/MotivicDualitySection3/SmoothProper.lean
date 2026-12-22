import MotivicDualitySection2.Localized
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Smooth sources proper over the base

The objects over a base whose source is smooth of pure dimension and proper over the base.
-/

set_option autoImplicit false

namespace MotivicDuality.Section2

open AlgebraicGeometry DiamondIntegral.Section5.EquivariantVariety

/-- The source is smooth of pure dimension `n` and proper over the base. -/
structure Rel.IsSmoothProper {B : Object} (n : ℕ) (X : Rel B) : Prop where
  /-- The source is smooth of pure dimension `n`. -/
  smooth : SmoothOfRelativeDimension n X.source.toC
  /-- The structure map is proper. -/
  proper : IsProper X.map.hom

end MotivicDuality.Section2
