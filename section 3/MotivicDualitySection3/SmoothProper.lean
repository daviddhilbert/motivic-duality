import MotivicDualitySection2.Localized
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Smooth sources proper over the base

The classes of smooth pure-dimensional sources proper over the base, and the one geometric input of
the paper: the existence of smooth equivariant compactifications.
-/

set_option autoImplicit false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2

open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety

end MotivicDuality.Section3

namespace MotivicDuality.Section2

open AlgebraicGeometry DiamondIntegral.Section5.EquivariantVariety

/-- The source is smooth of pure dimension `n` and proper over the base. -/
structure Rel.IsSmoothProper {B : Object} (n : ℕ) (X : Rel B) : Prop where
  /-- The source is smooth of pure dimension `n`. -/
  smooth : SmoothOfRelativeDimension n X.source.toC
  /-- The structure map is proper. -/
  proper : IsProper X.map.hom

end MotivicDuality.Section2

namespace MotivicDuality.Section3

open MotivicDuality.Section2
open AlgebraicGeometry DiamondIntegral.Section5.EquivariantVariety

/-- **Literature input**: smooth equivariant compactifications relative to a base with trivial action.

A smooth variety `Y` of pure dimension `n` with a good action of a finite group of roots of unity and an
invariant morphism to `B` is a dense invariant open subvariety of a smooth variety of pure
dimension `n`, with a good action of the same group, proper over `B`.

Sources: Nagata's compactification theorem (Conrad, *Deligne's notes on Nagata compactifications*), applied to
the quotient of `Y` and followed by normalization in `Y`; and functorial resolution of
singularities in characteristic zero (Hironaka; Bierstone and Milman, *Canonical desingularization in
characteristic zero*; Villamayor), which is an isomorphism over the smooth locus. -/
structure EquivariantCompactification : Prop where
  /-- Existence of the compactification. -/
  exists_compactification : ∀ (B : Object), TrivialAction B → ∀ (n : ℕ) (Y : Rel B),
    SmoothOfRelativeDimension n Y.source.toC →
    ∃ (W : Rel B) (j : Morphism Y.source W.source), W.IsSmoothProper n ∧ IsOpenImmersion j.hom ∧
      Dense (Set.range j.hom) ∧ W.map.comp j = Y.map

end MotivicDuality.Section3
