import MotivicDualitySection3.SmoothProper

/-!
# Literature used in Section 3

One published result is assumed as a named hypothesis: the existence of smooth equivariant compactifications relative to a base with
trivial action, `EquivariantCompactification`. It is used only through the generation of the relative Grothendieck group by smooth
sources proper over the base (`closure_smoothProper`), hence in the involutivity and the uniqueness of Theorem 3.3 and in (3.8). The
duality map itself, its functorialities and its normalization (3.6) do not use it, and no comparison of two compactifications and no
weak factorization is used anywhere.

Bittner's own construction of the relative duality is not formalized. The identification of `D_S` with it is through the properties that
characterize `D_S` (`theorem_3_3_unique`).

Everything else that the text of Section 3 cites is proved in the dependencies or in this library: descent of points and the
convention for the action (`TwistedPoints` of Section 2 and `Frames`), the valuative criterion (Mathlib), local triviality of descended
affine bundles (replaced by the relation for products with linear representations, `TwistedSet.cls_pullback_linear`).
-/

set_option autoImplicit false

namespace MotivicDuality.Section3

open MotivicDuality.Section2
open AlgebraicGeometry DiamondIntegral.Section5.EquivariantVariety

/-- **Literature input**: smooth equivariant compactifications relative to a base with trivial action.

A smooth variety `Y` of pure dimension `n`, with a good action of a finite group `G` of roots of unity and an invariant morphism to `B`,
is a dense invariant open subvariety of a smooth variety `W` of pure dimension `n`, with a good action of the same group, proper
over `B`.

Sources:
* A. Grothendieck, *SGA 1*, Exposé V, §1: a finite group acting so that each orbit lies in an affine open subset has a quotient, and the
  quotient map is finite;
* B. Conrad, *Deligne's notes on Nagata compactifications*, J. Ramanujan Math. Soc. 22 (2007): a separated scheme of finite type over
  `B` is a dense open subscheme of a proper `B`-scheme;
* functorial resolution of singularities in characteristic zero: H. Hironaka, Ann. of Math. 79 (1964); E. Bierstone and P. Milman,
  *Canonical desingularization in characteristic zero*, Invent. Math. 128 (1997); O. Villamayor, *Patching local
  uniformizations*, Ann. Sci. ÉNS 25 (1992), with the lifting of group actions; J. Kollár, *Lectures on resolution of
  singularities*, Chapter 3. The resolution is projective, commutes with automorphisms, and is an isomorphism over the smooth locus.

How the statement follows. The action is good, so the quotient `Y / G` exists, is separated of finite type, and maps to `B`. Choose a
reduced compactification `Z` of `Y / G` over `B`, and let `W₀` be the normalization of `Z` in `Y`. It is finite over `Z`, since varieties
over `ℂ` are excellent; it contains `Y` as a dense open subvariety, because `Y` is normal and finite over `Y / G`; and `G` acts on it
over `Z`. The inverse images of the affine open subsets of `Z` are affine and invariant, so the action is good. The functorial
resolution `W` of `W₀` carries the action, is proper over `B`, and contains `Y`. Over an invariant affine open subset of `W₀` it is
quasi-projective, so each orbit lies in an affine open subset, and the action is good. Since `Y` is dense and of pure dimension `n`, so
is `W`. -/
structure EquivariantCompactification : Prop where
  /-- Existence of the compactification. -/
  exists_compactification : ∀ (B : Object), TrivialAction B → ∀ (n : ℕ) (Y : Rel B),
    SmoothOfRelativeDimension n Y.source.toC →
    ∃ (W : Rel B) (j : Morphism Y.source W.source), W.IsSmoothProper n ∧ IsOpenImmersion j.hom ∧
      Dense (Set.range j.hom) ∧ W.map.comp j = Y.map

end MotivicDuality.Section3
