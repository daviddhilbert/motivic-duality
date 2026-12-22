import MotivicDualitySection3.Literature
import MotivicDualitySection4.CoefficientAlgebra

/-!
# Literature used in Section 4

Section 4 adds no literature hypothesis. It uses the one of Section 3, `EquivariantCompactification`: smooth equivariant
compactifications relative to a base with trivial action. As for the duality map, it is used only through the generation of the
relative Grothendieck group by smooth sources proper over the base. The statements that depend on it are

* the involutivity of `F` on the coefficient algebra and of `F_S` on `𝓜_S` (Proposition 4.2);
* the first identity of (4.16), `e_b (F_S α) = α`, which rests on (3.8);
* the uniqueness of the map with the normalization (4.13).

Proposition 4.1, the construction of `F_S`, (4.12)–(4.15), the second identity of (4.16), the compatibility with proper pushforward,
open restriction and external products, and the identity `e_g F_S = D_S e_g` do not use it.

The text compares the coefficient algebra with the logarithmic Grothendieck ring of varieties, and `F` with two involutions of that
ring. These are remarks on the literature. They are not used, and they are not formalized. The algebra
is defined as the free module on `1, P` with `P ^ 2 = -c P`, and `CoeffAlg.adjoinRootEquiv` identifies it with the quotient (4.1).
-/
