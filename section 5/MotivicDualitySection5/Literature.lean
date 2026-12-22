import MotivicDualitySection4.Literature
import MotivicDualitySection5.Boundaries

/-!
# Literature used in Section 5

Section 5 adds no literature hypothesis. It uses the one of Section 3, `EquivariantCompactification`: smooth equivariant
compactifications relative to a base with trivial action. It enters through Theorem 3.3, that is, through the involutivity of `D` and `D_S`, and through
Proposition 4.2, that is, through the involutivity of `F` and `F_S` and the first identity of (4.16). The statements that depend on it are

* the linearity of `j_*^F` and `Λ_F` over the coefficient algebra, and that of `∂` over `R`;
* `j^* j_*^F = id`, (5.3), the exchange identities and Lemma 5.1;
* the vanishing of the bounded evaluation of `Λ_F` on `R_U`, hence (5.5), Theorem 1.2, (5.6) and (5.7), and the formula for `∂` after
  `1 - 𝕃` is inverted;
* the corresponding statements for the ordinary operations `j_*` and `i^* j_*`: their linearity over `R`, the exchange of `j_!` and `j_*` by duality,
  `i_! i^* j_* = j_* - j_!`, and the rule for the dual of `i^* j_*`;
* the exchange of `v^*` and `v^! = D v^* D` by duality.

The following do not use it: the construction and the uniqueness of open-closed pairs, their inverse images, scissors and base change; the
definitions of `j_*^F`, `Λ_F` and `∂` (as additive maps); `F_X i_! = i_! F_S`; (5.4); the geometric specializations `e_g j_*^F = j_* e_g` and
`e_g Λ_F = i^* j_* e_g`; Proposition 5.2; the computation of the basic puncture; and the formula `OpenClosedPair.boundary_restrict` for `∂ (j^* x)`, when `x` is a class on `X`
with `F_X x = a ^ n x` and `i^* x` is a combination of classes `z` with `F_S z = a ^ r z`, `r ≤ n`.

The text attributes the operations `j_*`, `i^* j_*` and their formal properties to Bittner. They are proved here, and no result is quoted.
-/
