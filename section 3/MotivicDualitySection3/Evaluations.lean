import MotivicDualitySection3.Relabelling
import MotivicDualitySection2.BaseWeighted

/-!
# (3.3) and (3.4) for the evaluations

The bounded volume and every weighted volume of the relative twist commute with proper pushforward and with open restriction. For the
geometric volume see `relDuality_push` and `relDuality_restrict`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section3

open MotivicDuality.Section2 MotivicDuality.Section2.Labelled
open AlgebraicGeometry
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety DiamondIntegral.Section8.Hm
open scoped TensorProduct

variable {S T V : Object} (hS : TrivialAction S) (c : ResidueChart S) (x : K0 S)

theorem volB_relTwist_push (hT : TrivialAction T) (g : Morphism S T) [IsProper g.hom] (d : ResidueChart T) :
    volB d (relTwist hT d (K0.push g x)) = K0.push g (volB c (relTwist hS c x)) := by
  rw [relTwist_push hS hT g c d]
  exact DFunLike.congr_fun (volB_relabel g c d) _

theorem volB_relTwist_restrict (hV : TrivialAction V) (i : Morphism V S) [IsOpenImmersion i.hom] :
    volB (c.restrict i hV) (relTwist hV (c.restrict i hV) (K0.restrict i x)) = K0.restrict i (volB c (relTwist hS c x)) := by
  rw [relTwist_restrict hS hV i c]
  exact DFunLike.congr_fun (volB_restrictLabel i c hV) _

variable {C : Type*} [CommRing C] [Algebra Rloc C] [Module.Free Rloc C] (W : GammaWeight C)

theorem volW_relTwist_push (hT : TrivialAction T) (g : Morphism S T) [IsProper g.hom] (d : ResidueChart T) :
    volW W d (relTwist hT d (K0.push g x)) = LinearMap.lTensor C (RS.push g) (volW W c (relTwist hS c x)) := by
  rw [relTwist_push hS hT g c d]
  exact DFunLike.congr_fun (volW_relabel W g c d) _

theorem volW_relTwist_restrict (hV : TrivialAction V) (i : Morphism V S) [IsOpenImmersion i.hom] :
    volW W (c.restrict i hV) (relTwist hV (c.restrict i hV) (K0.restrict i x)) =
      LinearMap.lTensor C (RS.restrict i) (volW W c (relTwist hS c x)) := by
  rw [relTwist_restrict hS hV i c]
  exact DFunLike.congr_fun (volW_restrictLabel i c hV W) _

end MotivicDuality.Section3
