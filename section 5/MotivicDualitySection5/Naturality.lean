import MotivicDualitySection5.Boundaries

/-!
# Maps of pairs (Proposition 5.2)

The normalized boundary commutes with proper pushforward and with open restriction. Both statements follow from the same compatibilities of
the refined involution and from base change; no hypothesis from the literature is used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MotivicDuality.Section5

open MotivicDuality.Section2 MotivicDuality.Section3 MotivicDuality.Section4
open Classical AlgebraicGeometry CategoryTheory
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Hm

namespace OpenClosedPair.Map

variable {X U S X' U' S' : Object} {T' : OpenClosedPair X' U' S'} {T : OpenClosedPair X U S} (m : Map T' T)

/-! ### Proper maps -/

/-- The restriction of a proper map to the open parts is proper. -/
instance isProper_pU [IsProper m.p.hom] : IsProper m.pU.hom := by
  let L : U'.scheme ⟶ Limits.pullback m.p.hom T.j.hom := Limits.pullback.lift T'.j.hom m.pU.hom m.comm_j
  have h1 : L ≫ Limits.pullback.fst m.p.hom T.j.hom = T'.j.hom := Limits.pullback.lift_fst ..
  have h2 : L ≫ Limits.pullback.snd m.p.hom T.j.hom = m.pU.hom := Limits.pullback.lift_snd ..
  have : IsOpenImmersion (L ≫ Limits.pullback.fst m.p.hom T.j.hom) := by rw [h1]; infer_instance
  have : IsOpenImmersion L := IsOpenImmersion.of_comp L (Limits.pullback.fst m.p.hom T.j.hom)
  have : Surjective L := ⟨fun z => by
    have hz : Limits.pullback.fst m.p.hom T.j.hom z ∈ Set.range T'.j.hom := by
      rw [m.range_j']
      exact ⟨Limits.pullback.snd m.p.hom T.j.hom z,
        (congrArg (fun f : Limits.pullback m.p.hom T.j.hom ⟶ X.scheme => f z) (Limits.pullback.condition (f := m.p.hom) (g := T.j.hom))).symm⟩
    obtain ⟨y, hy⟩ := hz
    refine ⟨y, (Limits.pullback.fst m.p.hom T.j.hom).isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun f : U'.scheme ⟶ X'.scheme => f y) h1).trans hy⟩
  have : IsIso L := (isIso_iff_isOpenImmersion_and_surjective L).mpr ⟨inferInstance, inferInstance⟩
  rw [← h2]
  infer_instance

/-- The restriction of a proper map to the closed parts is proper. -/
instance isProper_pS [IsProper m.p.hom] : IsProper m.pS.hom := by
  have : IsProper (m.pS.hom ≫ T.i.hom) := by rw [← m.comm_i]; infer_instance
  exact MorphismProperty.of_postcomp @IsProper (W' := @IsSeparated) m.pS.hom T.i.hom inferInstance this

theorem map_push_push_j (z : MS U') : RefinedModule.map (RS.push m.p) (RefinedModule.map (L := Lunit) (RS.push T'.j) z) =
    RefinedModule.map (RS.push T.j) (RefinedModule.map (RS.push m.pU) z) := by
  ext
  · exact m.push_push_j _
  · exact m.push_push_j _

theorem map_restrict_i_push (z : MS X') : RefinedModule.map (RS.restrict T.i) (RefinedModule.map (L := Lunit) (RS.push m.p) z) =
    RefinedModule.map (RS.push m.pS) (RefinedModule.map (RS.restrict T'.i) z) := by
  ext
  · exact m.restrict_i_push _
  · exact m.restrict_i_push _

/-- `j_*^F (p_U)_! = p_! j'_*^F` for a proper map of pairs. -/
theorem jStarF_push [IsProper m.p.hom] (z : MS U') :
    T.jStarF (RefinedModule.map (RS.push m.pU) z) = RefinedModule.map (RS.push m.p) (T'.jStarF z) := by
  rw [jStarF_apply, jStarF_apply, FS_push T'.trivial_U T.trivial_U, ← map_push_push_j, FS_push T'.trivial T.trivial]

/-- `Λ_F (p_U)_! = (p_S)_! Λ'_F` for a proper map of pairs. -/
theorem boundaryF_push [IsProper m.p.hom] (z : MS U') :
    T.boundaryF (RefinedModule.map (RS.push m.pU) z) = RefinedModule.map (RS.push m.pS) (T'.boundaryF z) := by
  rw [boundaryF_apply, jStarF_push, map_restrict_i_push, boundaryF_apply]

/-- Proposition 5.2 for a proper map: `(p_S)_! ∂' = ∂ (p_U)_!`. -/
theorem boundary_push [IsProper m.p.hom] (x : RS U') : RS.push m.pS (T'.boundary x) = T.boundary (RS.push m.pU x) := by
  rw [boundary_apply, boundary_apply, ← RefinedModule.map_of, boundaryF_push, RefinedModule.map_im]

/-! ### Open immersions -/

theorem map_restrict_push_j [IsImmersion m.p.hom] (z : MS U) :
    RefinedModule.map (RS.restrict m.p) (RefinedModule.map (L := Lunit) (RS.push T.j) z) =
      RefinedModule.map (RS.push T'.j) (RefinedModule.map (RS.restrict m.pU) z) := by
  ext
  · exact m.restrict_push_j _
  · exact m.restrict_push_j _

theorem map_restrict_restrict_i [IsImmersion m.p.hom] (z : MS X) :
    RefinedModule.map (RS.restrict m.pS) (RefinedModule.map (L := Lunit) (RS.restrict T.i) z) =
      RefinedModule.map (RS.restrict T'.i) (RefinedModule.map (RS.restrict m.p) z) := by
  ext
  · exact m.restrict_restrict_i _
  · exact m.restrict_restrict_i _

/-- `v^* j_*^F = j'_*^F (v_U)^*` for an open immersion of pairs. -/
theorem restrict_jStarF [IsOpenImmersion m.p.hom] (z : MS U) :
    RefinedModule.map (RS.restrict m.p) (T.jStarF z) = T'.jStarF (RefinedModule.map (RS.restrict m.pU) z) := by
  rw [jStarF_apply, jStarF_apply, FS_restrict T.trivial_U T'.trivial_U, ← map_restrict_push_j, FS_restrict T.trivial T'.trivial]

/-- `(v_S)^* Λ_F = Λ'_F (v_U)^*` for an open immersion of pairs. -/
theorem restrict_boundaryF [IsOpenImmersion m.p.hom] (z : MS U) :
    RefinedModule.map (RS.restrict m.pS) (T.boundaryF z) = T'.boundaryF (RefinedModule.map (RS.restrict m.pU) z) := by
  rw [boundaryF_apply, map_restrict_restrict_i, restrict_jStarF, boundaryF_apply]

/-- Proposition 5.2 for an open immersion: `(v_S)^* ∂ = ∂' (v_U)^*`. -/
theorem restrict_boundary [IsOpenImmersion m.p.hom] (x : RS U) :
    RS.restrict m.pS (T.boundary x) = T'.boundary (RS.restrict m.pU x) := by
  rw [boundary_apply, boundary_apply, ← RefinedModule.map_of, ← restrict_boundaryF, RefinedModule.map_im]

end OpenClosedPair.Map

end MotivicDuality.Section5
