import MotivicDualitySection5.BasicPuncture
import MotivicDualitySection6.Arrangements

/-!
# Smooth centers and Zariski-locally trivial fibrations

For a smooth closed subvariety `S` of constant codimension `r > 0` in a smooth variety `X`, the class `∂ [id_{X ∖ S}]` is `[ℙ ^ (r - 1)] [id_S]`. A source over `S` which is
Zariski-locally a product with a variety `F` has the class `[F] [id_S]`. So `∂ [id_{X ∖ S}]` is the class of every Zariski-locally trivial fibration over `S` with fibre
`ℙ ^ (r - 1)`. No hypothesis from the literature is used.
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

/-! ### Classes and open covers -/

/-- The class of the base restricts to the class of the subvariety. -/
theorem restrict_unit {B C : Object} (i : Morphism C B) [IsImmersion i.hom] : RS.restrict i (RS.cls (idRel B)) = RS.cls (idRel C) := by
  rw [RS.cls, RS.restrict_ofK0]
  refine congrArg _ (restrict_cls_eq i (Morphism.id C) (Morphism.id B) i ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Set.preimage_id).symm

/-- A class on `S` that vanishes on the members of an open cover is zero. -/
theorem RS_eq_zero_of_openCover (hS : TrivialAction S) {z : RS S}
    (h : ∀ s : S.scheme, ∃ (V : Object) (v : Morphism V S) (_ : IsOpenImmersion v.hom), s ∈ Set.range v.hom ∧ RS.restrict v z = 0) : z = 0 := by
  have := S.noetherian
  -- the restriction to every closed subvariety is zero, by induction on the closed subset
  have key : ∀ Z : TopologicalSpace.Closeds S.scheme, ∀ (C : Object) (k : Morphism C S) (_ : IsClosedImmersion k.hom),
      Set.range k.hom = Z → RS.restrict k z = 0 := by
    intro Z
    induction Z using WellFoundedLT.induction with
    | ind Z ih =>
      intro C k hk hZ
      rcases isEmpty_or_nonempty C.scheme with hC | ⟨⟨c⟩⟩
      · exact RS_eq_zero_of_isEmpty hC _
      obtain ⟨V, v, hv, hs, hz⟩ := h (k.hom c)
      let T := OpenClosedPair.ofOpen hS v
      let T' := T.preimage k (hS.of_mono k)
      let m : OpenClosedPair.Map T' T := T.preimageMap k (hS.of_mono k)
      have : IsImmersion m.p.hom := inferInstanceAs (IsImmersion k.hom)
      have h1 : RS.restrict T'.j (RS.restrict k z) = 0 := by
        have h2 := m.restrict_restrict_j z
        rw [show RS.restrict T.j z = 0 from hz, map_zero] at h2
        exact h2.symm
      have h3 : RS.restrict T'.i (RS.restrict k z) = 0 := by
        have hc : IsClosedImmersion (k.comp T'.i).hom := inferInstanceAs (IsClosedImmersion (T'.i.hom ≫ k.hom))
        rw [RS.restrict_restrict k T'.i (k.comp T'.i) rfl]
        have hlt : (⟨Set.range (k.comp T'.i).hom, hc.isClosedEmbedding.isClosed_range⟩ : TopologicalSpace.Closeds S.scheme) < Z := by
          refine lt_of_le_of_ne ?_ ?_
          · rintro _ ⟨y, rfl⟩
            exact hZ.subset ⟨T'.i.hom y, rfl⟩
          · intro he
            have h4 : k.hom c ∈ Set.range (k.comp T'.i).hom := by
              have h5 : k.hom c ∈ (Z : Set S.scheme) := hZ.subset ⟨c, rfl⟩
              rw [← he] at h5
              exact h5
            obtain ⟨y, hy⟩ := h4
            have h6 : T.i.hom (m.pS.hom y) = k.hom c := (m.comm_i_apply y).symm.trans hy
            exact T.range_i.subset ⟨_, h6⟩ hs
        exact ih _ hlt _ _ hc rfl
      rw [← T'.scissors (RS.restrict k z), h1, h3, map_zero, map_zero, add_zero]
  have hid : IsClosedImmersion (Morphism.id S).hom := inferInstanceAs (IsClosedImmersion (𝟙 S.scheme))
  have h1 := key ⟨Set.univ, isClosed_univ⟩ S (Morphism.id S) hid Set.range_id
  have h2 := RS.restrict_push_self (Morphism.id S) z
  rwa [RS.push_id, h1, eq_comm] at h2

/-- Two classes on `S` that agree on the members of an open cover are equal. -/
theorem RS_eq_of_openCover (hS : TrivialAction S) {x y : RS S}
    (h : ∀ s : S.scheme, ∃ (V : Object) (v : Morphism V S) (_ : IsOpenImmersion v.hom), s ∈ Set.range v.hom ∧ RS.restrict v x = RS.restrict v y) : x = y := by
  rw [← sub_eq_zero]
  refine RS_eq_zero_of_openCover hS fun s => ?_
  obtain ⟨V, v, hv, hs, he⟩ := h s
  exact ⟨V, v, hv, hs, by rw [map_sub, he, sub_self]⟩

/-- A source `E → S` is Zariski-locally trivial with fibre `F` if every point of `S` has an open neighborhood `V` over which `E` is isomorphic to `F × V`. -/
def IsLocallyTrivial (E : Rel S) (F : Object) : Prop :=
  ∀ s : S.scheme, ∃ (V : Object) (v : Morphism V S) (_ : IsOpenImmersion v.hom), s ∈ Set.range v.hom ∧ Nonempty (Rel.IsoOver (E.restrict v) ((idRel V).ext F))

/-- The class of a Zariski-locally trivial fibration with fibre `F` is `[F] [id_S]`. -/
theorem IsLocallyTrivial.cls_eq (hS : TrivialAction S) {E : Rel S} {F : Object} (h : IsLocallyTrivial E F) : RS.cls E = rClass F • RS.cls (idRel S) := by
  refine RS_eq_of_openCover hS fun s => ?_
  obtain ⟨V, v, hv, hs, ⟨e⟩⟩ := h s
  refine ⟨V, v, hv, hs, ?_⟩
  rw [RS.restrict_cls, map_smul, restrict_unit, RS.rClass_smul_cls, RS.cls, RS.cls, K0.cls_iso e]

/-- The product with `F` is locally trivial. -/
theorem isLocallyTrivial_ext (F : Object) : IsLocallyTrivial ((idRel S).ext F) F := by
  intro s
  have hid : IsOpenImmersion (Morphism.id S).hom := inferInstanceAs (IsOpenImmersion (𝟙 S.scheme))
  have hid' : IsImmersion (Morphism.id ((idRel S).ext F).source).hom := inferInstanceAs (IsImmersion (𝟙 ((idRel S).ext F).source.scheme))
  refine ⟨S, Morphism.id S, hid, ⟨s, rfl⟩, ⟨restrictIso (Morphism.id S) ((idRel S).ext F).map ((idRel S).ext F).map (Morphism.id _) ?_ ?_⟩⟩
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · have h1 : Set.range (Morphism.id S).hom = Set.univ := Set.range_id
    rw [h1, Set.preimage_univ]
    exact Set.range_id

/-! ### Smooth centers -/

/-- The boundary for a smooth center of codimension `r`: `∂ [id_{X ∖ S}] = [ℙ ^ (r - 1)] [id_S]`. -/
theorem smoothCenter_boundary (T : OpenClosedPair X U S) {d r : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (h0 : 0 < r) (hr : r ≤ d)
    (hS : SmoothOfRelativeDimension (d - r) S.toC) : ambientBoundary T = rClass (projSpace (r - 1)) • RS.cls (idRel S) := by
  have h := ambientBoundary_of_combination T hX {()} (fun _ => 1) (fun _ => d - r) (fun _ => idRel S) (fun _ _ => idRel_isSmoothProper hS)
    (fun _ _ => Nat.sub_lt (h0.trans_le hr) h0) (by simp)
  rwa [Finset.sum_singleton, one_smul, Nat.sub_sub_self hr, ← projClass_smul_cls, ← rClass_projSpace] at h

/-- For a smooth center of codimension `r` the boundary `∂ [id_{X ∖ S}]` is the class of every Zariski-locally trivial fibration over `S` with fibre `ℙ ^ (r - 1)`. -/
theorem smoothCenter_boundary_eq_cls (T : OpenClosedPair X U S) {d r : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (h0 : 0 < r) (hr : r ≤ d)
    (hS : SmoothOfRelativeDimension (d - r) S.toC) {E : Rel S} (hE : IsLocallyTrivial E (projSpace (r - 1))) : ambientBoundary T = RS.cls E := by
  rw [smoothCenter_boundary T hX h0 hr hS, hE.cls_eq T.trivial_S]

/-- For a smooth divisor the boundary `∂ [id_{X ∖ S}]` is the class of the identity of `S`. -/
theorem smoothDivisor_boundary (T : OpenClosedPair X U S) {d : ℕ} (hX : SmoothOfRelativeDimension d X.toC) (hd : 0 < d)
    (hS : SmoothOfRelativeDimension (d - 1) S.toC) : ambientBoundary T = RS.cls (idRel S) := by
  rw [smoothCenter_boundary T hX one_pos hd hS, rClass_projSpace, projClass, Nat.sub_self, zero_add, Finset.sum_range_one, pow_zero, one_smul]

end MotivicDuality.Section6
