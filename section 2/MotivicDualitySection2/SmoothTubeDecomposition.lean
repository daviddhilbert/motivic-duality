import MotivicDualitySection2.HenselGraph
import MotivicDualitySection2.TwistedPoints
import MotivicDualitySection2.ResidueCharts
import Section3.GammaQEValueAlgebra
import FubiniTheorems.Decomposition.InvariantAffineStratification
import FubiniTheorems.Corollaries.VarietySubsetScissors

/-! # Coordinate strata and Henselian lifting for a smooth tube -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace
open scoped AlgebraicGeometry
open DiamondIntegral.Section5 DiamondIntegral.Section5.EquivariantVariety
open DiamondIntegral.Section8.Closed (ambient)
open SpecialTransformations.Section3
open DiamondIntegral.Section6 (rv_eq_iff_value_close)
open MotivicDuality.Section2.Labelled (𝕌 VFU)

namespace MotivicDuality.Section2

attribute [local instance] chartAlgebra

variable {U : Object} (a : AffineCoordinates U) (i : Fin a.m)
variable {n : ℕ}

/-- Coordinate étale loci are invariant on a chart with diagonal action on its generators. -/
theorem smoothTube_etaleLocus_invariant (β : Fin n ↪ Fin (a.n i))
    (hU : ∀ g, ((U.action g).asIso.hom) ''ᵁ a.U i = a.U i)
    (s : CompatibleRoots ℂ → Fin (a.n i) → ℂˣ)
    (hs : ∀ g j, (U.action g).asIso.hom.appLE (a.U i) (a.U i)
      (by
        have h := (U.action g).asIso.hom.preimage_image_eq (a.U i)
        rw [hU g] at h
        exact h.ge) (a.coord i j) = (s g j : ℂ) • a.coord i j) :
    U.Invariant (a.etaleLocus i β : Set U.scheme) := by
  intro g x
  have h := a.etaleLocus_preimage_eq i β (U.action g).asIso (U.overC g)
    (hU g) (fun j => (s g j : ℂ)) (fun j => Units.ne_zero _) (hs g)
  change x ∈ (U.action g).asIso.hom ⁻¹ᵁ a.etaleLocus i β ↔ x ∈ a.etaleLocus i β
  rw [h]

/-- The nonvanishing locus of a chart coordinate is invariant when the action scales it. -/
theorem smoothTube_coordinateOpen_invariant (j : Fin (a.n i))
    (hU : ∀ g, (U.action g).asIso.hom ⁻¹ᵁ a.U i = a.U i)
    (s : CompatibleRoots ℂ → ℂˣ)
    (hs : ∀ g, (U.action g).asIso.hom.appLE (a.U i) (a.U i)
      (hU g).ge (a.coord i j) = (s g : ℂ) • a.coord i j) :
    U.Invariant (U.scheme.basicOpen (a.coord i j) : Set U.scheme) := by
  intro g x
  let O := U.scheme.basicOpen (a.coord i j)
  let σ := (U.action g).asIso.hom
  have hle : σ ⁻¹ᵁ O ≤ a.U i := by
    have hb := U.scheme.basicOpen_le (a.coord i j)
    exact (σ.preimage_mono hb).trans (hU g).le
  have hu : IsUnit (algebraMap ℂ Γ(U.scheme, a.U i) (s g : ℂ)) :=
    ((s g).isUnit.map (algebraMap ℂ Γ(U.scheme, a.U i)))
  have he := Scheme.basicOpen_appLE σ (a.U i) (a.U i) (hU g).ge (a.coord i j)
  rw [hs g, Algebra.smul_def, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ hu,
    inf_eq_right.mpr (U.scheme.basicOpen_le _), inf_eq_right.mpr hle] at he
  change x ∈ σ ⁻¹ᵁ O ↔ x ∈ O
  rw [← he]

/-- The points where exactly the listed coordinates of a chart vanish. -/
def smoothTubeZeroPattern (Z : Finset (Fin (a.n i))) : Set U.scheme :=
  {x | ∀ j, j ∈ Z ↔ x ∉ U.scheme.basicOpen (a.coord i j)}

/-- Smooth centres split into finitely many invariant strata with fixed vanishing patterns. -/
theorem smoothTube_exists_strata [SmoothOfRelativeDimension n U.toC]
    (C : Set U.scheme) (hC : IsConstructible C) (hCinv : U.Invariant C)
    (hChart : C ⊆ a.U i)
    (hEtale : ∀ β : Fin n ↪ Fin (a.n i), U.Invariant (a.etaleLocus i β : Set U.scheme))
    (hOpen : ∀ j, U.Invariant (U.scheme.basicOpen (a.coord i j) : Set U.scheme)) :
    ∃ (S : (Fin n ↪ Fin (a.n i)) × Finset (Fin (a.n i)) → Set U.scheme),
      (∀ j, IsConstructible (S j)) ∧ (∀ j, U.Invariant (S j)) ∧
      (∀ j, S j ⊆ C ∩ a.etaleLocus i j.1 ∩ smoothTubeZeroPattern a i j.2) ∧
      (∀ x, x ∈ C ↔ ∃! j, x ∈ S j) := by
  classical
  let := U.locally_finite_type
  let := U.compact
  let : IsNoetherian U.scheme := { __ := LocallyOfFiniteType.isLocallyNoetherian U.toC }
  let F := Fin n ↪ Fin (a.n i)
  let e : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let V (k : Fin (Fintype.card F)) := a.etaleLocus i (e.symm k)
  let S (j : F × Finset (Fin (a.n i))) :=
    (C ∩ orderedOpenPiece V (e j.1)) ∩ smoothTubeZeroPattern a i j.2
  have memV (x : U.scheme) (β : F) :
      x ∈ V (e β) ↔ x ∈ a.etaleLocus i β := by
    simp [V]
  have constructibleOpen (O : U.scheme.Opens) : IsConstructible (O : Set U.scheme) :=
    (NoetherianSpace.isCompact _).isConstructible O.isOpen
  have pieceConstructible (k : Fin (Fintype.card F)) :
      IsConstructible (orderedOpenPiece V k) := by
    have h : orderedOpenPiece V k = (V k : Set U.scheme) ∩
        ⋂ j, ⋂ (_ : j < k), (V j : Set U.scheme)ᶜ := by
      ext x
      simp [orderedOpenPiece]
    rw [h]
    exact (constructibleOpen _).inter (.iInter fun _ => .iInter fun _ =>
      (constructibleOpen _).compl)
  have patternConstructible (Z : Finset (Fin (a.n i))) :
      IsConstructible (smoothTubeZeroPattern a i Z) := by
    let A (j : Fin (a.n i)) : Set U.scheme := U.scheme.basicOpen (a.coord i j)
    have h : smoothTubeZeroPattern a i Z = ⋂ j, if j ∈ Z then (A j)ᶜ else A j := by
      ext x
      simp only [smoothTubeZeroPattern, Set.mem_ofPred_eq, Set.mem_iInter]
      apply forall_congr'
      intro j
      by_cases hj : j ∈ Z <;> simp [hj, A]
    rw [h]
    apply IsConstructible.iInter
    intro j
    split
    · exact (constructibleOpen _).compl
    · exact constructibleOpen _
  refine ⟨S, fun j => (hC.inter (pieceConstructible _)).inter (patternConstructible _), ?_, ?_, ?_⟩
  · intro j g x
    exact and_congr
      (and_congr (hCinv g x) (orderedOpenPiece_invariant V (schemePointAction U.action g)
        (fun k z => hEtale (e.symm k) g z) (e j.1) x))
      (forall_congr' fun k => iff_congr Iff.rfl (not_congr (hOpen k g x)))
  · intro j x hx
    exact ⟨⟨hx.1.1, (memV x j.1).mp hx.1.2.1⟩, hx.2⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨β, hβ⟩ := a.exists_mem_etaleLocus i (hChart hx) (n := n)
      let W := Finset.univ.filter (fun k : Fin (Fintype.card F) => x ∈ V k)
      have hex : W.Nonempty := ⟨e β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (memV x β).mpr hβ⟩⟩
      let k := W.min' hex
      let Z := Finset.univ.filter (fun j => x ∉ U.scheme.basicOpen (a.coord i j))
      have hk : x ∈ orderedOpenPiece V k := by
        refine ⟨(Finset.mem_filter.mp (W.min'_mem hex)).2, ?_⟩
        intro l hl hxl
        exact (not_lt_of_ge (Finset.min'_le W l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl⟩))) hl
      have hZ : x ∈ smoothTubeZeroPattern a i Z :=
        fun j => by simp [Z]
      refine ⟨⟨e.symm k, Z⟩, ⟨⟨hx, ?_⟩, hZ⟩, ?_⟩
      · simpa only [e.apply_symm_apply] using hk
      · intro j hj
        apply Prod.ext
        · apply e.injective
          rw [e.apply_symm_apply]
          have hjk : x ∈ orderedOpenPiece V (e j.1) := hj.1.2
          apply le_antisymm
          · exact le_of_not_gt fun h => hjk.2 k h hk.1
          · exact le_of_not_gt fun h => hk.2 (e j.1) h hjk.1
        · exact Finset.ext fun l => (hj.2 l).trans (hZ l).symm
    · rintro ⟨j, hj, _⟩
      exact hj.1.1

/-- Membership in a vanishing pattern reads off the residue coordinates. -/
theorem smoothTube_zeroPattern_iff {k : Type} [Field k] [Algebra ℂ k]
    (x : U.Points k) (hx : a.InChart i x) (Z : Finset (Fin (a.n i))) :
    x.closedImage ∈ smoothTubeZeroPattern a i Z ↔
      ∀ j, j ∈ Z ↔ a.coords i x hx j = 0 := by
  change (∀ j, j ∈ Z ↔ x.closedImage ∉ U.scheme.basicOpen (a.coord i j)) ↔ _
  apply forall_congr'
  intro j
  have hj := a.closedImage_mem_basicOpen_iff i x hx (MvPolynomial.X j)
  rw [show a.polynomialMap i (MvPolynomial.X j) = a.coord i j from MvPolynomial.aeval_X _ _,
    MvPolynomial.aeval_X, isUnit_iff_ne_zero] at hj
  rw [hj, not_not]

private theorem smoothTube_value_mul_lt_iff (r : VFU) (hr : r ≠ 0) (x y : VFU) :
    Values.vfValueHom (r * x) < Values.vfValueHom (r * y) ↔
      Values.vfValueHom x < Values.vfValueHom y := by
  rw [map_mul, map_mul, lt_iff_not_ge, lt_iff_not_ge, mul_comm (Values.vfValueHom r),
    mul_comm (Values.vfValueHom r)]
  exact not_congr (GammaQE.gammaTop_mul_le_mul_iff _ _ _ ((map_ne_zero _).mpr hr))

/-- Scaling the kernel of reduction gives the entire open ball above the scale value. -/
theorem smoothTube_scaled_zero_residue (r : VFU) (hr : r ≠ 0) (z : VFU) :
    Values.vfValueHom r < Values.vfValueHom z ↔
      ∃ x : 𝒪U, z = r * (x : VFU) ∧ IsLocalRing.residue 𝒪U x = 0 := by
  let y := z / r
  have hy : r * y = z := by rw [mul_comm, div_mul_cancel₀ _ hr]
  have hv : Values.vfValueHom r < Values.vfValueHom z ↔ 1 < Values.vfValueHom y := by
    simpa only [mul_one, map_one, hy] using smoothTube_value_mul_lt_iff r hr 1 y
  constructor
  · intro h
    have h' := hv.mp h
    let x : 𝒪U := ⟨y, (mem_𝒪U_iff y).mpr h'.le⟩
    exact ⟨x, hy.symm, (IsLocalRing.residue_eq_zero_iff _).mpr
      ((mem_maximalIdeal_𝒪U_iff x).mpr h')⟩
  · rintro ⟨x, rfl, hx⟩
    have h := (mem_maximalIdeal_𝒪U_iff x).mp ((IsLocalRing.residue_eq_zero_iff _).mp hx)
    simpa only [mul_one] using (smoothTube_value_mul_lt_iff r hr 1 x).mpr
      (by simpa only [map_one] using h)

/-- A scaled nonzero residue fibre is exactly the prescribed leading-term fibre. -/
theorem smoothTube_scaled_nonzero_residue (r : VFU) (hr : r ≠ 0) (u : 𝒪U)
    (hu : IsLocalRing.residue 𝒪U u ≠ 0) (z : VFU) :
    DiamondIntegral.Section2.rv 𝕌 z = DiamondIntegral.Section2.rv 𝕌 (r * (u : VFU)) ↔
      ∃ x : 𝒪U, z = r * (x : VFU) ∧ IsLocalRing.residue 𝒪U x = IsLocalRing.residue 𝒪U u := by
  have hu' : IsUnit u := IsLocalRing.notMem_maximalIdeal.mp fun h =>
    hu ((IsLocalRing.residue_eq_zero_iff _).mpr h)
  have hun : (u : VFU) ≠ 0 := fun h => hu'.ne_zero (Subtype.ext h)
  have huval := (isUnit_𝒪U_iff u).mp hu'
  let y := z / r
  have hy : r * y = z := by rw [mul_comm, div_mul_cancel₀ _ hr]
  have hclose :
      DiamondIntegral.Section2.rv 𝕌 z = DiamondIntegral.Section2.rv 𝕌 (r * (u : VFU)) ↔
        1 < Values.vfValueHom (y - (u : VFU)) := by
    rw [rv_eq_iff_value_close (mul_ne_zero hr hun), ← hy, ← mul_sub]
    change Values.vfValueHom (r * (u : VFU)) < Values.vfValueHom (r * (y - (u : VFU))) ↔ _
    rw [smoothTube_value_mul_lt_iff r hr, huval]
  rw [hclose]
  constructor
  · intro h
    let v : 𝒪U := ⟨y - u, (mem_𝒪U_iff _).mpr h.le⟩
    have hv : IsLocalRing.residue 𝒪U v = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr
      ((mem_maximalIdeal_𝒪U_iff v).mpr h)
    refine ⟨v + u, ?_, by rw [map_add, hv, zero_add]⟩
    change z = r * ((y - (u : VFU)) + u)
    rw [sub_add_cancel, hy]
  · rintro ⟨x, hx, hxu⟩
    have hxy : y = (x : VFU) := mul_left_cancel₀ hr (hy.trans hx)
    have hz : IsLocalRing.residue 𝒪U (x - u) = 0 := by rw [map_sub, hxu, sub_self]
    rw [hxy]
    exact (mem_maximalIdeal_𝒪U_iff (x - u)).mp ((IsLocalRing.residue_eq_zero_iff _).mp hz)

/-- A residue point and independently chosen compatible scaled coordinates determine one lift. -/
theorem smoothTube_existsUnique_scaledLift (β : Fin n ↪ Fin (a.n i))
    (r : Fin n → VFU) (hr : ∀ j, r j ≠ 0) (z : Fin n → VFU)
    (x : U.Points (IsLocalRing.ResidueField 𝒪U)) (hx : x.closedImage ∈ a.etaleLocus i β)
    (u : Fin n → 𝒪U)
    (hu : ∀ j, IsLocalRing.residue 𝒪U (u j) =
      a.coords i x ((a.inChart_iff_closedImage i x).mpr (a.etaleLocus_le i β hx)) (β j)) :
    (∀ j, (IsLocalRing.residue 𝒪U (u j) = 0 →
      Values.vfValueHom (r j) < Values.vfValueHom (z j)) ∧
      (IsLocalRing.residue 𝒪U (u j) ≠ 0 → DiamondIntegral.Section2.rv 𝕌 (z j) =
        DiamondIntegral.Section2.rv 𝕌 (r j * (u j : VFU)))) ↔
    ∃! y : U.Points 𝒪U, ∃ hy : a.InChart i y,
      (∀ j, z j = r j * ((a.coords i y hy (β j) : 𝒪U) : VFU)) ∧ reduceLocalPoint y = x := by
  classical
  have compat (j : Fin n) :
      ((IsLocalRing.residue 𝒪U (u j) = 0 →
        Values.vfValueHom (r j) < Values.vfValueHom (z j)) ∧
        (IsLocalRing.residue 𝒪U (u j) ≠ 0 → DiamondIntegral.Section2.rv 𝕌 (z j) =
          DiamondIntegral.Section2.rv 𝕌 (r j * (u j : VFU)))) ↔
      ∃ v : 𝒪U, z j = r j * (v : VFU) ∧
        IsLocalRing.residue 𝒪U v = IsLocalRing.residue 𝒪U (u j) := by
    by_cases h : IsLocalRing.residue 𝒪U (u j) = 0
    · rw [h]
      exact ⟨fun hh => (smoothTube_scaled_zero_residue (r j) (hr j) (z j)).mp (hh.1 rfl),
        fun hh => ⟨fun _ => (smoothTube_scaled_zero_residue (r j) (hr j) (z j)).mpr hh,
          fun hn => (hn rfl).elim⟩⟩
    · exact ⟨fun hh => (smoothTube_scaled_nonzero_residue (r j) (hr j) (u j) h (z j)).mp (hh.2 h),
        fun hh => ⟨fun he => (h he).elim, fun _ =>
          (smoothTube_scaled_nonzero_residue (r j) (hr j) (u j) h (z j)).mpr hh⟩⟩
  constructor
  · intro h
    choose v hv hvres using fun j => (compat j).mp (h j)
    obtain ⟨y, ⟨hy, hycoords, hyred⟩, _⟩ := a.existsUnique_integralCoords_reduce i β v x hx
      (fun j => (hu j).symm.trans (hvres j).symm)
    refine ⟨y, ⟨hy, fun j => (hv j).trans (congrArg (fun w : 𝒪U => r j * (w : VFU))
      (hycoords j).symm), hyred⟩, ?_⟩
    rintro w ⟨hw, hwcoords, hwred⟩
    have hwlocus : w.closedImage ∈ a.etaleLocus i β := by
      rw [← reduceLocalPoint_closedImage w, hwred]
      exact hx
    apply a.eq_of_integralCoords_eq_of_reduction_eq i β hw hy hwlocus (hwred.trans hyred.symm)
    intro j
    apply Subtype.ext
    apply mul_left_cancel₀ (hr j)
    rw [← hwcoords j, hycoords j, ← hv j]
  · rintro ⟨y, ⟨hy, hycoords, hred⟩, _⟩ j
    apply (compat j).mpr
    refine ⟨a.coords i y hy (β j), hycoords j, ?_⟩
    let φ := IsScalarTower.toAlgHom ℂ 𝒪U (IsLocalRing.ResidueField 𝒪U)
    let hyr : a.InChart i (reduceLocalPoint y) := a.inChart_baseChange i y hy φ
    have hbase := congrFun (a.coords_baseChange i y hy φ) (β j)
    change a.coords i (reduceLocalPoint y) hyr (β j) =
      IsLocalRing.residue 𝒪U (a.coords i y hy (β j)) at hbase
    subst x
    rw [hu j]
    exact hbase.symm

/-- Evaluation on a reduced point is residue applied to the integral chart coordinates. -/
theorem smoothTube_coords_reduce (x : U.Points 𝒪U) (hx : a.InChart i x)
    (hx' : a.InChart i (reduceLocalPoint x)) (j : Fin (a.n i)) :
    a.coords i (reduceLocalPoint x) hx' j = IsLocalRing.residue 𝒪U (a.coords i x hx j) :=
  congrFun (a.coords_baseChange i x hx
    (IsScalarTower.toAlgHom ℂ 𝒪U (IsLocalRing.ResidueField 𝒪U))) j

/-- At an integral point the vanishing pattern records which chart coordinates have zero residue. -/
theorem smoothTube_integral_zeroPattern_iff
    (x : U.Points 𝒪U) (hx : a.InChart i x) (Z : Finset (Fin (a.n i))) :
    x.closedImage ∈ smoothTubeZeroPattern a i Z ↔
      ∀ j, j ∈ Z ↔ IsLocalRing.residue 𝒪U (a.coords i x hx j) = 0 := by
  let x' := reduceLocalPoint x
  have hx' : a.InChart i x' := a.inChart_baseChange i x hx _
  rw [← reduceLocalPoint_closedImage x, smoothTube_zeroPattern_iff a i x' hx' Z]
  apply forall_congr'
  intro j
  change (j ∈ Z ↔ a.coords i (reduceLocalPoint x) hx' j = 0) ↔ _
  rw [smoothTube_coords_reduce a i x hx hx' j]

/-- The nonvanishing leading terms distinguish residue points with the same vanishing pattern. -/
theorem smoothTube_scaledCentre_eq_iff_reduce (r : Fin (a.n i) → VFU) (hr : ∀ j, r j ≠ 0)
    (Z : Finset (Fin (a.n i))) (x y : U.Points 𝒪U) (hx : a.InChart i x) (hy : a.InChart i y)
    (hxZ : x.closedImage ∈ smoothTubeZeroPattern a i Z)
    (hyZ : y.closedImage ∈ smoothTubeZeroPattern a i Z) :
    (∀ j ∉ Z, DiamondIntegral.Section2.rv 𝕌 (r j * ((a.coords i x hx j : 𝒪U) : VFU)) =
      DiamondIntegral.Section2.rv 𝕌 (r j * ((a.coords i y hy j : 𝒪U) : VFU))) ↔
      reduceLocalPoint x = reduceLocalPoint y := by
  have hxr : a.InChart i (reduceLocalPoint x) := a.inChart_baseChange i x hx _
  have hyr : a.InChart i (reduceLocalPoint y) := a.inChart_baseChange i y hy _
  have hqx := (smoothTube_integral_zeroPattern_iff a i x hx Z).mp hxZ
  have hqy := (smoothTube_integral_zeroPattern_iff a i y hy Z).mp hyZ
  have hred : reduceLocalPoint x = reduceLocalPoint y ↔
      ∀ j, IsLocalRing.residue 𝒪U (a.coords i x hx j) =
        IsLocalRing.residue 𝒪U (a.coords i y hy j) := by
    let rx : {p : U.Points (IsLocalRing.ResidueField 𝒪U) // a.InChart i p} :=
      ⟨reduceLocalPoint x, hxr⟩
    let ry : {p : U.Points (IsLocalRing.ResidueField 𝒪U) // a.InChart i p} :=
      ⟨reduceLocalPoint y, hyr⟩
    let coords := fun w : {p : U.Points (IsLocalRing.ResidueField 𝒪U) // a.InChart i p} =>
      a.coords i w.val w.property
    have hcoords (j : Fin (a.n i)) : coords rx j = coords ry j ↔
        IsLocalRing.residue 𝒪U (a.coords i x hx j) =
          IsLocalRing.residue 𝒪U (a.coords i y hy j) := by
      have hcx : coords rx j = IsLocalRing.residue 𝒪U (a.coords i x hx j) :=
        smoothTube_coords_reduce a i x hx hxr j
      have hcy : coords ry j = IsLocalRing.residue 𝒪U (a.coords i y hy j) :=
        smoothTube_coords_reduce a i y hy hyr j
      rw [hcx, hcy]
    constructor
    · intro h j
      have he : rx = ry := Subtype.ext h
      exact (hcoords j).mp (congrFun (congrArg coords he) j)
    · intro h
      have hc : coords rx = coords ry := funext fun j => (hcoords j).mpr (h j)
      have he : rx = ry := a.coords_injective i hc
      exact congrArg Subtype.val he
  rw [hred]
  constructor
  · intro h j
    by_cases hj : j ∈ Z
    · exact ((hqx j).mp hj).trans ((hqy j).mp hj).symm
    · have hny : IsLocalRing.residue 𝒪U (a.coords i y hy j) ≠ 0 := fun hzero =>
        hj ((hqy j).mpr hzero)
      obtain ⟨v, hv, hvres⟩ := (smoothTube_scaled_nonzero_residue (r j) (hr j)
        (a.coords i y hy j) hny _).mp (h j hj)
      have he : a.coords i x hx j = v := Subtype.ext (mul_left_cancel₀ (hr j) hv)
      exact he ▸ hvres
  · intro h j hj
    have hny : IsLocalRing.residue 𝒪U (a.coords i y hy j) ≠ 0 := fun hzero =>
      hj ((hqy j).mpr hzero)
    exact (smoothTube_scaled_nonzero_residue (r j) (hr j) (a.coords i y hy j) hny _).mpr
      ⟨a.coords i x hx j, rfl, h j⟩

/-- The leading terms and the open balls in the selected coordinates give the pointwise product on a stratum. -/
theorem smoothTube_existsUnique_scaledProduct (β : Fin n ↪ Fin (a.n i))
    (r : Fin (a.n i) → VFU) (hr : ∀ j, r j ≠ 0) (Z : Finset (Fin (a.n i)))
    (C : Set U.scheme) (hC : C ⊆ a.etaleLocus i β ∩ smoothTubeZeroPattern a i Z)
    (x : U.Points 𝒪U) (hx : a.InChart i x) (hxC : x.closedImage ∈ C) (z : Fin n → VFU) :
    ((∀ j, β j ∈ Z → Values.vfValueHom (r (β j)) < Values.vfValueHom (z j)) ∧
      (∀ j, β j ∉ Z → DiamondIntegral.Section2.rv 𝕌 (z j) =
        DiamondIntegral.Section2.rv 𝕌 (r (β j) * ((a.coords i x hx (β j) : 𝒪U) : VFU)))) ↔
    ∃! y : U.Points 𝒪U, ∃ hy : a.InChart i y, y.closedImage ∈ C ∧
      (∀ j, z j = r (β j) * ((a.coords i y hy (β j) : 𝒪U) : VFU)) ∧
      (∀ j ∉ Z, DiamondIntegral.Section2.rv 𝕌 (r j * ((a.coords i y hy j : 𝒪U) : VFU)) =
        DiamondIntegral.Section2.rv 𝕌 (r j * ((a.coords i x hx j : 𝒪U) : VFU))) := by
  have hxr : (reduceLocalPoint x).closedImage ∈ a.etaleLocus i β := by
    rw [reduceLocalPoint_closedImage]
    exact (hC hxC).1
  have hzx := (smoothTube_integral_zeroPattern_iff a i x hx Z).mp (hC hxC).2
  have hnz (j : Fin (a.n i)) : j ∉ Z ↔ IsLocalRing.residue 𝒪U (a.coords i x hx j) ≠ 0 :=
    not_congr (hzx j)
  have h := smoothTube_existsUnique_scaledLift a i β (r ∘ β) (fun j => hr (β j)) z
    (reduceLocalPoint x) hxr (fun j => a.coords i x hx (β j))
    (fun j => (smoothTube_coords_reduce a i x hx _ (β j)).symm)
  simp only [Function.comp_apply, ← hnz, ← hzx, forall_and] at h
  rw [h]
  apply existsUnique_congr
  intro y
  apply exists_congr
  intro hy
  constructor
  · rintro ⟨hycoord, hyred⟩
    have hyC : y.closedImage ∈ C := by
      rw [← reduceLocalPoint_closedImage y, hyred, reduceLocalPoint_closedImage x]
      exact hxC
    exact ⟨hyC, hycoord,
      (smoothTube_scaledCentre_eq_iff_reduce a i r hr Z y x hy hx (hC hyC).2 (hC hxC).2).mpr hyred⟩
  · rintro ⟨hyC, hycoord, hyTag⟩
    exact ⟨hycoord,
      (smoothTube_scaledCentre_eq_iff_reduce a i r hr Z y x hy hx (hC hyC).2 (hC hxC).2).mp hyTag⟩

/-- Fixing the nonvanishing projected coordinates on a stratum gives a finite residue fibre. -/
theorem smoothTube_finite_nonzero_etale_fibre {k : Type} [Field k] [Algebra ℂ k]
    (β : Fin n ↪ Fin (a.n i)) (Z : Finset (Fin (a.n i))) (u : {j // β j ∉ Z} → k) :
    {x : U.Points k | x.closedImage ∈ (a.etaleLocus i β : Set U.scheme) ∩ smoothTubeZeroPattern a i Z ∧
      ∃ hx : a.InChart i x, ∀ j : {j // β j ∉ Z}, a.coords i x hx (β j) = u j}.Finite := by
  let v (j : Fin n) := if hj : β j ∉ Z then u ⟨j, hj⟩ else 0
  apply (a.finite_etaleLocus_fibre i β v).subset
  rintro x ⟨⟨hxE, hxZ⟩, hx, hu⟩
  refine ⟨hxE, hx, funext ?_⟩
  intro j
  change a.coords i x hx (β j) = v j
  by_cases hj : β j ∈ Z
  · have hzero := ((smoothTube_zeroPattern_iff a i x hx Z).mp hxZ (β j)).mp hj
    simpa [v, hj] using hzero
  · simpa [v, hj] using hu ⟨j, hj⟩

/-- Every residue point of the étale locus has an integral point above it. -/
theorem smoothTube_exists_integralLift (β : Fin n ↪ Fin (a.n i))
    (x : U.Points (IsLocalRing.ResidueField 𝒪U)) (hx : x.closedImage ∈ a.etaleLocus i β) :
    ∃ y : U.Points 𝒪U, a.InChart i y ∧ reduceLocalPoint y = x := by
  have hxr : a.InChart i x := (a.inChart_iff_closedImage i x).mpr (a.etaleLocus_le i β hx)
  choose z hz using fun j : Fin n => IsLocalRing.residue_surjective (R := 𝒪U)
    (a.coords i x hxr (β j))
  obtain ⟨y, ⟨hy, _, hred⟩, _⟩ :=
    a.existsUnique_integralCoords_reduce i β z x hx (fun j => (hz j).symm)
  exact ⟨y, hy, hred⟩

/-- Reduction commutes with the map on integral points. -/
theorem smoothTube_reduce_map {B : Object} (p : Morphism U B) (x : U.Points 𝒪U) :
    reduceLocalPoint (x.map p) = (reduceLocalPoint x).map p := by
  apply Object.Points.ext
  exact (Category.assoc _ _ _).symm

/-- The labels of two integral points in the same chart piece agree when their reductions agree. -/
theorem smoothTube_labelOf_eq_of_reduce_eq
    (c : ResidueChart U) (j : c.pres.index) (x y : U.Points 𝒪U)
    (hx : c.cover.InChart (c.chart j) x) (hy : c.cover.InChart (c.chart j) y)
    (hxpiece : x.closedImage ∈ Set.range (c.pres.inclusion j).hom)
    (hypiece : y.closedImage ∈ Set.range (c.pres.inclusion j).hom)
    (hred : reduceLocalPoint x = reduceLocalPoint y) :
    c.labelOf j ⟨(c.cover.integralPointsEquiv (c.chart j) ⟨x, hx⟩).val,
      (c.mem_integralLocus_iff j x hx).mpr hxpiece⟩ =
    c.labelOf j ⟨(c.cover.integralPointsEquiv (c.chart j) ⟨y, hy⟩).val,
      (c.mem_integralLocus_iff j y hy).mpr hypiece⟩ := by
  let A := c.cover
  let i := c.chart j
  let xx := A.integralPointsEquiv i ⟨x, hx⟩
  let yy := A.integralPointsEquiv i ⟨y, hy⟩
  let X : c.integralLocus j := ⟨xx.val, (c.mem_integralLocus_iff j x hx).mpr hxpiece⟩
  let Y : c.integralLocus j := ⟨yy.val, (c.mem_integralLocus_iff j y hy).mpr hypiece⟩
  let cx := A.coords i x hx
  let cy := A.coords i y hy
  let φ := IsScalarTower.toAlgHom ℂ 𝒪U (IsLocalRing.ResidueField 𝒪U)
  have hxr : A.InChart i (reduceLocalPoint x) := A.inChart_baseChange i x hx φ
  have hyr : A.InChart i (reduceLocalPoint y) := A.inChart_baseChange i y hy φ
  let rx : {p : U.Points (IsLocalRing.ResidueField 𝒪U) // A.InChart i p} :=
    ⟨reduceLocalPoint x, hxr⟩
  let ry : {p : U.Points (IsLocalRing.ResidueField 𝒪U) // A.InChart i p} :=
    ⟨reduceLocalPoint y, hyr⟩
  have hsub : rx = ry := Subtype.ext hred
  have hcoords : φ ∘ cx = φ ∘ cy := by
    have hres := congrArg (fun u : {p : U.Points (IsLocalRing.ResidueField 𝒪U) // A.InChart i p} =>
      A.coords i u.val u.property) hsub
    exact (A.coords_baseChange i x hx φ).symm.trans (hres.trans (A.coords_baseChange i y hy φ))
  have hxx : X.val.1 = fun k => ((cx k : 𝒪U) : VFU) := A.integralPointsEquiv_coords i ⟨x, hx⟩
  have hyy : Y.val.1 = fun k => ((cy k : 𝒪U) : VFU) := A.integralPointsEquiv_coords i ⟨y, hy⟩
  change c.labelOf j X = c.labelOf j Y
  apply Subtype.ext
  rw [c.labelOf_apply, c.labelOf_apply, hxx, hyy]
  funext l
  let H := c.fn j l
  let u := MvPolynomial.aeval cx H
  let v := MvPolynomial.aeval cy H
  have hucoerce : (u : VFU) = MvPolynomial.aeval (fun k => ((cx k : 𝒪U) : VFU)) H :=
    MvPolynomial.comp_aeval_apply cx ambientIntegralInclusion H
  have hvcoerce : (v : VFU) = MvPolynomial.aeval (fun k => ((cy k : 𝒪U) : VFU)) H :=
    MvPolynomial.comp_aeval_apply cy ambientIntegralInclusion H
  have huval : Values.vfValueHom (u : VFU) = 1 := by
    have h := (c.labels j).value_one _ (c.labelOf j X).property l
    rw [c.labelOf_apply, hxx] at h
    change Values.vfValueHom (MvPolynomial.aeval (fun k => ((cx k : 𝒪U) : VFU)) H : VFU) = 1 at h
    rwa [hucoerce]
  have hu : IsLocalRing.residue 𝒪U u ≠ 0 := by
    intro h
    exact ((mem_maximalIdeal_𝒪U_iff u).mp ((IsLocalRing.residue_eq_zero_iff _).mp h)).ne huval.symm
  have huv : IsLocalRing.residue 𝒪U v = IsLocalRing.residue 𝒪U u := by
    change φ (MvPolynomial.aeval cy H) = φ (MvPolynomial.aeval cx H)
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
    exact congrArg (fun w => MvPolynomial.aeval w H) hcoords.symm
  change DiamondIntegral.Section2.rv 𝕌
    (MvPolynomial.aeval (fun k => ((cx k : 𝒪U) : VFU)) H) =
    DiamondIntegral.Section2.rv 𝕌 (MvPolynomial.aeval (fun k => ((cy k : 𝒪U) : VFU)) H)
  rw [← hucoerce, ← hvcoerce]
  simpa only [one_mul] using
    ((smoothTube_scaled_nonzero_residue 1 one_ne_zero u hu (v : VFU)).mpr
      ⟨v, (one_mul _).symm, huv⟩).symm

end MotivicDuality.Section2
