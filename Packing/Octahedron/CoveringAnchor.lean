import Packing.Octahedron.ChartLocalHomeo
import Packing.Covering
import Mathlib

/-!
# Covering and anchor (the generic topological steps F and G of the E-G chain)

Step F: a proper map that is a local homeomorphism over `s` is a covering map on `s`
(Mathlib's `IsClosedMap.isCoveringMapOn_of_openPartialHomeomorph` with finite fibers from
properness and discreteness).  Step G (anchor): over a preconnected base the fiber cardinality of
a covering map is constant, so one singleton fiber makes every fiber over the base a singleton
(singleton fibers over `s`, not global bijectivity).  The applied statements use the projection of
an open region `Ω` of the Schur zero locus into an open base subtype `S` (relative properness, as in
the paper's `π : X₀ → R_VGP`), giving a covering map `Ω → S` from `Packing.Covering`'s
proper-local-homeomorphism theorem; the two anchor routes (a singleton fiber over a path-connected
base, the paper's simply-connected base with a preconnected source) come from `Packing.Covering`.
The ambient-codomain statements are kept as strictly stronger-hypothesis corollaries.
-/

namespace Packing.Octahedron

open Topology Set Filter

section generic

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {f : E → X} {s : Set X}

/-- Step F (generic): a proper map that is a local homeomorphism at every point over `s` is a
covering map on `s`. -/
theorem isCoveringMapOn_of_isProperMap [T2Space E] (hf : IsProperMap f)
    (h : IsLocalHomeomorphOn f (f ⁻¹' s)) : IsCoveringMapOn f s := by
  have h' : ∀ e ∈ f ⁻¹' s, ∃ φ : OpenPartialHomeomorph E X, e ∈ φ.source ∧ φ = f :=
    fun e he => let ⟨φ, hφ, hfφ⟩ := h e he; ⟨φ, hφ, hfφ.symm⟩
  refine hf.isClosedMap.isCoveringMapOn_of_openPartialHomeomorph (fun x hx => ?_) h'
  have hc : IsCompact (f ⁻¹' {x}) := hf.isCompact_preimage isCompact_singleton
  exact hc.finite (IsDiscrete.of_openPartialHomeomorph f subset_rfl fun e he =>
    h' e (by rw [mem_preimage, mem_singleton_iff.mp he]; exact hx))

/-- The fiber over a point of the trivializing set is in bijection with the model fiber. -/
def fiberEquiv {U : Set X} {I : Type*} [TopologicalSpace I] (H : f ⁻¹' U ≃ₜ U × I) (hH : ∀ p, ((H p).1 : X) = f p)
    {y : X} (hy : y ∈ U) : f ⁻¹' {y} ≃ I where
  toFun e := (H ⟨e.1, by rw [mem_preimage, mem_singleton_iff.mp e.2]; exact hy⟩).2
  invFun i := ⟨(H.symm (⟨y, hy⟩, i)).1, by
    rw [mem_preimage, mem_singleton_iff, ← hH (H.symm (⟨y, hy⟩, i)), H.apply_symm_apply]⟩
  left_inv e := by
    apply Subtype.ext
    set e' : f ⁻¹' U := ⟨e.1, by rw [mem_preimage, mem_singleton_iff.mp e.2]; exact hy⟩ with he'
    have h1 : (H e').1 = ⟨y, hy⟩ := Subtype.ext (by rw [hH]; exact mem_singleton_iff.mp e.2)
    show (H.symm (⟨y, hy⟩, (H e').2)).1 = e.1
    rw [← h1]
    simp [he']
  right_inv i := by
    show (H ⟨(H.symm (⟨y, hy⟩, i)).1, _⟩).2 = i
    have : (⟨(H.symm (⟨y, hy⟩, i)).1, (H.symm (⟨y, hy⟩, i)).2⟩ : f ⁻¹' U) = H.symm (⟨y, hy⟩, i) :=
      rfl
    rw [this, H.apply_symm_apply]

/-- Over an evenly covered point, nearby fibers all have the cardinality of the model fiber. -/
theorem evenlyCovered_eventually_card_fiber_eq {x : X} {I : Type*} [TopologicalSpace I]
    (h : IsEvenlyCovered f x I) : ∀ᶠ y in 𝓝 x, Nat.card (f ⁻¹' {y}) = Nat.card I := by
  obtain ⟨_, U, hxU, hU, -, H, hH⟩ := h
  filter_upwards [hU.mem_nhds hxU] with y hy
  exact Nat.card_congr (fiberEquiv H hH hy)

/-- The fiber cardinality of a covering map on `s` is locally constant on `s`. -/
theorem coveringMapOn_eventually_card_fiber_eq (hf : IsCoveringMapOn f s) {x : X} (hx : x ∈ s) :
    ∀ᶠ y in 𝓝 x, Nat.card (f ⁻¹' {y}) = Nat.card (f ⁻¹' {x}) :=
  evenlyCovered_eventually_card_fiber_eq (hf x hx)

/-- Step G (generic, first half): over a preconnected `s` the fiber cardinality of a covering map is
constant. -/
theorem coveringMapOn_card_fiber_eq_of_isPreconnected (hf : IsCoveringMapOn f s)
    (hs : IsPreconnected s) {y₀ y : X} (hy₀ : y₀ ∈ s) (hy : y ∈ s) :
    Nat.card (f ⁻¹' {y}) = Nat.card (f ⁻¹' {y₀}) := by
  have hcont : ContinuousOn (fun y => Nat.card (f ⁻¹' {y})) s := by
    intro x hx
    have hev : (fun y => Nat.card (f ⁻¹' {y})) =ᶠ[𝓝 x] fun _ => Nat.card (f ⁻¹' {x}) :=
      coveringMapOn_eventually_card_fiber_eq hf hx
    exact (continuousAt_const.congr hev.symm).continuousWithinAt
  exact hs.constant hcont hy hy₀

/-- Step G (generic, anchor): a covering map on a preconnected `s` with one singleton fiber has a
unique preimage over every point of `s` (singleton fibers over `s`; points of `E` over the
complement of `s` are not controlled). -/
theorem coveringMapOn_existsUnique_of_card_fiber_eq_one (hf : IsCoveringMapOn f s)
    (hs : IsPreconnected s) {y₀ : X} (hy₀ : y₀ ∈ s) (h1 : Nat.card (f ⁻¹' {y₀}) = 1) {y : X}
    (hy : y ∈ s) : ∃! e, f e = y := by
  have hcard : Nat.card (f ⁻¹' {y}) = 1 :=
    (coveringMapOn_card_fiber_eq_of_isPreconnected hf hs hy₀ hy).trans h1
  obtain ⟨hsub, ⟨⟨e, he⟩⟩⟩ := Nat.card_eq_one_iff_unique.mp hcard
  refine ⟨e, mem_singleton_iff.mp he, fun e' he' => ?_⟩
  have := hsub.elim (⟨e', mem_singleton_iff.mpr he'⟩ : f ⁻¹' {y}) ⟨e, he⟩
  exact congrArg Subtype.val this

/-- A local homeomorphism on `t` restricted to an open subspace `Ω` is a local homeomorphism on the
preimage of `t` in `Ω`. -/
theorem isLocalHomeomorphOn_restrict {t : Set E} {Ω : TopologicalSpace.Opens E} [Nonempty Ω]
    (h : IsLocalHomeomorphOn f t) :
    IsLocalHomeomorphOn (fun p : Ω => f p) (Subtype.val ⁻¹' t) := by
  intro p hp
  obtain ⟨ψ, hmem, hψ⟩ := h p hp
  refine ⟨ψ.subtypeRestr ‹Nonempty Ω›, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hmem
  · ext q
    rw [OpenPartialHomeomorph.subtypeRestr_coe, Set.restrict_apply, ← hψ]

/-- A local homeomorphism into `X` that maps into a set `S` is a local homeomorphism into the
subtype `S`. -/
theorem isLocalHomeomorph_codRestrict {S : Set X} (hmaps : ∀ x, f x ∈ S)
    (hf : IsLocalHomeomorph f) : IsLocalHomeomorph (Set.codRestrict f S hmaps) := by
  intro x
  obtain ⟨ψ, hmem, hψ⟩ := hf x
  have hψS : ∀ y, ψ y ∈ S := fun y => by rw [← hψ]; exact hmaps y
  refine ⟨{ toFun := fun y => ⟨ψ y, hψS y⟩
            invFun := fun z => ψ.symm z.1
            source := ψ.source
            target := Subtype.val ⁻¹' ψ.target
            map_source' := fun y hy => ψ.map_source hy
            map_target' := fun z hz => ψ.map_target hz
            left_inv' := fun y hy => ψ.left_inv hy
            right_inv' := fun z hz => Subtype.ext (ψ.right_inv hz)
            open_source := ψ.open_source
            open_target := ψ.open_target.preimage continuous_subtype_val
            continuousOn_toFun := IsInducing.subtypeVal.continuousOn_iff.mpr ψ.continuousOn
            continuousOn_invFun := ψ.continuousOn_symm.comp continuous_subtype_val.continuousOn
              fun z hz => hz }, hmem, ?_⟩
  ext y
  simp [Set.codRestrict, hψ]

end generic


section applied

variable (e : BlockSplit)

/-- The projection of an open region `Ω` of the zero locus to the `x`-variables (ambient codomain). -/
def projRestrict (Ω : TopologicalSpace.Opens (schurZeroLocus e)) : Ω → (OctVertex → ℝ) :=
  fun p => p.1.1.1

/-- The projection of `Ω` into an open base subtype `S` that it maps into (the paper's
`π : X₀ → R_VGP`). -/
def projTo (Ω : TopologicalSpace.Opens (schurZeroLocus e))
    (S : TopologicalSpace.Opens (OctVertex → ℝ)) (hmaps : ∀ p : Ω, projRestrict e Ω p ∈ S) :
    Ω → S :=
  Set.codRestrict (projRestrict e Ω) S hmaps

variable {e}

/-- If every point of `Ω` is regular, the ambient projection is a local homeomorphism on `Ω`. -/
theorem isLocalHomeomorph_projRestrict (Ω : TopologicalSpace.Opens (schurZeroLocus e))
    [Nonempty Ω] (hreg : ∀ p : Ω, RegularZero e p.1.1) : IsLocalHomeomorph (projRestrict e Ω) := by
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  have h := isLocalHomeomorphOn_restrict (f := fun p : schurZeroLocus e => p.1.1) (Ω := Ω)
    (isLocalHomeomorphOn_proj (e := e))
  exact h.mono fun p _ => hreg p

/-- The projection into the base subtype is a local homeomorphism. -/
theorem isLocalHomeomorph_projTo (Ω : TopologicalSpace.Opens (schurZeroLocus e)) [Nonempty Ω]
    (S : TopologicalSpace.Opens (OctVertex → ℝ)) (hmaps : ∀ p : Ω, projRestrict e Ω p ∈ S)
    (hreg : ∀ p : Ω, RegularZero e p.1.1) : IsLocalHomeomorph (projTo e Ω S hmaps) :=
  isLocalHomeomorph_codRestrict hmaps (isLocalHomeomorph_projRestrict Ω hreg)

/-- Step F applied (relative properness): if the projection `Ω → S` is proper and every point of
`Ω` is regular, it is a covering map. -/
theorem isCoveringMap_projTo (Ω : TopologicalSpace.Opens (schurZeroLocus e)) [Nonempty Ω]
    (S : TopologicalSpace.Opens (OctVertex → ℝ)) (hmaps : ∀ p : Ω, projRestrict e Ω p ∈ S)
    (hproper : IsProperMap (projTo e Ω S hmaps)) (hreg : ∀ p : Ω, RegularZero e p.1.1) :
    IsCoveringMap (projTo e Ω S hmaps) :=
  Packing.isCoveringMap_of_isProperMap_isLocalHomeomorph hproper
    (isLocalHomeomorph_projTo Ω S hmaps hreg)

/-- Step G applied, singleton-fiber route (an alternative to the paper's route): over a
path-connected base, one singleton fiber makes the projection a homeomorphism `Ω ≃ₜ S`. -/
theorem exists_homeomorph_projTo_of_singleton_fiber (Ω : TopologicalSpace.Opens (schurZeroLocus e))
    [Nonempty Ω] (S : TopologicalSpace.Opens (OctVertex → ℝ)) [PathConnectedSpace S]
    (hmaps : ∀ p : Ω, projRestrict e Ω p ∈ S) (hproper : IsProperMap (projTo e Ω S hmaps))
    (hreg : ∀ p : Ω, RegularZero e p.1.1) (y₀ : S) (h₀ : ∃! p : Ω, projTo e Ω S hmaps p = y₀) :
    ∃ h : Ω ≃ₜ S, (h : Ω → S) = projTo e Ω S hmaps :=
  Packing.exists_homeomorph_of_isCoveringMap_of_singleton_fiber
    (isCoveringMap_projTo Ω S hmaps hproper hreg) y₀ h₀

/-- Step G applied, the paper's route: a preconnected `Ω` covering a simply connected, locally
path-connected base `S` is homeomorphic to it through the projection. -/
theorem exists_homeomorph_projTo (Ω : TopologicalSpace.Opens (schurZeroLocus e)) [Nonempty Ω]
    [PreconnectedSpace Ω] (S : TopologicalSpace.Opens (OctVertex → ℝ)) [SimplyConnectedSpace S]
    [LocPathConnectedSpace S] (hmaps : ∀ p : Ω, projRestrict e Ω p ∈ S)
    (hproper : IsProperMap (projTo e Ω S hmaps)) (hreg : ∀ p : Ω, RegularZero e p.1.1) :
    ∃ h : Ω ≃ₜ S, (h : Ω → S) = projTo e Ω S hmaps :=
  Packing.exists_homeomorph_of_isCoveringMap (isCoveringMap_projTo Ω S hmaps hproper hreg)

/-- Either route gives a bijection `Ω → S`: existence and uniqueness of the point of `Ω` over every
point of the base. -/
theorem bijective_projTo_of_homeomorph (Ω : TopologicalSpace.Opens (schurZeroLocus e))
    (S : TopologicalSpace.Opens (OctVertex → ℝ)) (hmaps : ∀ p : Ω, projRestrict e Ω p ∈ S)
    (h : ∃ h : Ω ≃ₜ S, (h : Ω → S) = projTo e Ω S hmaps) :
    Function.Bijective (projTo e Ω S hmaps) := by
  obtain ⟨h, hh⟩ := h
  rw [← hh]; exact h.bijective

/-- Ambient-codomain corollary (strictly stronger hypothesis: properness into the whole space):
the ambient projection is a covering map on `s` when every point of `Ω` over `s` is regular. -/
theorem isCoveringMapOn_proj_restrict (Ω : TopologicalSpace.Opens (schurZeroLocus e)) [Nonempty Ω]
    {s : Set (OctVertex → ℝ)} (hproper : IsProperMap (projRestrict e Ω))
    (hreg : ∀ p : Ω, projRestrict e Ω p ∈ s → RegularZero e p.1.1) :
    IsCoveringMapOn (projRestrict e Ω) s := by
  refine isCoveringMapOn_of_isProperMap hproper ?_
  have h := isLocalHomeomorphOn_restrict (f := fun p : schurZeroLocus e => p.1.1) (Ω := Ω)
    (isLocalHomeomorphOn_proj (e := e))
  exact h.mono fun p hp => hreg p hp

/-- Ambient-codomain corollary of the singleton-fiber route: singleton fibers over a preconnected
`s`. -/
theorem existsUnique_proj_restrict (Ω : TopologicalSpace.Opens (schurZeroLocus e)) [Nonempty Ω]
    {s : Set (OctVertex → ℝ)} (hproper : IsProperMap (projRestrict e Ω))
    (hreg : ∀ p : Ω, projRestrict e Ω p ∈ s → RegularZero e p.1.1) (hs : IsPreconnected s)
    {y₀ : OctVertex → ℝ} (hy₀ : y₀ ∈ s) (h1 : Nat.card (projRestrict e Ω ⁻¹' {y₀}) = 1)
    {y : OctVertex → ℝ} (hy : y ∈ s) : ∃! p : Ω, projRestrict e Ω p = y :=
  coveringMapOn_existsUnique_of_card_fiber_eq_one (isCoveringMapOn_proj_restrict Ω hproper hreg)
    hs hy₀ h1 hy

end applied

end Packing.Octahedron
