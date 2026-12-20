import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The global topological step

The results here are independent of polyhedra.  Properness upgrades a local
homeomorphism to a covering when the source is Hausdorff.  A nonempty
preconnected covering of a simply connected, locally path-connected base has
one sheet.
-/

namespace Packing

universe u v

/-- A proper local homeomorphism with Hausdorff source is a covering map. -/
theorem isCoveringMap_of_isProperMap_isLocalHomeomorph
    {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] [T2Space E]
    {p : E → X}
    (hp : IsProperMap p)
    (hl : IsLocalHomeomorph p) :
    IsCoveringMap p := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  apply hp.isClosedMap.isCoveringMapOn_of_openPartialHomeomorph
  · intro x _
    apply (hp.isCompact_preimage isCompact_singleton).finite
    apply IsDiscrete.of_openPartialHomeomorph p Set.Subset.rfl
    intro e _
    obtain ⟨φ, he, hφ⟩ := hl e
    exact ⟨φ, he, hφ.symm⟩
  · intro e _
    obtain ⟨φ, he, hφ⟩ := hl e
    exact ⟨φ, he, hφ.symm⟩

/-- A covering of a path-connected base with one singleton fiber has one
sheet.  This is the abstract interior-anchor version of the proposed ideal
singleton/collar route. -/
theorem exists_homeomorph_of_isCoveringMap_of_singleton_fiber
    {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X]
    [PathConnectedSpace X]
    {p : E → X}
    (hp : IsCoveringMap p)
    (x₀ : X)
    (h₀ : ∃! e : E, p e = x₀) :
    ∃ e : E ≃ₜ X, (e : E → X) = p := by
  let e₀ : p ⁻¹' ({x₀} : Set X) :=
    ⟨Classical.choose h₀.exists, Classical.choose_spec h₀.exists⟩
  have hFiberNonempty (x : X) : Nonempty (p ⁻¹' ({x} : Set X)) := by
    let γ : Path.Homotopic.Quotient x₀ x :=
      .mk (PathConnectedSpace.somePath x₀ x)
    exact ⟨hp.monodromy γ e₀⟩
  have hFiberSubsingleton (x : X) : Subsingleton (p ⁻¹' ({x} : Set X)) := by
    constructor
    intro a b
    let γ : Path.Homotopic.Quotient x₀ x :=
      .mk (PathConnectedSpace.somePath x₀ x)
    obtain ⟨a₀, ha₀⟩ := (hp.monodromy_bijective γ).2 a
    obtain ⟨b₀, hb₀⟩ := (hp.monodromy_bijective γ).2 b
    have hab₀ : a₀ = b₀ := Subtype.ext (h₀.unique a₀.2 b₀.2)
    rw [← ha₀, ← hb₀, hab₀]
  have hsurj : Function.Surjective p := by
    intro x
    let e := Classical.choice (hFiberNonempty x)
    exact ⟨e.1, e.2⟩
  have hinj : Function.Injective p := by
    intro a b hab
    let a' : p ⁻¹' ({p a} : Set X) := ⟨a, by simp⟩
    let b' : p ⁻¹' ({p a} : Set X) := ⟨b, by simpa using hab.symm⟩
    exact congr_arg Subtype.val (@Subsingleton.elim _ (hFiberSubsingleton (p a)) a' b')
  let e := hp.isLocalHomeomorph.toHomeomorphOfBijective ⟨hinj, hsurj⟩
  exact ⟨e, rfl⟩

/-- A nonempty preconnected covering of a simply connected, locally
path-connected base is the underlying map of a homeomorphism. -/
theorem exists_homeomorph_of_isCoveringMap
    {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X]
    [Nonempty E] [PreconnectedSpace E]
    [SimplyConnectedSpace X] [LocPathConnectedSpace X]
    {p : E → X}
    (hp : IsCoveringMap p) :
    ∃ e : E ≃ₜ X, (e : E → X) = p := by
  let e₀ : E := Classical.choice inferInstance
  let x₀ : X := p e₀
  obtain ⟨s, hs, _⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀ e₀ rfl
  have hp_s : p ∘ s = id := by
    simpa using hs.2
  have hsurj : Function.Surjective p := by
    intro x
    exact ⟨s x, congr_fun hp_s x⟩
  have hsp : (s : X → E) ∘ p = id := by
    apply hp.eq_of_comp_eq
        (s.continuous.comp hp.continuous) continuous_id
        (a := e₀)
    · funext e
      exact congr_fun hp_s (p e)
    · exact hs.1
  have hinj : Function.Injective p := by
    intro a b hab
    calc
      a = s (p a) := (congr_fun hsp a).symm
      _ = s (p b) := by rw [hab]
      _ = b := congr_fun hsp b
  let e := hp.isLocalHomeomorph.toHomeomorphOfBijective ⟨hinj, hsurj⟩
  exact ⟨e, rfl⟩

end Packing
