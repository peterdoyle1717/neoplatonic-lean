import Packing.NeoAF
import Packing.Covering

/-!
# Conditional packing theorem

This theorem is a dependency ledger with a genuine global conclusion.  The
Neo-AF and flex hypotheses yield pointwise reduced rigidity.  The one supplied
analytic hypothesis includes the index-zero argument and inverse-function
theorem needed to turn that rigidity into local charts.  Properness and the
topological hypotheses then give unique existence and continuous dependence.
-/

namespace Packing

universe u v w z

/-- The strict packing realization map is a homeomorphism, conditional on the
pointwise Neo-AF bridge, the infinitesimal-to-local theorem, properness, and
the topology of the full realization and metric spaces. -/
theorem packing_homeomorph_of_neoAF
    {Realization : Type u} {Metric : Type v}
    [TopologicalSpace Realization] [TopologicalSpace Metric]
    [T2Space Realization]
    [Nonempty Realization] [PreconnectedSpace Realization]
    [SimplyConnectedSpace Metric] [LocPathConnectedSpace Metric]
    (Flex : Realization → Type w)
    (Comparison : Realization → Type z)
    [∀ x, AddCommGroup (Flex x)] [∀ x, Module ℝ (Flex x)]
    [∀ x, AddCommGroup (Comparison x)] [∀ x, Module ℝ (Comparison x)]
    (B : ∀ x, LinearMap.BilinForm ℝ (Comparison x))
    (φ : ∀ x, Flex x →ₗ[ℝ] Comparison x)
    (p : Realization → Metric)
    (hRadicalFree : ∀ x, RadicalFree (B x))
    (hBridge : ∀ x, MapsFlexesToRadical (B x) (φ x))
    (hBridgeInjective : ∀ x, Function.Injective (φ x))
    (hInfinitesimalToLocal :
      ∀ x, Subsingleton (Flex x) →
        ∃ e : OpenPartialHomeomorph Realization Metric,
          x ∈ e.source ∧ p = e)
    (hProper : IsProperMap p) :
    ∃ e : Realization ≃ₜ Metric, (e : Realization → Metric) = p := by
  have hRigid : ∀ x, Subsingleton (Flex x) := fun x ↦
    subsingleton_of_mapsFlexesToRadical
      (hRadicalFree x) (hBridge x) (hBridgeInjective x)
  have hLocal : IsLocalHomeomorph p := fun x ↦
    hInfinitesimalToLocal x (hRigid x)
  have hCover : IsCoveringMap p :=
    isCoveringMap_of_isProperMap_isLocalHomeomorph hProper hLocal
  exact exists_homeomorph_of_isCoveringMap hCover

/-- The same local Neo-AF package with a one-fiber anchor instead of source
preconnectedness and simple connectedness of the metric base.  An ideal anchor
can feed this theorem only after a collar result transfers it to the strict
covering space. -/
theorem packing_homeomorph_of_neoAF_of_singleton_fiber
    {Realization : Type u} {Metric : Type v}
    [TopologicalSpace Realization] [TopologicalSpace Metric]
    [T2Space Realization] [PathConnectedSpace Metric]
    (Flex : Realization → Type w)
    (Comparison : Realization → Type z)
    [∀ x, AddCommGroup (Flex x)] [∀ x, Module ℝ (Flex x)]
    [∀ x, AddCommGroup (Comparison x)] [∀ x, Module ℝ (Comparison x)]
    (B : ∀ x, LinearMap.BilinForm ℝ (Comparison x))
    (φ : ∀ x, Flex x →ₗ[ℝ] Comparison x)
    (p : Realization → Metric)
    (hRadicalFree : ∀ x, RadicalFree (B x))
    (hBridge : ∀ x, MapsFlexesToRadical (B x) (φ x))
    (hBridgeInjective : ∀ x, Function.Injective (φ x))
    (hInfinitesimalToLocal :
      ∀ x, Subsingleton (Flex x) →
        ∃ e : OpenPartialHomeomorph Realization Metric,
          x ∈ e.source ∧ p = e)
    (hProper : IsProperMap p)
    (m₀ : Metric)
    (hSingletonFiber : ∃! r : Realization, p r = m₀) :
    ∃ e : Realization ≃ₜ Metric, (e : Realization → Metric) = p := by
  have hRigid : ∀ x, Subsingleton (Flex x) := fun x ↦
    subsingleton_of_mapsFlexesToRadical
      (hRadicalFree x) (hBridge x) (hBridgeInjective x)
  have hLocal : IsLocalHomeomorph p := fun x ↦
    hInfinitesimalToLocal x (hRigid x)
  have hCover : IsCoveringMap p :=
    isCoveringMap_of_isProperMap_isLocalHomeomorph hProper hLocal
  exact exists_homeomorph_of_isCoveringMap_of_singleton_fiber
    hCover m₀ hSingletonFiber

/-- Being the underlying map of a homeomorphism gives one realization over
each point of the supplied `Metric` type.  The theorem does not define which
edge assignments belong to that type. -/
theorem unique_preimage_of_exists_homeomorph
    {Realization : Type u} {Metric : Type v}
    [TopologicalSpace Realization] [TopologicalSpace Metric]
    {p : Realization → Metric}
    (h : ∃ e : Realization ≃ₜ Metric, (e : Realization → Metric) = p) :
    ∀ m : Metric, ∃! r : Realization, p r = m := by
  obtain ⟨e, rfl⟩ := h
  intro m
  refine ⟨e.symm m, e.apply_symm_apply m, ?_⟩
  intro r hr
  apply e.injective
  exact hr.trans (e.apply_symm_apply m).symm

/-- Existence and uniqueness over the supplied metric domain, under the same
explicit lemma package.  For the packing conjecture, `Metric` is to be
instantiated by `StrictCPMetric N`, not by arbitrary edge assignments. -/
theorem packing_unique_realization_of_neoAF
    {Realization : Type u} {Metric : Type v}
    [TopologicalSpace Realization] [TopologicalSpace Metric]
    [T2Space Realization]
    [Nonempty Realization] [PreconnectedSpace Realization]
    [SimplyConnectedSpace Metric] [LocPathConnectedSpace Metric]
    (Flex : Realization → Type w)
    (Comparison : Realization → Type z)
    [∀ x, AddCommGroup (Flex x)] [∀ x, Module ℝ (Flex x)]
    [∀ x, AddCommGroup (Comparison x)] [∀ x, Module ℝ (Comparison x)]
    (B : ∀ x, LinearMap.BilinForm ℝ (Comparison x))
    (φ : ∀ x, Flex x →ₗ[ℝ] Comparison x)
    (p : Realization → Metric)
    (hRadicalFree : ∀ x, RadicalFree (B x))
    (hBridge : ∀ x, MapsFlexesToRadical (B x) (φ x))
    (hBridgeInjective : ∀ x, Function.Injective (φ x))
    (hInfinitesimalToLocal :
      ∀ x, Subsingleton (Flex x) →
        ∃ e : OpenPartialHomeomorph Realization Metric,
          x ∈ e.source ∧ p = e)
    (hProper : IsProperMap p) :
    ∀ m : Metric, ∃! r : Realization, p r = m :=
  unique_preimage_of_exists_homeomorph <|
    packing_homeomorph_of_neoAF Flex Comparison B φ p
      hRadicalFree hBridge hBridgeInjective hInfinitesimalToLocal hProper

end Packing
