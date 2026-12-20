import Packing.Octahedron.CoveringAnchor
import Mathlib

/-!
# Final assembly: the conditional existence and uniqueness theorem, and the G4 radius-derivative
conclusion

The E-G chain tied together for the fixed block split `e`.  Every unproved input is a named
hypothesis of the theorems (never a structure field): `hmaps` (the region `Ω` of the Schur zero
locus projects into the base region `S`), `hproper` (the projection `Ω → S` is proper, the paper's
step E transported to these coordinates), `hregular` (one block split `e` is regular at every point
of `Ω`, a hypothesis stronger than the paper's point-dependent choice of a nonsingular block), and
the base topology as instance hypotheses.  Under them the projection is a homeomorphism (steps F and
G), so every base point has exactly one point of `Ω` over it.  The G4 wrapper states only that a
radius variation with vanishing edge sums vanishes; the paper's fixed-metric rigidity (G5) needs
more (the differentiation of `ℓ_uv = r_u + r_v`, C6-C7 for the opposite-entry derivatives, `Ġ = 0`,
and C1 for the Killing field) and is not stated here.  The full ledger of conditional inputs is in
the packet specification.
-/

namespace Packing.Octahedron

open Topology

section assembly

variable {e : BlockSplit}

/-- Existence and uniqueness, the paper's route (fixed `e`): for a nonempty preconnected region
`Ω` projecting properly into a simply connected, locally path-connected base `S`, with `e` regular
on all of `Ω`, every base point has exactly one point of `Ω` over it. -/
theorem existsUnique_projTo (Ω : TopologicalSpace.Opens (schurZeroLocus e)) [Nonempty Ω]
    [PreconnectedSpace Ω] (S : TopologicalSpace.Opens (OctVertex → ℝ)) [SimplyConnectedSpace S]
    [LocPathConnectedSpace S] (hmaps : ∀ p : Ω, projRestrict e Ω p ∈ S)
    (hproper : IsProperMap (projTo e Ω S hmaps)) (hregular : ∀ p : Ω, RegularZero e p.1.1)
    (y : S) : ∃! p : Ω, projTo e Ω S hmaps p = y :=
  (bijective_projTo_of_homeomorph Ω S hmaps
    (exists_homeomorph_projTo Ω S hmaps hproper hregular)).existsUnique y

/-- Existence and uniqueness, the singleton-fiber route (an alternative not in the paper): with `S`
path connected and one base point with exactly one point of `Ω` over it (which makes `Ω`
nonempty), every base point has exactly one. -/
theorem existsUnique_projTo_of_singleton_fiber (Ω : TopologicalSpace.Opens (schurZeroLocus e))
    (S : TopologicalSpace.Opens (OctVertex → ℝ)) [PathConnectedSpace S]
    (hmaps : ∀ p : Ω, projRestrict e Ω p ∈ S) (hproper : IsProperMap (projTo e Ω S hmaps))
    (hregular : ∀ p : Ω, RegularZero e p.1.1) (y₀ : S)
    (h₀ : ∃! p : Ω, projTo e Ω S hmaps p = y₀) (y : S) : ∃! p : Ω, projTo e Ω S hmaps p = y := by
  haveI : Nonempty Ω := ⟨h₀.exists.choose⟩
  exact (bijective_projTo_of_homeomorph Ω S hmaps
    (exists_homeomorph_projTo_of_singleton_fiber Ω S hmaps hproper hregular y₀ h₀)).existsUnique y

/-- The G4 radius-derivative conclusion as a function equality: a radius variation whose edge sums
vanish on every edge is zero.  This is not the paper's fixed-metric rigidity (G5). -/
theorem radiusDeriv_eq_zero_of_edge_sums_zero (d : OctVertex → ℝ)
    (h : ∀ u v, OctVertex.Adjacent u v → d u + d v = 0) : d = 0 :=
  funext fun v => eq_zero_of_edge_sums_zero d h v

end assembly

end Packing.Octahedron
