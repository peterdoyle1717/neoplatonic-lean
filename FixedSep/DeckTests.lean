import FixedSep.Deck
import FixedSep.LatBandTests
import FixedSep.DiscBound

/-!
# The deck motion (B2, part 1): controls

On the seven-vertex torus every vertex has degree six, and the lattice points `0` and `(1, 2)`, both
in the disc of radius 3, carry the label `0`: the chart is not injective there, and the development
closes up along a nonzero lattice vector shorter than 8 (positive control). About the degree-six
vertex 1 of the prime 6-net `net14`, which has neighbours of degree four, the lattice points `(1, 1)`
and `(-1, 2)`, of norm `√3`, both carry the label 3, but their difference `(-2, 1)` carries the label
12, not 1: without the cone-free hypothesis two points with one label need not differ by a closing
vector (negative control). With no short closing vector, the chart's injectivity and the cone-free
hypothesis are the inputs of the disc bound `DiscBound.abs_surfQ_le` (interface control).
-/

set_option autoImplicit false

namespace FixedSep.DeckTests

noncomputable section

open FixedSep Net FixedSep.LatChart FixedSep.LatDev FixedSep.Seam FixedSep.Tests FixedSep.FlatTests
  FixedSep.ChartTests FixedSep.LatDevTests FixedSep.LatBandTests FixedSep.Deck Complex
open scoped Real

/-- **A chart that is not injective closes up** (positive control): on the torus the chart about
the vertex `0` sends `latZ (1, 2)` and `0`, both in the disc of radius 3, to the vertex `0`, so
`exists_close_of_not_injOn` applies with `r = 3` and `R = 14`. -/
theorem torus7_exists_close : ∃ t : ℤ × ℤ, t ≠ 0 ∧ ‖latZ t‖ < 8 ∧ devLabel torus7 0 0 t = 0 ∧
    devLabel torus7 0 0 (t + ustep 0) = torus7.lv 0 0 := by
  have hsq := sq_norm_latZ_seven (c := ((1 : ℤ), (2 : ℤ))) (by decide)
  have hn := norm_nonneg (latZ ((1 : ℤ), (2 : ℤ)))
  have hc0 : 0 < ‖latZ ((1 : ℤ), (2 : ℤ))‖ := by nlinarith
  have hc3 : ‖latZ ((1 : ℤ), (2 : ℤ))‖ < 3 := by nlinarith
  have hni : ¬ Set.InjOn (latChart torus7_isTriSurface.1 (devLabel torus7 0 0)) (Metric.ball 0 3) := by
    intro hinj
    have e : latChart torus7_isTriSurface.1 (devLabel torus7 0 0) (latZ ((1 : ℤ), (2 : ℤ))) =
        latChart torus7_isTriSurface.1 (devLabel torus7 0 0) 0 := by
      rw [latChart_latZ_vtxPt, latChart_devLabel_zero, torus7_close.1]
    have e0 := hinj (mem_ball_zero_iff.2 hc3) (mem_ball_zero_iff.2 (by rw [norm_zero]; norm_num)) e
    rw [e0, norm_zero] at hc0
    exact lt_irrefl _ hc0
  obtain ⟨t, ht0, htn, h1, h2⟩ := exists_close_of_not_injOn torus7_isTriSurface (torus7_deg 0)
    (R := 14) (fun v _ => torus7_deg v) (by norm_num) hni
  exact ⟨t, ht0, by linarith, h1, h2⟩

/-- **The deck motion needs the cone-free hypothesis** (negative control): about the degree-six
vertex 1 of `net14`, the lattice points `(1, 1)` and `(-1, 2)`, of norm `√3 < 2`, carry the label 3,
but their difference `(-2, 1)` carries the label 12, not 1, with `ρ = 2` and `R = 3 · 2 + √3/3 + 1`. -/
theorem devLabel_close_of_eq_needs_hcone : ¬ ∀ (N : Net), N.IsTriSurface → ∀ (x₀ : Fin N.V)
    (k₀ : ℕ) (R ρ : ℝ), N.deg x₀ = 6 → 3 * ρ + √3 / 3 + 1 ≤ R → ∀ u u' : ℤ × ℤ, ‖latZ u‖ < ρ →
    ‖latZ u'‖ < ρ → devLabel N x₀ k₀ u' = devLabel N x₀ k₀ u →
    devLabel N x₀ k₀ (u' - u) = x₀ ∧ devLabel N x₀ k₀ (u' - u + ustep 0) = N.lv x₀ k₀ := fun H => by
  have hn3 : ∀ u : ℤ × ℤ, latQ u = 3 → ‖latZ u‖ < 2 := fun u hu => by
    have e : ‖latZ u‖ ^ 2 = 3 := by
      rw [← latQ_cast, hu]
      norm_num
    nlinarith [norm_nonneg (latZ u)]
  have e1 : devLabel net14 1 0 ((1 : ℤ), (1 : ℤ)) = 3 := by
    simp [devLabel, devQuad, devRay]; decide
  have e2 : devLabel net14 1 0 ((-1 : ℤ), (2 : ℤ)) = 3 := by
    simp [devLabel, devQuad, devRay]; decide
  have e3 : devLabel net14 1 0 ((-2 : ℤ), (1 : ℤ)) = 12 := by
    simp [devLabel, devQuad, devRay]; decide
  have hc := (H net14 net14_isTriSurface 1 0 (3 * 2 + √3 / 3 + 1) 2 (by decide) le_rfl _ _
    (hn3 _ (by decide)) (hn3 _ (by decide)) (e2.trans e1.symm)).1
  have e4 : ((-1 : ℤ), (2 : ℤ)) - ((1 : ℤ), (1 : ℤ)) = ((-2 : ℤ), (1 : ℤ)) := by decide
  rw [e4, e3] at hc
  exact absurd hc (by decide)

/-- **The interface with the disc bound** (`DiscBound.abs_surfQ_le`): with the cone-free hypothesis
at `3R + 5` and no closing vector shorter than `2R + 2`, `injOn_latChart_of_noClose` gives the
chart's injectivity on the disc of radius `R`, and the cone-free hypothesis at `R` follows by
monotonicity: the bound `288/ρ²` on the edge term. -/
theorem abs_surfQ_le_of_noClose {N : Net} {hP : N.IsPrimeSixNet} {h₀ x₀ : Fin N.V} {k₀ : ℕ}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    (h6 : N.deg x₀ = 6) (h6h : N.deg h₀ = 6) (hx₀ : x₀ ≠ h₀) {R : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal (3 * R + 5) →
      N.deg v = 6)
    (hshort : ∀ t : ℤ × ℤ, t ≠ 0 → ‖latZ t‖ < 2 * R + 2 →
      ¬(devLabel N x₀ k₀ t = x₀ ∧ devLabel N x₀ k₀ (t + ustep 0) = N.lv x₀ k₀))
    {ρ : ℝ} (hρ16 : 16 ≤ ρ) (hρ : ρ + 1 + √3 / 3 ≤ R) {y z : Fin N.V}
    (hyz : (y, z) ∈ N.linkArcs x₀) (hy : y ≠ h₀) :
    |DiscBound.surfQ hP.1 f x₀ y| ≤ 288 / ρ ^ 2 := by
  have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hR : R ≤ 3 * R + 5 := by linarith
  exact DiscBound.abs_surfQ_le hU h6 h6h hx₀
    (fun v hv => hcone v (hv.trans_le (ENNReal.ofReal_le_ofReal hR)))
    (injOn_latChart_of_noClose (isTriSurface_of_isPrimeSixNet hP) h6 hcone le_rfl hshort)
    hρ16 hρ hyz hy

end

end FixedSep.DeckTests
