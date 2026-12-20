import FixedSep.Sweep
import FixedSep.DeckTests

/-!
# Controls for the sweep (B2 part 3, the degree-6 side)

`not_closing_needs_sphere` (negative control): `not_closing` over tri surfaces is false; the flat
7-vertex torus has no cone point and a closing vector. `abs_surfQ_le_of_sep` (interface control):
the disc bound from the cone-point hypotheses, through Deck's `abs_surfQ_le_of_noClose`.
-/

set_option autoImplicit false

namespace FixedSep.SweepTests

noncomputable section

open FixedSep Net Seam LatChart LatDev LatBand ConeChart Tests
open scoped Real

/-- **The sphere is needed** (negative control): `not_closing` with `IsTriSurface` in place of
`IsPrimeSixNet` is false. On the flat 7-vertex torus, with no cone point, `(1, 2)` closes at the
vertex `0`. -/
theorem not_closing_needs_sphere : ¬ ∀ (N : Net) (h : N.IsTriSurface) (x₀ : Fin N.V) (k₀ : ℕ)
    (R M : ℝ), N.deg x₀ = 6 →
    (∀ v : Fin N.V, edist (N.vtxPt h.1 x₀) (N.vtxPt h.1 v) < ENNReal.ofReal R → N.deg v = 6) →
    (∀ o : Fin N.V, N.deg o ≠ 6 → ∀ v : Fin N.V, v ≠ o →
      edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M → N.deg v = 6) →
    (∀ o : Fin N.V, N.deg o ≠ 6 → ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M →
      devQuad N o k a b ≠ o) →
    ∀ t : ℤ × ℤ, t ≠ 0 → ‖latZ t‖ < M → ‖latZ t‖ + 1 ≤ R →
      (‖latZ t‖ / 2 + 1) ^ 2 + (‖latZ t‖ / (2 * √3) + 3) ^ 2 ≤ (R - 1) ^ 2 →
      ¬(devLabel N x₀ k₀ t = x₀ ∧ devLabel N x₀ k₀ (t + ustep 0) = N.lv x₀ k₀) := by
  intro H
  have hsq := LatBandTests.sq_norm_latZ_seven (c := ((1 : ℤ), (2 : ℤ))) (by decide)
  have hn := norm_nonneg (latZ ((1 : ℤ), (2 : ℤ)))
  have hc3 : ‖latZ ((1 : ℤ), (2 : ℤ))‖ < 3 := by nlinarith
  have hs1 : (1 : ℝ) ≤ √3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have e1 : ‖latZ ((1 : ℤ), (2 : ℤ))‖ / (2 * √3) ≤ ‖latZ ((1 : ℤ), (2 : ℤ))‖ / 2 :=
    div_le_div_of_nonneg_left hn (by norm_num) (by linarith)
  have hA : ‖latZ ((1 : ℤ), (2 : ℤ))‖ / 2 + 1 ≤ 3 := by linarith
  have hB : ‖latZ ((1 : ℤ), (2 : ℤ))‖ / (2 * √3) + 3 ≤ 5 := by linarith
  have hA0 : 0 ≤ ‖latZ ((1 : ℤ), (2 : ℤ))‖ / 2 + 1 := by positivity
  have hB0 : 0 ≤ ‖latZ ((1 : ℤ), (2 : ℤ))‖ / (2 * √3) + 3 := by positivity
  exact H torus7 ChartTests.torus7_isTriSurface 0 0 10 3 (LatDevTests.torus7_deg 0)
    (fun v _ => LatDevTests.torus7_deg v) (fun o ho => absurd (LatDevTests.torus7_deg o) ho)
    (fun o ho => absurd (LatDevTests.torus7_deg o) ho) ((1 : ℤ), (2 : ℤ)) (by decide) hc3
    (by linarith) (by nlinarith [pow_le_pow_left₀ hA0 hA 2, pow_le_pow_left₀ hB0 hB 2])
    LatBandTests.torus7_close

/-- **The interface with the disc bound**: DiscBound's bound `288/ρ²` about a degree-6 vertex from
the cone-free hypothesis at `3R + 5` and, at every cone point, `hcone` and `hret` at
`M ≥ 2R + 2` (`no_short_closing` into Deck's `abs_surfQ_le_of_noClose`). -/
theorem abs_surfQ_le_of_sep {N : Net} {hP : N.IsPrimeSixNet} {h₀ x₀ : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    (h6 : N.deg x₀ = 6) (h6h : N.deg h₀ = 6) (hx₀ : x₀ ≠ h₀) {R M : ℝ}
    (hcone : ∀ v : Fin N.V, edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 v) < ENNReal.ofReal (3 * R + 5) →
      N.deg v = 6)
    (hconeM : ∀ o : Fin N.V, N.deg o ≠ 6 → ∀ v : Fin N.V, v ≠ o →
      edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal M → N.deg v = 6)
    (hretM : ∀ o : Fin N.V, N.deg o ≠ 6 → ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M →
      devQuad N o k a b ≠ o)
    (hRM : 2 * R + 2 ≤ M) {ρ : ℝ} (hρ16 : 16 ≤ ρ) (hρ : ρ + 1 + √3 / 3 ≤ R) {y z : Fin N.V}
    (hyz : (y, z) ∈ N.linkArcs x₀) (hy : y ≠ h₀) :
    |DiscBound.surfQ hP.1 f x₀ y| ≤ 288 / ρ ^ 2 := by
  have h3 : 0 ≤ √3 := Real.sqrt_nonneg 3
  exact DeckTests.abs_surfQ_le_of_noClose (k₀ := 0) hU h6 h6h hx₀ hcone
    (Sweep.no_short_closing hP h6 hcone hconeM hretM (by linarith) le_rfl hRM) hρ16 hρ hyz hy

end

end FixedSep.SweepTests
