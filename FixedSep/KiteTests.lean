import FixedSep.Kite
import FixedSep.LatDevTests

/-!
# The kite lemma (B2, part 3): controls

Every vertex of the seven-vertex torus has degree six, so the cone-free hypothesis holds at
every radius, and the quadrant label `devQuad 0 0 1 2`, of norm `√7 < 3`, is the vertex `0`: the
kite lemma needs the degree bound (negative control). The vertex `0` of the octahedron has
degree four and the straight ray from it returns after three steps, `devQuad 0 0 3 0 = 0`:
without the cone-free hypothesis a cone point returns (negative control). With the kite lemma
the holomorphy of the uniformizer through the cone chart
(`ConeChart.differentiableOn_coneChart`) needs no `hret` at a cone point of degree at most five
(interface control).
-/

set_option autoImplicit false

namespace FixedSep.KiteTests

noncomputable section

open FixedSep Net FixedSep.LatDev FixedSep.ConeChart FixedSep.Tests FixedSep.ChartTests
  FixedSep.LatDevTests FixedSep.Kite Complex
open scoped Real

/-- **The kite lemma needs the degree bound** (negative control): on the torus every vertex has
degree six, so the cone-free hypothesis holds at `M = 3`, but `devQuad 0 0 1 2 = 0` at norm `√7`. -/
theorem hret_of_hcone_needs_deg : ¬ ∀ (N : Net) (h : N.IsTriSurface) (o : Fin N.V) (M : ℝ),
    (∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M →
      N.deg v = 6) →
    ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o := fun H => by
  have e : devQuad torus7 0 0 1 2 = 0 := by
    simp [devQuad, devRay]; decide
  have hn : ‖latPt ((1 : ℕ) : ℤ) ((2 : ℕ) : ℤ)‖ < 3 := by
    have h7 := norm_latPt_sq 1 2
    norm_num at h7
    simp only [Nat.cast_one, Nat.cast_ofNat]
    nlinarith [norm_nonneg (latPt 1 2)]
  exact H torus7 torus7_isTriSurface 0 3 (fun v _ _ => torus7_deg v) 0 1 2 le_rfl hn e

/-- **The kite lemma needs the cone-free hypothesis** (negative control): the vertex `0` of the
octahedron has degree four, and the straight ray from it returns after three steps. -/
theorem hret_of_hcone_needs_hcone : ¬ ∀ (N : Net), N.IsTriSurface → ∀ (o : Fin N.V),
    N.deg o ≤ 5 → ∀ M : ℝ, ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o :=
  fun H => by
  have e : devQuad octa 0 0 3 0 = 0 := by
    simp [devQuad, devRay]; decide
  have hn : ‖latPt ((3 : ℕ) : ℤ) ((0 : ℕ) : ℤ)‖ < 4 := by
    have h9 := norm_latPt_sq 3 0
    norm_num at h9
    simp only [Nat.cast_ofNat, Nat.cast_zero]
    nlinarith [norm_nonneg (latPt 3 0)]
  exact H octa octa_isTriSurface 0 (by decide) 4 0 3 0 (by norm_num) hn e

/-- **The uniformizer through the cone chart without `hret`** (interface control): at a cone point
of degree at most five, `hret_of_hcone` supplies `ConeChart.differentiableOn_coneChart`'s `hret`. -/
theorem differentiableOn_coneChart_of_hcone {N : Net} {hP : N.IsPrimeSixNet} {h₀ o : Fin N.V}
    {Z : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f)
    (hd5 : N.deg o ≤ 5) {R : ℝ}
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hR : ENNReal.ofReal R ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 h₀)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ + 1 + √3 / 3 ≤ R) :
    DifferentiableOn ℂ (f ∘ coneChart N hP.1 o) (Metric.ball 0 (ρ ^ N.coneExp o)) :=
  differentiableOn_coneChart hU hcone
    (hret_of_hcone (isTriSurface_of_isPrimeSixNet hP) hd5 hcone) hR hρ0 hρ

end

end FixedSep.KiteTests
