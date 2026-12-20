import FixedSep.NetDiscs
import FixedSep.ConeChartTests
import FixedSep.FlatTests

/-!
# Controls for B2's assembly (the discs at the vertices of a net)

`exists_hub_needs_large_s` (negative control): without `16 ≤ s` the hub need not exist; the
octahedron is flat-separated by `1` and has no vertex of degree 6. Interface controls: B2's discs
give `mobius_matching`'s expansion at every cone point through `cone_disc_of_disc`
(`cone_mobius_of_sep`), the hub bounds of `hub_bounds_of_disc` (`hub_bounds_of_sep`), and (U1) and
(U2) on the edges from a vertex of degree 6 (`edge_bounds_of_flatSep`).
-/

set_option autoImplicit false

namespace FixedSep.NetDiscsTests

open FixedSep Net Seam LatChart LatDev ConeChart NetDiscs Tests FlatTests
open scoped Real

/-- **Largeness of `s` is needed** (negative control): `exists_hub` without `16 ≤ s` is false. The
octahedron is a prime 6-net flat-separated by `1`, and all its vertices have degree 4. -/
theorem exists_hub_needs_large_s : ¬ ∀ (N : Net) (hP : N.IsPrimeSixNet) (s : ℝ),
    N.FlatConeSeparated s → ∃ o₁ h₀ : Fin N.V, N.deg o₁ ≠ 6 ∧ N.deg h₀ = 6 ∧
      edist (N.vtxPt hP.1 o₁) (N.vtxPt hP.1 h₀) ≤ ENNReal.ofReal (s / 4) ∧
      ∀ c : Fin N.V, N.deg c ≠ 6 →
        ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀) := by
  intro H
  obtain ⟨-, h₀, -, h6, -⟩ := H octa octa_isPrimeSixNet 1 octa_flatConeSeparated_one
  have h4 : ∀ v : Fin 6, octa.deg v = 4 := by decide
  rw [h4 h₀] at h6
  exact absurd h6 (by norm_num)

/-- **The cone discs into the matching** (interface control): with the pole at `exists_hub`'s hub,
every cone point has `mobius_matching`'s second-order expansion at `ρ = 2K − 162`, through
`cone_disc_of_disc` (ConeChartTests' `cone_mobius`). -/
theorem cone_mobius_of_sep {N : Net} (hP : N.IsPrimeSixNet) {s : ℝ} (hs : 328050 ≤ s)
    (hsep : N.FlatConeSeparated s) :
    ∃ h₀ : Fin N.V, N.deg h₀ = 6 ∧ ∀ {Φ : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ},
      IsUniformizer hP h₀ Φ f → ∀ o : Fin N.V, N.deg o ≠ 6 → ∀ {r : ℝ} {u : ℂ}, 0 ≤ r →
        r ≤ 4 * √(s / 50) → ‖u‖ ≤ r ^ N.coneExp o / N.coneExp o →
        ‖ConeChartTests.coneZ N hP.1 f o u - ConeChartTests.coneZ N hP.1 f o 0 -
            deriv (ConeChartTests.coneZ N hP.1 f o) 0 * u *
              (1 + Germ.germCoeff (ConeChartTests.coneZ N hP.1 f o) 0 * u)‖ ≤
          227 * ‖deriv (ConeChartTests.coneZ N hP.1 f o) 0‖ * ‖u‖ *
            ((r / (2 * (s / 50) - 162)) ^ N.coneExp o) ^ 2 := by
  obtain ⟨-, h₀, -, -, -, hfar⟩ := exists_hub hP (by linarith) hsep
  obtain ⟨h6, -, -, hcone⟩ := net_discs hP hs hsep hfar
  refine ⟨h₀, h6, fun {Φ f} hU o ho r u hr hr4 hu => ?_⟩
  obtain ⟨hc, he, hR⟩ := hcone o ho
  exact ConeChartTests.cone_mobius hU hc he hR (by linarith) le_rfl hs le_rfl hr hr4 hu

/-- **The hub disc into the hub bounds** (interface control): `hub_bounds_of_disc` at
`ρ = 2K − 1 − √3/3` about `exists_hub`'s hub, in every frame (`net_discs`). -/
theorem hub_bounds_of_sep {N : Net} (hP : N.IsPrimeSixNet) {s : ℝ} (hs : 328050 ≤ s)
    (hsep : N.FlatConeSeparated s) :
    ∃ h₀ : Fin N.V, N.deg h₀ = 6 ∧ ∀ {Φ : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ},
      IsUniformizer hP h₀ Φ f → ∀ k₀ : ℕ, ∃ (k₁ : ℕ) (g : ℂ → ℂ),
        (∀ σ ∈ Metric.ball (0 : ℂ) (2 * (s / 50) - 1 - √3 / 3), σ ≠ 0 →
          σ⁻¹ + g σ = f (latChart hP.1 (devLabel N h₀ k₀) (σ / ω ^ k₁))) ∧
        (∀ n : ℕ, 1 ≤ n → ‖iteratedDeriv n g 0 / n.factorial‖ ≤
          1 / ((2 * (s / 50) - 1 - √3 / 3) ^ (n + 1) * Real.sqrt n)) ∧
        ∀ σ : ℂ, ‖σ‖ ≤ (2 * (s / 50) - 1 - √3 / 3) / 2 →
          ‖g σ - g 0‖ ≤ 2 * ‖σ‖ / (2 * (s / 50) - 1 - √3 / 3) ^ 2 ∧
            ‖deriv g σ - deriv g 0‖ ≤ 8 * ‖σ‖ / (2 * (s / 50) - 1 - √3 / 3) ^ 3 := by
  obtain ⟨-, h₀, -, -, -, hfar⟩ := exists_hub hP (by linarith) hsep
  obtain ⟨h6, hc, he, -⟩ := net_discs hP hs hsep hfar
  refine ⟨h₀, h6, fun {Φ f} hU k₀ => ?_⟩
  have h32 : √3 < 2 := DiscBound.sqrt_three_lt_two
  exact DiscBound.hub_bounds_of_disc hU h6 hc (he k₀) (by linarith) (le_of_eq (by ring))

/-- **The bulk discs into (U1) and (U2)** (interface control): about a vertex `x₀` at flat distance
at least `d` from every cone point, for `16 ≤ ρ ≤ min ((d − 8 − √3)/3) (s/2 − 2 − √3/3)`, (U1) on
each edge from `x₀` with neither end the pole (`abs_surfQ_le`), and, with the pole at flat distance
at least `ρ + 1 + √3/3` from `x₀`, (U2) (`abs_qOut_sub_le`). -/
theorem edge_bounds_of_flatSep {N : Net} {hP : N.IsPrimeSixNet} {h₀ x₀ : Fin N.V}
    {Φ : N.FlatPt ≃ₜ OnePoint ℂ} {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Φ f)
    (h6h : N.deg h₀ = 6) {s d : ℝ} (hsep : N.FlatConeSeparated s)
    (hd : ∀ c : Fin N.V, N.deg c ≠ 6 →
      ENNReal.ofReal d ≤ edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 c))
    {ρ : ℝ} (hρ16 : 16 ≤ ρ) (hρ : ρ ≤ min ((d - 8 - √3) / 3) (s / 2 - 2 - √3 / 3))
    {y z : Fin N.V} (hyz : (y, z) ∈ N.linkArcs x₀) :
    (x₀ ≠ h₀ → y ≠ h₀ → |DiscBound.surfQ hP.1 f x₀ y| ≤ 288 / ρ ^ 2) ∧
      (ENNReal.ofReal (ρ + 1 + √3 / 3) ≤ edist (N.vtxPt hP.1 x₀) (N.vtxPt hP.1 h₀) →
        |DiscBound.qOut hP.1 f y - DiscBound.qOut hP.1 f x₀| ≤ 2 / (ρ - 1)) := by
  obtain ⟨h6, hc, he⟩ := bulk_hyps_of_flatSep hP hsep hd (by linarith) hρ
  exact ⟨fun hx hy => DiscBound.abs_surfQ_le hU h6 h6h hx hc (he 0) hρ16 le_rfl hyz hy,
    fun hR => DiscBound.abs_qOut_sub_le hU h6 hc (he 0) hR (by linarith) le_rfl hyz⟩

end FixedSep.NetDiscsTests
