import FixedSep.ConeCover
import FixedSep.ConeChartTests

/-!
# The cone charts (C4d, part 2): controls
-/

set_option autoImplicit false

namespace FixedSep.ConeCoverTests

noncomputable section

open FixedSep Net FixedSep.LatChart FixedSep.LatDev FixedSep.Seam FixedSep.Tests FixedSep.FlatTests
  FixedSep.ChartTests FixedSep.ConeChart FixedSep.ConeChartTests Complex
open scoped Real

/-- **The exact distance needs the embedded hypothesis** (negative control): every vertex of the seven-vertex torus
has degree 6, so the cone hypothesis holds at every radius, but the point of norm 7 of the cone chart at the vertex
`0` on the ray of the developed labelling `0` is the vertex `0` itself, at flat distance `0`. -/
theorem edist_vtxPt_coneChart_needs_hemb : ¬ ∀ (N : Net) (h : N.IsTriSurface) (o : Fin N.V) (R : ℝ),
    (∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal R → N.deg v = 6) →
    ∀ ζ : ℂ, ‖ζ‖ ^ ((N.deg o : ℝ) / 6) + 1 + √3 / 3 < R →
      edist (N.vtxPt h.1 o) (coneChart N h.1 o ζ) = ENNReal.ofReal (‖ζ‖ ^ ((N.deg o : ℝ) / 6)) :=
    fun H => by
  obtain ⟨ζ, hn, hc⟩ := coneChart_vtx (o := (0 : Fin torus7.V)) torus7_isTriSurface 0 7 0 (by norm_num)
  have h6 : torus7.deg 0 = 6 := by decide
  have hp : torus7.coneExp 0 = 1 := by
    unfold Net.coneExp
    rw [h6]
    norm_num
  have h7 : ‖latPt ((7 : ℕ) : ℤ) ((0 : ℕ) : ℤ)‖ = 7 := by norm_num [latPt]
  have hr : ‖ζ‖ ^ ((torus7.deg 0 : ℝ) / 6) = 7 := by
    rw [hn, h7, hp, Real.rpow_one, h6]
    norm_num
  have hq : devQuad torus7 0 0 7 0 = 0 := by
    rw [devQuad_zero_right]
    decide
  have e := H torus7 torus7_isTriSurface 0 9
    (fun v _ _ => (by decide : ∀ v : Fin torus7.V, torus7.deg v = 6) v) ζ
    (by rw [hr]; nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
  rw [hc, hq, edist_self, hr] at e
  have := ENNReal.ofReal_eq_zero.1 e.symm
  linarith

/-- **The interface with the Möbius estimate at a point** (positive control): every point at flat distance at
most `4√K` from the cone point has a regular coordinate `u₀` meeting `DiscBound.mobius_matching`'s `hu` with `r`
its flat distance, so the second-order expansion of the cone chart holds there. -/
theorem cone_mobius_point {N : Net} {hP : N.IsPrimeSixNet} {h₀ : Fin N.V} {Φ : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} {o : Fin N.V} {R ρ s : ℝ} (hU : IsUniformizer hP h₀ Φ f)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal R →
      N.deg v = 6)
    (hemb : Set.InjOn (coneChart N hP.1 o) (Metric.ball 0 (R ^ N.coneExp o)))
    (hR : ENNReal.ofReal R ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 h₀)) (hρ0 : 0 < ρ)
    (hρ : ρ + 1 + √3 / 3 ≤ R) (hs : 328050 ≤ s) (hρs : 2 * (s / 50) - 162 ≤ ρ) {q : N.FlatPt}
    (hq : edist (N.vtxPt hP.1 o) q ≤ ENNReal.ofReal (4 * √(s / 50))) :
    ∃ u₀ : ℂ, coneZ N hP.1 f o u₀ = f q ∧
      ‖coneZ N hP.1 f o u₀ - coneZ N hP.1 f o 0 -
          deriv (coneZ N hP.1 f o) 0 * u₀ * (1 + Germ.germCoeff (coneZ N hP.1 f o) 0 * u₀)‖ ≤
        227 * ‖deriv (coneZ N hP.1 f o) 0‖ * ‖u₀‖ *
          (((edist (N.vtxPt hP.1 o) q).toReal / ρ) ^ N.coneExp o) ^ 2 := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have hret := devQuad_ne_of_injOn h hemb
  obtain ⟨h81, h160, -⟩ := DiscBound.disc_thresholds hs
  have h4 : 4 * √(s / 50) < ρ := by linarith
  have hq' : edist (N.vtxPt hP.1 o) q < ENNReal.ofReal ρ :=
    hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ0).2 h4)
  obtain ⟨u₀, hu₀, hn⟩ := exists_coneCoord h hcone hret hρ hq'
  refine ⟨u₀, by unfold coneZ; rw [hu₀], ?_⟩
  obtain ⟨hp, hZ, hinj⟩ := cone_disc_of_disc hU hcone hemb hR hρ0 hρ
  have hr4 : (edist (N.vtxPt hP.1 o) q).toReal ≤ 4 * √(s / 50) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hq
  have h' := (DiscBound.mobius_matching (Z := coneZ N hP.1 f o) (x := 0) hp hs hρs hZ hinj
    ENNReal.toReal_nonneg hr4 hn.le).2.2.2.1
  rwa [zero_add] at h'

end

end FixedSep.ConeCoverTests
