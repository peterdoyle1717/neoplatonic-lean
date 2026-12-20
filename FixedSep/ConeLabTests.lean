import FixedSep.ConeLab
import FixedSep.ConeChartTests

/-!
# The cone disc embeds (B2, part 2): controls

At the cone point `0` of `net14`, of degree 4, the star of each neighbour is the six labels of its
neighbours in the cone, in rotational order (positive control). On the seven-vertex torus, all of
degree 6, the cone hypothesis holds at every radius, but the ray from the vertex `0` returns to it
after seven steps: the labels of `(0, 1, 0)` and `(0, 8, 0)` agree, and the cone chart is not
injective on `ball 0 8`, so both conclusions need the no-return hypothesis (negative controls). With
the cone hypothesis, no-return at `M` and the pole at flat distance at least `R`, the conclusions of
`cone_disc_of_disc` follow, its embedded hypothesis supplied by `injOn_coneChart_of_label` (interface
control).
-/

set_option autoImplicit false

namespace FixedSep.ConeLabTests

noncomputable section

open FixedSep Net FixedSep.LatChart FixedSep.LatDev FixedSep.Seam FixedSep.Tests FixedSep.FlatTests
  FixedSep.ChartTests FixedSep.ConeChart FixedSep.ConeLab Complex
open scoped Real

/-- **The stars of the neighbours** (positive control): at the cone point `0` of `net14`, of degree 4,
each neighbour has degree 6 and its star is the six labels of its neighbours in the cone, in
rotational order: the conclusion of `exists_lv_coneNbr` at the points `(k, 1, 0)`. -/
theorem net14_star : ∀ k : Fin 4, net14.deg (coneLab net14 0 ((k : ℕ), 1, 0)) = 6 ∧
    ∃ k₀ : Fin 6, ∀ n : Fin 6, net14.lv (coneLab net14 0 ((k : ℕ), 1, 0)) ((k₀ : ℕ) + (n : ℕ)) =
      coneLab net14 0 (coneNbr (net14.deg 0) n ((k : ℕ), 1, 0)) := by
  have hd : net14.deg 0 = 4 := by decide
  rw [hd]
  intro k
  fin_cases k <;> simp [Fin.exists_fin_succ, Fin.forall_fin_succ, coneLab, coneNbr, devQuad, devRay] <;> decide

/-- **Label injectivity needs no-return** (negative control): every vertex of the seven-vertex torus has
degree 6, so the cone hypothesis holds at every radius, but the labels of `(0, 1, 0)` and `(0, 8, 0)`,
of level sum `9 < 10`, are both `lv 0 0`. -/
theorem coneLab_inj_needs_hret : ¬ ∀ (N : Net) (h : N.IsTriSurface) (o : Fin N.V) (M : ℝ),
    (∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M → N.deg v = 6) →
    ∀ P P' : ℕ × ℕ × ℕ, 1 ≤ P.2.1 → 1 ≤ P'.2.1 →
    ((P.2.1 + P.2.2 + (P'.2.1 + P'.2.2) : ℕ) : ℝ) < M → coneLab N o P = coneLab N o P' →
    P.1 % N.deg o = P'.1 % N.deg o ∧ P.2 = P'.2 := fun H => by
  have he : coneLab torus7 0 (0, 1, 0) = coneLab torus7 0 (0, 8, 0) := by
    simp only [coneLab, devQuad_zero_right]
    decide
  have h2 := (H torus7 torus7_isTriSurface 0 10
    (fun v _ _ => (by decide : ∀ v : Fin torus7.V, torus7.deg v = 6) v) (0, 1, 0) (0, 8, 0) le_rfl
    (by norm_num) (by norm_num) he).2
  exact absurd h2 (by decide)

/-- **The embedding needs no-return** (negative control): on the seven-vertex torus the cone
hypothesis holds at every radius, `2 (2 · 8/√3 + 2) ≤ 40`, but the cone chart at the vertex `0` is not
injective on `ball 0 8`. -/
theorem injOn_coneChart_needs_hret : ¬ ∀ (N : Net) (h : N.IsTriSurface) (o : Fin N.V) (M R : ℝ),
    N.deg o ≤ 6 →
    (∀ v : Fin N.V, v ≠ o → edist (N.vtxPt h.1 o) (N.vtxPt h.1 v) < ENNReal.ofReal M → N.deg v = 6) →
    0 ≤ R → 2 * (2 * R / √3 + 2) ≤ M →
    Set.InjOn (coneChart N h.1 o) (Metric.ball 0 (R ^ N.coneExp o)) := fun H => by
  have h3 : (1 : ℝ) ≤ √3 := by
    rw [show (1 : ℝ) = √1 by rw [Real.sqrt_one]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hd : 2 * 8 / √3 ≤ 16 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hinj := H torus7 torus7_isTriSurface 0 40 8 (by decide)
    (fun v _ _ => (by decide : ∀ v : Fin torus7.V, torus7.deg v = 6) v) (by norm_num) (by linarith)
  exact devQuad_ne_of_injOn torus7_isTriSurface hinj 0 7 0 (by norm_num) (by norm_num [latPt])
    (by rw [devQuad_zero_right]; decide)

/-- **The interface with the cone disc** (positive control): with the cone hypothesis and no-return at
`M ≥ 2 (2R/√3 + 2)` and the pole at flat distance at least `R`, `injOn_coneChart_of_label` supplies the
embedded hypothesis of `cone_disc_of_disc`, whose conclusions are `mobius_matching`'s `hp`, `hZ`, `hinj`
at `x = 0`. -/
theorem cone_disc_of_label {N : Net} {hP : N.IsPrimeSixNet} {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} {o : Fin N.V} {M R : ℝ} (hU : IsUniformizer hP h₀ Z f)
    (hcone : ∀ v : Fin N.V, v ≠ o → edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) < ENNReal.ofReal M →
      N.deg v = 6)
    (hret : ∀ k a b : ℕ, 1 ≤ a → ‖latPt a b‖ < M → devQuad N o k a b ≠ o)
    (hRM : 2 * (2 * R / √3 + 2) ≤ M)
    (hR : ENNReal.ofReal R ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 h₀)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ + 1 + √3 / 3 ≤ R) :
    1 ≤ N.coneExp o ∧
      DifferentiableOn ℂ (fun u₀ => f (coneChart N hP.1 o (N.coneExp o * u₀)))
        (Metric.ball 0 (ρ ^ N.coneExp o / N.coneExp o)) ∧
      Set.InjOn (fun u₀ => f (coneChart N hP.1 o (N.coneExp o * u₀)))
        (Metric.ball 0 (ρ ^ N.coneExp o / N.coneExp o)) := by
  have h := isTriSurface_of_isPrimeSixNet hP
  have h6 : N.deg o ≤ 6 := (deg_le_maxDeg o).trans (isPrimeSixNet_parts hP).2.2.2.2.2
  have hs3 : 0 < √3 := by positivity
  have hR0 : 0 ≤ R := by linarith
  have hRM' : R ≤ M := by
    have : R ≤ 2 * R / √3 * √3 / 2 := by field_simp; rfl
    have h3 : √3 ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h0 : 0 ≤ 2 * R / √3 := by positivity
    nlinarith
  exact cone_disc_of_disc hU (fun v hv hd => hcone v hv (hd.trans_le (ENNReal.ofReal_le_ofReal hRM')))
    (injOn_coneChart_of_label h h6 hcone hret hR0 hRM) hR hρ0 hρ

end

end FixedSep.ConeLabTests
