import FixedSep.Harmonic

/-!
# Validation tests for harmonic and sub-mean-value functions on the flat surface

Lean controls 1–5 of the G1 spec `notes/g1-specs/2026-10-18-fixedsep-harmonic.md`, §3, for `FixedSep/Harmonic.lean`,
and control 6 of its §7 (G1 fix 2): the real part of the chart coordinate is harmonic; the squared chart distance
`sqd p` is sub-mean and not harmonic, and its negative is not sub-mean; the maximum principles need `W ≠ univ` and
`W.Nonempty`. The numerical checks are `notes/g1-specs/checks/harmonic_spec_check.py`.
-/

set_option autoImplicit false

open Complex Metric Real Set Filter Topology InnerProductSpace

namespace FixedSep.HarmonicTests

open FixedSep Net

variable {N : Net} [hF : Fact N.IsTriSurface]

/-- Control 1: the real part of the chart coordinate at `p` is harmonic at `p`. -/
theorem harmonicAtPt_chart_re (p : N.FlatPt) : HarmonicAtPt (fun q => (chartAt ℂ p q).re) p := by
  have hps : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have h : (fun q => (chartAt ℂ p q).re) ∘ (chartAt ℂ p).symm =ᶠ[𝓝 (chartAt ℂ p p)] fun ζ => ζ.re := by
    filter_upwards [(chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source hps)] with ζ hζ
    simp only [Function.comp_apply, (chartAt ℂ p).right_inv hζ]
  exact (harmonicAt_congr_nhds h).2 (analyticAt_id (𝕜 := ℂ) (z := chartAt ℂ p p)).harmonicAt_re

/-- The squared distance from `p` in the chart at `p`. -/
noncomputable def sqd (p : N.FlatPt) : N.FlatPt → ℝ := fun q => ‖chartAt ℂ p q - chartAt ℂ p p‖ ^ 2

theorem sqd_comp_symm {p : N.FlatPt} {ζ : ℂ} (hζ : ζ ∈ (chartAt ℂ p).target) :
    (sqd p ∘ (chartAt ℂ p).symm) ζ = ‖ζ - chartAt ℂ p p‖ ^ 2 := by
  simp only [sqd, Function.comp_apply, (chartAt ℂ p).right_inv hζ]

theorem sqd_self (p : N.FlatPt) : sqd p p = 0 := by simp [sqd]

/-- Over a circle of radius `ρ` about `p` inside the chart, the average of `sqd p` is `ρ²`. -/
theorem circleAverage_sqd {p : N.FlatPt} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : closedBall (chartAt ℂ p p) ρ ⊆ (chartAt ℂ p).target) :
    Real.circleAverage (sqd p ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ρ = ρ ^ 2 := by
  apply Real.circleAverage_const_on_circle
  intro ζ hζ
  rw [abs_of_pos hρ] at hζ
  rw [sqd_comp_symm (hsub (sphere_subset_closedBall hζ))]
  rw [mem_sphere, dist_eq_norm] at hζ
  rw [hζ]

/-- Control 2: `sqd p` is not harmonic at `p` (its circle averages are `ρ² ≠ 0`). -/
theorem not_harmonicAtPt_sqd (p : N.FlatPt) : ¬ HarmonicAtPt (sqd p) p := by
  intro hu
  obtain ⟨ρ₀, hρ₀, hsub, -, hmean⟩ := hu.exists_circleAverage_eq
  have hρ : ρ₀ / 2 ∈ Ioo 0 ρ₀ := ⟨half_pos hρ₀, half_lt_self hρ₀⟩
  have h := hmean _ hρ
  rw [circleAverage_sqd hρ.1 ((closedBall_subset_closedBall hρ.2.le).trans hsub), sqd_self] at h
  have : 0 < (ρ₀ / 2) ^ 2 := by positivity
  linarith

/-- Control 3: `sqd p` has the sub-mean-value property at `p`. -/
theorem submeanAt_sqd (p : N.FlatPt) : SubmeanAt (sqd p) p := by
  have hps : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (chartAt ℂ p).open_target (chartAt ℂ p p)
    ((chartAt ℂ p).map_source hps)
  have hsub : closedBall (chartAt ℂ p p) (ε / 2) ⊆ (chartAt ℂ p).target :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  refine ⟨ε / 2, half_pos hε, hsub, ?_, fun ρ hρ => ?_⟩
  · have hc : ContinuousOn (fun ζ : ℂ => ‖ζ - chartAt ℂ p p‖ ^ 2) (closedBall (chartAt ℂ p p) (ε / 2)) :=
      ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
    exact hc.congr fun ζ hζ => sqd_comp_symm (hsub hζ)
  · rw [circleAverage_sqd hρ.1 ((closedBall_subset_closedBall hρ.2.le).trans hsub), sqd_self]
    positivity

/-- Control 4: `-sqd p` does not have the sub-mean-value property at `p`. -/
theorem not_submeanAt_neg_sqd (p : N.FlatPt) : ¬ SubmeanAt (fun q => -sqd p q) p := by
  rintro ⟨ρ₀, hρ₀, hsub, -, hmean⟩
  have hρ : ρ₀ / 2 ∈ Ioo 0 ρ₀ := ⟨half_pos hρ₀, half_lt_self hρ₀⟩
  have hval : Real.circleAverage ((fun q => -sqd p q) ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) (ρ₀ / 2) =
      -(ρ₀ / 2) ^ 2 := by
    apply Real.circleAverage_const_on_circle
    intro ζ hζ
    rw [abs_of_pos hρ.1] at hζ
    have ht : ζ ∈ (chartAt ℂ p).target :=
      hsub (closedBall_subset_closedBall hρ.2.le (sphere_subset_closedBall hζ))
    have h1 := sqd_comp_symm ht
    simp only [Function.comp_apply] at h1 ⊢
    rw [h1]
    rw [mem_sphere, dist_eq_norm] at hζ
    rw [hζ]
  have h := hmean _ hρ
  rw [hval] at h
  simp only [sqd_self, neg_zero] at h
  have : 0 < (ρ₀ / 2) ^ 2 := by positivity
  linarith

omit hF in
/-- Control 5: the maximum principle needs `W ≠ univ`: for `W = univ` its conclusion fails even for a
constant. -/
theorem not_exists_frontier_univ :
    ¬ ∃ q ∈ frontier (univ : Set N.FlatPt), IsMaxOn (fun _ => (0 : ℝ)) (closure univ) q := by
  simp [frontier_univ]

/-- Control 6 (G1 fix 2): the maximum principles need `W.Nonempty`. For every net, `W = ∅` and the constant `0` meet
every other explicit hypothesis of `exists_mem_frontier_isMaxOn` and `exists_mem_frontier_isMaxOn_of_submean`, and
their common conclusion fails, since the frontier of `∅` is empty. -/
theorem empty_hyps_and_not_exists_frontier [Nonempty N.FlatPt] :
    (IsOpen (∅ : Set N.FlatPt) ∧ (∅ : Set N.FlatPt) ≠ univ ∧
      (∀ p ∈ (∅ : Set N.FlatPt), HarmonicAtPt (fun _ => (0 : ℝ)) p) ∧
      (∀ p ∈ (∅ : Set N.FlatPt), SubmeanAt (fun _ => (0 : ℝ)) p) ∧
      ContinuousOn (fun _ : N.FlatPt => (0 : ℝ)) (closure ∅)) ∧
    ¬ ∃ q ∈ frontier (∅ : Set N.FlatPt), IsMaxOn (fun _ => (0 : ℝ)) (closure ∅) q := by
  refine ⟨⟨isOpen_empty, Set.empty_ne_univ, fun p hp => hp.elim, fun p hp => hp.elim, continuousOn_const⟩, ?_⟩
  simp [frontier_empty]

end FixedSep.HarmonicTests
