import FixedSep.Dipole

/-!
# Validation tests for the dipole at a vertex

Lean controls 1–12 of the G1 spec `notes/g1-specs/2026-10-18-fixedsep-dipole-v2.md`, §3, for `FixedSep/Dipole.lean`,
and control 13 of its §7 (G1 fix 1): the kernel is not zero inside the disc, and with `μ` in place of `μ̄` not zero on
its circle; `Re (μ/ζ)` is not continuous at `0`, and the dipole is not harmonic at the vertex; without `μ ≠ 0` the
conclusion of `exists_dipole` holds for `0`; fixed points modulo constants are not unique, but their drift is; the
contraction factor is below `1` exactly because `r < R`; `logRatio` is `0` and `1` on the two circles, and the annulus
is nonempty; the iterates vanish at the base point; the combined moment vanishes only for zero drifts; and
`c · logRatio` is not continuous at the vertex for `c ≠ 0`, so the drift terms must cancel. The numerical checks are
`notes/g1-specs/checks/dipole_v2_spec_check_v2.py`.
-/

set_option autoImplicit false

open Complex Metric Real Set Filter Topology InnerProductSpace

namespace FixedSep.DipoleTests

open FixedSep Net
open scoped Manifold

/-- Control 1: the kernel is not zero inside the disc: `dipKer R 1 (R/2) = 3/(2R)`. -/
theorem dipKer_half {R : ℝ} (hR : 0 < R) : dipKer R 1 ((R / 2 : ℝ) : ℂ) = 3 / (2 * R) := by
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have h : 1 * ((R / 2 : ℝ) : ℂ)⁻¹ - (starRingEnd ℂ) 1 * ((R / 2 : ℝ) : ℂ) / (R : ℂ) ^ 2 =
      ((3 / (2 * R) : ℝ) : ℂ) := by
    rw [map_one]
    push_cast
    field_simp
    ring
  rw [dipKer, h, Complex.ofReal_re]

/-- Control 2: with `μ` in place of `μ̄` the kernel is not zero on the circle: for `μ = i` it is `2/R` at
`ζ = R i`. -/
theorem wrong_conj_kernel {R : ℝ} (hR : 0 < R) :
    (I * ((R : ℂ) * I)⁻¹ - I * ((R : ℂ) * I) / (R : ℂ) ^ 2).re = 2 / R ∧ ‖(R : ℂ) * I‖ = R := by
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  refine ⟨?_, by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]⟩
  have h : I * ((R : ℂ) * I)⁻¹ - I * ((R : ℂ) * I) / (R : ℂ) ^ 2 = ((2 / R : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [h, Complex.ofReal_re]

/-- Control 3: `Re (μ/ζ)` is not continuous at `0` for `μ ≠ 0`. -/
theorem not_continuousAt_mul_inv_re {μ : ℂ} (hμ : μ ≠ 0) :
    ¬ ContinuousAt (fun ζ : ℂ => (μ * ζ⁻¹).re) 0 := by
  intro h
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 h 1 one_pos
  have hn : 0 < ‖μ‖ := norm_pos_iff.2 hμ
  set t : ℝ := min (δ / (2 * ‖μ‖)) (1 / 2) with ht
  have ht0 : 0 < t := lt_min (div_pos hδ (by positivity)) (by norm_num)
  have htδ : t * ‖μ‖ < δ := by
    have h1 : t ≤ δ / (2 * ‖μ‖) := min_le_left _ _
    have h2 : δ / (2 * ‖μ‖) * ‖μ‖ = δ / 2 := by field_simp
    nlinarith
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hdist : dist ((t : ℂ) * μ) 0 < δ := by
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact htδ
  have h1 := hball hdist
  have hre : (μ * ((t : ℂ) * μ)⁻¹).re = t⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hμ, mul_one, ← Complex.ofReal_inv, Complex.ofReal_re]
  have h0 : (μ * (0 : ℂ)⁻¹).re = 0 := by simp
  simp only [hre, h0, Real.dist_eq, sub_zero, abs_of_pos (inv_pos.2 ht0)] at h1
  linarith [(one_lt_inv₀ ht0).2 ht1]

variable {N : Net} [hF : Fact N.IsTriSurface]

/-- Control 4: the dipole of `exists_dipole` is not harmonic at the vertex (the singularity is genuine; in
particular no constant satisfies the conclusion). -/
theorem not_harmonicAt_of_dipole {v : Fin N.V} {U : N.FlatPt → ℝ} {μ : ℂ} (hμ : μ ≠ 0)
    (hU : HarmonicAt (fun ζ => U ((N.vertexChart hF.out v).symm ζ) - (μ * ζ⁻¹).re) 0) :
    ¬ HarmonicAt (fun ζ => U ((N.vertexChart hF.out v).symm ζ)) 0 := by
  intro h
  have h2 := h.sub hU
  have h3 : ((fun ζ => U ((N.vertexChart hF.out v).symm ζ)) -
      fun ζ => U ((N.vertexChart hF.out v).symm ζ) - (μ * ζ⁻¹).re) = fun ζ : ℂ => (μ * ζ⁻¹).re := by
    funext ζ
    simp
  rw [h3] at h2
  exact not_continuousAt_mul_inv_re hμ h2.1.continuousAt

/-- Control 5: without `μ ≠ 0` the conclusion of `exists_dipole` holds for `U = 0`, `μ = 0`. -/
theorem dipole_conclusion_zero (v : Fin N.V) :
    (∀ x, x ≠ N.vtxPt hF.out.1 v → HarmonicAtPt (fun _ => (0 : ℝ)) x) ∧
      HarmonicAt (fun ζ => (fun _ : N.FlatPt => (0 : ℝ)) ((N.vertexChart hF.out v).symm ζ) -
        ((0 : ℂ) * ζ⁻¹).re) 0 := by
  refine ⟨fun x _ => harmonicAtPt_const 0 x, ?_⟩
  have h : (fun ζ : ℂ => (fun _ : N.FlatPt => (0 : ℝ)) ((N.vertexChart hF.out v).symm ζ) -
      ((0 : ℂ) * ζ⁻¹).re) = fun _ => 0 := by
    funext ζ
    simp
  rw [h]
  exact harmonicAt_const 0

/-- Control 6: fixed points modulo constants are never unique (`g + a` is one with the same drift), so the
iteration must be normalized. -/
theorem dipT_fixed_add_const [PreconnectedSpace N.FlatPt] {v : Fin N.V} {r R : ℝ} {μ : ℂ} (hr : 0 < r)
    (hrR : r < R) (hRt : R < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 R)) {c : ℝ}
    (hfix : EqOn (dipT v r R μ g) (fun x => g x + c) (chartSphere (N.vertexChart hF.out v) 0 R)) (a : ℝ) :
    EqOn (dipT v r R μ fun y => g y + a) (fun x => (g x + a) + c)
      (chartSphere (N.vertexChart hF.out v) 0 R) := fun x hx => by
  have h0 := dipT_add_const (μ := μ) hr hrR hRt hg a
    (((chartSphere_subset_chartExterior hrR hRt).trans subset_closure) hx)
  have h1 : dipT v r R μ g x = g x + c := hfix hx
  rw [h0]
  show dipT v r R μ g x + a = g x + a + c
  rw [h1]
  ring

/-- Control 7: the drift of a fixed point modulo constants is determined by it. -/
theorem drift_unique {v : Fin N.V} {r R : ℝ} {μ : ℂ} (hR : 0 ≤ R) {g : N.FlatPt → ℝ} {c c' : ℝ}
    (h₁ : EqOn (dipT v r R μ g) (fun x => g x + c) (chartSphere (N.vertexChart hF.out v) 0 R))
    (h₂ : EqOn (dipT v r R μ g) (fun x => g x + c') (chartSphere (N.vertexChart hF.out v) 0 R)) : c = c' := by
  obtain ⟨x, hx⟩ := chartSphere_nonempty_of_nonneg (N.vertexChart hF.out v) hR
  have h3 : g x + c = g x + c' := (h₁ hx).symm.trans (h₂ hx)
  linarith

/-- Control 8: the contraction factor is below `1` exactly because `r < R` (it is `1` at `r = R`). -/
theorem contraction_lt_one {r R : ℝ} (hr : 0 < r) (hrR : r < R) : 2 * r / (R + r) < 1 := by
  rw [div_lt_one (by linarith)]
  linarith

theorem contraction_eq_one {r : ℝ} (hr : 0 < r) : 2 * r / (r + r) = 1 := by
  rw [div_eq_one_iff_eq (by linarith)]
  ring

/-- Control 9: `logRatio` is `0` on the inner circle and `1` on the outer one. -/
theorem logRatio_inner {v : Fin N.V} {r R : ℝ} (hr : 0 < r) (hrt : r < (√3 / 2) ^ N.coneExp v) {x : N.FlatPt}
    (hx : x ∈ chartSphere (N.vertexChart hF.out v) 0 r) : logRatio v r R x = 0 := by
  have h := ((mem_chartSphere (closedBall_subset_vertexChart_target hrt)).1 hx).2
  rw [mem_sphere_zero_iff_norm] at h
  rw [logRatio, h, div_self hr.ne', Real.log_one, zero_div]

theorem logRatio_outer {v : Fin N.V} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hRt : R < (√3 / 2) ^ N.coneExp v) {x : N.FlatPt} (hx : x ∈ chartSphere (N.vertexChart hF.out v) 0 R) :
    logRatio v r R x = 1 := by
  have h := ((mem_chartSphere (closedBall_subset_vertexChart_target hRt)).1 hx).2
  rw [mem_sphere_zero_iff_norm] at h
  rw [logRatio, h, div_self (Real.log_pos ((one_lt_div hr).2 hrR)).ne']

/-- Control 10: the open annulus of the identity is not empty. -/
theorem annulus_nonempty {v : Fin N.V} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hRt : R < (√3 / 2) ^ N.coneExp v) :
    (chartBall (N.vertexChart hF.out v) 0 R ∩ chartExterior (N.vertexChart hF.out v) 0 r).Nonempty := by
  have h1 : r < (r + R) / 2 := by linarith
  have h2 : (r + R) / 2 < R := by linarith
  obtain ⟨x, hx⟩ := chartSphere_nonempty_of_nonneg (N.vertexChart hF.out v) (by linarith : 0 ≤ (r + R) / 2)
  exact ⟨x, chartSphere_subset_chartBall h2 hRt hx, chartSphere_subset_chartExterior h1 (h2.trans hRt) hx⟩

/-- Control 11: the iterates vanish at the base point. -/
theorem dipIter_base {v : Fin N.V} {r R : ℝ} {μ : ℂ} (x₀ : N.FlatPt) (n : ℕ) :
    dipIter v r R μ x₀ (n + 1) x₀ = 0 :=
  sub_self _

/-- Control 12: the moment of the combination `c₂ V₁ − c₁ V₂` is nonzero exactly when `(c₁, c₂) ≠ 0`. -/
theorem combo_moment_eq_zero_iff (c₁ c₂ : ℝ) : (c₂ : ℂ) - c₁ * I = 0 ↔ c₁ = 0 ∧ c₂ = 0 := by
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact ⟨h2, h1⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Control 13: `c` times `logRatio` is not continuous at the vertex for `c ≠ 0`. Lean's `log 0 = 0` gives it the
value `0` there, but along the chart it tends to `∓∞`; so the `logRatio` terms in `exists_dipole` must cancel. -/
theorem not_continuousAt_logRatio {v : Fin N.V} {r R : ℝ} (hr : 0 < r) (hrR : r < R) {c : ℝ} (hc : c ≠ 0) :
    ¬ ContinuousAt (fun x => c * logRatio v r R x) (N.vtxPt hF.out.1 v) := by
  intro h
  have hL : Real.log (R / r) ≠ 0 := (Real.log_pos ((one_lt_div hr).2 hrR)).ne'
  have h0 : (0 : ℂ) ∈ (N.vertexChart hF.out v).target := by
    rw [← vertexChart_vtxPt v]
    exact (N.vertexChart hF.out v).map_source (vtxPt_mem_source v)
  have hof : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hγ : Tendsto (fun t : ℝ => (N.vertexChart hF.out v).symm (t : ℂ)) (𝓝[>] 0)
      (𝓝 (N.vtxPt hF.out.1 v)) := by
    simpa only [vertexChart_symm_zero] using ((N.vertexChart hF.out v).continuousAt_symm h0).tendsto.comp hof
  have hdiv : Tendsto (fun t : ℝ => t / r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_id.div_const r).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos ht hr
  have hev : (fun t : ℝ => c * logRatio v r R ((N.vertexChart hF.out v).symm (t : ℂ)) * (Real.log (R / r) / c))
      =ᶠ[𝓝[>] 0] fun t => Real.log (t / r) := by
    filter_upwards [hof.eventually ((N.vertexChart hF.out v).open_target.mem_nhds h0), self_mem_nhdsWithin]
      with t ht htp
    rw [logRatio, (N.vertexChart hF.out v).right_inv ht, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mem_Ioi.1 htp)]
    field_simp
  exact (Real.tendsto_log_nhdsGT_zero.comp hdiv).not_tendsto (disjoint_nhds_atBot _).symm
    (((h.tendsto.comp hγ).mul_const _).congr' hev)

end FixedSep.DipoleTests
