import Mathlib

/-!
# Potential theory on a disc (blueprint node C0.1)

G1 spec `notes/g1-specs/2026-10-18-fixedsep-disc.md` (APPROVE WITH FIXES; the fixes, both to the validation, in
its §7). The Dirichlet problem on a disc by Mathlib's Poisson integral, with the plane facts that C0.2–C0.4 use, so
that those steps are about the surface only.

* `poissonInt c R g w` is the normalized circle average of `poissonKernel c w * g`; `dirichletDisc c R g` is the
  Poisson integral on the open disc and `g` elsewhere.
* Existence (`dirichletDisc_spec`): for `g` continuous on the circle, `dirichletDisc c R g` is harmonic on the open
  disc, continuous on the closed disc and equal to `g` on the circle. Harmonicity from
  `P[g] = 2 Re C[g] − mean g` (`poissonInt_eq`), `C` the Cauchy integral, analytic by Mathlib's power series;
  boundary values (`tendsto_poissonInt`, the limit within the disc, every direction) by the approximate-identity
  estimate.
* Uniqueness and comparison: `poissonInt_eq_of_harmonicContOnCl` (from Mathlib's Poisson representation),
  `eqOn_dirichletDisc`, `poissonInt_mono`, `poissonInt_add_const`, `abs_poissonInt_sub_poissonInt_le`.
* The kernel bounds `(R − ρ)/(R + ρ) ≤ P ≤ (R + ρ)/(R − ρ)` for `‖w − c‖ ≤ ρ < R`, Harnack's inequality
  (`harnack`) and the oscillation bound `2ρ/(R + ρ) · (b − a)` behind C0.4's contraction
  (`abs_poissonInt_sub_le`).
* Maximum principles through the maximum modulus principle applied to `exp F`, `u = Re F` near the point
  (`eventually_eq_of_isLocalMax`, `eqOn_of_isPreconnected_of_isMaxOn`); for functions with only a sub-mean-value
  property, which C0.2 needs, `eqOn_of_le_of_le_circleAverage`.
* Harmonicity under holomorphic maps (`harmonicAt_comp`), uniform limits on the closed disc
  (`harmonicContOnCl_of_tendstoUniformlyOn`), and Harnack's principle for increasing sequences converging at every
  point of the disc (`harmonicOnNhd_of_monotone`, the form C0.3 uses).
-/

set_option autoImplicit false

open Complex Metric Real Set Filter Topology InnerProductSpace

namespace FixedSep

/-- The Poisson integral of `g` over the circle `sphere c R`, evaluated at `w`. -/
noncomputable def poissonInt (c : ℂ) (R : ℝ) (g : ℂ → ℝ) (w : ℂ) : ℝ :=
  Real.circleAverage (fun z => poissonKernel c w z * g z) c R

/-- The Cauchy integral of `g` over the circle `sphere c R`, evaluated at `w`. -/
noncomputable def cauchyInt (c : ℂ) (R : ℝ) (g : ℂ → ℝ) (w : ℂ) : ℂ :=
  (2 * π * I)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • (g z : ℂ)

variable {c w z : ℂ} {R : ℝ} {g : ℂ → ℝ}

theorem sub_ne_zero_of_mem_sphere_of_mem_ball (hz : z ∈ sphere c R) (hw : w ∈ ball c R) :
    z - w ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  rw [h, mem_sphere] at hz
  rw [mem_ball] at hw
  linarith

theorem poissonKernel_eq_of_mem (hz : z ∈ sphere c R) :
    poissonKernel c w z = (R ^ 2 - dist w c ^ 2) / dist z w ^ 2 := by
  rw [poissonKernel_def, show z - c - (w - c) = z - w by ring, ← dist_eq_norm, ← dist_eq_norm,
    ← dist_eq_norm, mem_sphere.1 hz]

theorem poissonKernel_pos (hz : z ∈ sphere c R) (hw : w ∈ ball c R) : 0 < poissonKernel c w z := by
  rw [poissonKernel_eq_of_mem hz]
  have h2 : dist w c < R := hw
  have h3 : 0 ≤ dist w c := dist_nonneg
  apply div_pos
  · nlinarith
  · exact pow_pos (dist_pos.2 (sub_ne_zero.1 (sub_ne_zero_of_mem_sphere_of_mem_ball hz hw))) 2

/-- On the circle, the Poisson kernel is `Re (2 (z - c)/(z - w)) - 1`. -/
theorem poissonKernel_eq_re (hz : z ∈ sphere c R) (hw : w ∈ ball c R) :
    poissonKernel c w z = (2 * ((z - c) / (z - w))).re - 1 := by
  have hzw := sub_ne_zero_of_mem_sphere_of_mem_ball hz hw
  have e : herglotzRieszKernel c w z = 2 * ((z - c) / (z - w)) - 1 := by
    rw [herglotzRieszKernel_def, show z - c - (w - c) = z - w by ring]
    field_simp
    ring
  rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, e, sub_re, one_re]

theorem continuousOn_poissonKernel (hw : w ∈ ball c R) :
    ContinuousOn (poissonKernel c w) (sphere c R) := by
  have : ∀ z ∈ sphere c R, ‖z - c - (w - c)‖ ^ 2 ≠ 0 := fun z hz => by
    rw [show z - c - (w - c) = z - w by ring]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero_of_mem_sphere_of_mem_ball hz hw))
  change ContinuousOn (fun z => (‖z - c‖ ^ 2 - ‖w - c‖ ^ 2) / ‖z - c - (w - c)‖ ^ 2) (sphere c R)
  exact ContinuousOn.div (by fun_prop) (by fun_prop) this

theorem circleIntegrable_poissonKernel_mul (hR : 0 ≤ R) (hw : w ∈ ball c R)
    (hg : ContinuousOn g (sphere c R)) :
    CircleIntegrable (fun z => poissonKernel c w z * g z) c R :=
  ((continuousOn_poissonKernel hw).mul hg).circleIntegrable hR

/-- The Poisson integral is `2 Re` of the Cauchy integral minus the mean. -/
theorem poissonInt_eq (hR : 0 < R) (hw : w ∈ ball c R) (hg : ContinuousOn g (sphere c R)) :
    poissonInt c R g w = 2 * (cauchyInt c R g w).re - Real.circleAverage g c R := by
  have hRa : |R| = R := abs_of_pos hR
  have hgc : ContinuousOn (fun z => (g z : ℂ)) (sphere c R) := continuous_ofReal.comp_continuousOn hg
  have hq : ContinuousOn (fun z => (z - c) / (z - w)) (sphere c R) :=
    ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun z hz => sub_ne_zero_of_mem_sphere_of_mem_ball hz hw)
  have hI1 : CircleIntegrable (fun z => 2 * ((z - c) / (z - w)) * (g z : ℂ)) c R :=
    ((continuousOn_const.mul hq).mul hgc).circleIntegrable hR.le
  have hI2 : CircleIntegrable (fun z => (2 * ((z - c) / (z - w)) * (g z : ℂ)).re) c R :=
    (continuous_re.comp_continuousOn ((continuousOn_const.mul hq).mul hgc)).circleIntegrable hR.le
  have hI3 : CircleIntegrable g c R := hg.circleIntegrable hR.le
  -- the kernel identity on the circle
  have h1 : poissonInt c R g w = Real.circleAverage
      (fun z => (2 * ((z - c) / (z - w)) * (g z : ℂ)).re - g z) c R := by
    unfold poissonInt
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [hRa] at hz
    simp only
    rw [poissonKernel_eq_re hz hw, mul_comm (2 * ((z - c) / (z - w))) (g z : ℂ), re_ofReal_mul]
    ring
  rw [h1, Real.circleAverage_fun_sub hI2 hI3]
  congr 1
  -- the real part commutes with the average
  have h2 : Real.circleAverage (fun z => (2 * ((z - c) / (z - w)) * (g z : ℂ)).re) c R =
      (Real.circleAverage (fun z => 2 * ((z - c) / (z - w)) * (g z : ℂ)) c R).re :=
    reCLM.circleAverage_comp_comm hI1
  rw [h2, Real.circleAverage_eq_circleIntegral hR.ne']
  -- the average of `(z - c)/(z - w) g` is the Cauchy integral
  have h3 : (∮ z in C(c, R), (z - c)⁻¹ • (2 * ((z - c) / (z - w)) * (g z : ℂ))) =
      ∮ z in C(c, R), (2 : ℂ) • ((z - w)⁻¹ • (g z : ℂ)) := by
    apply circleIntegral.integral_congr hR.le
    intro z hz
    have hzc : z - c ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      subst h
      rw [mem_sphere, dist_self] at hz
      exact hR.ne' hz.symm
    have hzw := sub_ne_zero_of_mem_sphere_of_mem_ball hz hw
    simp only [smul_eq_mul]
    field_simp
  rw [h3, circleIntegral.integral_smul, cauchyInt]
  generalize (∮ z in C(c, R), (z - w)⁻¹ • (g z : ℂ)) = J
  generalize (2 * (π : ℂ) * I)⁻¹ = a
  simp only [smul_eq_mul, mul_re, mul_im, re_ofNat, im_ofNat, zero_mul, sub_zero, add_zero]
  ring

/-- The Cauchy integral is analytic inside the circle. -/
theorem analyticAt_cauchyInt (hR : 0 < R) (hg : ContinuousOn g (sphere c R)) (hw : w ∈ ball c R) :
    AnalyticAt ℂ (cauchyInt c R g) w := by
  have hgc : ContinuousOn (fun z => (g z : ℂ)) (sphere c R) := continuous_ofReal.comp_continuousOn hg
  let R' : NNReal := ⟨R, hR.le⟩
  have hp := hasFPowerSeriesOn_cauchy_integral (R := R') (hgc.circleIntegrable hR.le) hR
  refine hp.analyticAt_of_mem ?_
  rw [Metric.mem_eball, edist_dist]
  rw [mem_ball] at hw
  exact (ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg ENNReal.coe_ne_top).2 (by simpa [R'] using hw)

/-- The Poisson integral is harmonic inside the circle. -/
theorem harmonicOnNhd_poissonInt (hR : 0 < R) (hg : ContinuousOn g (sphere c R)) :
    HarmonicOnNhd (poissonInt c R g) (ball c R) := by
  intro w hw
  have he : poissonInt c R g =ᶠ[𝓝 w]
      fun x => (2 : ℝ) • (cauchyInt c R g x).re - Real.circleAverage g c R := by
    filter_upwards [isOpen_ball.mem_nhds hw] with x hx
    rw [poissonInt_eq hR hx hg, smul_eq_mul]
  rw [harmonicAt_congr_nhds he]
  exact ((analyticAt_cauchyInt hR hg hw).harmonicAt_re.const_smul).sub (harmonicAt_const _)

/-- The Poisson kernel has mass one. -/
theorem circleAverage_poissonKernel (hw : w ∈ ball c R) :
    Real.circleAverage (poissonKernel c w) c R = 1 := by
  have h := (InnerProductSpace.harmonicContOnCl_const (c := (1 : ℝ)) (s := ball c R)).circleAverage_poissonKernel_smul hw
  have e : (poissonKernel c w • fun _ : ℂ => (1 : ℝ)) = poissonKernel c w := by
    ext z; simp
  rwa [e] at h

/-- **Boundary values**: the Poisson integral tends to `g z₀` at a point `z₀` of the circle. -/
theorem tendsto_poissonInt (hR : 0 < R) (hg : ContinuousOn g (sphere c R)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ sphere c R) :
    Tendsto (poissonInt c R g) (𝓝[ball c R] z₀) (𝓝 (g z₀)) := by
  have hRa : |R| = R := abs_of_pos hR
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousWithinAt_iff.1 (hg z₀ hz₀) (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hg
  set M' := |M| + 1 with hM'def
  have hM' : 0 < M' := by positivity
  have hgM : ∀ x ∈ sphere c R, |g x| ≤ M' := fun x hx => by
    have := hM x hx
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self M]
  refine ⟨min (δ / 2) (ε * δ ^ 2 / (32 * M' * R)), by positivity, fun w hw hwz => ?_⟩
  have hw1 : dist w z₀ < δ / 2 := lt_of_lt_of_le hwz (min_le_left _ _)
  have hw2 : dist w z₀ < ε * δ ^ 2 / (32 * M' * R) := lt_of_lt_of_le hwz (min_le_right _ _)
  have hwc : dist w c < R := hw
  have hz₀c : dist z₀ c = R := hz₀
  set K := R ^ 2 - dist w c ^ 2 with hK
  have hKpos : 0 < K := by nlinarith [dist_nonneg (x := w) (y := c)]
  have hKle : K ≤ 2 * R * dist w z₀ := by
    have h1 : R - dist w c ≤ dist w z₀ := by
      have := dist_triangle z₀ w c
      rw [hz₀c, dist_comm z₀ w] at this
      linarith
    nlinarith [dist_nonneg (x := w) (y := c)]
  -- integrability
  have hP := continuousOn_poissonKernel hw
  have hIP : CircleIntegrable (poissonKernel c w) c R := hP.circleIntegrable hR.le
  have hIPg : CircleIntegrable (fun z => poissonKernel c w z * g z) c R :=
    (hP.mul hg).circleIntegrable hR.le
  have hIPc : CircleIntegrable (fun z => poissonKernel c w z * g z₀) c R :=
    (hP.mul continuousOn_const).circleIntegrable hR.le
  -- the difference as one average
  have hsplit : Real.circleAverage (fun z => poissonKernel c w z * (g z - g z₀)) c R =
      poissonInt c R g w - g z₀ := by
    simp_rw [mul_sub]
    rw [Real.circleAverage_fun_sub hIPg hIPc, poissonInt]
    congr 1
    have e : (fun z => poissonKernel c w z * g z₀) = fun z => g z₀ • poissonKernel c w z := by
      ext z; rw [smul_eq_mul, mul_comm]
    rw [e, Real.circleAverage_fun_smul, circleAverage_poissonKernel hw, smul_eq_mul, mul_one]
  -- the pointwise bound on the circle
  have hpt : ∀ x ∈ sphere c |R|, |poissonKernel c w x * (g x - g z₀)| ≤
      ε / 2 * poissonKernel c w x + 8 * M' * K / δ ^ 2 := by
    intro x hx
    rw [hRa] at hx
    have hPx := poissonKernel_pos hx hw
    rw [abs_mul, abs_of_pos hPx]
    have h8 : 0 ≤ 8 * M' * K / δ ^ 2 := by positivity
    by_cases hxz : dist x z₀ < δ
    · have := hδg hx hxz
      rw [Real.dist_eq] at this
      nlinarith
    · push Not at hxz
      have hxw : δ / 2 ≤ dist x w := by
        have := dist_triangle x w z₀
        linarith [dist_comm w z₀]
      have hPle : poissonKernel c w x ≤ 4 * K / δ ^ 2 := by
        rw [poissonKernel_eq_of_mem hx, div_le_div_iff₀ (pow_pos (by linarith) 2) (by positivity)]
        have : δ ^ 2 ≤ 4 * dist x w ^ 2 := by nlinarith
        nlinarith
      have hgd : |g x - g z₀| ≤ 2 * M' := by
        have := abs_sub (g x) (g z₀)
        linarith [hgM x hx, hgM z₀ hz₀]
      have : poissonKernel c w x * |g x - g z₀| ≤ 4 * K / δ ^ 2 * (2 * M') :=
        mul_le_mul hPle hgd (abs_nonneg _) (by positivity)
      have e : 4 * K / δ ^ 2 * (2 * M') = 8 * M' * K / δ ^ 2 := by ring
      nlinarith
  have hIabs : CircleIntegrable (|fun z => poissonKernel c w z * (g z - g z₀)|) c R :=
    (continuous_abs.comp_continuousOn (hP.mul (hg.sub continuousOn_const))).circleIntegrable hR.le
  have hIbd : CircleIntegrable (fun z => ε / 2 * poissonKernel c w z + 8 * M' * K / δ ^ 2) c R :=
    ((continuousOn_const.mul hP).add continuousOn_const).circleIntegrable hR.le
  have hmono := Real.circleAverage_mono hIabs hIbd hpt
  have havg : Real.circleAverage (fun z => ε / 2 * poissonKernel c w z + 8 * M' * K / δ ^ 2) c R =
      ε / 2 + 8 * M' * K / δ ^ 2 := by
    have hI1 : CircleIntegrable (fun z => ε / 2 * poissonKernel c w z) c R :=
      (continuousOn_const.mul hP).circleIntegrable hR.le
    have hI2 : CircleIntegrable (fun _ : ℂ => 8 * M' * K / δ ^ 2) c R :=
      continuousOn_const.circleIntegrable hR.le
    rw [Real.circleAverage_fun_add hI1 hI2, Real.circleAverage_const]
    have e : (fun z => ε / 2 * poissonKernel c w z) = fun z => (ε / 2) • poissonKernel c w z := by
      ext z; rw [smul_eq_mul]
    rw [e, Real.circleAverage_fun_smul, circleAverage_poissonKernel hw, smul_eq_mul, mul_one]
  rw [Real.dist_eq, ← hsplit]
  calc |Real.circleAverage (fun z => poissonKernel c w z * (g z - g z₀)) c R|
      ≤ Real.circleAverage (|fun z => poissonKernel c w z * (g z - g z₀)|) c R :=
        Real.abs_circleAverage_le_circleAverage_abs
    _ ≤ ε / 2 + 8 * M' * K / δ ^ 2 := hmono.trans_eq havg
    _ < ε := by
        have h16 : 8 * M' * K / δ ^ 2 ≤ 16 * M' * R * dist w z₀ / δ ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith
        have h17 : 16 * M' * R * dist w z₀ / δ ^ 2 < ε / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          have := (lt_div_iff₀ (by positivity : (0:ℝ) < 32 * M' * R)).1 hw2
          nlinarith
        linarith

open Classical in
/-- The solution of the Dirichlet problem on the disc `ball c R` with boundary values `g`: the Poisson
integral inside, `g` outside. -/
noncomputable def dirichletDisc (c : ℂ) (R : ℝ) (g : ℂ → ℝ) (w : ℂ) : ℝ :=
  if w ∈ ball c R then poissonInt c R g w else g w

theorem dirichletDisc_of_mem_ball (hw : w ∈ ball c R) : dirichletDisc c R g w = poissonInt c R g w := by
  simp [dirichletDisc, hw]

theorem dirichletDisc_of_not_mem_ball (hw : w ∉ ball c R) : dirichletDisc c R g w = g w := by
  simp [dirichletDisc, hw]

/-- **C0.1, the Dirichlet problem on a disc**: for `g` continuous on the circle, `dirichletDisc c R g` is
harmonic in the disc, continuous on its closure, and equal to `g` on the circle. -/
theorem dirichletDisc_spec (hR : 0 < R) (hg : ContinuousOn g (sphere c R)) :
    HarmonicContOnCl (dirichletDisc c R g) (ball c R) ∧
      EqOn (dirichletDisc c R g) g (sphere c R) := by
  have hsph : ∀ {x : ℂ}, x ∈ sphere c R → x ∉ ball c R := fun hx hb => by
    rw [mem_sphere] at hx; rw [mem_ball] at hb; linarith
  have hloc : ∀ {x : ℂ}, x ∈ ball c R → dirichletDisc c R g =ᶠ[𝓝 x] poissonInt c R g := fun hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact dirichletDisc_of_mem_ball hy
  have hharm : HarmonicOnNhd (dirichletDisc c R g) (ball c R) := fun x hx =>
    (harmonicAt_congr_nhds (hloc hx)).2 (harmonicOnNhd_poissonInt hR hg x hx)
  refine ⟨⟨hharm, ?_⟩, fun x hx => dirichletDisc_of_not_mem_ball (hsph hx)⟩
  rw [closure_ball c hR.ne', ← ball_union_sphere]
  intro x hx
  rcases hx with hx | hx
  · exact ((hharm x hx).1.continuousAt.continuousWithinAt)
  · have hx' : dirichletDisc c R g x = g x := dirichletDisc_of_not_mem_ball (hsph hx)
    refine ContinuousWithinAt.union ?_ ?_
    · rw [ContinuousWithinAt, hx']
      refine (tendsto_poissonInt hR hg hx).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (dirichletDisc_of_mem_ball hy).symm
    · refine (hg x hx).congr (fun y hy => dirichletDisc_of_not_mem_ball (hsph hy)) hx'

/-! ## Uniqueness, comparison and the oscillation bound -/

/-- A harmonic function continuous on the closed disc is the Poisson integral of its boundary values. -/
theorem poissonInt_eq_of_harmonicContOnCl {u : ℂ → ℝ} (hu : HarmonicContOnCl u (ball c R))
    (hw : w ∈ ball c R) (hug : EqOn u g (sphere c R)) : poissonInt c R g w = u w := by
  have hR : 0 < R := pos_of_mem_ball hw
  rw [← hu.circleAverage_poissonKernel_smul hw, poissonInt]
  apply Real.circleAverage_congr_sphere
  intro z hz
  rw [abs_of_pos hR] at hz
  change poissonKernel c w z * g z = poissonKernel c w z * u z
  rw [hug hz]

/-- **Uniqueness**: a harmonic function continuous on the closed disc with boundary values `g` is
`dirichletDisc c R g` there. -/
theorem eqOn_dirichletDisc {u : ℂ → ℝ} (hu : HarmonicContOnCl u (ball c R))
    (hug : EqOn u g (sphere c R)) : EqOn u (dirichletDisc c R g) (closedBall c R) := by
  intro x hx
  rw [← ball_union_sphere] at hx
  rcases hx with hb | hs
  · rw [dirichletDisc_of_mem_ball hb, poissonInt_eq_of_harmonicContOnCl hu hb hug]
  · have hnb : x ∉ ball c R := fun hb => by
      rw [mem_sphere] at hs; rw [mem_ball] at hb; linarith
    rw [dirichletDisc_of_not_mem_ball hnb, hug hs]

theorem poissonInt_mono {g₁ g₂ : ℂ → ℝ} (hw : w ∈ ball c R) (hg₁ : ContinuousOn g₁ (sphere c R))
    (hg₂ : ContinuousOn g₂ (sphere c R)) (h : ∀ z ∈ sphere c R, g₁ z ≤ g₂ z) :
    poissonInt c R g₁ w ≤ poissonInt c R g₂ w := by
  have hR := pos_of_mem_ball hw
  apply Real.circleAverage_mono (circleIntegrable_poissonKernel_mul hR.le hw hg₁)
    (circleIntegrable_poissonKernel_mul hR.le hw hg₂)
  intro z hz
  rw [abs_of_pos hR] at hz
  exact mul_le_mul_of_nonneg_left (h z hz) (poissonKernel_pos hz hw).le

theorem poissonInt_add_const (hw : w ∈ ball c R) (hg : ContinuousOn g (sphere c R)) (a : ℝ) :
    poissonInt c R (fun z => g z + a) w = poissonInt c R g w + a := by
  have hR := pos_of_mem_ball hw
  unfold poissonInt
  simp_rw [mul_add]
  have hI : CircleIntegrable (fun z => poissonKernel c w z * a) c R :=
    ((continuousOn_poissonKernel hw).mul continuousOn_const).circleIntegrable hR.le
  rw [Real.circleAverage_fun_add (circleIntegrable_poissonKernel_mul hR.le hw hg) hI]
  congr 1
  have e : (fun z => poissonKernel c w z * a) = fun z => a • poissonKernel c w z := by
    ext z; rw [smul_eq_mul, mul_comm]
  rw [e, Real.circleAverage_fun_smul, circleAverage_poissonKernel hw, smul_eq_mul, mul_one]

/-- Harnack's lower bound for the kernel at points of norm at most `ρ < R`. -/
theorem poissonKernel_ge {ρ : ℝ} (hρ : ρ < R) (hz : z ∈ sphere c R) (hw : ‖w - c‖ ≤ ρ) :
    (R - ρ) / (R + ρ) ≤ poissonKernel c w z := by
  have ht := norm_nonneg (w - c)
  have hwb : w ∈ ball c R := by rw [mem_ball, dist_eq_norm]; linarith
  have h1 : (R - ‖w - c‖) / (R + ‖w - c‖) ≤ poissonKernel c w z := by
    rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
    exact le_re_herglotzRieszKernel hz hwb
  refine le_trans ?_ h1
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ R by linarith)]

/-- The Poisson integral of `g` with values in `[a, b]`, at a point of norm at most `ρ < R`, lies in an
interval of length `(1 - m)(b - a)`, `m = (R - ρ)/(R + ρ)`, that does not depend on the point. -/
theorem poissonInt_sub_mem {a b ρ : ℝ} (hρ : ρ < R) (hw : ‖w - c‖ ≤ ρ)
    (hg : ContinuousOn g (sphere c R)) (hab : ∀ z ∈ sphere c R, a ≤ g z ∧ g z ≤ b) :
    (R - ρ) / (R + ρ) * Real.circleAverage (fun z => g z - a) c R ≤ poissonInt c R g w - a ∧
      poissonInt c R g w - a ≤ (R - ρ) / (R + ρ) * Real.circleAverage (fun z => g z - a) c R +
        (1 - (R - ρ) / (R + ρ)) * (b - a) := by
  have ht := norm_nonneg (w - c)
  have hwb : w ∈ ball c R := by rw [mem_ball, dist_eq_norm]; linarith
  have hR : 0 < R := pos_of_mem_ball hwb
  have hRa : |R| = R := abs_of_pos hR
  set m := (R - ρ) / (R + ρ) with hm
  have hga : ContinuousOn (fun z => g z - a) (sphere c R) := hg.sub continuousOn_const
  have hshift : poissonInt c R g w - a = poissonInt c R (fun z => g z - a) w := by
    have := poissonInt_add_const hwb hga a
    simp only [sub_add_cancel] at this
    rw [this]; ring
  have hP := continuousOn_poissonKernel hwb
  have hIPh : CircleIntegrable (fun z => poissonKernel c w z * (g z - a)) c R :=
    (hP.mul hga).circleIntegrable hR.le
  have hIh : CircleIntegrable (fun z => g z - a) c R := hga.circleIntegrable hR.le
  rw [hshift]
  constructor
  · have hI : CircleIntegrable (fun z => m * (g z - a)) c R :=
      (continuousOn_const.mul hga).circleIntegrable hR.le
    have hmono := Real.circleAverage_mono hI hIPh (fun z hz => by
      rw [hRa] at hz
      exact mul_le_mul_of_nonneg_right (poissonKernel_ge hρ hz hw) (sub_nonneg.2 (hab z hz).1))
    have e : (fun z => m * (g z - a)) = fun z => m • (g z - a) := by ext z; rw [smul_eq_mul]
    rw [e, Real.circleAverage_fun_smul, smul_eq_mul] at hmono
    exact hmono
  · have hI1 : CircleIntegrable (fun z => m * (g z - a)) c R :=
      (continuousOn_const.mul hga).circleIntegrable hR.le
    have hI2 : CircleIntegrable (fun z => (poissonKernel c w z - m) * (b - a)) c R :=
      ((hP.sub continuousOn_const).mul continuousOn_const).circleIntegrable hR.le
    have hmono := Real.circleAverage_mono hIPh (hI1.add hI2) (fun z hz => by
      rw [hRa] at hz
      have h1 := poissonKernel_ge hρ hz hw
      have h2 := hab z hz
      have : (poissonKernel c w z - m) * (g z - a) ≤ (poissonKernel c w z - m) * (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      simp only [Pi.add_apply]
      nlinarith)
    have hsum : Real.circleAverage ((fun z => m * (g z - a)) + fun z => (poissonKernel c w z - m) * (b - a)) c R
        = m * Real.circleAverage (fun z => g z - a) c R + (1 - m) * (b - a) := by
      rw [Real.circleAverage_add hI1 hI2]
      have e1 : (fun z => m * (g z - a)) = fun z => m • (g z - a) := by ext z; rw [smul_eq_mul]
      have e2 : (fun z => (poissonKernel c w z - m) * (b - a)) =
          fun z => (b - a) • (poissonKernel c w z - m) := by ext z; rw [smul_eq_mul, mul_comm]
      have hIm : CircleIntegrable (fun _ : ℂ => m) c R := continuousOn_const.circleIntegrable hR.le
      rw [e1, e2, Real.circleAverage_fun_smul, Real.circleAverage_fun_smul,
        Real.circleAverage_fun_sub (hP.circleIntegrable hR.le) hIm, circleAverage_poissonKernel hwb,
        Real.circleAverage_const, smul_eq_mul, smul_eq_mul]
      ring
    rw [hsum] at hmono
    exact hmono

/-- **Oscillation bound**: on the closed disc of radius `ρ < R` the Poisson integral of `g` with values in
`[a, b]` oscillates by at most `2ρ/(R + ρ) · (b - a)`. -/
theorem abs_poissonInt_sub_le {a b ρ : ℝ} (hρ : ρ < R) {w₁ w₂ : ℂ} (hw₁ : ‖w₁ - c‖ ≤ ρ)
    (hw₂ : ‖w₂ - c‖ ≤ ρ) (hg : ContinuousOn g (sphere c R))
    (hab : ∀ z ∈ sphere c R, a ≤ g z ∧ g z ≤ b) :
    |poissonInt c R g w₁ - poissonInt c R g w₂| ≤ 2 * ρ / (R + ρ) * (b - a) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hw₁
  have h1 := poissonInt_sub_mem hρ hw₁ hg hab
  have h2 := poissonInt_sub_mem hρ hw₂ hg hab
  have hRρ : R + ρ ≠ 0 := (by linarith : (0 : ℝ) < R + ρ).ne'
  have e : 1 - (R - ρ) / (R + ρ) = 2 * ρ / (R + ρ) := by
    rw [eq_div_iff hRρ, sub_mul, one_mul, div_mul_cancel₀ (R - ρ) hRρ]
    ring
  rw [e] at h1 h2
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## Harnack, the local maximum principle, limits and holomorphic changes of variable -/

/-- Harnack's upper bound for the kernel at points of norm at most `ρ < R`. -/
theorem poissonKernel_le {ρ : ℝ} (hρ : ρ < R) (hz : z ∈ sphere c R) (hw : ‖w - c‖ ≤ ρ) :
    poissonKernel c w z ≤ (R + ρ) / (R - ρ) := by
  have ht := norm_nonneg (w - c)
  have hwb : w ∈ ball c R := by rw [mem_ball, dist_eq_norm]; linarith
  have h1 : poissonKernel c w z ≤ (R + ‖w - c‖) / (R - ‖w - c‖) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
    exact re_herglotzRieszKernel_le hz hwb
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hw (show (0 : ℝ) ≤ R by linarith)]

/-- **Harnack's inequality** on a disc: for `u` harmonic on the disc, continuous on its closure and
nonnegative on the circle, `(R - ρ)/(R + ρ) u(c) ≤ u(w) ≤ (R + ρ)/(R - ρ) u(c)` when `‖w - c‖ ≤ ρ < R`. -/
theorem harnack {u : ℂ → ℝ} {ρ : ℝ} (hu : HarmonicContOnCl u (ball c R)) (hρ : ρ < R)
    (hw : ‖w - c‖ ≤ ρ) (hpos : ∀ z ∈ sphere c R, 0 ≤ u z) :
    (R - ρ) / (R + ρ) * u c ≤ u w ∧ u w ≤ (R + ρ) / (R - ρ) * u c := by
  have ht := norm_nonneg (w - c)
  have hwb : w ∈ ball c R := by rw [mem_ball, dist_eq_norm]; linarith
  have hR : 0 < R := pos_of_mem_ball hwb
  have hRa : |R| = R := abs_of_pos hR
  have hcont : ContinuousOn u (sphere c R) := hu.continuousOn_ball.mono sphere_subset_closedBall
  have hrep : poissonInt c R u w = u w :=
    poissonInt_eq_of_harmonicContOnCl hu hwb (fun _ _ => rfl)
  have hmean : Real.circleAverage u c R = u c := by
    have h' := hu
    rw [← hRa] at h'
    exact _root_.HarmonicContOnCl.circleAverage_eq h'
  rw [← hrep, ← hmean]
  unfold poissonInt
  have hP := continuousOn_poissonKernel hwb
  have hIPu : CircleIntegrable (fun z => poissonKernel c w z * u z) c R :=
    (hP.mul hcont).circleIntegrable hR.le
  have hIm : ∀ m : ℝ, CircleIntegrable (fun z => m * u z) c R := fun m =>
    (continuousOn_const.mul hcont).circleIntegrable hR.le
  have hsm : ∀ m : ℝ, Real.circleAverage (fun z => m * u z) c R = m * Real.circleAverage u c R := by
    intro m
    have e : (fun z => m * u z) = fun z => m • u z := by ext z; rw [smul_eq_mul]
    rw [e, Real.circleAverage_fun_smul, smul_eq_mul]
  constructor
  · rw [← hsm]
    apply Real.circleAverage_mono (hIm _) hIPu
    intro z hz
    rw [hRa] at hz
    exact mul_le_mul_of_nonneg_right (poissonKernel_ge hρ hz hw) (hpos z hz)
  · rw [← hsm]
    apply Real.circleAverage_mono hIPu (hIm _)
    intro z hz
    rw [hRa] at hz
    exact mul_le_mul_of_nonneg_right (poissonKernel_le hρ hz hw) (hpos z hz)

/-- **Local maximum principle**: a function harmonic at `c` with a local maximum there is constant near
`c`. -/
theorem eventually_eq_of_isLocalMax {u : ℂ → ℝ} (hu : HarmonicAt u c) (hmax : IsLocalMax u c) :
    ∀ᶠ x in 𝓝 c, u x = u c := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_setOf_harmonicAt u) c hu
  obtain ⟨F, hF, hFu⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (fun x hx => hsub hx : HarmonicOnNhd u (ball c r))
  have hball : ball c r ∈ 𝓝 c := ball_mem_nhds c hr
  have hd : ∀ᶠ x in 𝓝 c, DifferentiableAt ℂ (fun x => Complex.exp (F x)) x := by
    filter_upwards [hball] with x hx
    exact (hF x hx).differentiableAt.cexp
  have hnorm : ∀ x ∈ ball c r, ‖Complex.exp (F x)‖ = Real.exp (u x) := fun x hx => by
    rw [Complex.norm_exp]
    congr 1
    exact hFu hx
  have hloc : IsLocalMax (norm ∘ fun x => Complex.exp (F x)) c := by
    have hm : ∀ᶠ x in 𝓝 c, u x ≤ u c := hmax
    show ∀ᶠ x in 𝓝 c, (norm ∘ fun x => Complex.exp (F x)) x ≤ (norm ∘ fun x => Complex.exp (F x)) c
    filter_upwards [hm, hball] with x hx hxb
    simp only [Function.comp_apply]
    rw [hnorm x hxb, hnorm c (mem_ball_self hr)]
    exact Real.exp_le_exp.2 hx
  filter_upwards [Complex.eventually_eq_of_isLocalMax_norm hd hloc, hball] with x hx hxb
  have h := congr_arg norm hx
  rw [hnorm x hxb, hnorm c (mem_ball_self hr)] at h
  exact Real.exp_injective h

/-- **Strong maximum principle** on a preconnected open set: a harmonic function attaining its maximum over
`U` at a point of `U` is constant on `U`. -/
theorem eqOn_of_isPreconnected_of_isMaxOn {u : ℂ → ℝ} {U : Set ℂ} (hU : IsPreconnected U)
    (ho : IsOpen U) (hu : HarmonicOnNhd u U) (hcU : c ∈ U) (hm : IsMaxOn u U c) :
    EqOn u (Function.const ℂ (u c)) U := by
  set V := U ∩ {z | u z = u c}
  suffices U ⊆ V from fun x hx => (this hx).2
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hxc : u x = u c := hx.2
    have hloc : IsLocalMax u x := by
      show ∀ᶠ y in 𝓝 x, u y ≤ u x
      filter_upwards [ho.mem_nhds hx.1] with y hy
      rw [hxc]
      exact hm hy
    filter_upwards [eventually_eq_of_isLocalMax (hu x hx.1) hloc, ho.mem_nhds hx.1] with y hy hyU
    exact ⟨hyU, hy.trans hxc⟩
  have hVne : (U ∩ V).Nonempty := ⟨c, hcU, hcU, rfl⟩
  set W := U ∩ {z | u z ≠ u c}
  have hWo : IsOpen W := hu.continuousOn.isOpen_inter_preimage ho isOpen_ne
  have hdVW : Disjoint V W := Set.disjoint_left.mpr fun x hxV hxW => hxW.2 hxV.2
  have hUVW : U ⊆ V ∪ W := fun x hx =>
    (eq_or_ne (u x) (u c)).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)
  exact hU.subset_left_of_subset_union hVo hWo hdVW hUVW hVne

/-- A harmonic function composed with a holomorphic map is harmonic. -/
theorem harmonicAt_comp {u : ℂ → ℝ} {φ : ℂ → ℂ} {x : ℂ} (hu : HarmonicAt u (φ x))
    (hφ : AnalyticAt ℂ φ x) : HarmonicAt (u ∘ φ) x := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_setOf_harmonicAt u) (φ x) hu
  obtain ⟨F, hF, hFu⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (fun y hy => hsub hy : HarmonicOnNhd u (ball (φ x) r))
  have hev : ∀ᶠ y in 𝓝 x, φ y ∈ ball (φ x) r :=
    hφ.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
  have he : u ∘ φ =ᶠ[𝓝 x] fun y => (F (φ y)).re := by
    filter_upwards [hev] with y hy
    exact (hFu hy).symm
  rw [harmonicAt_congr_nhds he]
  exact ((hF (φ x) (mem_ball_self hr)).comp hφ).harmonicAt_re

/-- Poisson integrals of data within `ε` of each other are within `ε` of each other. -/
theorem abs_poissonInt_sub_poissonInt_le {g₁ g₂ : ℂ → ℝ} {ε : ℝ} (hw : w ∈ ball c R)
    (hg₁ : ContinuousOn g₁ (sphere c R)) (hg₂ : ContinuousOn g₂ (sphere c R))
    (h : ∀ z ∈ sphere c R, |g₁ z - g₂ z| ≤ ε) :
    |poissonInt c R g₁ w - poissonInt c R g₂ w| ≤ ε := by
  have h1 : poissonInt c R g₁ w ≤ poissonInt c R (fun z => g₂ z + ε) w :=
    poissonInt_mono hw hg₁ (hg₂.add continuousOn_const) (fun z hz => by
      have := (abs_le.1 (h z hz)).2
      linarith)
  have h2 : poissonInt c R g₂ w ≤ poissonInt c R (fun z => g₁ z + ε) w :=
    poissonInt_mono hw hg₂ (hg₁.add continuousOn_const) (fun z hz => by
      have := (abs_le.1 (h z hz)).1
      linarith)
  rw [poissonInt_add_const hw hg₂] at h1
  rw [poissonInt_add_const hw hg₁] at h2
  rw [abs_le]
  constructor <;> linarith

/-- A uniform limit of harmonic functions on a closed disc is harmonic. -/
theorem harmonicContOnCl_of_tendstoUniformlyOn {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ} (hR : 0 < R)
    (hu : ∀ n, HarmonicContOnCl (u n) (ball c R))
    (hlim : TendstoUniformlyOn u v atTop (closedBall c R)) :
    HarmonicContOnCl v (ball c R) := by
  have hcl : closure (ball c R) = closedBall c R := closure_ball c hR.ne'
  have hvc : ContinuousOn v (closedBall c R) :=
    hlim.continuousOn (Filter.Frequently.of_forall fun n => (hu n).continuousOn_ball)
  have hun : ∀ n, ContinuousOn (u n) (sphere c R) := fun n =>
    (hu n).continuousOn_ball.mono sphere_subset_closedBall
  have hvs : ContinuousOn v (sphere c R) := hvc.mono sphere_subset_closedBall
  have hrep : ∀ x ∈ ball c R, v x = poissonInt c R v x := by
    intro x hx
    have h1 : Tendsto (fun n => u n x) atTop (𝓝 (v x)) :=
      hlim.tendsto_at (ball_subset_closedBall hx)
    have h2 : Tendsto (fun n => u n x) atTop (𝓝 (poissonInt c R v x)) := by
      have e : (fun n => u n x) = fun n => poissonInt c R (u n) x := by
        ext n
        exact (poissonInt_eq_of_harmonicContOnCl (hu n) hx (fun _ _ => rfl)).symm
      rw [e, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
        (Metric.tendstoUniformlyOn_iff.1 hlim (ε / 2) (half_pos hε))
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hb : ∀ z ∈ sphere c R, |u n z - v z| ≤ ε / 2 := fun z hz => by
        have := hN n hn z (sphere_subset_closedBall hz)
        rw [Real.dist_eq, abs_sub_comm] at this
        exact this.le
      have := abs_poissonInt_sub_poissonInt_le hx (hun n) hvs hb
      linarith
    exact tendsto_nhds_unique h1 h2
  refine ⟨fun x hx => ?_, by rw [hcl]; exact hvc⟩
  have he : v =ᶠ[𝓝 x] poissonInt c R v := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hrep y hy
  exact (harmonicAt_congr_nhds he).2 (harmonicOnNhd_poissonInt hR hvs x hx)

/-- **Harnack's principle** on a disc: a monotone sequence of harmonic functions with a finite limit at every
point has a harmonic limit. -/
theorem harmonicOnNhd_of_monotone {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hu : ∀ n, HarmonicOnNhd (u n) (ball c R))
    (hmono : ∀ x ∈ ball c R, Monotone fun n => u n x)
    (hlim : ∀ x ∈ ball c R, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    HarmonicOnNhd v (ball c R) := by
  intro x hx
  obtain ⟨s, hs, hsub⟩ : ∃ s > 0, closedBall x (3 * s) ⊆ ball c R := by
    obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
    exact ⟨e / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
  have hs2 : 0 < 2 * s := by positivity
  have hsub2 : closedBall x (2 * s) ⊆ ball c R :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have hsub1 : closedBall x s ⊆ ball c R :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have hdiff : ∀ n m, n ≤ m → ∀ y ∈ closedBall x s, u m y - u n y ≤ 3 * (u m x - u n x) := by
    intro n m hnm y hy
    have hd : HarmonicContOnCl (u m - u n) (ball x (2 * s)) := by
      apply InnerProductSpace.HarmonicOnNhd.harmonicContOnCl
      rw [closure_ball x hs2.ne']
      exact fun z hz => (hu m z (hsub2 hz)).sub (hu n z (hsub2 hz))
    have hpos : ∀ z ∈ sphere x (2 * s), 0 ≤ (u m - u n) z := fun z hz =>
      sub_nonneg.2 (hmono z (hsub2 (sphere_subset_closedBall hz)) hnm)
    have hy' : ‖y - x‖ ≤ s := by rw [← dist_eq_norm]; exact hy
    have h := (harnack hd (by linarith : s < 2 * s) hy' hpos).2
    have e : (2 * s + s) / (2 * s - s) = 3 := by
      rw [show 2 * s + s = 3 * s by ring, show 2 * s - s = s by ring, mul_div_assoc, div_self hs.ne',
        mul_one]
    rw [e] at h
    exact h
  have hvx := hlim x hx
  have hge : ∀ n, ∀ y ∈ closedBall x s, u n y ≤ v y := fun n y hy =>
    (hmono y (hsub1 hy)).ge_of_tendsto (hlim y (hsub1 hy)) n
  have hle : ∀ n, ∀ y ∈ closedBall x s, v y - u n y ≤ 3 * (v x - u n x) := by
    intro n y hy
    have h1 : Tendsto (fun m => u m y - u n y) atTop (𝓝 (v y - u n y)) :=
      (hlim y (hsub1 hy)).sub_const _
    have h2 : Tendsto (fun m => 3 * (u m x - u n x)) atTop (𝓝 (3 * (v x - u n x))) :=
      (hvx.sub_const _).const_mul 3
    exact le_of_tendsto_of_tendsto h1 h2
      (Filter.eventually_atTop.2 ⟨n, fun m hm => hdiff n m hm y hy⟩)
  have hunif : TendstoUniformlyOn u v atTop (closedBall x s) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hvx (ε / 3) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn y hy
    have h1 := hN n hn
    rw [Real.dist_eq, abs_lt] at h1
    rw [Real.dist_eq, abs_lt]
    have := hge n y hy
    have := hle n y hy
    constructor <;> linarith
  have hcl : ∀ n, HarmonicContOnCl (u n) (ball x s) := fun n => by
    apply InnerProductSpace.HarmonicOnNhd.harmonicContOnCl
    rw [closure_ball x hs.ne']
    exact fun y hy => hu n y (hsub1 hy)
  exact (harmonicContOnCl_of_tendstoUniformlyOn hs hcl hunif).harmonicOnNhd x (mem_ball_self hs)

/-- A continuous function at most `M` on a circle whose average is at least `M` equals `M` on the circle. -/
theorem eqOn_of_le_of_le_circleAverage {f : ℂ → ℝ} {M ρ : ℝ} (hρ : 0 < ρ)
    (hf : ContinuousOn f (sphere c ρ)) (hle : ∀ z ∈ sphere c ρ, f z ≤ M)
    (hM : M ≤ Real.circleAverage f c ρ) : EqOn f (fun _ => M) (sphere c ρ) := by
  intro z hz
  by_contra hne
  have hlt : f z < M := lt_of_le_of_ne (hle z hz) hne
  have hz' : z ∈ range (circleMap c ρ) := by
    rw [range_circleMap, abs_of_pos hρ]
    exact hz
  obtain ⟨θ, rfl⟩ := hz'
  rw [Real.circleAverage_eq_integral_add θ] at hM
  have hcont : ContinuousOn (fun t => f (circleMap c ρ (t + θ))) (Icc 0 (2 * π)) :=
    hf.comp ((continuous_circleMap c ρ).comp (continuous_add_const θ)).continuousOn
      (fun t _ => circleMap_mem_sphere c hρ.le _)
  have hlt' := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.two_pi_pos hcont continuousOn_const
    (fun t _ => hle _ (circleMap_mem_sphere c hρ.le _))
    ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, by simpa using hlt⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlt'
  have : (2 * π)⁻¹ • ∫ t in (0 : ℝ)..2 * π, f (circleMap c ρ (t + θ)) < M := by
    rw [smul_eq_mul, inv_mul_lt_iff₀ Real.two_pi_pos]
    linarith
  linarith

end FixedSep
