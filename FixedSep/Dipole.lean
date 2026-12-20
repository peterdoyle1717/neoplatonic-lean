import FixedSep.Perron

/-!
# The dipole at a vertex (blueprint node C0.4)

G1 spec `notes/g1-specs/2026-10-18-fixedsep-dipole-v2.md` (APPROVE WITH FIXES; the fixes in its §7: circle means
across radii and a real-scale bound in the checker v2, Lean control 13 in `FixedSep/DipoleTests.lean`, and the plan of
C0.5). Neumann's method, with the exterior problem of C0.3: a function harmonic off one vertex whose singular part in
the vertex chart is `Re (μ/ζ)`, for some `μ ≠ 0`.

* The plane kernel `dipKer R μ ζ = Re (μ/ζ − μ̄ ζ/R²)`, harmonic off `0` and zero on `‖ζ‖ = R`.
* The inner function `dipoleIn` on the chart disc of radius `R` (the kernel plus the Poisson integral of the data) and
  the operator `dipT`, C0.3's solution off the chart disc of radius `r` with the inner function as data (`dipT_spec`),
  which shrinks oscillation by `q = 2r/(R + r)` (`dipT_osc`).
* A fixed point modulo constants, `T g = g + c` on the circle of radius `R`, from the normalized iterates `dipIter`
  (`exists_dipT_fixed`), and the annulus identity `dipT g − dipoleIn g = c · logRatio` (`dipT_sub_dipoleIn`).
* The glued function `dipGlue` (`dipoleIn + c · logRatio` on the chart disc of radius `R`, `dipT` elsewhere), harmonic
  off the vertex (`harmonicAtPt_dipGlue`), and `exists_dipole`: for the moments `1` and `i`, with drifts `c₁` and `c₂`,
  the first alone if `c₁ = 0`, otherwise `c₂ V₁ − c₁ V₂`, which cancels the `logRatio` terms and has moment
  `c₂ − c₁ i ≠ 0`.
-/

set_option autoImplicit false

open Complex Metric Real Set Filter Topology InnerProductSpace

namespace FixedSep

open Net
open scoped Manifold

/-! ## The dipole kernel in the plane -/

/-- The dipole kernel of moment `μ` for the disc of radius `R`: `Re (μ/ζ − μ̄ ζ/R²)`, harmonic off `0` and zero
on `‖ζ‖ = R`. -/
noncomputable def dipKer (R : ℝ) (μ : ℂ) (ζ : ℂ) : ℝ := (μ * ζ⁻¹ - (starRingEnd ℂ) μ * ζ / (R : ℂ) ^ 2).re

theorem dipKer_eq_zero {R : ℝ} {μ ζ : ℂ} (hζ : ‖ζ‖ = R) : dipKer R μ ζ = 0 := by
  have hn : normSq ζ = R ^ 2 := by rw [normSq_eq_norm_sq, hζ]
  rw [dipKer, sub_re, show (R : ℂ) ^ 2 = ((R ^ 2 : ℝ) : ℂ) by push_cast; ring, div_ofReal_re,
    mul_re, mul_re, inv_re, inv_im, conj_re, conj_im, hn]
  ring

theorem analyticAt_dipKer_aux (R : ℝ) (μ : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => μ * z⁻¹ - (starRingEnd ℂ) μ * z / (R : ℂ) ^ 2) ζ :=
  (analyticAt_const.mul (analyticAt_inv hζ)).sub (analyticAt_const.mul analyticAt_id).div_const

theorem harmonicAt_dipKer (R : ℝ) (μ : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) : HarmonicAt (dipKer R μ) ζ :=
  (analyticAt_dipKer_aux R μ hζ).harmonicAt_re

theorem continuousAt_dipKer (R : ℝ) (μ : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) : ContinuousAt (dipKer R μ) ζ :=
  (harmonicAt_dipKer R μ hζ).1.continuousAt

/-- The singular part of the kernel at `0` is `Re (μ/ζ)`. -/
theorem harmonicAt_dipKer_sub (R : ℝ) (μ : ℂ) (ζ : ℂ) :
    HarmonicAt (fun z => dipKer R μ z - (μ * z⁻¹).re) ζ := by
  have h : (fun z => dipKer R μ z - (μ * z⁻¹).re) = fun z => (-((starRingEnd ℂ) μ * z / (R : ℂ) ^ 2)).re := by
    funext z
    rw [dipKer, sub_re, neg_re]
    ring
  rw [h]
  exact ((analyticAt_const.mul analyticAt_id).div_const.neg).harmonicAt_re

variable {N : Net} [hF : Fact N.IsTriSurface]

/-! ## The chart at a vertex -/

section Centre

variable (v : Fin N.V)

theorem vtxPt_mem_source : N.vtxPt hF.out.1 v ∈ (N.vertexChart hF.out v).source := by
  rw [mem_vertexChart_source, edist_self]
  exact ENNReal.ofReal_pos.2 (by positivity)

theorem vertexChart_vtxPt : N.vertexChart hF.out v (N.vtxPt hF.out.1 v) = 0 :=
  (vertexChart_eq_zero_iff hF.out (vtxPt_mem_source v)).2 rfl

theorem vertexChart_symm_zero : (N.vertexChart hF.out v).symm 0 = N.vtxPt hF.out.1 v := by
  rw [← vertexChart_vtxPt v, (N.vertexChart hF.out v).left_inv (vtxPt_mem_source v)]

theorem vertexChart_ne_zero {x : N.FlatPt} (hx : x ∈ (N.vertexChart hF.out v).source)
    (hxp : x ≠ N.vtxPt hF.out.1 v) : N.vertexChart hF.out v x ≠ 0 :=
  fun h => hxp ((vertexChart_eq_zero_iff hF.out hx).1 h)

end Centre


/-! ## Linearity of the Poisson integral -/

theorem poissonInt_sub {c w : ℂ} {R : ℝ} {g₁ g₂ : ℂ → ℝ} (hw : w ∈ ball c R)
    (hg₁ : ContinuousOn g₁ (sphere c R)) (hg₂ : ContinuousOn g₂ (sphere c R)) :
    poissonInt c R (fun z => g₁ z - g₂ z) w = poissonInt c R g₁ w - poissonInt c R g₂ w := by
  have hR : 0 ≤ R := (pos_of_mem_ball hw).le
  rw [poissonInt, poissonInt, poissonInt, ← Real.circleAverage_fun_sub
    (circleIntegrable_poissonKernel_mul hR hw hg₁) (circleIntegrable_poissonKernel_mul hR hw hg₂)]
  congr 1
  funext z
  ring

/-! ## Chart circles about a vertex -/

section Circles

variable {v : Fin N.V} {r R : ℝ}

theorem chartSphere_nonempty_of_nonneg {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : (chartSphere e 0 ρ).Nonempty :=
  (NormedSpace.sphere_nonempty.2 hρ).image _

theorem chartSphere_subset_chartBall (hrR : r < R) (hRt : R < (√3 / 2) ^ N.coneExp v) :
    chartSphere (N.vertexChart hF.out v) 0 r ⊆ chartBall (N.vertexChart hF.out v) 0 R := by
  intro x hx
  obtain ⟨hxs, hxr⟩ := (mem_chartSphere (closedBall_subset_vertexChart_target (hrR.trans hRt))).1 hx
  refine ⟨hxs, ?_⟩
  rw [mem_preimage, mem_ball]
  rw [mem_sphere] at hxr
  rw [hxr]
  exact hrR

theorem vtxPt_not_mem_chartSphere (hr : 0 < r) (hrt : r < (√3 / 2) ^ N.coneExp v) :
    N.vtxPt hF.out.1 v ∉ chartSphere (N.vertexChart hF.out v) 0 r := by
  intro h
  obtain ⟨-, h2⟩ := (mem_chartSphere (closedBall_subset_vertexChart_target hrt)).1 h
  rw [vertexChart_vtxPt, mem_sphere, dist_self] at h2
  exact hr.ne h2

theorem chartSphere_subset_chartExterior (hrR : r < R) (hRt : R < (√3 / 2) ^ N.coneExp v) :
    chartSphere (N.vertexChart hF.out v) 0 R ⊆ chartExterior (N.vertexChart hF.out v) 0 r := by
  intro x hx hK
  obtain ⟨-, hxR⟩ := (mem_chartSphere (closedBall_subset_vertexChart_target hRt)).1 hx
  obtain ⟨-, hxr⟩ := (mem_chartClosedBall (closedBall_subset_vertexChart_target (hrR.trans hRt))).1 hK
  rw [mem_sphere] at hxR
  rw [mem_closedBall] at hxr
  linarith

end Circles

/-! ## The inner function on the chart disc -/

section Dipole

variable {v : Fin N.V} {r R : ℝ} {μ : ℂ}

/-- The inner function: the dipole kernel plus the Poisson integral of `g` over the chart circle of radius
`R` about `v`, read in the chart at `v`. -/
noncomputable def dipoleIn (v : Fin N.V) (R : ℝ) (μ : ℂ) (g : N.FlatPt → ℝ) (x : N.FlatPt) : ℝ :=
  dipKer R μ (N.vertexChart hF.out v x) +
    dirichletDisc 0 R (g ∘ (N.vertexChart hF.out v).symm) (N.vertexChart hF.out v x)

theorem dipoleIn_eq_of_mem_chartSphere (hRt : R < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    {x : N.FlatPt} (hx : x ∈ chartSphere (N.vertexChart hF.out v) 0 R) : dipoleIn v R μ g x = g x := by
  set e := N.vertexChart hF.out v
  obtain ⟨hxs, hxR⟩ := (mem_chartSphere (closedBall_subset_vertexChart_target hRt)).1 hx
  have hn : ‖e x‖ = R := by rw [mem_sphere, dist_zero_right] at hxR; exact hxR
  rw [dipoleIn, dipKer_eq_zero hn, zero_add,
    dirichletDisc_of_not_mem_ball (fun hb => (ne_of_lt (mem_ball.1 hb)) (mem_sphere.1 hxR)),
    Function.comp_apply, e.left_inv hxs]

theorem continuousOn_dipoleIn (hR : 0 < R) (hRt : R < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 R)) :
    ContinuousOn (dipoleIn v R μ g)
      (chartClosedBall (N.vertexChart hF.out v) 0 R \ {N.vtxPt hF.out.1 v}) := by
  set e := N.vertexChart hF.out v
  have hsub := closedBall_subset_vertexChart_target (v := v) hRt
  have hD := dirichletDisc_spec hR (continuousOn_comp_symm_sphere hsub hg)
  have hDc : ContinuousOn (dirichletDisc 0 R (g ∘ e.symm)) (closedBall 0 R) := by
    have h := hD.1.continuousOn
    rwa [closure_ball 0 hR.ne'] at h
  intro x hx
  obtain ⟨hxs, hxb⟩ := (mem_chartClosedBall hsub).1 hx.1
  have hx0 : e x ≠ 0 := vertexChart_ne_zero v hxs hx.2
  have he : ContinuousWithinAt e (chartClosedBall e 0 R \ {N.vtxPt hF.out.1 v}) x :=
    (e.continuousAt hxs).continuousWithinAt
  refine ContinuousWithinAt.add ((continuousAt_dipKer R μ hx0).comp_continuousWithinAt he) ?_
  exact (hDc (e x) hxb).comp he (fun y hy => ((mem_chartClosedBall hsub).1 hy.1).2)

theorem harmonicAtPt_dipoleIn (hR : 0 < R) (hRt : R < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 R)) {x : N.FlatPt}
    (hx : x ∈ chartBall (N.vertexChart hF.out v) 0 R) (hxp : x ≠ N.vtxPt hF.out.1 v) :
    HarmonicAtPt (dipoleIn v R μ g) x := by
  set e := N.vertexChart hF.out v
  have hsub := closedBall_subset_vertexChart_target (v := v) hRt
  rw [harmonicAtPt_iff hx.1]
  have hx0 : e x ≠ 0 := vertexChart_ne_zero v hx.1 hxp
  have hP := harmonicOnNhd_poissonInt hR (continuousOn_comp_symm_sphere hsub hg) (e x) hx.2
  have hsum := (harmonicAt_dipKer R μ hx0).add hP
  refine (harmonicAt_congr_nhds ?_).1 hsum
  filter_upwards [isOpen_ball.mem_nhds hx.2] with ζ hζ
  have hζt : ζ ∈ e.target := hsub (ball_subset_closedBall hζ)
  simp only [Function.comp_apply, Pi.add_apply, dipoleIn]
  rw [e.right_inv hζt, dirichletDisc_of_mem_ball hζ]

/-- At the vertex, the inner function minus `Re (1/ζ)` is harmonic (read in the chart). -/
theorem harmonicAt_dipoleIn_sub (hR : 0 < R) (hRt : R < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 R)) :
    HarmonicAt (fun ζ => dipoleIn v R μ g ((N.vertexChart hF.out v).symm ζ) - (μ * ζ⁻¹).re) 0 := by
  set e := N.vertexChart hF.out v
  have hsub := closedBall_subset_vertexChart_target (v := v) hRt
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hP := harmonicOnNhd_poissonInt hR (continuousOn_comp_symm_sphere hsub hg) 0 h0
  have hsum := (harmonicAt_dipKer_sub R μ 0).add hP
  refine (harmonicAt_congr_nhds ?_).1 hsum
  filter_upwards [isOpen_ball.mem_nhds h0] with ζ hζ
  have hζt : ζ ∈ e.target := hsub (ball_subset_closedBall hζ)
  simp only [Pi.add_apply, dipoleIn]
  rw [e.right_inv hζt, dirichletDisc_of_mem_ball hζ]
  ring

theorem dipoleIn_add_const (hRt : R < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 R)) (a : ℝ) {x : N.FlatPt}
    (hx : x ∈ chartBall (N.vertexChart hF.out v) 0 R) :
    dipoleIn v R μ (fun y => g y + a) x = dipoleIn v R μ g x + a := by
  have hsub := closedBall_subset_vertexChart_target (v := v) hRt
  rw [dipoleIn, dipoleIn, dirichletDisc_of_mem_ball hx.2, dirichletDisc_of_mem_ball hx.2]
  have h := poissonInt_add_const hx.2 (continuousOn_comp_symm_sphere hsub hg) a
  rw [show ((fun y => g y + a) ∘ (N.vertexChart hF.out v).symm) =
    fun z => (g ∘ (N.vertexChart hF.out v).symm) z + a from rfl, h]
  ring

theorem dipoleIn_sub (hRt : R < (√3 / 2) ^ N.coneExp v) {g₁ g₂ : N.FlatPt → ℝ}
    (hg₁ : ContinuousOn g₁ (chartSphere (N.vertexChart hF.out v) 0 R))
    (hg₂ : ContinuousOn g₂ (chartSphere (N.vertexChart hF.out v) 0 R)) {x : N.FlatPt}
    (hx : x ∈ chartBall (N.vertexChart hF.out v) 0 R) :
    dipoleIn v R μ g₁ x - dipoleIn v R μ g₂ x =
      poissonInt 0 R ((fun y => g₁ y - g₂ y) ∘ (N.vertexChart hF.out v).symm) (N.vertexChart hF.out v x) := by
  have hsub := closedBall_subset_vertexChart_target (v := v) hRt
  rw [dipoleIn, dipoleIn, dirichletDisc_of_mem_ball hx.2, dirichletDisc_of_mem_ball hx.2,
    show ((fun y => g₁ y - g₂ y) ∘ (N.vertexChart hF.out v).symm) =
      fun z => (g₁ ∘ (N.vertexChart hF.out v).symm) z - (g₂ ∘ (N.vertexChart hF.out v).symm) z from rfl,
    poissonInt_sub hx.2 (continuousOn_comp_symm_sphere hsub hg₁) (continuousOn_comp_symm_sphere hsub hg₂)]
  ring

theorem continuousOn_dipoleIn_sphere (hr : 0 < r) (hrR : r < R) (hRt : R < (√3 / 2) ^ N.coneExp v)
    {g : N.FlatPt → ℝ} (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 R)) :
    ContinuousOn (dipoleIn v R μ g) (chartSphere (N.vertexChart hF.out v) 0 r) :=
  (continuousOn_dipoleIn (hr.trans hrR) hRt hg).mono fun _ hx =>
    ⟨chartBall_subset_chartClosedBall (closedBall_subset_vertexChart_target hRt)
      (chartSphere_subset_chartBall hrR hRt hx),
      fun h => vtxPt_not_mem_chartSphere hr (hrR.trans hRt) ((mem_singleton_iff.1 h) ▸ hx)⟩

end Dipole


/-! ## The dipole operator -/

section Operator

variable {v : Fin N.V} {r R : ℝ} {μ : ℂ}

/-- The exterior Dirichlet solution depends only on the data on the circle. -/
theorem dirichletExt_congr [PreconnectedSpace N.FlatPt] (hr : 0 < r) (hrt : r < (√3 / 2) ^ N.coneExp v)
    {g₁ g₂ : N.FlatPt → ℝ} (hg₁ : ContinuousOn g₁ (chartSphere (N.vertexChart hF.out v) 0 r))
    (h : EqOn g₁ g₂ (chartSphere (N.vertexChart hF.out v) 0 r)) :
    EqOn (dirichletExt v r g₁) (dirichletExt v r g₂)
      (closure (chartExterior (N.vertexChart hF.out v) 0 r)) := by
  obtain ⟨a1, a2, a3⟩ := dirichletExt_spec hr hrt hg₁
  exact eqOn_dirichletExt hr hrt (hg₁.congr h.symm) a2 a1 (a3.trans h)

/-- The dipole operator `T`: the exterior Dirichlet solution (C0.3) off the chart disc of radius `r` about `v`,
with the inner function of `g` as data. `T g` is its restriction to the circle of radius `R`. -/
noncomputable def dipT (v : Fin N.V) (r R : ℝ) (μ : ℂ) (g : N.FlatPt → ℝ) : N.FlatPt → ℝ :=
  dirichletExt v r (dipoleIn v R μ g)

theorem dipT_spec [PreconnectedSpace N.FlatPt] (hr : 0 < r) (hrR : r < R)
    (hRt : R < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 R)) :
    ContinuousOn (dipT v r R μ g) (closure (chartExterior (N.vertexChart hF.out v) 0 r)) ∧
      (∀ x ∈ chartExterior (N.vertexChart hF.out v) 0 r, HarmonicAtPt (dipT v r R μ g) x) ∧
      EqOn (dipT v r R μ g) (dipoleIn v R μ g) (chartSphere (N.vertexChart hF.out v) 0 r) :=
  dirichletExt_spec hr (hrR.trans hRt) (continuousOn_dipoleIn_sphere (μ := μ) hr hrR hRt hg)

/-- `T (g + a) = T g + a`. -/
theorem dipT_add_const [PreconnectedSpace N.FlatPt] (hr : 0 < r) (hrR : r < R)
    (hRt : R < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 R)) (a : ℝ) :
    EqOn (dipT v r R μ fun y => g y + a) (fun x => dipT v r R μ g x + a)
      (closure (chartExterior (N.vertexChart hF.out v) 0 r)) := by
  have hrt := hrR.trans hRt
  have hc := continuousOn_dipoleIn_sphere (μ := μ) hr hrR hRt (g := fun y => g y + a) (hg.add continuousOn_const)
  intro x hx
  rw [dipT, dirichletExt_congr hr hrt hc
    (fun y hy => dipoleIn_add_const hRt hg a (chartSphere_subset_chartBall hrR hRt hy)) hx]
  exact (dirichletExt_add_const hr hrt (continuousOn_dipoleIn_sphere (μ := μ) hr hrR hRt hg) a hx).symm

/-- `T` is 1-Lipschitz in the sup norm. -/
theorem abs_dipT_sub_le [PreconnectedSpace N.FlatPt] (hr : 0 < r) (hrR : r < R)
    (hRt : R < (√3 / 2) ^ N.coneExp v) {g₁ g₂ : N.FlatPt → ℝ}
    (hg₁ : ContinuousOn g₁ (chartSphere (N.vertexChart hF.out v) 0 R))
    (hg₂ : ContinuousOn g₂ (chartSphere (N.vertexChart hF.out v) 0 R)) {ε : ℝ}
    (h : ∀ x ∈ chartSphere (N.vertexChart hF.out v) 0 R, |g₁ x - g₂ x| ≤ ε) :
    ∀ x ∈ closure (chartExterior (N.vertexChart hF.out v) 0 r),
      |dipT v r R μ g₁ x - dipT v r R μ g₂ x| ≤ ε := by
  have hrt := hrR.trans hRt
  have hsub := closedBall_subset_vertexChart_target (v := v) hRt
  have hc₁ := continuousOn_dipoleIn_sphere (μ := μ) hr hrR hRt hg₁
  have hc₂ := continuousOn_dipoleIn_sphere (μ := μ) hr hrR hRt hg₂
  have hdc := hc₁.sub hc₂
  have hd : ∀ x ∈ chartSphere (N.vertexChart hF.out v) 0 r,
      |(dipoleIn v R μ g₁ - dipoleIn v R μ g₂) x| ≤ ε := by
    intro x hx
    have hxb := chartSphere_subset_chartBall hrR hRt hx
    rw [Pi.sub_apply, dipoleIn, dipoleIn, dirichletDisc_of_mem_ball hxb.2,
      dirichletDisc_of_mem_ball hxb.2, add_sub_add_left_eq_sub]
    exact abs_poissonInt_sub_poissonInt_le hxb.2 (continuousOn_comp_symm_sphere hsub hg₁)
      (continuousOn_comp_symm_sphere hsub hg₂) (fun z hz => h _ ⟨z, hz, rfl⟩)
  intro x hx
  have hE := dirichletExt_sub hr hrt hc₁ hc₂ hx
  simp only [Pi.sub_apply] at hE
  rw [dipT, dipT, hE, abs_le]
  exact ⟨le_dirichletExt hr hrt hdc (fun y hy => (abs_le.1 (hd y hy)).1) x hx,
    dirichletExt_le hr hrt hdc (fun y hy => (abs_le.1 (hd y hy)).2) x hx⟩

/-- **The contraction**: if `g₁ - g₂` takes values in `[a, b]` on the circle of radius `R`, then `T g₁ - T g₂`
takes values in an interval of length `q (b - a)`, `q = 2r/(R + r)`, on the closure of the exterior. -/
theorem dipT_osc [PreconnectedSpace N.FlatPt] (hr : 0 < r) (hrR : r < R)
    (hRt : R < (√3 / 2) ^ N.coneExp v) {g₁ g₂ : N.FlatPt → ℝ}
    (hg₁ : ContinuousOn g₁ (chartSphere (N.vertexChart hF.out v) 0 R))
    (hg₂ : ContinuousOn g₂ (chartSphere (N.vertexChart hF.out v) 0 R)) {a b : ℝ}
    (hab : ∀ x ∈ chartSphere (N.vertexChart hF.out v) 0 R, a ≤ g₁ x - g₂ x ∧ g₁ x - g₂ x ≤ b) :
    ∃ a' : ℝ, ∀ x ∈ closure (chartExterior (N.vertexChart hF.out v) 0 r),
      a' ≤ dipT v r R μ g₁ x - dipT v r R μ g₂ x ∧
        dipT v r R μ g₁ x - dipT v r R μ g₂ x ≤ a' + 2 * r / (R + r) * (b - a) := by
  have hrt := hrR.trans hRt
  have hsub := closedBall_subset_vertexChart_target (v := v) hRt
  have hsubr := closedBall_subset_vertexChart_target (v := v) hrt
  have hc₁ := continuousOn_dipoleIn_sphere (μ := μ) hr hrR hRt hg₁
  have hc₂ := continuousOn_dipoleIn_sphere (μ := μ) hr hrR hRt hg₂
  have hdc := hc₁.sub hc₂
  have hD : ∀ x ∈ chartSphere (N.vertexChart hF.out v) 0 r, (dipoleIn v R μ g₁ - dipoleIn v R μ g₂) x =
      poissonInt 0 R ((fun y => g₁ y - g₂ y) ∘ (N.vertexChart hF.out v).symm) (N.vertexChart hF.out v x) :=
    fun x hx => dipoleIn_sub hRt hg₁ hg₂ (chartSphere_subset_chartBall hrR hRt hx)
  have hhc : ContinuousOn ((fun y => g₁ y - g₂ y) ∘ (N.vertexChart hF.out v).symm) (sphere 0 R) :=
    continuousOn_comp_symm_sphere hsub (hg₁.sub hg₂)
  have hhab : ∀ z ∈ sphere (0 : ℂ) R, a ≤ ((fun y => g₁ y - g₂ y) ∘ (N.vertexChart hF.out v).symm) z ∧
      ((fun y => g₁ y - g₂ y) ∘ (N.vertexChart hF.out v).symm) z ≤ b :=
    fun z hz => hab _ ⟨z, hz, rfl⟩
  obtain ⟨xm, hxm, hmin⟩ := (isCompact_chartSphere hsubr).exists_isMinOn
    (chartSphere_nonempty_of_nonneg _ hr.le) hdc
  refine ⟨(dipoleIn v R μ g₁ - dipoleIn v R μ g₂) xm, fun x hx => ?_⟩
  have hosc : ∀ y ∈ chartSphere (N.vertexChart hF.out v) 0 r,
      (dipoleIn v R μ g₁ - dipoleIn v R μ g₂) xm ≤ (dipoleIn v R μ g₁ - dipoleIn v R μ g₂) y ∧
        (dipoleIn v R μ g₁ - dipoleIn v R μ g₂) y ≤
          (dipoleIn v R μ g₁ - dipoleIn v R μ g₂) xm + 2 * r / (R + r) * (b - a) := by
    intro y hy
    refine ⟨isMinOn_iff.1 hmin y hy, ?_⟩
    have hy' := ((mem_chartSphere hsubr).1 hy).2
    have hxm' := ((mem_chartSphere hsubr).1 hxm).2
    rw [mem_sphere_zero_iff_norm] at hy' hxm'
    have h1 := abs_poissonInt_sub_le hrR (by rw [sub_zero, hy']) (by rw [sub_zero, hxm']) hhc hhab
    rw [← hD y hy, ← hD xm hxm] at h1
    linarith [(abs_le.1 h1).2]
  have hE := dirichletExt_sub hr hrt hc₁ hc₂ hx
  simp only [Pi.sub_apply] at hE
  rw [dipT, dipT, hE]
  exact ⟨le_dirichletExt hr hrt hdc (fun y hy => (hosc y hy).1) x hx,
    dirichletExt_le hr hrt hdc (fun y hy => (hosc y hy).2) x hx⟩

end Operator


/-! ## The fixed point modulo constants -/

section Fixed

variable {v : Fin N.V} {r R : ℝ} {μ : ℂ}

/-- The normalized iterates `g₀ = 0`, `g_{n+1} = T g_n − (T g_n)(x₀)`. -/
noncomputable def dipIter (v : Fin N.V) (r R : ℝ) (μ : ℂ) (x₀ : N.FlatPt) : ℕ → N.FlatPt → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun x => dipT v r R μ (dipIter v r R μ x₀ n) x - dipT v r R μ (dipIter v r R μ x₀ n) x₀

theorem continuousOn_dipIter [PreconnectedSpace N.FlatPt] (hr : 0 < r) (hrR : r < R)
    (hRt : R < (√3 / 2) ^ N.coneExp v) (x₀ : N.FlatPt) (n : ℕ) :
    ContinuousOn (dipIter v r R μ x₀ n) (chartSphere (N.vertexChart hF.out v) 0 R) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    exact ((dipT_spec hr hrR hRt ih).1.mono
      ((chartSphere_subset_chartExterior hrR hRt).trans subset_closure)).sub continuousOn_const

/-- **C0.4, the fixed point of `T` modulo constants**: some `g` continuous on the circle of radius `R` has
`T g = g + c` there. -/
theorem exists_dipT_fixed [PreconnectedSpace N.FlatPt] (hr : 0 < r) (hrR : r < R)
    (hRt : R < (√3 / 2) ^ N.coneExp v) :
    ∃ g : N.FlatPt → ℝ, ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 R) ∧
      ∃ c : ℝ, EqOn (dipT v r R μ g) (fun x => g x + c) (chartSphere (N.vertexChart hF.out v) 0 R) := by
  have hsub := closedBall_subset_vertexChart_target (v := v) hRt
  have hSe : chartSphere (N.vertexChart hF.out v) 0 R ⊆
      closure (chartExterior (N.vertexChart hF.out v) 0 r) :=
    (chartSphere_subset_chartExterior hrR hRt).trans subset_closure
  obtain ⟨x₀, hx₀⟩ := chartSphere_nonempty_of_nonneg (N.vertexChart hF.out v) (hr.trans hrR).le
  set S := chartSphere (N.vertexChart hF.out v) 0 R with hS
  set q := 2 * r / (R + r) with hq
  have hq0 : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq1 : q < 1 := by rw [hq, div_lt_one (by linarith)]; linarith
  set f := dipIter v r R μ x₀ with hf
  have hcont : ∀ n, ContinuousOn (f n) S := continuousOn_dipIter hr hrR hRt x₀
  obtain ⟨M, hM⟩ := (isCompact_chartSphere hsub).exists_bound_of_continuousOn (hcont 1)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ hx₀)
  have hsucc : ∀ n x, f (n + 1) x = dipT v r R μ (f n) x - dipT v r R μ (f n) x₀ := fun n x => rfl
  have hosc : ∀ n, ∃ a, ∀ x ∈ S,
      a ≤ f (n + 1) x - f n x ∧ f (n + 1) x - f n x ≤ a + q ^ n * (2 * M) := by
    intro n
    induction n with
    | zero =>
      refine ⟨-M, fun x hx => ?_⟩
      have h1 := abs_le.1 ((Real.norm_eq_abs _) ▸ hM x hx)
      have h0 : f 0 x = 0 := rfl
      rw [h0, sub_zero, pow_zero, one_mul]
      constructor <;> linarith [h1.1, h1.2]
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨a', ha'⟩ := dipT_osc (μ := μ) hr hrR hRt (hcont (n + 1)) (hcont n) ha
      refine ⟨a' - (dipT v r R μ (f (n + 1)) x₀ - dipT v r R μ (f n) x₀), fun x hx => ?_⟩
      have h1 := ha' x (hSe hx)
      have heq : f (n + 1 + 1) x - f (n + 1) x = (dipT v r R μ (f (n + 1)) x - dipT v r R μ (f n) x) -
          (dipT v r R μ (f (n + 1)) x₀ - dipT v r R μ (f n) x₀) := by
        rw [hsucc (n + 1), hsucc n]; ring
      have hqq : q * (a + q ^ n * (2 * M) - a) = q ^ (n + 1) * (2 * M) := by ring
      rw [heq]
      constructor
      · linarith [h1.1]
      · linarith [h1.2]
  have hstep : ∀ n, ∀ x ∈ S, dist (f n x) (f (n + 1) x) ≤ 2 * M * q ^ n := by
    intro n x hx
    rw [Real.dist_eq, abs_sub_comm]
    cases n with
    | zero =>
      have h0 : f 0 x = 0 := rfl
      have := hM x hx
      rw [Real.norm_eq_abs] at this
      rw [h0, sub_zero, pow_zero, mul_one]
      linarith
    | succ n =>
      obtain ⟨a, ha⟩ := hosc (n + 1)
      have hx0 := ha x₀ hx₀
      have hz : f (n + 1 + 1) x₀ - f (n + 1) x₀ = 0 := by
        rw [hsucc (n + 1), hsucc n, sub_self, sub_self, sub_self]
      rw [hz] at hx0
      have hxx := ha x hx
      have he : q ^ (n + 1) * (2 * M) = 2 * M * q ^ (n + 1) := by ring
      rw [abs_le]
      constructor <;> linarith [hxx.1, hxx.2, hx0.1, hx0.2]
  have hcauchy : ∀ x ∈ S, CauchySeq fun n => f n x := fun x hx =>
    cauchySeq_of_le_geometric q (2 * M) hq1 (fun n => hstep n x hx)
  set G : N.FlatPt → ℝ := fun x => limUnder atTop fun n => f n x with hG
  have hGlim : ∀ x ∈ S, Tendsto (fun n => f n x) atTop (𝓝 (G x)) := fun x hx =>
    (hcauchy x hx).tendsto_limUnder
  have hunif : ∀ n, ∀ x ∈ S, dist (f n x) (G x) ≤ 2 * M * q ^ n / (1 - q) := fun n x hx =>
    dist_le_of_le_geometric_of_tendsto q (2 * M) hq1 (fun n => hstep n x hx) (hGlim x hx) n
  have hlim0 : Tendsto (fun n : ℕ => 2 * M * q ^ n / (1 - q)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (2 * M)).div_const (1 - q)
    simpa using this
  have hTU : TendstoUniformlyOn f G atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_order.1 hlim0).2 ε hε] with n hn x hx
    rw [dist_comm]
    exact (hunif n x hx).trans_lt hn
  have hGc : ContinuousOn G S := hTU.continuousOn (Filter.Frequently.of_forall hcont)
  have hT : ∀ x ∈ S, Tendsto (fun n => dipT v r R μ (f n) x) atTop (𝓝 (dipT v r R μ G x)) := by
    intro x hx
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hlim0
    rw [Real.dist_eq]
    exact abs_dipT_sub_le hr hrR hRt (hcont n) hGc
      (fun y hy => by rw [← Real.dist_eq]; exact hunif n y hy) x (hSe hx)
  refine ⟨G, hGc, dipT v r R μ G x₀, fun x hx => ?_⟩
  have h1 : Tendsto (fun n => f (n + 1) x) atTop (𝓝 (dipT v r R μ G x - dipT v r R μ G x₀)) :=
    ((hT x hx).sub (hT x₀ hx₀)).congr (fun n => (hsucc n x).symm)
  have h2 : Tendsto (fun n => f (n + 1) x) atTop (𝓝 (G x)) :=
    (hGlim x hx).comp (tendsto_add_atTop_nat 1)
  have h3 := tendsto_nhds_unique h1 h2
  show dipT v r R μ G x = G x + dipT v r R μ G x₀
  linarith

end Fixed


/-! ## The annulus identity -/

section Annulus

variable {v : Fin N.V} {r R : ℝ} {μ : ℂ}

/-- `log (‖ζ‖/r) / log (R/r)` in the chart at `v`: harmonic off the vertex, `0` on the chart circle of radius `r`
and `1` on that of radius `R`. -/
noncomputable def logRatio (v : Fin N.V) (r R : ℝ) (x : N.FlatPt) : ℝ :=
  Real.log (‖N.vertexChart hF.out v x‖ / r) / Real.log (R / r)

theorem harmonicAtPt_logRatio (hr : 0 < r) {x : N.FlatPt} (hx : x ∈ (N.vertexChart hF.out v).source)
    (hxp : x ≠ N.vtxPt hF.out.1 v) : HarmonicAtPt (logRatio v r R) x := by
  set e := N.vertexChart hF.out v
  rw [harmonicAtPt_iff hx]
  have hx0 : e x ≠ 0 := vertexChart_ne_zero v hx hxp
  have hlog := analyticAt_id.harmonicAt_log_norm (z := e x) hx0
  have h1 : HarmonicAt (fun ζ : ℂ => (Real.log (R / r))⁻¹ • (Real.log ‖ζ‖ - Real.log r)) (e x) :=
    (hlog.sub (harmonicAt_const (Real.log r))).const_smul
  refine (harmonicAt_congr_nhds ?_).1 h1
  have hopen : IsOpen (e.target ∩ {(0 : ℂ)}ᶜ) := e.open_target.inter isOpen_compl_singleton
  filter_upwards [hopen.mem_nhds ⟨e.map_source hx, hx0⟩] with ζ hζ
  simp only [Function.comp_apply, logRatio, smul_eq_mul]
  rw [e.right_inv hζ.1, Real.log_div (norm_ne_zero_iff.2 (mem_compl_singleton_iff.1 hζ.2)) hr.ne']
  ring

theorem continuousOn_logRatio (hr : 0 < r) :
    ContinuousOn (logRatio v r R) ((N.vertexChart hF.out v).source \ {N.vtxPt hF.out.1 v}) := fun _ hx =>
  (harmonicAtPt_logRatio hr hx.1 hx.2).continuousAt.continuousWithinAt

theorem chartClosedBall_subset_chartBall (hrR : r < R) (hRt : R < (√3 / 2) ^ N.coneExp v) :
    chartClosedBall (N.vertexChart hF.out v) 0 r ⊆ chartBall (N.vertexChart hF.out v) 0 R := by
  intro x hx
  obtain ⟨hxs, hxr⟩ := (mem_chartClosedBall (closedBall_subset_vertexChart_target (hrR.trans hRt))).1 hx
  refine ⟨hxs, ?_⟩
  rw [mem_preimage, mem_ball]
  rw [mem_closedBall] at hxr
  linarith

theorem vtxPt_mem_chartBall (hr : 0 < r) : N.vtxPt hF.out.1 v ∈ chartBall (N.vertexChart hF.out v) 0 r :=
  ⟨vtxPt_mem_source v, by rw [mem_preimage, vertexChart_vtxPt]; exact mem_ball_self hr⟩

/-- **The annulus identity**: if `T g = g + c` on the chart circle of radius `R`, then the exterior solution minus
the inner function is `c log (‖ζ‖/r) / log (R/r)` on the closed annulus `r ≤ ‖ζ‖ ≤ R`. -/
theorem dipT_sub_dipoleIn [PreconnectedSpace N.FlatPt] (hr : 0 < r) (hrR : r < R)
    (hRt : R < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 R)) {c : ℝ}
    (hfix : EqOn (dipT v r R μ g) (fun x => g x + c) (chartSphere (N.vertexChart hF.out v) 0 R)) :
    EqOn (fun x => dipT v r R μ g x - dipoleIn v R μ g x) (fun x => c * logRatio v r R x)
      (closure (chartBall (N.vertexChart hF.out v) 0 R ∩ chartExterior (N.vertexChart hF.out v) 0 r)) := by
  set e := N.vertexChart hF.out v
  have hrt := hrR.trans hRt
  have hsub := closedBall_subset_vertexChart_target (v := v) hRt
  have hsubr := closedBall_subset_vertexChart_target (v := v) hrt
  have hAo : IsOpen (chartBall e 0 R ∩ chartExterior e 0 r) :=
    isOpen_chartBall.inter (isOpen_chartExterior hsubr)
  have hp : N.vtxPt hF.out.1 v ∉ chartBall e 0 R ∩ chartExterior e 0 r := fun h =>
    h.2 (chartBall_subset_chartClosedBall hsubr (vtxPt_mem_chartBall hr))
  have hAu : chartBall e 0 R ∩ chartExterior e 0 r ≠ univ := fun h => hp (h ▸ mem_univ _)
  have hcl : closure (chartBall e 0 R ∩ chartExterior e 0 r) ⊆ chartClosedBall e 0 R ∩ (chartBall e 0 r)ᶜ := by
    refine (closure_inter_subset_inter_closure _ _).trans ?_
    rw [closure_chartBall (hr.trans hrR) hsub, closure_chartExterior hr hsubr]
  have hclp : closure (chartBall e 0 R ∩ chartExterior e 0 r) ⊆
      chartClosedBall e 0 R \ {N.vtxPt hF.out.1 v} := by
    intro x hx
    refine ⟨(hcl hx).1, fun h => (hcl hx).2 ?_⟩
    rw [mem_singleton_iff.1 h]
    exact vtxPt_mem_chartBall hr
  have hclE : closure (chartBall e 0 R ∩ chartExterior e 0 r) ⊆ closure (chartExterior e 0 r) :=
    closure_mono inter_subset_right
  have hclS : closure (chartBall e 0 R ∩ chartExterior e 0 r) ⊆ e.source \ {N.vtxPt hF.out.1 v} :=
    fun x hx => ⟨((mem_chartClosedBall hsub).1 (hclp hx).1).1, (hclp hx).2⟩
  obtain ⟨T1, T2, T3⟩ := dipT_spec (μ := μ) hr hrR hRt hg
  refine dirichlet_unique hAo hAu
    (fun x hx => (T2 x hx.2).sub (harmonicAtPt_dipoleIn (hr.trans hrR) hRt hg hx.1 (fun h => hp (h ▸ hx))))
    (fun x hx => (harmonicAtPt_logRatio hr (hclS (subset_closure hx)).1 (hclS (subset_closure hx)).2).const_smul c)
    ((T1.mono hclE).sub ((continuousOn_dipoleIn (hr.trans hrR) hRt hg).mono hclp))
    (continuousOn_const.mul ((continuousOn_logRatio hr).mono hclS)) ?_
  intro x hx
  have hfr := frontier_inter_subset (chartBall e 0 R) (chartExterior e 0 r) hx
  rw [frontier_chartBall (hr.trans hrR) hsub, frontier_chartExterior hr hsubr] at hfr
  show dipT v r R μ g x - dipoleIn v R μ g x = c * logRatio v r R x
  rcases hfr with ⟨hxR, -⟩ | ⟨-, hxr⟩
  · have hxR' := ((mem_chartSphere hsub).1 hxR).2
    rw [mem_sphere_zero_iff_norm] at hxR'
    have hL : Real.log (R / r) ≠ 0 := (Real.log_pos ((one_lt_div hr).2 hrR)).ne'
    have h1 : dipT v r R μ g x = g x + c := hfix hxR
    rw [h1, dipoleIn_eq_of_mem_chartSphere hRt hxR, logRatio, hxR', div_self hL]
    ring
  · have hxr' := ((mem_chartSphere hsubr).1 hxr).2
    rw [mem_sphere_zero_iff_norm] at hxr'
    rw [T3 hxr, logRatio, hxr', div_self hr.ne', Real.log_one]
    ring

end Annulus

/-! ## Gluing, with the drift -/

section Glue

variable {v : Fin N.V} {r R : ℝ} {μ : ℂ}

open Classical in
/-- The glued function: the inner function plus `c` times `logRatio` on the chart disc of radius `R`, the exterior
solution elsewhere. -/
noncomputable def dipGlue (v : Fin N.V) (r R : ℝ) (μ : ℂ) (g : N.FlatPt → ℝ) (c : ℝ) (x : N.FlatPt) : ℝ :=
  if x ∈ chartBall (N.vertexChart hF.out v) 0 R then dipoleIn v R μ g x + c * logRatio v r R x
  else dipT v r R μ g x

theorem dipGlue_eqOn_chartBall {g : N.FlatPt → ℝ} {c : ℝ} :
    EqOn (dipGlue v r R μ g c) (fun x => dipoleIn v R μ g x + c * logRatio v r R x)
      (chartBall (N.vertexChart hF.out v) 0 R) := fun x hx => by
  simp [dipGlue, hx]

theorem dipGlue_eqOn_chartExterior [PreconnectedSpace N.FlatPt] (hr : 0 < r) (hrR : r < R)
    (hRt : R < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 R)) {c : ℝ}
    (hfix : EqOn (dipT v r R μ g) (fun x => g x + c) (chartSphere (N.vertexChart hF.out v) 0 R)) :
    EqOn (dipGlue v r R μ g c) (dipT v r R μ g) (chartExterior (N.vertexChart hF.out v) 0 r) := by
  intro x hx
  by_cases hb : x ∈ chartBall (N.vertexChart hF.out v) 0 R
  · have h := dipT_sub_dipoleIn hr hrR hRt hg hfix (subset_closure ⟨hb, hx⟩)
    simp only at h
    rw [dipGlue, if_pos hb]
    linear_combination -h
  · rw [dipGlue, if_neg hb]

/-- The glued function of a fixed point of `T` modulo constants is harmonic off the vertex. -/
theorem harmonicAtPt_dipGlue [PreconnectedSpace N.FlatPt] (hr : 0 < r) (hrR : r < R)
    (hRt : R < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 R)) {c : ℝ}
    (hfix : EqOn (dipT v r R μ g) (fun x => g x + c) (chartSphere (N.vertexChart hF.out v) 0 R))
    {x : N.FlatPt} (hxp : x ≠ N.vtxPt hF.out.1 v) : HarmonicAtPt (dipGlue v r R μ g c) x := by
  have hsubr := closedBall_subset_vertexChart_target (v := v) (hrR.trans hRt)
  by_cases hb : x ∈ chartBall (N.vertexChart hF.out v) 0 R
  · have h1 := (harmonicAtPt_dipoleIn (μ := μ) (hr.trans hrR) hRt hg hb hxp).add
      ((harmonicAtPt_logRatio (R := R) hr hb.1 hxp).const_smul c)
    refine h1.congr_nhds ?_
    filter_upwards [isOpen_chartBall.mem_nhds hb] with y hy
    rw [dipGlue_eqOn_chartBall hy]
    rfl
  · have hxE : x ∈ chartExterior (N.vertexChart hF.out v) 0 r := fun hK =>
      hb (chartClosedBall_subset_chartBall hrR hRt hK)
    obtain ⟨-, T2, -⟩ := dipT_spec (μ := μ) hr hrR hRt hg
    refine (T2 x hxE).congr_nhds ?_
    filter_upwards [(isOpen_chartExterior hsubr).mem_nhds hxE] with y hy
    exact (dipGlue_eqOn_chartExterior hr hrR hRt hg hfix hy).symm

/-- At the vertex, the glued function minus `Re (μ/ζ)` and minus `c` times `logRatio` is harmonic (read in the
chart). -/
theorem harmonicAt_dipGlue_sub (hR : 0 < R) (hRt : R < (√3 / 2) ^ N.coneExp v) {g : N.FlatPt → ℝ}
    (hg : ContinuousOn g (chartSphere (N.vertexChart hF.out v) 0 R)) (c : ℝ) :
    HarmonicAt (fun ζ => dipGlue v r R μ g c ((N.vertexChart hF.out v).symm ζ) - (μ * ζ⁻¹).re -
      c * logRatio v r R ((N.vertexChart hF.out v).symm ζ)) 0 := by
  have hsub := closedBall_subset_vertexChart_target (v := v) hRt
  refine (harmonicAt_congr_nhds ?_).1 (harmonicAt_dipoleIn_sub (μ := μ) hR hRt hg)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with ζ hζ
  have hζt : ζ ∈ (N.vertexChart hF.out v).target := hsub (ball_subset_closedBall hζ)
  have hmem : (N.vertexChart hF.out v).symm ζ ∈ chartBall (N.vertexChart hF.out v) 0 R :=
    ⟨(N.vertexChart hF.out v).map_target hζt, by
      rw [mem_preimage, (N.vertexChart hF.out v).right_inv hζt]; exact hζ⟩
  rw [dipGlue_eqOn_chartBall hmem]
  ring

/-- **C0.4, the dipole at a vertex**: a function harmonic off the vertex whose difference with `Re (μ/ζ)` is
harmonic at the vertex, for some nonzero moment `μ`. From the fixed points modulo constants for the moments `1`
and `i`: if the first has drift `0` it is the dipole; otherwise the combination `c₂ V₁ − c₁ V₂` cancels the
`logRatio` terms and has moment `c₂ − c₁ i ≠ 0`. -/
theorem exists_dipole [PreconnectedSpace N.FlatPt] (hr : 0 < r) (hrR : r < R)
    (hRt : R < (√3 / 2) ^ N.coneExp v) :
    ∃ (U : N.FlatPt → ℝ) (μ : ℂ), μ ≠ 0 ∧ (∀ x, x ≠ N.vtxPt hF.out.1 v → HarmonicAtPt U x) ∧
      HarmonicAt (fun ζ => U ((N.vertexChart hF.out v).symm ζ) - (μ * ζ⁻¹).re) 0 := by
  obtain ⟨g₁, hg₁, c₁, hfix₁⟩ := exists_dipT_fixed (μ := 1) hr hrR hRt
  by_cases hc : c₁ = 0
  · subst hc
    refine ⟨dipGlue v r R 1 g₁ 0, 1, one_ne_zero,
      fun x hx => harmonicAtPt_dipGlue hr hrR hRt hg₁ hfix₁ hx, ?_⟩
    simpa using harmonicAt_dipGlue_sub (r := r) (μ := 1) (hr.trans hrR) hRt hg₁ 0
  · obtain ⟨g₂, hg₂, c₂, hfix₂⟩ := exists_dipT_fixed (μ := I) hr hrR hRt
    refine ⟨fun x => c₂ * dipGlue v r R 1 g₁ c₁ x - c₁ * dipGlue v r R I g₂ c₂ x, (c₂ : ℂ) - c₁ * I,
      fun h => hc (by simpa using congrArg Complex.im h), fun x hx =>
        ((harmonicAtPt_dipGlue hr hrR hRt hg₁ hfix₁ hx).const_smul c₂).sub
          ((harmonicAtPt_dipGlue hr hrR hRt hg₂ hfix₂ hx).const_smul c₁), ?_⟩
    have h := ((harmonicAt_dipGlue_sub (r := r) (μ := 1) (hr.trans hrR) hRt hg₁ c₁).const_smul
      (c := c₂)).sub ((harmonicAt_dipGlue_sub (r := r) (μ := I) (hr.trans hrR) hRt hg₂ c₂).const_smul
      (c := c₁))
    refine (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun ζ => ?_)).1 h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [sub_mul, sub_re, mul_assoc, re_ofReal_mul, re_ofReal_mul, one_mul]
    ring

end Glue

end FixedSep
