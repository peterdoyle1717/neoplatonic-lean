import FixedSep.Bieber

/-!
# Long flat cylinders (U5) (blueprint node C4b)

G1 spec `notes/g1-specs/2026-10-18-fixedsep-germcyl.md` (APPROVE WITH FIXES; the fixes in its §7).

A cylinder of circumference `ℓ` and height `H` is `strip H = {0 < Im z < H}` modulo `z ↦ z + ℓ`. For `Z`
differentiable on the strip, `ℓ`-periodic and injective modulo `ℓ`, with `2ℓ ≤ H` (`long_cylinder`): there are
`ε = ±1`, `lam₀` and `Λ` differentiable on the strip with `Z′(z) = exp(lam₀ + 2πiεz/ℓ + Λ(z))` and
`‖Λ(z)‖ + ℓ‖Λ′(z)‖ ≤ 269 η(Im z)` for `ℓ ≤ Im z ≤ H − ℓ`, where `η(y) = e^{−2πy/ℓ} + e^{−2π(H−y)/ℓ}` (`cylEta`).

The route: a logarithm `L` of `Z′` on the strip (`exists_log_strip`, through `stripToBall` and C2–C3's `exists_log`);
`‖L′‖ ≤ 4/r` on discs of radius `r ≤ ℓ/2` (`norm_deriv_log_le`); the period, `L(z + ℓ) = L(z) + 2πin` (`log_period`),
with `|n| ≤ 1` (`log_period_bound`) and `n ≠ 0` by Rolle (`log_period_ne_zero`); the two-line kernel
`kern ℓ w z = q(z)/(q(z) − q(w))`, `q = qmap ℓ`, from Cauchy's theorem on a rectangle (`two_line`, `band_decay`); the
decay of `L′ − 2πin/ℓ` (`log_deriv_decay`) and the subtraction of the mean.
-/

section Cyl

open Complex Metric Set Filter Topology intervalIntegral FixedSep.Bieber
open scoped Real Interval

namespace FixedSep.Cyl

/-- The period map `q(z) = exp(2πiz/ℓ)` of a horizontal period `ℓ`. -/
noncomputable def qmap (ℓ : ℝ) (z : ℂ) : ℂ := exp (2 * π * I * z / ℓ)

theorem norm_qmap (ℓ : ℝ) (z : ℂ) : ‖qmap ℓ z‖ = Real.exp (-2 * π * z.im / ℓ) := by
  rw [qmap, norm_exp]
  congr 1
  simp [Complex.div_ofReal_re]

theorem qmap_add_period {ℓ : ℝ} (hℓ : ℓ ≠ 0) (z : ℂ) : qmap ℓ (z + ℓ) = qmap ℓ z := by
  have hℓ' : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ
  have e : 2 * π * I * (z + ℓ) / ℓ = 2 * π * I * z / ℓ + 2 * π * I := by
    field_simp
  rw [qmap, qmap, e, exp_add, exp_two_pi_mul_I, mul_one]

theorem hasDerivAt_qmap (ℓ : ℝ) (z : ℂ) :
    HasDerivAt (qmap ℓ) (2 * π * I / ℓ * qmap ℓ z) z := by
  have h : HasDerivAt (fun z : ℂ => 2 * π * I * z / ℓ) (2 * π * I / ℓ) z := by
    have := ((hasDerivAt_id z).const_mul (2 * π * I)).div_const (ℓ : ℂ)
    simpa only [id, mul_one] using this
  exact h.cexp.congr_deriv (by simp only [qmap]; ring)

theorem qmap_ne_of_im_ne {ℓ : ℝ} (hℓ : 0 < ℓ) {z w : ℂ} (h : z.im ≠ w.im) : qmap ℓ z ≠ qmap ℓ w := by
  intro he
  have hn := congrArg norm he
  rw [norm_qmap, norm_qmap, Real.exp_eq_exp] at hn
  apply h
  field_simp at hn
  nlinarith [Real.pi_pos]

/-- The two-line kernel `q(z)/(q(z) - q(w))`. -/
noncomputable def kern (ℓ : ℝ) (w z : ℂ) : ℂ := qmap ℓ z / (qmap ℓ z - qmap ℓ w)

/-- (C1) The integrals over one period of two horizontal lines agree when the function is holomorphic
on the rectangle between them and takes equal values on its two vertical sides. -/
theorem integral_line_eq {G : ℂ → ℂ} {ℓ a y₁ y₂ : ℝ}
    (hG : DifferentiableOn ℂ G ([[a, a + ℓ]] ×ℂ [[y₁, y₂]]))
    (hper : ∀ y ∈ [[y₁, y₂]], G (↑(a + ℓ) + ↑y * I) = G (↑a + ↑y * I)) :
    ∫ x in a..a + ℓ, G (↑x + ↑y₁ * I) = ∫ x in a..a + ℓ, G (↑x + ↑y₂ * I) := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn G (↑a + ↑y₁ * I)
    (↑(a + ℓ) + ↑y₂ * I) (by simpa using hG)
  have hv : ∫ y in y₁..y₂, G (↑(a + ℓ) + ↑y * I) = ∫ y in y₁..y₂, G (↑a + ↑y * I) :=
    integral_congr (fun y hy => hper y hy)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at h
  rw [hv] at h
  rw [← sub_eq_zero]
  simpa using h

theorem kern_add_period {ℓ : ℝ} (hℓ : ℓ ≠ 0) (w z : ℂ) : kern ℓ w (z + ℓ) = kern ℓ w z := by
  rw [kern, kern, qmap_add_period hℓ]

theorem differentiableAt_kern {ℓ : ℝ} {w z : ℂ} (h : qmap ℓ z ≠ qmap ℓ w) :
    DifferentiableAt ℂ (kern ℓ w) z := by
  have hq : DifferentiableAt ℂ (qmap ℓ) z := (hasDerivAt_qmap ℓ z).differentiableAt
  show DifferentiableAt ℂ (fun z => qmap ℓ z / (qmap ℓ z - qmap ℓ w)) z
  exact hq.div (hq.sub_const _) (sub_ne_zero.2 h)

theorem norm_kern_le_above {ℓ : ℝ} {w z : ℂ} (h : ‖qmap ℓ z‖ < ‖qmap ℓ w‖) :
    ‖kern ℓ w z‖ ≤ ‖qmap ℓ z‖ / (‖qmap ℓ w‖ - ‖qmap ℓ z‖) := by
  rw [kern, norm_div]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.2 h)
  rw [norm_sub_rev]
  exact norm_sub_norm_le _ _

theorem kern_sub_one {ℓ : ℝ} {w z : ℂ} (h : qmap ℓ z ≠ qmap ℓ w) :
    kern ℓ w z - 1 = qmap ℓ w / (qmap ℓ z - qmap ℓ w) := by
  have h' : qmap ℓ z - qmap ℓ w ≠ 0 := sub_ne_zero.2 h
  rw [kern]
  field_simp
  ring

theorem norm_kern_sub_one_le_below {ℓ : ℝ} {w z : ℂ} (h : ‖qmap ℓ w‖ < ‖qmap ℓ z‖) :
    ‖kern ℓ w z - 1‖ ≤ ‖qmap ℓ w‖ / (‖qmap ℓ z‖ - ‖qmap ℓ w‖) := by
  have hne : qmap ℓ z ≠ qmap ℓ w := fun he => by rw [he] at h; exact lt_irrefl _ h
  rw [kern_sub_one hne, norm_div]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.2 h)
  exact norm_sub_norm_le _ _

theorem norm_qmap_line (ℓ x y : ℝ) : ‖qmap ℓ (↑x + ↑y * I)‖ = Real.exp (-2 * π * y / ℓ) := by
  rw [norm_qmap]
  simp

theorem continuous_line {G : ℂ → ℂ} {y : ℝ} (h : ∀ x : ℝ, ContinuousAt G (↑x + ↑y * I)) :
    Continuous (fun x : ℝ => G (↑x + ↑y * I)) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hf : Continuous fun x : ℝ => (↑x + ↑y * I : ℂ) := by fun_prop
  have hc := ContinuousAt.comp (f := fun x : ℝ => (↑x + ↑y * I : ℂ)) (x := x) (h x) hf.continuousAt
  exact hc

theorem qmap_ne_line {ℓ : ℝ} (hℓ : 0 < ℓ) {w : ℂ} {x y : ℝ} (hy : y ≠ w.im) :
    qmap ℓ (↑x + ↑y * I) ≠ qmap ℓ w :=
  qmap_ne_of_im_ne hℓ (by simpa using hy)

/-- (C2) The kernel integrates to `0` over one period of a line above `w`. -/
theorem integral_kern_above {ℓ a y : ℝ} (hℓ : 0 < ℓ) {w : ℂ} (hy : w.im < y) :
    ∫ x in a..a + ℓ, kern ℓ w (↑x + ↑y * I) = 0 := by
  set I₀ := ∫ x in a..a + ℓ, kern ℓ w (↑x + ↑y * I) with hI₀
  have hconst : ∀ Y, y ≤ Y → I₀ = ∫ x in a..a + ℓ, kern ℓ w (↑x + ↑Y * I) := by
    intro Y hY
    apply integral_line_eq
    · intro z hz
      apply DifferentiableAt.differentiableWithinAt
      apply differentiableAt_kern
      apply qmap_ne_of_im_ne hℓ
      have hzi : z.im ∈ [[y, Y]] := hz.2
      rw [uIcc_of_le hY] at hzi
      exact ne_of_gt (lt_of_lt_of_le hy hzi.1)
    · intro t _
      rw [show (↑(a + ℓ) + ↑t * I : ℂ) = (↑a + ↑t * I) + ↑ℓ by push_cast; ring, kern_add_period hℓ.ne']
  have hqw : 0 < ‖qmap ℓ w‖ := by rw [norm_qmap]; exact Real.exp_pos _
  have hbound : ∀ Y, y ≤ Y →
      ‖I₀‖ ≤ Real.exp (-2 * π * Y / ℓ) / (‖qmap ℓ w‖ - Real.exp (-2 * π * Y / ℓ)) * ℓ := by
    intro Y hY
    rw [hconst Y hY]
    have hlt : Real.exp (-2 * π * Y / ℓ) < ‖qmap ℓ w‖ := by
      rw [norm_qmap, Real.exp_lt_exp]
      apply div_lt_div_of_pos_right _ hℓ
      nlinarith [Real.pi_pos]
    have h := norm_integral_le_of_norm_le_const (a := a) (b := a + ℓ)
      (C := Real.exp (-2 * π * Y / ℓ) / (‖qmap ℓ w‖ - Real.exp (-2 * π * Y / ℓ)))
      (f := fun x : ℝ => kern ℓ w (↑x + ↑Y * I)) (fun x _ => by
        rw [← norm_qmap_line ℓ x Y]
        apply norm_kern_le_above
        rw [norm_qmap_line]
        exact hlt)
    rwa [add_sub_cancel_left, abs_of_pos hℓ] at h
  have h1 : Tendsto (fun Y : ℝ => Real.exp (-2 * π * Y / ℓ)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have hneg : -2 * π / ℓ < 0 := div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hℓ
    have := tendsto_id.const_mul_atTop_of_neg hneg
    refine this.congr (fun Y => ?_)
    simp only [id]
    ring
  have htend : Tendsto (fun Y : ℝ =>
      Real.exp (-2 * π * Y / ℓ) / (‖qmap ℓ w‖ - Real.exp (-2 * π * Y / ℓ)) * ℓ) atTop (𝓝 0) := by
    have h2 := (h1.div (tendsto_const_nhds.sub h1) (by rw [sub_zero]; exact hqw.ne')).mul_const ℓ
    simpa using h2
  have hle : ‖I₀‖ ≤ 0 := ge_of_tendsto htend (eventually_atTop.2 ⟨y, hbound⟩)
  exact norm_le_zero_iff.1 hle

/-- (C2) The kernel integrates to `ℓ` over one period of a line below `w`. -/
theorem integral_kern_below {ℓ a y : ℝ} (hℓ : 0 < ℓ) {w : ℂ} (hy : y < w.im) :
    ∫ x in a..a + ℓ, kern ℓ w (↑x + ↑y * I) = ℓ := by
  have hcont : ∀ Y, Y < w.im → Continuous (fun x : ℝ => kern ℓ w (↑x + ↑Y * I)) := fun Y hY =>
    continuous_line fun x => (differentiableAt_kern (qmap_ne_line hℓ hY.ne)).continuousAt
  set I₀ := ∫ x in a..a + ℓ, (kern ℓ w (↑x + ↑y * I) - 1) with hI₀
  have hconst : ∀ Y, Y ≤ y → I₀ = ∫ x in a..a + ℓ, (kern ℓ w (↑x + ↑Y * I) - 1) := by
    intro Y hY
    apply integral_line_eq (G := fun z => kern ℓ w z - 1)
    · intro z hz
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub_const
      apply differentiableAt_kern
      apply qmap_ne_of_im_ne hℓ
      have hzi : z.im ∈ [[y, Y]] := hz.2
      rw [uIcc_of_ge hY] at hzi
      exact ne_of_lt (lt_of_le_of_lt hzi.2 hy)
    · intro t _
      rw [show (↑(a + ℓ) + ↑t * I : ℂ) = (↑a + ↑t * I) + ↑ℓ by push_cast; ring, kern_add_period hℓ.ne']
  have hbound : ∀ Y, Y ≤ y →
      ‖I₀‖ ≤ ‖qmap ℓ w‖ / (Real.exp (-2 * π * Y / ℓ) - ‖qmap ℓ w‖) * ℓ := by
    intro Y hY
    rw [hconst Y hY]
    have hlt : ‖qmap ℓ w‖ < Real.exp (-2 * π * Y / ℓ) := by
      rw [norm_qmap, Real.exp_lt_exp]
      apply div_lt_div_of_pos_right _ hℓ
      nlinarith [Real.pi_pos]
    have h := norm_integral_le_of_norm_le_const (a := a) (b := a + ℓ)
      (C := ‖qmap ℓ w‖ / (Real.exp (-2 * π * Y / ℓ) - ‖qmap ℓ w‖))
      (f := fun x : ℝ => kern ℓ w (↑x + ↑Y * I) - 1) (fun x _ => by
        rw [← norm_qmap_line ℓ x Y]
        apply norm_kern_sub_one_le_below
        rw [norm_qmap_line]
        exact hlt)
    rwa [add_sub_cancel_left, abs_of_pos hℓ] at h
  have h1 : Tendsto (fun Y : ℝ => Real.exp (-2 * π * Y / ℓ)) atBot atTop := by
    apply Real.tendsto_exp_atTop.comp
    have hneg : -2 * π / ℓ < 0 := div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hℓ
    have := tendsto_id.const_mul_atBot_of_neg hneg
    refine this.congr (fun Y => ?_)
    simp only [id]
    ring
  have htend : Tendsto (fun Y : ℝ =>
      ‖qmap ℓ w‖ / (Real.exp (-2 * π * Y / ℓ) - ‖qmap ℓ w‖) * ℓ) atBot (𝓝 0) := by
    have hden : Tendsto (fun Y : ℝ => Real.exp (-2 * π * Y / ℓ) - ‖qmap ℓ w‖) atBot atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-‖qmap ℓ w‖) h1
    have h2 := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => ‖qmap ℓ w‖) atBot
      (𝓝 ‖qmap ℓ w‖)).div_atTop hden).mul_const ℓ
    simpa using h2
  have hle : ‖I₀‖ ≤ 0 := ge_of_tendsto htend (eventually_atBot.2 ⟨y, hbound⟩)
  have hI0 : I₀ = 0 := norm_le_zero_iff.1 hle
  have hint : IntervalIntegrable (fun x : ℝ => kern ℓ w (↑x + ↑y * I)) MeasureTheory.volume a (a + ℓ) :=
    (hcont y hy).intervalIntegrable _ _
  rw [hI₀, integral_sub hint intervalIntegrable_const] at hI0
  simp only [integral_const, add_sub_cancel_left] at hI0
  rw [sub_eq_zero] at hI0
  rw [hI0]
  exact (by simp : (ℓ • (1 : ℂ)) = (ℓ : ℂ))

theorem eq_of_qmap_eq {ℓ : ℝ} (hℓ : 0 < ℓ) {z w : ℂ} (hre : |z.re - w.re| < ℓ)
    (h : qmap ℓ z = qmap ℓ w) : z = w := by
  have hℓ' : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ.ne'
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hzw : z - w = n * ℓ := by
    have h2 : 2 * π * I * (z - w) = 2 * π * I * (n * ℓ) := by
      have h3 : 2 * π * I * z / ℓ * ℓ = (2 * π * I * w / ℓ + n * (2 * π * I)) * ℓ := by rw [hn]
      rw [add_mul, div_mul_cancel₀ _ hℓ', div_mul_cancel₀ _ hℓ'] at h3
      linear_combination h3
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [hpi, I_ne_zero]
    exact mul_left_cancel₀ h2pi h2
  have hre' : (z - w).re = n * ℓ := by rw [hzw]; simp
  have hn0 : n = 0 := by
    rw [sub_re] at hre'
    rw [hre', abs_mul, abs_of_pos hℓ] at hre
    have h1 : |(n : ℝ)| < 1 := by
      by_contra hc
      have hc' : 1 ≤ |(n : ℝ)| := le_of_not_gt hc
      nlinarith
    have h2 : |n| < 1 := by exact_mod_cast h1
    rw [abs_lt] at h2
    omega
  rw [hn0] at hzw
  simpa [sub_eq_zero] using hzw

theorem mem_rect_line {a b y₁ y₂ x y : ℝ} (hx : x ∈ [[a, b]]) (hy : y ∈ [[y₁, y₂]]) :
    (↑x + ↑y * I : ℂ) ∈ [[a, b]] ×ℂ [[y₁, y₂]] := by
  rw [mem_reProdIm]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  exact ⟨hx, hy⟩

theorem intervalIntegrable_line {G : ℂ → ℂ} {a b y : ℝ} {s : Set ℂ} (hG : ContinuousOn G s)
    (hs : ∀ x ∈ [[a, b]], (↑x + ↑y * I : ℂ) ∈ s) :
    IntervalIntegrable (fun x : ℝ => G (↑x + ↑y * I)) MeasureTheory.volume a b := by
  have hf : Continuous fun x : ℝ => (↑x + ↑y * I : ℂ) := by fun_prop
  have hc := ContinuousOn.comp (f := fun x : ℝ => (↑x + ↑y * I : ℂ)) (s := [[a, b]]) hG
    hf.continuousOn (fun x hx => hs x hx)
  exact hc.intervalIntegrable

/-- (C3)-(C4) The two-line formula: `ℓ F(w)` is the difference of the kernel integrals of `F` over the
lines below and above `w`, for `F` holomorphic on the period rectangle centred under `w` and taking
equal values on its two vertical sides. -/
theorem two_line {F : ℂ → ℂ} {ℓ y₁ y₂ : ℝ} {w : ℂ} (hℓ : 0 < ℓ) (h₁ : y₁ < w.im) (h₂ : w.im < y₂)
    (hF : DifferentiableOn ℂ F ([[w.re - ℓ / 2, w.re - ℓ / 2 + ℓ]] ×ℂ [[y₁, y₂]]))
    (hper : ∀ y ∈ [[y₁, y₂]], F (↑(w.re - ℓ / 2 + ℓ) + ↑y * I) = F (↑(w.re - ℓ / 2) + ↑y * I)) :
    ℓ * F w = (∫ x in (w.re - ℓ / 2)..(w.re - ℓ / 2 + ℓ), F (↑x + ↑y₁ * I) * kern ℓ w (↑x + ↑y₁ * I))
      - ∫ x in (w.re - ℓ / 2)..(w.re - ℓ / 2 + ℓ), F (↑x + ↑y₂ * I) * kern ℓ w (↑x + ↑y₂ * I) := by
  set a := w.re - ℓ / 2 with ha
  set R := [[a, a + ℓ]] ×ℂ [[y₁, y₂]] with hR
  have hy12 : y₁ ≤ y₂ := by linarith
  -- `R` is a neighbourhood of `w`
  have hRw : R ∈ 𝓝 w := by
    have hopen : IsOpen (Ioo a (a + ℓ) ×ℂ Ioo y₁ y₂) := isOpen_Ioo.reProdIm isOpen_Ioo
    have hw : w ∈ Ioo a (a + ℓ) ×ℂ Ioo y₁ y₂ := by
      rw [mem_reProdIm]
      exact ⟨⟨by rw [ha]; linarith, by rw [ha]; linarith⟩, ⟨h₁, h₂⟩⟩
    refine Filter.mem_of_superset (hopen.mem_nhds hw) ?_
    intro z hz
    rw [mem_reProdIm] at hz ⊢
    rw [uIcc_of_le (by linarith), uIcc_of_le hy12]
    exact ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  -- `q z = q w` only at `w` in `R`
  have hqR : ∀ z ∈ R, z ≠ w → qmap ℓ z ≠ qmap ℓ w := by
    intro z hz hzw hq
    apply hzw
    apply eq_of_qmap_eq hℓ _ hq
    rw [hR, mem_reProdIm, uIcc_of_le (by linarith)] at hz
    rw [abs_lt]
    constructor <;> linarith [hz.1.1, hz.1.2]
  have hq : Differentiable ℂ (qmap ℓ) := fun z => (hasDerivAt_qmap ℓ z).differentiableAt
  have hdF : DifferentiableOn ℂ (dslope F w) R := (Complex.differentiableOn_dslope hRw).2 hF
  have hdq : DifferentiableOn ℂ (dslope (qmap ℓ) w) R :=
    (Complex.differentiableOn_dslope hRw).2 hq.differentiableOn
  have hdq0 : ∀ z ∈ R, dslope (qmap ℓ) w z ≠ 0 := by
    intro z hz
    by_cases hzw : z = w
    · rw [hzw, dslope_same, (hasDerivAt_qmap ℓ w).deriv]
      have hℓ' : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ.ne'
      have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      simp [qmap, hℓ', hpi, I_ne_zero, Complex.exp_ne_zero]
    · rw [dslope_of_ne _ hzw, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 (hqR z hz hzw)) (sub_ne_zero.2 hzw)
  set g : ℂ → ℂ := fun z => qmap ℓ z * dslope F w z / dslope (qmap ℓ) w z with hg
  have hgd : DifferentiableOn ℂ g R := (hq.differentiableOn.mul hdF).div hdq hdq0
  have hgeq : ∀ z, z ≠ w → qmap ℓ z ≠ qmap ℓ w → g z = (F z - F w) * kern ℓ w z := by
    intro z hzw hqz
    have h1 : z - w ≠ 0 := sub_ne_zero.2 hzw
    have h2 : qmap ℓ z - qmap ℓ w ≠ 0 := sub_ne_zero.2 hqz
    simp only [hg, kern, dslope_of_ne _ hzw, slope_def_field]
    field_simp
  -- the line values of `g`
  have hline : ∀ y, y ≠ w.im → ∀ x : ℝ, g (↑x + ↑y * I) = (F (↑x + ↑y * I) - F w) * kern ℓ w (↑x + ↑y * I) := by
    intro y hy x
    apply hgeq
    · intro he
      apply hy
      rw [← he]
      simp
    · exact qmap_ne_line hℓ hy
  -- the vertical sides
  have hside : ∀ y ∈ [[y₁, y₂]], g (↑(a + ℓ) + ↑y * I) = g (↑a + ↑y * I) := by
    intro y hy
    have hmemL : (↑a + ↑y * I : ℂ) ∈ R := mem_rect_line (left_mem_uIcc) hy
    have hmemR : (↑(a + ℓ) + ↑y * I : ℂ) ∈ R := mem_rect_line (right_mem_uIcc) hy
    have hneL : (↑a + ↑y * I : ℂ) ≠ w := by
      intro he
      have := congrArg Complex.re he
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero] at this
      rw [ha] at this
      linarith
    have hneR : (↑(a + ℓ) + ↑y * I : ℂ) ≠ w := by
      intro he
      have := congrArg Complex.re he
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero] at this
      rw [ha] at this
      linarith
    rw [hgeq _ hneR (hqR _ hmemR hneR), hgeq _ hneL (hqR _ hmemL hneL), hper y hy,
      show (↑(a + ℓ) + ↑y * I : ℂ) = (↑a + ↑y * I) + ↑ℓ by push_cast; ring, kern_add_period hℓ.ne']
  have hC1 := integral_line_eq hgd hside
  -- integrability on the two lines
  have hFc : ContinuousOn F R := hF.continuousOn
  have hKc : ∀ y, y ≠ w.im → Continuous (fun x : ℝ => kern ℓ w (↑x + ↑y * I)) := fun y hy =>
    continuous_line fun x => (differentiableAt_kern (qmap_ne_line hℓ hy)).continuousAt
  have hFi : ∀ y ∈ [[y₁, y₂]], IntervalIntegrable (fun x : ℝ => F (↑x + ↑y * I)) MeasureTheory.volume a (a + ℓ) :=
    fun y hy => intervalIntegrable_line hFc fun x hx => mem_rect_line hx hy
  have hsplit : ∀ y ∈ [[y₁, y₂]], y ≠ w.im →
      ∫ x in a..a + ℓ, g (↑x + ↑y * I) =
        (∫ x in a..a + ℓ, F (↑x + ↑y * I) * kern ℓ w (↑x + ↑y * I)) -
          F w * ∫ x in a..a + ℓ, kern ℓ w (↑x + ↑y * I) := by
    intro y hy hyw
    have hKi : IntervalIntegrable (fun x : ℝ => kern ℓ w (↑x + ↑y * I)) MeasureTheory.volume a (a + ℓ) :=
      (hKc y hyw).intervalIntegrable _ _
    have hmul : ∫ x in a..a + ℓ, F w * kern ℓ w (↑x + ↑y * I) =
        F w * ∫ x in a..a + ℓ, kern ℓ w (↑x + ↑y * I) :=
      intervalIntegral.integral_const_mul _ _
    rw [← hmul, ← integral_sub ((hFi y hy).mul_continuousOn (hKc y hyw).continuousOn)
      (hKi.const_mul _)]
    apply integral_congr
    intro x _
    simp only
    rw [hline y hyw x]
    ring
  rw [hsplit y₁ left_mem_uIcc h₁.ne, hsplit y₂ right_mem_uIcc h₂.ne',
    integral_kern_below hℓ h₁, integral_kern_above hℓ h₂] at hC1
  linear_combination -hC1

theorem exp_ratio {A B : ℝ} (hAB : B < A) :
    Real.exp B / (Real.exp A - Real.exp B) = Real.exp (B - A) / (1 - Real.exp (B - A)) := by
  have hA := Real.exp_pos A
  have hlt : Real.exp B < Real.exp A := Real.exp_lt_exp.2 hAB
  have h1 : Real.exp A - Real.exp B ≠ 0 := (sub_pos.2 hlt).ne'
  rw [Real.exp_sub]
  have h2 : 1 - Real.exp B / Real.exp A ≠ 0 := by
    rw [sub_ne_zero, ne_comm, ne_eq, div_eq_one_iff_eq hA.ne']
    exact hlt.ne
  field_simp

/-- The decay lemma: a periodic holomorphic function on a band with zero mean on one line and bound `M` on
the two boundary lines is bounded inside by `M (θ₁/(1-θ₁) + θ₂/(1-θ₂))`, with `θ` the exponentials of the
distances to the two lines. -/
theorem band_decay {F : ℂ → ℂ} {ℓ y₁ y₂ M : ℝ} {w : ℂ} (hℓ : 0 < ℓ) (h₁ : y₁ < w.im) (h₂ : w.im < y₂)
    (hF : DifferentiableOn ℂ F {z | y₁ ≤ z.im ∧ z.im ≤ y₂})
    (hper : ∀ z : ℂ, y₁ ≤ z.im → z.im ≤ y₂ → F (z + ℓ) = F z)
    (hmean : ∫ x in (0 : ℝ)..ℓ, F (↑x + ↑y₁ * I) = 0)
    (hM₁ : ∀ x : ℝ, ‖F (↑x + ↑y₁ * I)‖ ≤ M) (hM₂ : ∀ x : ℝ, ‖F (↑x + ↑y₂ * I)‖ ≤ M) :
    ‖F w‖ ≤ M * (Real.exp (-2 * π * (w.im - y₁) / ℓ) / (1 - Real.exp (-2 * π * (w.im - y₁) / ℓ)) +
      Real.exp (-2 * π * (y₂ - w.im) / ℓ) / (1 - Real.exp (-2 * π * (y₂ - w.im) / ℓ))) := by
  set a := w.re - ℓ / 2 with ha
  have hy12 : y₁ ≤ y₂ := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM₁ 0)
  have hRsub : [[a, a + ℓ]] ×ℂ [[y₁, y₂]] ⊆ {z | y₁ ≤ z.im ∧ z.im ≤ y₂} := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le hy12] at hz
    exact hz.2
  have hline_im : ∀ x y : ℝ, (↑x + ↑y * I : ℂ).im = y := by intro x y; simp
  have hside : ∀ y ∈ [[y₁, y₂]], F (↑(a + ℓ) + ↑y * I) = F (↑a + ↑y * I) := by
    intro y hy
    rw [uIcc_of_le hy12] at hy
    rw [show (↑(a + ℓ) + ↑y * I : ℂ) = (↑a + ↑y * I) + ↑ℓ by push_cast; ring]
    exact hper _ (by rw [hline_im]; exact hy.1) (by rw [hline_im]; exact hy.2)
  have h2l := two_line hℓ h₁ h₂ (hF.mono hRsub) hside
  -- zero mean on the window `[a, a + ℓ]`
  have hP : Function.Periodic (fun x : ℝ => F (↑x + ↑y₁ * I)) ℓ := by
    intro x
    simp only
    rw [show (↑(x + ℓ) + ↑y₁ * I : ℂ) = (↑x + ↑y₁ * I) + ↑ℓ by push_cast; ring]
    exact hper _ (by rw [hline_im]) (by rw [hline_im]; exact hy12)
  have hmean' : ∫ x in a..a + ℓ, F (↑x + ↑y₁ * I) = 0 := by
    rw [hP.intervalIntegral_add_eq a 0, zero_add]
    exact hmean
  -- integrability
  have hFc : ContinuousOn F {z | y₁ ≤ z.im ∧ z.im ≤ y₂} := hF.continuousOn
  have hmem : ∀ y, y₁ ≤ y → y ≤ y₂ → ∀ x : ℝ, (↑x + ↑y * I : ℂ) ∈ {z : ℂ | y₁ ≤ z.im ∧ z.im ≤ y₂} := by
    intro y hy1 hy2 x
    simp only [mem_setOf_eq, hline_im]
    exact ⟨hy1, hy2⟩
  have hFi1 : IntervalIntegrable (fun x : ℝ => F (↑x + ↑y₁ * I)) MeasureTheory.volume a (a + ℓ) :=
    intervalIntegrable_line hFc fun x _ => hmem y₁ le_rfl hy12 x
  have hK1 : Continuous (fun x : ℝ => kern ℓ w (↑x + ↑y₁ * I)) :=
    continuous_line fun x => (differentiableAt_kern (qmap_ne_line hℓ h₁.ne)).continuousAt
  have hFK1 : IntervalIntegrable (fun x : ℝ => F (↑x + ↑y₁ * I) * kern ℓ w (↑x + ↑y₁ * I))
      MeasureTheory.volume a (a + ℓ) := hFi1.mul_continuousOn hK1.continuousOn
  have hsplit : ∫ x in a..a + ℓ, F (↑x + ↑y₁ * I) * kern ℓ w (↑x + ↑y₁ * I) =
      ∫ x in a..a + ℓ, F (↑x + ↑y₁ * I) * (kern ℓ w (↑x + ↑y₁ * I) - 1) := by
    have h := integral_sub hFK1 hFi1
    rw [hmean', sub_zero] at h
    rw [← h]
    apply integral_congr
    intro x _
    simp only
    ring
  rw [hsplit] at h2l
  -- the two bounds
  have hqw : ‖qmap ℓ w‖ = Real.exp (-2 * π * w.im / ℓ) := norm_qmap ℓ w
  have hB1 : ∀ x : ℝ, ‖F (↑x + ↑y₁ * I) * (kern ℓ w (↑x + ↑y₁ * I) - 1)‖ ≤
      M * (Real.exp (-2 * π * (w.im - y₁) / ℓ) / (1 - Real.exp (-2 * π * (w.im - y₁) / ℓ))) := by
    intro x
    have hlt : ‖qmap ℓ w‖ < ‖qmap ℓ (↑x + ↑y₁ * I)‖ := by
      rw [hqw, norm_qmap_line, Real.exp_lt_exp]
      apply div_lt_div_of_pos_right _ hℓ
      nlinarith [Real.pi_pos]
    have hk := norm_kern_sub_one_le_below hlt
    rw [hqw, norm_qmap_line, exp_ratio (by
      apply div_lt_div_of_pos_right _ hℓ
      nlinarith [Real.pi_pos])] at hk
    rw [show -2 * π * w.im / ℓ - -2 * π * y₁ / ℓ = -2 * π * (w.im - y₁) / ℓ by ring] at hk
    rw [norm_mul]
    exact mul_le_mul (hM₁ x) hk (norm_nonneg _) hM0
  have hB2 : ∀ x : ℝ, ‖F (↑x + ↑y₂ * I) * kern ℓ w (↑x + ↑y₂ * I)‖ ≤
      M * (Real.exp (-2 * π * (y₂ - w.im) / ℓ) / (1 - Real.exp (-2 * π * (y₂ - w.im) / ℓ))) := by
    intro x
    have hlt : ‖qmap ℓ (↑x + ↑y₂ * I)‖ < ‖qmap ℓ w‖ := by
      rw [hqw, norm_qmap_line, Real.exp_lt_exp]
      apply div_lt_div_of_pos_right _ hℓ
      nlinarith [Real.pi_pos]
    have hk := norm_kern_le_above hlt
    rw [hqw, norm_qmap_line, exp_ratio (by
      apply div_lt_div_of_pos_right _ hℓ
      nlinarith [Real.pi_pos])] at hk
    rw [show -2 * π * y₂ / ℓ - -2 * π * w.im / ℓ = -2 * π * (y₂ - w.im) / ℓ by ring] at hk
    rw [norm_mul]
    exact mul_le_mul (hM₂ x) hk (norm_nonneg _) hM0
  have hI1 := norm_integral_le_of_norm_le_const (a := a) (b := a + ℓ) (fun x _ => hB1 x)
  have hI2 := norm_integral_le_of_norm_le_const (a := a) (b := a + ℓ) (fun x _ => hB2 x)
  rw [add_sub_cancel_left, abs_of_pos hℓ] at hI1 hI2
  have hnorm : ‖(ℓ : ℂ) * F w‖ = ℓ * ‖F w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hℓ.le]
  have htri := norm_sub_le (∫ x in a..a + ℓ, F (↑x + ↑y₁ * I) * (kern ℓ w (↑x + ↑y₁ * I) - 1))
    (∫ x in a..a + ℓ, F (↑x + ↑y₂ * I) * kern ℓ w (↑x + ↑y₂ * I))
  rw [← h2l, hnorm] at htri
  have hfin : ℓ * ‖F w‖ ≤ ℓ * (M * (Real.exp (-2 * π * (w.im - y₁) / ℓ) /
      (1 - Real.exp (-2 * π * (w.im - y₁) / ℓ)) + Real.exp (-2 * π * (y₂ - w.im) / ℓ) /
      (1 - Real.exp (-2 * π * (y₂ - w.im) / ℓ)))) := by
    nlinarith
  exact le_of_mul_le_mul_left hfin hℓ

end FixedSep.Cyl

end Cyl
section CylStrip

open Complex Metric Set Filter Topology intervalIntegral FixedSep.Bieber
open scoped Real Interval

namespace FixedSep.Cyl

/-- The open horizontal strip `0 < im z < H`. -/
def strip (H : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.im < H}

theorem mem_strip {H : ℝ} {z : ℂ} : z ∈ strip H ↔ 0 < z.im ∧ z.im < H := Iff.rfl

theorem isOpen_strip (H : ℝ) : IsOpen (strip H) :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)

theorem convex_strip (H : ℝ) : Convex ℝ (strip H) :=
  (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt H)

theorem add_real_mem_strip {H : ℝ} {z : ℂ} (hz : z ∈ strip H) (t : ℝ) : z + t ∈ strip H := by
  rw [mem_strip] at hz ⊢
  simpa using hz

/-- Logarithms on a domain that is a holomorphic retract of the unit disc. -/
theorem exists_log_of_section {U : Set ℂ} {Φ Ψ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (ball 0 1)) (hΦU : MapsTo Φ (ball 0 1) U)
    (hΨ : DifferentiableOn ℂ Ψ U) (hΨb : MapsTo Ψ U (ball 0 1))
    (hΦΨ : ∀ w ∈ U, Φ (Ψ w) = w) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ U)
    (hne : ∀ z ∈ U, φ z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L U ∧ ∀ z ∈ U, exp (L z) = φ z := by
  obtain ⟨M, hMd, hMe⟩ := exists_log (φ := φ ∘ Φ) (c := 0) (r := 1) (hφ.comp hΦ hΦU)
    (fun z hz => hne _ (hΦU hz))
  refine ⟨M ∘ Ψ, hMd.comp hΨ hΨb, fun z hz => ?_⟩
  have h := hMe (Ψ z) (hΨb hz)
  simp only [Function.comp_apply] at h ⊢
  rw [h, hΦΨ z hz]

/-- The strip onto the unit disc. -/
noncomputable def stripToBall (H : ℝ) (w : ℂ) : ℂ :=
  (exp (π * w / H) - I) / (exp (π * w / H) + I)

/-- The unit disc onto the strip. -/
noncomputable def ballToStrip (H : ℝ) (ζ : ℂ) : ℂ :=
  ((H / π : ℝ) : ℂ) * log (I * (1 + ζ) / (1 - ζ))

theorem im_pi_mul_div (H : ℝ) (w : ℂ) : ((π : ℂ) * w / H).im = π * w.im / H := by
  rw [div_ofReal_im, im_ofReal_mul]

theorem im_exp_strip_pos {H : ℝ} (hH : 0 < H) {w : ℂ} (hw : w ∈ strip H) :
    0 < (exp (π * w / H)).im := by
  rw [mem_strip] at hw
  rw [exp_im, im_pi_mul_div]
  apply mul_pos (Real.exp_pos _)
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos Real.pi_pos hw.1) hH
  · rw [div_lt_iff₀ hH]
    exact mul_lt_mul_of_pos_left hw.2 Real.pi_pos

theorem norm_sub_I_lt {E : ℂ} (hE : 0 < E.im) : ‖E - I‖ < ‖E + I‖ := by
  have h1 : ‖E - I‖ ^ 2 < ‖E + I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, I_re, I_im]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1

theorem exp_add_I_ne {H : ℝ} (hH : 0 < H) {w : ℂ} (hw : w ∈ strip H) :
    exp (π * w / H) + I ≠ 0 := by
  intro h
  have h2 := congrArg im h
  rw [add_im, I_im, zero_im] at h2
  linarith [im_exp_strip_pos hH hw]

theorem stripToBall_mem {H : ℝ} (hH : 0 < H) {w : ℂ} (hw : w ∈ strip H) :
    stripToBall H w ∈ ball (0 : ℂ) 1 := by
  have hlt := norm_sub_I_lt (im_exp_strip_pos hH hw)
  have hpos : 0 < ‖exp (π * w / H) + I‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  rw [mem_ball, dist_zero_right, stripToBall, norm_div, div_lt_one hpos]
  exact hlt

theorem differentiableOn_stripToBall {H : ℝ} (hH : 0 < H) :
    DifferentiableOn ℂ (stripToBall H) (strip H) := by
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  have hd : DifferentiableAt ℂ (fun w : ℂ => exp (π * w / H)) w := by fun_prop
  exact (hd.sub_const I).div (hd.add_const I) (exp_add_I_ne hH hw)

theorem cayley_one_sub_ne_zero {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : 1 - ζ ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  rw [← h, mem_ball, dist_zero_right, norm_one] at hζ
  exact lt_irrefl _ hζ

theorem im_cayley_pos {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : 0 < (I * (1 + ζ) / (1 - ζ)).im := by
  have hn : ‖ζ‖ < 1 := by rwa [mem_ball, dist_zero_right] at hζ
  have hsq : ζ.re * ζ.re + ζ.im * ζ.im < 1 := by
    have h2 : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
    rwa [Complex.sq_norm, normSq_apply] at h2
  have hN : 0 < normSq (1 - ζ) := normSq_pos.2 (cayley_one_sub_ne_zero hζ)
  rw [div_im, div_sub_div_same]
  apply div_pos _ hN
  simp only [mul_re, mul_im, I_re, I_im, add_re, add_im, sub_re, sub_im, one_re, one_im]
  nlinarith

theorem ballToStrip_mem {H : ℝ} (hH : 0 < H) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ballToStrip H ζ ∈ strip H := by
  have hpos := im_cayley_pos hζ
  have ha0 : 0 < arg (I * (1 + ζ) / (1 - ζ)) := by
    rcases (arg_nonneg_iff.2 hpos.le).lt_or_eq with h | h
    · exact h
    · exfalso
      have h3 := (arg_eq_zero_iff.1 h.symm).2
      linarith
  have haπ : arg (I * (1 + ζ) / (1 - ζ)) < π := arg_lt_pi_iff.2 (Or.inr hpos.ne')
  have him : (ballToStrip H ζ).im = H / π * arg (I * (1 + ζ) / (1 - ζ)) := by
    rw [ballToStrip, im_ofReal_mul, log_im]
  have hHπ : 0 < H / π := div_pos hH Real.pi_pos
  rw [mem_strip, him]
  refine ⟨mul_pos hHπ ha0, ?_⟩
  calc H / π * arg (I * (1 + ζ) / (1 - ζ)) < H / π * π := mul_lt_mul_of_pos_left haπ hHπ
    _ = H := div_mul_cancel₀ H Real.pi_ne_zero

theorem differentiableOn_ballToStrip (H : ℝ) :
    DifferentiableOn ℂ (ballToStrip H) (ball 0 1) := by
  intro ζ hζ
  apply DifferentiableAt.differentiableWithinAt
  have h1 : DifferentiableAt ℂ (fun ζ : ℂ => I * (1 + ζ) / (1 - ζ)) ζ :=
    ((differentiableAt_const _).mul ((differentiableAt_const _).add differentiableAt_id)).div
      ((differentiableAt_const _).sub differentiableAt_id) (cayley_one_sub_ne_zero hζ)
  have h2 : I * (1 + ζ) / (1 - ζ) ∈ slitPlane :=
    mem_slitPlane_iff.2 (Or.inr (im_cayley_pos hζ).ne')
  exact (differentiableAt_const _).mul (h1.clog h2)

theorem ballToStrip_stripToBall {H : ℝ} (hH : 0 < H) {w : ℂ} (hw : w ∈ strip H) :
    ballToStrip H (stripToBall H w) = w := by
  have hEI := exp_add_I_ne hH hw
  have h1 : I * (1 + stripToBall H w) / (1 - stripToBall H w) = exp (π * w / H) := by
    rw [stripToBall]
    set E := exp (π * w / H)
    have ha : 1 + (E - I) / (E + I) = 2 * E / (E + I) := by field_simp; ring
    have hb : 1 - (E - I) / (E + I) = 2 * I / (E + I) := by field_simp; ring
    rw [ha, hb]
    field_simp
  have hH' : (H : ℂ) ≠ 0 := ofReal_ne_zero.2 hH.ne'
  have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [mem_strip] at hw
  have hlo : 0 < π * w.im / H := div_pos (mul_pos Real.pi_pos hw.1) hH
  have hhi : π * w.im / H ≤ π := by
    rw [div_le_iff₀ hH]
    exact mul_le_mul_of_nonneg_left hw.2.le Real.pi_pos.le
  rw [ballToStrip, h1, log_exp (by rw [im_pi_mul_div]; linarith [Real.pi_pos])
    (by rw [im_pi_mul_div]; exact hhi)]
  push_cast
  field_simp

/-- Nonvanishing holomorphic functions on a strip have holomorphic logarithms. -/
theorem exists_log_strip {φ : ℂ → ℂ} {H : ℝ} (hH : 0 < H)
    (hφ : DifferentiableOn ℂ φ (strip H)) (hne : ∀ z ∈ strip H, φ z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (strip H) ∧ ∀ z ∈ strip H, exp (L z) = φ z :=
  exists_log_of_section (differentiableOn_ballToStrip H) (fun _ hζ => ballToStrip_mem hH hζ)
    (differentiableOn_stripToBall hH) (fun _ hw => stripToBall_mem hH hw)
    (fun _ hw => ballToStrip_stripToBall hH hw) hφ hne

end FixedSep.Cyl

end CylStrip

section CylLines

open Complex Metric Set Filter Topology intervalIntegral FixedSep.Bieber
open scoped Real Interval

namespace FixedSep.Cyl

theorem line_im (t y : ℝ) : ((t : ℂ) + (y : ℂ) * I).im = y := by simp

theorem hasDerivAt_line {f : ℂ → ℂ} {t y : ℝ} (hf : DifferentiableAt ℂ f (↑t + ↑y * I)) :
    HasDerivAt (fun s : ℝ => f (↑s + ↑y * I)) (deriv f (↑t + ↑y * I)) t :=
  (HasDerivAt.comp_add_const (t : ℂ) ((y : ℂ) * I) hf.hasDerivAt).comp_ofReal

/-- Mean value inequality along a horizontal line. -/
theorem norm_sub_le_line {f : ℂ → ℂ} {y C : ℝ}
    (hf : ∀ t : ℝ, DifferentiableAt ℂ f (↑t + ↑y * I))
    (hC : ∀ t : ℝ, ‖deriv f (↑t + ↑y * I)‖ ≤ C) (a b : ℝ) :
    ‖f (↑b + ↑y * I) - f (↑a + ↑y * I)‖ ≤ C * |b - a| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => f (↑s + ↑y * I)) (f' := fun s : ℝ => deriv f (↑s + ↑y * I))
    (s := univ) (C := C) (fun s _ => (hasDerivAt_line (hf s)).hasDerivWithinAt)
    (fun s _ => hC s) convex_univ (mem_univ a) (mem_univ b)
  simpa [Real.norm_eq_abs] using h

/-- The fundamental theorem of calculus along a horizontal segment. -/
theorem integral_deriv_line {f : ℂ → ℂ} {a b y : ℝ} {s : Set ℂ} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) (hline : ∀ t ∈ [[a, b]], (↑t + ↑y * I : ℂ) ∈ s) :
    ∫ t in a..b, deriv f (↑t + ↑y * I) = f (↑b + ↑y * I) - f (↑a + ↑y * I) :=
  integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_line (hf.differentiableAt (hs.mem_nhds (hline t ht))))
    (intervalIntegrable_line (hf.deriv hs).continuousOn hline)

theorem ball_subset_strip {H r : ℝ} {w : ℂ} (h₁ : r ≤ w.im) (h₂ : r ≤ H - w.im) :
    ball w r ⊆ strip H := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have h := lt_of_le_of_lt (abs_im_le_norm (z - w)) hz
  rw [sub_im, abs_lt] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem injOn_ball_of_mod {Z : ℂ → ℂ} {ℓ H r : ℝ} {w : ℂ} (hℓ : 0 < ℓ) (hr : 2 * r ≤ ℓ)
    (hsub : ball w r ⊆ strip H)
    (hinj : ∀ z₁ ∈ strip H, ∀ z₂ ∈ strip H, Z z₁ = Z z₂ → ∃ n : ℤ, z₁ - z₂ = n * ℓ) :
    InjOn Z (ball w r) := by
  intro z₁ h₁ z₂ h₂ he
  obtain ⟨n, hn⟩ := hinj z₁ (hsub h₁) z₂ (hsub h₂) he
  have hd : ‖z₁ - z₂‖ < ℓ := by
    rw [mem_ball, dist_eq_norm] at h₁ h₂
    calc ‖z₁ - z₂‖ = ‖(z₁ - w) - (z₂ - w)‖ := by congr 1; ring
      _ ≤ ‖z₁ - w‖ + ‖z₂ - w‖ := norm_sub_le _ _
      _ < r + r := add_lt_add h₁ h₂
      _ ≤ ℓ := by linarith
  rw [hn, norm_mul, norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓ] at hd
  have h1 : |(n : ℝ)| < 1 := by
    by_contra hc
    nlinarith [le_of_not_gt hc]
  obtain ⟨h2, h3⟩ := abs_lt.mp h1
  have h4 : -1 < n := by exact_mod_cast h2
  have h5 : n < 1 := by exact_mod_cast h3
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hn
  exact hn

theorem deriv_ne_zero_strip {Z : ℂ → ℂ} {ℓ H : ℝ} (hℓ : 0 < ℓ)
    (hZ : DifferentiableOn ℂ Z (strip H))
    (hinj : ∀ z₁ ∈ strip H, ∀ z₂ ∈ strip H, Z z₁ = Z z₂ → ∃ n : ℤ, z₁ - z₂ = n * ℓ)
    {w : ℂ} (hw : w ∈ strip H) : deriv Z w ≠ 0 := by
  rw [mem_strip] at hw
  have hr0 : 0 < min (min w.im (H - w.im)) (ℓ / 2) :=
    lt_min (lt_min hw.1 (by linarith [hw.2])) (by linarith)
  have hsub : ball w (min (min w.im (H - w.im)) (ℓ / 2)) ⊆ strip H :=
    ball_subset_strip (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (min_le_left _ _) (min_le_right _ _))
  have hr2 : 2 * min (min w.im (H - w.im)) (ℓ / 2) ≤ ℓ := by
    linarith [min_le_right (min w.im (H - w.im)) (ℓ / 2)]
  exact deriv_ne_zero_of_injOn isOpen_ball (hZ.mono hsub) (injOn_ball_of_mod hℓ hr2 hsub hinj)
    (mem_ball_self hr0)

/-- Differentiating `exp ∘ L = Z'`. -/
theorem deriv_mul_deriv_log {Z L : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hL : DifferentiableOn ℂ L U) (hexp : ∀ z ∈ U, exp (L z) = deriv Z z) {w : ℂ}
    (hw : w ∈ U) : deriv Z w * deriv L w = deriv (deriv Z) w := by
  have hev : (fun z => exp (L z)) =ᶠ[𝓝 w] deriv Z := eventually_of_mem (hU.mem_nhds hw) hexp
  have hd : HasDerivAt (fun z => exp (L z)) (exp (L w) * deriv L w) w :=
    (hL.differentiableAt (hU.mem_nhds hw)).hasDerivAt.cexp
  rw [← hev.deriv_eq, hd.deriv, hexp w hw]

theorem deriv_add_period {G : ℂ → ℂ} {U : Set ℂ} {p : ℂ} (hU : IsOpen U)
    (hper : ∀ z ∈ U, G (z + p) = G z) {w : ℂ} (hw : w ∈ U) :
    deriv G (w + p) = deriv G w := by
  have hev : (fun z => G (z + p)) =ᶠ[𝓝 w] G := eventually_of_mem (hU.mem_nhds hw) hper
  rw [← deriv_comp_add_const, hev.deriv_eq]

/-- The logarithmic derivative of an injective map is at most `4 / r` at depth `r`. -/
theorem norm_deriv_log_le {Z L : ℂ → ℂ} {ℓ H r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r)
    (hr2 : 2 * r ≤ ℓ) (hZ : DifferentiableOn ℂ Z (strip H))
    (hinj : ∀ z₁ ∈ strip H, ∀ z₂ ∈ strip H, Z z₁ = Z z₂ → ∃ n : ℤ, z₁ - z₂ = n * ℓ)
    (hL : DifferentiableOn ℂ L (strip H)) (hexp : ∀ z ∈ strip H, exp (L z) = deriv Z z)
    {w : ℂ} (h₁ : r ≤ w.im) (h₂ : r ≤ H - w.im) : ‖deriv L w‖ ≤ 4 / r := by
  have hsub := ball_subset_strip h₁ h₂
  have hw : w ∈ strip H := hsub (mem_ball_self hr)
  have hb := norm_iteratedDeriv_two_le hr (hZ.mono hsub) (injOn_ball_of_mod hℓ hr2 hsub hinj)
  have hpos : 0 < ‖deriv Z w‖ := norm_pos_iff.2 (deriv_ne_zero_strip hℓ hZ hinj hw)
  rw [iteratedDeriv_succ, iteratedDeriv_one, ← deriv_mul_deriv_log (isOpen_strip H) hL hexp hw,
    norm_mul] at hb
  have hb' : ‖deriv Z w‖ * ‖deriv L w‖ ≤ ‖deriv Z w‖ * (4 / r) := by linarith
  exact le_of_mul_le_mul_left hb' hpos

theorem deriv_log_add_period {Z L : ℂ → ℂ} {ℓ H : ℝ} (hℓ : 0 < ℓ)
    (hZ : DifferentiableOn ℂ Z (strip H)) (hper : ∀ z ∈ strip H, Z (z + ℓ) = Z z)
    (hinj : ∀ z₁ ∈ strip H, ∀ z₂ ∈ strip H, Z z₁ = Z z₂ → ∃ n : ℤ, z₁ - z₂ = n * ℓ)
    (hL : DifferentiableOn ℂ L (strip H)) (hexp : ∀ z ∈ strip H, exp (L z) = deriv Z z)
    {w : ℂ} (hw : w ∈ strip H) : deriv L (w + ℓ) = deriv L w := by
  have hZ1 : ∀ z ∈ strip H, deriv Z (z + ℓ) = deriv Z z :=
    fun z hz => deriv_add_period (isOpen_strip H) hper hz
  have hZ2 := deriv_add_period (isOpen_strip H) hZ1 hw
  have h1 := deriv_mul_deriv_log (isOpen_strip H) hL hexp hw
  have h2 := deriv_mul_deriv_log (isOpen_strip H) hL hexp (add_real_mem_strip hw ℓ)
  rw [hZ2, hZ1 w hw] at h2
  exact mul_left_cancel₀ (deriv_ne_zero_strip hℓ hZ hinj hw) (h2.trans h1.symm)

/-- The logarithm of `Z'` changes by a constant multiple of `2πi` over one period. -/
theorem log_period {Z L : ℂ → ℂ} {ℓ H : ℝ} (hℓ : 0 < ℓ) (hH : 0 < H)
    (hZ : DifferentiableOn ℂ Z (strip H)) (hper : ∀ z ∈ strip H, Z (z + ℓ) = Z z)
    (hinj : ∀ z₁ ∈ strip H, ∀ z₂ ∈ strip H, Z z₁ = Z z₂ → ∃ n : ℤ, z₁ - z₂ = n * ℓ)
    (hL : DifferentiableOn ℂ L (strip H)) (hexp : ∀ z ∈ strip H, exp (L z) = deriv Z z) :
    ∃ n : ℤ, ∀ z ∈ strip H, L (z + ℓ) = L z + n * (2 * π * I) := by
  have hg : ∀ w ∈ strip H, HasDerivAt (fun z => L (z + ℓ) - L z)
      (deriv L (w + ℓ) - deriv L w) w := fun w hw =>
    ((hL.differentiableAt ((isOpen_strip H).mem_nhds (add_real_mem_strip hw ℓ))).hasDerivAt.comp_add_const
      w (ℓ : ℂ)).sub (hL.differentiableAt ((isOpen_strip H).mem_nhds hw)).hasDerivAt
  have hconst : ∀ x ∈ strip H, ∀ y ∈ strip H, L (x + ℓ) - L x = L (y + ℓ) - L y :=
    fun x hx y hy => (isOpen_strip H).is_const_of_deriv_eq_zero (convex_strip H).isPreconnected
      (fun w hw => (hg w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [Pi.zero_apply, (hg w hw).deriv,
          deriv_log_add_period hℓ hZ hper hinj hL hexp hw, sub_self]) hx hy
  have hw₀ : ((H / 2 : ℝ) : ℂ) * I ∈ strip H := by
    rw [mem_strip, im_ofReal_mul, I_im, mul_one]
    constructor <;> linarith
  have hexp1 : exp (L (((H / 2 : ℝ) : ℂ) * I + ℓ) - L (((H / 2 : ℝ) : ℂ) * I)) = 1 := by
    rw [exp_sub, hexp _ (add_real_mem_strip hw₀ ℓ), hexp _ hw₀,
      deriv_add_period (isOpen_strip H) hper hw₀,
      div_self (deriv_ne_zero_strip hℓ hZ hinj hw₀)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp1
  refine ⟨n, fun z hz => ?_⟩
  have h := hconst z hz _ hw₀
  rw [hn] at h
  linear_combination h

end FixedSep.Cyl

end CylLines

section CylAssembly

open Complex Metric Set Filter Topology intervalIntegral FixedSep.Bieber
open scoped Real Interval

namespace FixedSep.Cyl

theorem line_mem_strip {H y : ℝ} (h₀ : 0 < y) (h₁ : y < H) (t : ℝ) :
    (↑t + ↑y * I : ℂ) ∈ strip H := by
  rw [mem_strip, line_im]
  exact ⟨h₀, h₁⟩

theorem line_add_period (ℓ t y : ℝ) : (↑(t + ℓ) + ↑y * I : ℂ) = (↑t + ↑y * I) + ℓ := by
  push_cast
  ring

/-- The change of `log Z'` over one period is `2πi n` with `n ∈ {-1, 0, 1}`. -/
theorem log_period_bound {Z L : ℂ → ℂ} {ℓ H : ℝ} {n : ℤ} (hℓ : 0 < ℓ) (hH : 2 * ℓ ≤ H)
    (hZ : DifferentiableOn ℂ Z (strip H))
    (hinj : ∀ z₁ ∈ strip H, ∀ z₂ ∈ strip H, Z z₁ = Z z₂ → ∃ n : ℤ, z₁ - z₂ = n * ℓ)
    (hL : DifferentiableOn ℂ L (strip H)) (hexp : ∀ z ∈ strip H, exp (L z) = deriv Z z)
    (hn : ∀ z ∈ strip H, L (z + ℓ) = L z + n * (2 * π * I)) :
    n = -1 ∨ n = 0 ∨ n = 1 := by
  have hy₀ : 0 < H / 2 := by linarith
  have hy₁ : H / 2 < H := by linarith
  have hbd : ∀ t : ℝ, ‖deriv L (↑t + ↑(H / 2) * I)‖ ≤ 4 / (ℓ / 2) := fun t =>
    norm_deriv_log_le hℓ (half_pos hℓ) (by linarith) hZ hinj hL hexp
      (by rw [line_im]; linarith) (by rw [line_im]; linarith)
  have hdiff : ∀ t : ℝ, DifferentiableAt ℂ L (↑t + ↑(H / 2) * I) := fun t =>
    hL.differentiableAt ((isOpen_strip H).mem_nhds (line_mem_strip hy₀ hy₁ t))
  have hmv := norm_sub_le_line hdiff hbd 0 ℓ
  have hpt : (↑ℓ + ↑(H / 2) * I : ℂ) = (↑(0 : ℝ) + ↑(H / 2) * I) + ℓ := by push_cast; ring
  rw [hpt, hn _ (line_mem_strip hy₀ hy₁ 0), add_sub_cancel_left] at hmv
  have hnorm : ‖(n : ℂ) * (2 * π * I)‖ = |(n : ℝ)| * (2 * π) := by
    rw [norm_mul, norm_intCast]
    congr 1
    simp [abs_of_pos Real.pi_pos]
  have h8 : 4 / (ℓ / 2) * ℓ = 8 := by field_simp; ring
  rw [hnorm, sub_zero, abs_of_pos hℓ, h8] at hmv
  have hlt : |(n : ℝ)| < 2 := by
    by_contra hc
    have h2 := mul_le_mul_of_nonneg_right (le_of_not_gt hc) (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith [Real.pi_gt_three]
  obtain ⟨h1, h2⟩ := abs_lt.mp hlt
  have h3 : -2 < n := by exact_mod_cast h1
  have h4 : n < 2 := by exact_mod_cast h2
  omega

theorem log_line_mean {L : ℂ → ℂ} {ℓ H y : ℝ} {n : ℤ}
    (hL : DifferentiableOn ℂ L (strip H))
    (hn : ∀ z ∈ strip H, L (z + ℓ) = L z + n * (2 * π * I)) (hy₀ : 0 < y) (hy₁ : y < H) :
    ∫ x in (0 : ℝ)..ℓ, deriv L (↑x + ↑y * I) = n * (2 * π * I) := by
  rw [integral_deriv_line (isOpen_strip H) hL (fun t _ => line_mem_strip hy₀ hy₁ t)]
  have hpt : (↑ℓ + ↑y * I : ℂ) = (↑(0 : ℝ) + ↑y * I) + ℓ := by push_cast; ring
  rw [hpt, hn _ (line_mem_strip hy₀ hy₁ 0)]
  ring

/-- The decay lemma applied to `(log Z')' - 2πin/ℓ` between the heights `r` and `H - r`. -/
theorem log_decay {Z L : ℂ → ℂ} {ℓ H r M : ℝ} {n : ℤ} (hℓ : 0 < ℓ) (hr : 0 < r)
    (hr2 : 2 * r ≤ ℓ) (hrH : r < H - r)
    (hZ : DifferentiableOn ℂ Z (strip H)) (hper : ∀ z ∈ strip H, Z (z + ℓ) = Z z)
    (hinj : ∀ z₁ ∈ strip H, ∀ z₂ ∈ strip H, Z z₁ = Z z₂ → ∃ n : ℤ, z₁ - z₂ = n * ℓ)
    (hL : DifferentiableOn ℂ L (strip H)) (hexp : ∀ z ∈ strip H, exp (L z) = deriv Z z)
    (hn : ∀ z ∈ strip H, L (z + ℓ) = L z + n * (2 * π * I))
    (hM : 4 / r + ‖(n : ℂ) * (2 * π * I) / ℓ‖ ≤ M) {w : ℂ} (h₁ : r < w.im)
    (h₂ : w.im < H - r) :
    ‖deriv L w - n * (2 * π * I) / ℓ‖ ≤ M * (Real.exp (-2 * π * (w.im - r) / ℓ) /
      (1 - Real.exp (-2 * π * (w.im - r) / ℓ)) + Real.exp (-2 * π * (H - r - w.im) / ℓ) /
      (1 - Real.exp (-2 * π * (H - r - w.im) / ℓ))) := by
  have hrH' : r < H := by linarith
  have hband : {z : ℂ | r ≤ z.im ∧ z.im ≤ H - r} ⊆ strip H := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hlineM : ∀ y : ℝ, r ≤ y → y ≤ H - r → ∀ x : ℝ,
      ‖deriv L (↑x + ↑y * I) - n * (2 * π * I) / ℓ‖ ≤ M := by
    intro y hy₁ hy₂ x
    have hb := norm_deriv_log_le hℓ hr hr2 hZ hinj hL hexp (w := ↑x + ↑y * I)
      (by rw [line_im]; exact hy₁) (by rw [line_im]; linarith)
    calc ‖deriv L (↑x + ↑y * I) - n * (2 * π * I) / ℓ‖
        ≤ ‖deriv L (↑x + ↑y * I)‖ + ‖(n : ℂ) * (2 * π * I) / ℓ‖ := norm_sub_le _ _
      _ ≤ M := by linarith
  have hmean : ∫ x in (0 : ℝ)..ℓ, (deriv L (↑x + ↑r * I) - n * (2 * π * I) / ℓ) = 0 := by
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_line ((hL.deriv (isOpen_strip H)).continuousOn)
        (fun t _ => line_mem_strip hr hrH' t)) intervalIntegrable_const,
      log_line_mean hL hn hr hrH', intervalIntegral.integral_const, sub_zero, sub_eq_zero]
    have hℓ' : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ.ne'
    have h1 : (ℓ : ℂ) * ((n : ℂ) * (2 * π * I) / ℓ) = (n : ℂ) * (2 * π * I) := by
      field_simp
    exact h1.symm.trans Complex.real_smul.symm
  exact band_decay (F := fun z => deriv L z - n * (2 * π * I) / ℓ) (y₁ := r) (y₂ := H - r) hℓ h₁ h₂
    (((hL.deriv (isOpen_strip H)).sub_const _).mono hband)
    (fun z hz₁ hz₂ => by
      simp only
      rw [deriv_log_add_period hℓ hZ hper hinj hL hexp (hband ⟨hz₁, hz₂⟩)])
    hmean (hlineM r le_rfl hrH.le) (hlineM (H - r) hrH.le le_rfl)

theorem exp_three_ge : 20 ≤ Real.exp 3 := by
  have h := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  have h4 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h.le 3
  linarith [show (20 : ℝ) ≤ 2.7182818283 ^ 3 by norm_num]

theorem exp_two_le : Real.exp 2 ≤ 7.6 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  have h4 : Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 2
  linarith [show (2.7182818286 : ℝ) ^ 2 ≤ 7.6 by norm_num]

theorem exp_le_of_le_neg_three {s : ℝ} (hs : s ≤ -3) : Real.exp s ≤ 1 / 20 :=
  calc Real.exp s ≤ Real.exp (-3) := Real.exp_le_exp.2 hs
    _ = 1 / Real.exp 3 := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) exp_three_ge

theorem ratio_le_inv19 {s : ℝ} (hs : s ≤ -3) : Real.exp s / (1 - Real.exp s) ≤ 1 / 19 := by
  have hX := exp_le_of_le_neg_three hs
  have hpos : 0 < 1 - Real.exp s := by linarith
  rw [div_le_iff₀ hpos]
  linarith

theorem ratio_le_of_le_neg_three {s : ℝ} (hs : s ≤ -3) :
    Real.exp s / (1 - Real.exp s) ≤ 20 / 19 * Real.exp s := by
  have hX := exp_le_of_le_neg_three hs
  have hpos : 0 < 1 - Real.exp s := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith [Real.exp_pos s]

theorem midline_exponent_le {ℓ H : ℝ} (hℓ : 0 < ℓ) (hH : 2 * ℓ ≤ H) :
    -2 * π * (H / 2 - ℓ / 2) / ℓ ≤ -3 := by
  rw [div_le_iff₀ hℓ]
  nlinarith [Real.pi_gt_three, mul_pos (sub_pos.2 Real.pi_gt_three) hℓ,
    mul_nonneg (sub_pos.2 Real.pi_gt_three).le (by linarith : (0 : ℝ) ≤ H - 2 * ℓ)]

/-- If `log Z'` is periodic, its derivative is at most `16 / (19 ℓ)` on the middle circle. -/
theorem log_midline_bound {Z L : ℂ → ℂ} {ℓ H : ℝ} (hℓ : 0 < ℓ) (hH : 2 * ℓ ≤ H)
    (hZ : DifferentiableOn ℂ Z (strip H)) (hper : ∀ z ∈ strip H, Z (z + ℓ) = Z z)
    (hinj : ∀ z₁ ∈ strip H, ∀ z₂ ∈ strip H, Z z₁ = Z z₂ → ∃ n : ℤ, z₁ - z₂ = n * ℓ)
    (hL : DifferentiableOn ℂ L (strip H)) (hexp : ∀ z ∈ strip H, exp (L z) = deriv Z z)
    (hn : ∀ z ∈ strip H, L (z + ℓ) = L z + ((0 : ℤ) : ℂ) * (2 * π * I)) (t : ℝ) :
    ‖deriv L (↑t + ↑(H / 2) * I)‖ ≤ 16 / (19 * ℓ) := by
  have e1 := midline_exponent_le hℓ hH
  have e2 : -2 * π * (H - ℓ / 2 - H / 2) / ℓ ≤ -3 := by
    have h : H - ℓ / 2 - H / 2 = H / 2 - ℓ / 2 := by ring
    rw [h]
    exact e1
  have hM : 4 / (ℓ / 2) + ‖((0 : ℤ) : ℂ) * (2 * π * I) / ℓ‖ ≤ 8 / ℓ := by
    rw [Int.cast_zero, zero_mul, zero_div, norm_zero, add_zero]
    exact le_of_eq (by field_simp; ring)
  have hd := log_decay (r := ℓ / 2) hℓ (half_pos hℓ) (by linarith) (by linarith)
    hZ hper hinj hL hexp hn hM (w := ↑t + ↑(H / 2) * I)
    (by rw [line_im]; linarith) (by rw [line_im]; linarith)
  rw [Int.cast_zero, zero_mul, zero_div, sub_zero, line_im] at hd
  calc ‖deriv L (↑t + ↑(H / 2) * I)‖ ≤ 8 / ℓ * (1 / 19 + 1 / 19) :=
        le_trans hd (mul_le_mul_of_nonneg_left
          (add_le_add (ratio_le_inv19 e1) (ratio_le_inv19 e2)) (div_nonneg (by norm_num) hℓ.le))
    _ = 16 / (19 * ℓ) := by field_simp; ring

/-- `Re (Z / D)` along a horizontal line has derivative `Re (Z' / D)`. -/
theorem hasDerivAt_re_line {Z : ℂ → ℂ} {D : ℂ} {t y : ℝ}
    (hZ : DifferentiableAt ℂ Z (↑t + ↑y * I)) :
    HasDerivAt (fun s : ℝ => (Z (↑s + ↑y * I) / D).re) ((deriv Z (↑t + ↑y * I) / D).re) t :=
  ((HasDerivAt.comp_add_const (t : ℂ) ((y : ℂ) * I) hZ.hasDerivAt).div_const D).real_of_complex

/-- `Z'` winds once around each core circle. -/
theorem log_period_ne_zero {Z L : ℂ → ℂ} {ℓ H : ℝ} {n : ℤ} (hℓ : 0 < ℓ) (hH : 2 * ℓ ≤ H)
    (hZ : DifferentiableOn ℂ Z (strip H)) (hper : ∀ z ∈ strip H, Z (z + ℓ) = Z z)
    (hinj : ∀ z₁ ∈ strip H, ∀ z₂ ∈ strip H, Z z₁ = Z z₂ → ∃ n : ℤ, z₁ - z₂ = n * ℓ)
    (hL : DifferentiableOn ℂ L (strip H)) (hexp : ∀ z ∈ strip H, exp (L z) = deriv Z z)
    (hn : ∀ z ∈ strip H, L (z + ℓ) = L z + n * (2 * π * I)) : n ≠ 0 := by
  intro hn0
  subst hn0
  have hy₀ : 0 < H / 2 := by linarith
  have hy₁ : H / 2 < H := by linarith
  have hmem : ∀ t : ℝ, (↑t + ↑(H / 2) * I : ℂ) ∈ strip H := line_mem_strip hy₀ hy₁
  have hbound := log_midline_bound hℓ hH hZ hper hinj hL hexp hn
  have hdiff : ∀ t : ℝ, DifferentiableAt ℂ L (↑t + ↑(H / 2) * I) := fun t =>
    hL.differentiableAt ((isOpen_strip H).mem_nhds (hmem t))
  have hgd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (Z (↑s + ↑(H / 2) * I) /
      deriv Z (↑(0 : ℝ) + ↑(H / 2) * I)).re)
      ((deriv Z (↑t + ↑(H / 2) * I) / deriv Z (↑(0 : ℝ) + ↑(H / 2) * I)).re) t := fun t =>
    hasDerivAt_re_line (hZ.differentiableAt ((isOpen_strip H).mem_nhds (hmem t)))
  have hends : (Z (↑(-(ℓ / 2)) + ↑(H / 2) * I) / deriv Z (↑(0 : ℝ) + ↑(H / 2) * I)).re =
      (Z (↑(ℓ / 2) + ↑(H / 2) * I) / deriv Z (↑(0 : ℝ) + ↑(H / 2) * I)).re := by
    have hpt : (↑(ℓ / 2) + ↑(H / 2) * I : ℂ) = (↑(-(ℓ / 2)) + ↑(H / 2) * I) + ℓ := by
      push_cast; ring
    rw [hpt, hper _ (hmem _)]
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero (by linarith : -(ℓ / 2) < ℓ / 2)
    (fun t _ => (hgd t).continuousAt.continuousWithinAt) hends (fun t _ => hgd t)
  have hu := norm_sub_le_line hdiff hbound 0 c
  have hcabs : |c - 0| ≤ ℓ / 2 := by
    rw [sub_zero, abs_le]
    constructor <;> linarith [hc.1, hc.2]
  have hu' : ‖L (↑c + ↑(H / 2) * I) - L (↑(0 : ℝ) + ↑(H / 2) * I)‖ ≤ 8 / 19 := by
    calc _ ≤ 16 / (19 * ℓ) * |c - 0| := hu
      _ ≤ 16 / (19 * ℓ) * (ℓ / 2) :=
          mul_le_mul_of_nonneg_left hcabs (div_nonneg (by norm_num) (by linarith))
      _ = 8 / 19 := by field_simp; ring
  have hq : deriv Z (↑c + ↑(H / 2) * I) / deriv Z (↑(0 : ℝ) + ↑(H / 2) * I) =
      exp (L (↑c + ↑(H / 2) * I) - L (↑(0 : ℝ) + ↑(H / 2) * I)) := by
    rw [exp_sub, hexp _ (hmem c), hexp _ (hmem 0)]
  rw [hq] at hc0
  have he := norm_exp_sub_one_le (le_trans hu' (by norm_num))
  have hre := abs_re_le_norm (exp (L (↑c + ↑(H / 2) * I) - L (↑(0 : ℝ) + ↑(H / 2) * I)) - 1)
  rw [sub_re, one_re, hc0, zero_sub, abs_neg, abs_one] at hre
  linarith

/-- The decay weight `η(y) = e^{-2πy/ℓ} + e^{-2π(H-y)/ℓ}` of a cylinder of height `H`. -/
noncomputable def cylEta (ℓ H y : ℝ) : ℝ :=
  Real.exp (-2 * π * y / ℓ) + Real.exp (-2 * π * (H - y) / ℓ)

theorem cylEta_nonneg (ℓ H y : ℝ) : 0 ≤ cylEta ℓ H y := by
  unfold cylEta
  positivity

theorem ratio_shift_le {ℓ a : ℝ} (hℓ : 0 < ℓ) (ha : ℓ ≤ a) :
    Real.exp (-2 * π * (a - ℓ / 4) / ℓ) / (1 - Real.exp (-2 * π * (a - ℓ / 4) / ℓ)) ≤
      8 * Real.exp (-2 * π * a / ℓ) := by
  have hs : -2 * π * (a - ℓ / 4) / ℓ ≤ -3 := by
    rw [div_le_iff₀ hℓ]
    nlinarith [Real.pi_gt_three, mul_pos (sub_pos.2 Real.pi_gt_three) hℓ,
      mul_nonneg Real.pi_pos.le (by linarith : (0 : ℝ) ≤ a - ℓ)]
  have hsplit : Real.exp (-2 * π * (a - ℓ / 4) / ℓ) =
      Real.exp (π / 2) * Real.exp (-2 * π * a / ℓ) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hπ2 : Real.exp (π / 2) ≤ 7.6 :=
    le_trans (Real.exp_le_exp.2 (by linarith [Real.pi_le_four])) exp_two_le
  calc _ ≤ 20 / 19 * Real.exp (-2 * π * (a - ℓ / 4) / ℓ) := ratio_le_of_le_neg_three hs
    _ = 20 / 19 * (Real.exp (π / 2) * Real.exp (-2 * π * a / ℓ)) := by rw [hsplit]
    _ ≤ 20 / 19 * (7.6 * Real.exp (-2 * π * a / ℓ)) := by gcongr
    _ = 8 * Real.exp (-2 * π * a / ℓ) := by ring

/-- The decay of `(log Z')' - 2πiε/ℓ` at heights `ℓ ≤ y ≤ H - ℓ`. -/
theorem log_deriv_decay {Z L : ℂ → ℂ} {ℓ H : ℝ} {n : ℤ} (hℓ : 0 < ℓ) (hH : 2 * ℓ ≤ H)
    (hZ : DifferentiableOn ℂ Z (strip H)) (hper : ∀ z ∈ strip H, Z (z + ℓ) = Z z)
    (hinj : ∀ z₁ ∈ strip H, ∀ z₂ ∈ strip H, Z z₁ = Z z₂ → ∃ n : ℤ, z₁ - z₂ = n * ℓ)
    (hL : DifferentiableOn ℂ L (strip H)) (hexp : ∀ z ∈ strip H, exp (L z) = deriv Z z)
    (hn : ∀ z ∈ strip H, L (z + ℓ) = L z + n * (2 * π * I)) (hn1 : n = 1 ∨ n = -1)
    {w : ℂ} (h₁ : ℓ ≤ w.im) (h₂ : w.im ≤ H - ℓ) :
    ‖deriv L w - n * (2 * π * I) / ℓ‖ ≤ 179 / ℓ * cylEta ℓ H w.im := by
  have hc : ‖(n : ℂ) * (2 * π * I) / ℓ‖ = 2 * π / ℓ := by
    rw [norm_div, norm_mul, norm_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓ]
    have h2 : ‖(2 * π * I : ℂ)‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
    rw [h2]
    rcases hn1 with h | h <;> rw [h] <;> simp
  have hM : 4 / (ℓ / 4) + ‖(n : ℂ) * (2 * π * I) / ℓ‖ ≤ (16 + 2 * π) / ℓ := by
    rw [hc]
    exact le_of_eq (by field_simp; ring)
  have hd := log_decay (r := ℓ / 4) hℓ (by linarith) (by linarith) (by linarith)
    hZ hper hinj hL hexp hn hM (w := w) (by linarith) (by linarith)
  have hr2 : H - ℓ / 4 - w.im = (H - w.im) - ℓ / 4 := by ring
  rw [hr2] at hd
  have hA := ratio_shift_le hℓ h₁
  have hB := ratio_shift_le hℓ (by linarith : ℓ ≤ H - w.im)
  have hK : 0 ≤ (16 + 2 * π) / ℓ := div_nonneg (by positivity) hℓ.le
  calc ‖deriv L w - n * (2 * π * I) / ℓ‖ ≤ (16 + 2 * π) / ℓ * (8 * Real.exp (-2 * π * w.im / ℓ) +
        8 * Real.exp (-2 * π * (H - w.im) / ℓ)) :=
        le_trans hd (mul_le_mul_of_nonneg_left (add_le_add hA hB) hK)
    _ = 8 * (16 + 2 * π) * (cylEta ℓ H w.im / ℓ) := by rw [cylEta]; field_simp
    _ ≤ 179 * (cylEta ℓ H w.im / ℓ) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2])
          (div_nonneg (cylEta_nonneg _ _ _) hℓ.le)
    _ = 179 / ℓ * cylEta ℓ H w.im := by ring

theorem rect_subset_strip {H a b y₁ y₂ : ℝ} (h₁ : 0 < y₁ ∧ y₁ < H) (h₂ : 0 < y₂ ∧ y₂ < H) :
    ([[a, b]] ×ℂ [[y₁, y₂]]) ⊆ strip H := by
  intro w hw
  rw [mem_reProdIm] at hw
  have hv := hw.2
  rw [Set.mem_uIcc] at hv
  rw [mem_strip]
  rcases hv with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ <;> constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Over one period, the integral along any line of a periodic holomorphic function on the strip
is the same. -/
theorem line_integral_eq_mean {f : ℂ → ℂ} {ℓ H y y₀ : ℝ} (a : ℝ)
    (hf : DifferentiableOn ℂ f (strip H)) (hper : ∀ z ∈ strip H, f (z + ℓ) = f z)
    (hy : 0 < y ∧ y < H) (hy₀ : 0 < y₀ ∧ y₀ < H) :
    ∫ x in a..a + ℓ, f (↑x + ↑y * I) = ∫ x in (0 : ℝ)..ℓ, f (↑x + ↑y₀ * I) := by
  have hrect := rect_subset_strip (a := a) (b := a + ℓ) hy hy₀
  rw [integral_line_eq (hf.mono hrect) (fun v hv => by
    rw [line_add_period]
    exact hper _ (hrect (mem_rect_line left_mem_uIcc hv)))]
  have hP : Function.Periodic (fun x : ℝ => f (↑x + ↑y₀ * I)) ℓ := fun x => by
    simp only
    rw [line_add_period]
    exact hper _ (line_mem_strip hy₀.1 hy₀.2 x)
  rw [hP.intervalIntegral_add_eq a 0, zero_add]

/-- A function whose derivative along a line is at most `B` differs from its mean over a
centred window of length `ℓ` by at most `B ℓ / 2`. -/
theorem norm_sub_mean_le {f : ℂ → ℂ} {ℓ y B : ℝ} (hℓ : 0 < ℓ) (u : ℝ)
    (hf : ∀ t : ℝ, DifferentiableAt ℂ f (↑t + ↑y * I))
    (hB : ∀ t : ℝ, ‖deriv f (↑t + ↑y * I)‖ ≤ B) :
    ‖f (↑u + ↑y * I) - (∫ x in (u - ℓ / 2)..(u - ℓ / 2 + ℓ), f (↑x + ↑y * I)) / ℓ‖ ≤
      B * (ℓ / 2) := by
  have hcont : Continuous (fun t : ℝ => f (↑t + ↑y * I)) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_line (hf t)).continuousAt
  have hint : IntervalIntegrable (fun t : ℝ => f (↑t + ↑y * I)) MeasureTheory.volume
      (u - ℓ / 2) (u - ℓ / 2 + ℓ) := hcont.intervalIntegrable _ _
  have hℓ' : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ.ne'
  have hid : (ℓ : ℂ) * (f (↑u + ↑y * I) -
      (∫ x in (u - ℓ / 2)..(u - ℓ / 2 + ℓ), f (↑x + ↑y * I)) / ℓ) =
      ∫ x in (u - ℓ / 2)..(u - ℓ / 2 + ℓ), (f (↑u + ↑y * I) - f (↑x + ↑y * I)) := by
    rw [intervalIntegral.integral_sub (_root_.intervalIntegrable_const) hint,
      intervalIntegral.integral_const, add_sub_cancel_left, mul_sub]
    have h1 : (ℓ : ℂ) * ((∫ x in (u - ℓ / 2)..(u - ℓ / 2 + ℓ), f (↑x + ↑y * I)) / ℓ) =
        ∫ x in (u - ℓ / 2)..(u - ℓ / 2 + ℓ), f (↑x + ↑y * I) := by
      field_simp
    rw [h1]
    congr 1
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  have hpt : ∀ x ∈ Ι (u - ℓ / 2) (u - ℓ / 2 + ℓ),
      ‖f (↑u + ↑y * I) - f (↑x + ↑y * I)‖ ≤ B * (ℓ / 2) := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    have habs : |u - x| ≤ ℓ / 2 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    calc ‖f (↑u + ↑y * I) - f (↑x + ↑y * I)‖ ≤ B * |u - x| := norm_sub_le_line hf hB x u
      _ ≤ B * (ℓ / 2) := mul_le_mul_of_nonneg_left habs hB0
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [← hid, add_sub_cancel_left, abs_of_pos hℓ, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hℓ] at hn
  have h2 : ℓ * ‖f (↑u + ↑y * I) - (∫ x in (u - ℓ / 2)..(u - ℓ / 2 + ℓ), f (↑x + ↑y * I)) / ℓ‖ ≤
      ℓ * (B * (ℓ / 2)) := by linarith
  exact le_of_mul_le_mul_left h2 hℓ

/-- **(U5) Long cylinders.** A holomorphic map of the strip `0 < im z < H` (`H ≥ 2ℓ`) that is
`ℓ`-periodic and injective modulo `ℓ` has `Z' = exp (lam₀ + 2πiεz/ℓ + Λ)` with `ε = ±1` and
`|Λ| + ℓ |Λ'| ≤ 269 η` at heights `ℓ ≤ y ≤ H - ℓ`. -/
theorem long_cylinder {Z : ℂ → ℂ} {ℓ H : ℝ} (hℓ : 0 < ℓ) (hH : 2 * ℓ ≤ H)
    (hZ : DifferentiableOn ℂ Z (strip H)) (hper : ∀ z ∈ strip H, Z (z + ℓ) = Z z)
    (hinj : ∀ z₁ ∈ strip H, ∀ z₂ ∈ strip H, Z z₁ = Z z₂ → ∃ n : ℤ, z₁ - z₂ = n * ℓ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ lam₀ : ℂ, ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (strip H) ∧
      (∀ z ∈ strip H, deriv Z z = exp (lam₀ + 2 * π * I * ε * z / ℓ + Λ z)) ∧
      (∀ z : ℂ, ℓ ≤ z.im → z.im ≤ H - ℓ →
        ‖Λ z‖ + ℓ * ‖deriv Λ z‖ ≤ 269 * cylEta ℓ H z.im) := by
  have hH0 : 0 < H := by linarith
  obtain ⟨L, hL, hexp⟩ := exists_log_strip hH0 (hZ.deriv (isOpen_strip H))
    (fun z hz => deriv_ne_zero_strip hℓ hZ hinj hz)
  obtain ⟨n, hn⟩ := log_period hℓ hH0 hZ hper hinj hL hexp
  have hb := log_period_bound hℓ hH hZ hinj hL hexp hn
  have h0 := log_period_ne_zero hℓ hH hZ hper hinj hL hexp hn
  have hε : n = 1 ∨ n = -1 := by omega
  have hℓ' : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (n : ℂ) * (2 * π * I) / ℓ := ⟨_, rfl⟩
  have hfd : ∀ w ∈ strip H, HasDerivAt (fun z => L z - c * z) (deriv L w - c) w := by
    intro w hw
    have h1 := (hL.differentiableAt ((isOpen_strip H).mem_nhds hw)).hasDerivAt.sub
      ((hasDerivAt_id' w).const_mul c)
    rwa [mul_one] at h1
  have hfper : ∀ z ∈ strip H, L (z + ℓ) - c * (z + ℓ) = L z - c * z := by
    intro z hz
    rw [hn z hz, hc]
    field_simp
    ring
  have hfdiff : DifferentiableOn ℂ (fun z => L z - c * z) (strip H) :=
    fun w hw => (hfd w hw).differentiableAt.differentiableWithinAt
  have hy₀ : 0 < H / 2 ∧ H / 2 < H := ⟨by linarith, by linarith⟩
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀ : ℂ,
      lam₀ = (∫ x in (0 : ℝ)..ℓ, (L (↑x + ↑(H / 2) * I) - c * (↑x + ↑(H / 2) * I))) / ℓ :=
    ⟨_, rfl⟩
  refine ⟨n, hε, lam₀, fun z => L z - c * z - lam₀, hfdiff.sub_const lam₀, ?_, ?_⟩
  · intro z hz
    rw [← hexp z hz, hc]
    congr 1
    ring
  · intro z h₁ h₂
    have hy : 0 < z.im ∧ z.im < H := ⟨by linarith, by linarith⟩
    have hz : z ∈ strip H := hy
    have hline : ∀ t : ℝ, (↑t + ↑z.im * I : ℂ) ∈ strip H := line_mem_strip hy.1 hy.2
    have hdec : ∀ w : ℂ, ℓ ≤ w.im → w.im ≤ H - ℓ →
        ‖deriv L w - c‖ ≤ 179 / ℓ * cylEta ℓ H w.im := by
      intro w hw₁ hw₂
      rw [hc]
      exact log_deriv_decay hℓ hH hZ hper hinj hL hexp hn hε hw₁ hw₂
    have hB : ∀ t : ℝ, ‖deriv (fun z => L z - c * z) (↑t + ↑z.im * I)‖ ≤
        179 / ℓ * cylEta ℓ H z.im := by
      intro t
      rw [(hfd _ (hline t)).deriv]
      have h := hdec (↑t + ↑z.im * I) (by rw [line_im]; exact h₁) (by rw [line_im]; exact h₂)
      rwa [line_im] at h
    have hmean := norm_sub_mean_le hℓ z.re (fun t => (hfd _ (hline t)).differentiableAt) hB
    rw [line_integral_eq_mean (z.re - ℓ / 2) hfdiff hfper hy hy₀, ← hlam₀, re_add_im] at hmean
    rw [((hfd z hz).sub_const lam₀).deriv]
    have hF := hdec z h₁ h₂
    have hη := cylEta_nonneg ℓ H z.im
    calc ‖L z - c * z - lam₀‖ + ℓ * ‖deriv L z - c‖
        ≤ 179 / ℓ * cylEta ℓ H z.im * (ℓ / 2) + ℓ * (179 / ℓ * cylEta ℓ H z.im) :=
          add_le_add hmean (mul_le_mul_of_nonneg_left hF hℓ.le)
      _ = 268.5 * cylEta ℓ H z.im := by field_simp; ring
      _ ≤ 269 * cylEta ℓ H z.im := by linarith

end FixedSep.Cyl

end CylAssembly
