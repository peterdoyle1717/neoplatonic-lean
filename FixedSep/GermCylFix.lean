import FixedSep.GermCylTests

/-!
# The G1 audit's fixes 2 and 5 for C4a–C4b, in Lean

G1 spec `notes/g1-specs/2026-10-18-fixedsep-germcyl.md`, §7 items 2 and 5.

* Fix 5, the premise of the removable-singularity theorem at the hub: if `σ g(σ) → 0` as `σ → 0`, `σ ≠ 0`, then
  `g − c = o(σ⁻¹)` there for every constant `c` (`sub_const_isLittleO_inv`), and `g`, differentiable on the punctured
  ball and updated at `0` by its limit, is differentiable on the ball (`hub_removable`).
* Fix 2, three controls for (U5). `band_decay` fails without the zero mean on the lower line: the constant `1`, whose
  mean is `1` (`const_band_mean`, `band_decay_needs_mean`). `long_cylinder` fails without periodicity: `Z(z) = z` is
  injective (`id_hyps`, `long_cylinder_needs_period`). The exact model with `ε = −1` is `q(z)⁻¹ = qmap (-ℓ) z`
  (`qmap_neg`): it satisfies the hypotheses of `long_cylinder` (`qmap_neg_hyps`) and its conclusion with `ε = −1`,
  `Λ = 0` (`qmap_neg_long_cylinder`), and not with `ε = 1` when `H ≥ 4ℓ` (`qmap_neg_one_fails`).
-/

section GermCylFix

set_option autoImplicit false

open Complex Metric Set Filter Topology Asymptotics
open scoped Real

namespace FixedSep.GermCylFix

open FixedSep.Cyl FixedSep.GermCylTests

/-! ## Fix 5: the premise of the removable-singularity theorem at the hub -/

/-- If `σ g(σ) → 0` as `σ → 0` with `σ ≠ 0`, then `g − c = o(σ⁻¹)` there, for every constant `c`. -/
theorem sub_const_isLittleO_inv {g : ℂ → ℂ} (h : Tendsto (fun σ => σ * g σ) (𝓝[≠] 0) (𝓝 0)) (c : ℂ) :
    (fun σ => g σ - c) =o[𝓝[≠] (0 : ℂ)] fun σ => σ⁻¹ := by
  have h1 : (fun σ => g σ) =o[𝓝[≠] (0 : ℂ)] fun σ => σ⁻¹ := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with σ hσ h0
      exact absurd h0 (inv_ne_zero (mem_compl_singleton_iff.1 hσ))
    · exact h.congr fun σ => by rw [div_inv_eq_mul, mul_comm]
  have h2 : (fun _ : ℂ => c) =o[𝓝[≠] (0 : ℂ)] fun σ => σ⁻¹ :=
    isLittleO_const_left.2 (Or.inr tendsto_norm_inv_nhdsNE_zero_atTop)
  exact h1.sub h2

/-- The removable singularity at the hub: `g`, differentiable on the punctured ball with `σ g(σ) → 0`, updated at `0`
by its limit there, is differentiable on the ball (Mathlib's `differentiableOn_update_limUnder_of_isLittleO`, whose
premise `g − g(0) = o(σ⁻¹)` is `sub_const_isLittleO_inv`). -/
theorem hub_removable {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hg : DifferentiableOn ℂ g (ball 0 ρ \ {0}))
    (h : Tendsto (fun σ => σ * g σ) (𝓝[≠] 0) (𝓝 0)) :
    DifferentiableOn ℂ (Function.update g 0 (limUnder (𝓝[≠] 0) g)) (ball 0 ρ) := by
  refine Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds 0 hρ) hg ?_
  simpa only [sub_zero] using sub_const_isLittleO_inv h (g 0)

/-! ## Fix 2: controls for (U5)

### `band_decay` needs the zero mean on the lower line -/

/-- The constant `1` has mean `1`, not `0`, on the line `Im = 0` over one period `ℓ = 1`. -/
theorem const_band_mean : ∫ x in (0 : ℝ)..1, (fun _ : ℂ => (1 : ℂ)) (↑x + ↑(0 : ℝ) * I) = 1 := by
  simp

/-- Without the zero mean the conclusion of `band_decay` fails: the constant `1` on the band `0 ≤ Im ≤ 4`, with `ℓ = 1`
and `M = 1`, meets every other hypothesis, but at `w = 2i` the bound is `2e^{−4π}/(1 − e^{−4π}) < 1`. -/
theorem band_decay_needs_mean :
    ¬ ∀ (F : ℂ → ℂ) (ℓ y₁ y₂ M : ℝ) (w : ℂ), 0 < ℓ → y₁ < w.im → w.im < y₂ →
      DifferentiableOn ℂ F {z | y₁ ≤ z.im ∧ z.im ≤ y₂} →
      (∀ z : ℂ, y₁ ≤ z.im → z.im ≤ y₂ → F (z + ℓ) = F z) →
      (∀ x : ℝ, ‖F (↑x + ↑y₁ * I)‖ ≤ M) → (∀ x : ℝ, ‖F (↑x + ↑y₂ * I)‖ ≤ M) →
      ‖F w‖ ≤ M * (Real.exp (-2 * π * (w.im - y₁) / ℓ) / (1 - Real.exp (-2 * π * (w.im - y₁) / ℓ)) +
        Real.exp (-2 * π * (y₂ - w.im) / ℓ) / (1 - Real.exp (-2 * π * (y₂ - w.im) / ℓ))) := by
  intro h
  have hw : (2 * I : ℂ).im = 2 := by simp
  have key := h (fun _ => 1) 1 0 4 1 (2 * I) one_pos (by rw [hw]; norm_num) (by rw [hw]; norm_num)
    (differentiableOn_const 1) (fun _ _ _ => rfl) (fun _ => by simp) (fun _ => by simp)
  rw [hw] at key
  have e1 : -2 * π * (2 - 0) / 1 = -(4 * π) := by ring
  have e2 : -2 * π * (4 - 2) / 1 = -(4 * π) := by ring
  rw [e1, e2, norm_one, one_mul] at key
  have h4 := exp_neg_four_pi_le
  have hpos := Real.exp_pos (-(4 * π))
  have ht : Real.exp (-(4 * π)) / (1 - Real.exp (-(4 * π))) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-! ### `long_cylinder` needs periodicity: `Z(z) = z` -/

/-- `η(H/2) ≤ 2/160000` when `H ≥ 4ℓ`. -/
theorem cylEta_half_le {ℓ H : ℝ} (hℓ : 0 < ℓ) (hH : 4 * ℓ ≤ H) : cylEta ℓ H (H / 2) ≤ 2 / 160000 := by
  have hle : -2 * π * (H / 2) / ℓ ≤ -(4 * π) := by
    rw [div_le_iff₀ hℓ]
    nlinarith [Real.pi_pos]
  have hle' : -2 * π * (H - H / 2) / ℓ ≤ -(4 * π) := by
    rw [div_le_iff₀ hℓ]
    nlinarith [Real.pi_pos]
  have h4 := exp_neg_four_pi_le
  unfold cylEta
  have := Real.exp_le_exp.2 hle
  have := Real.exp_le_exp.2 hle'
  linarith

/-- `Z(z) = z` is differentiable and injective, so injective modulo `ℓ`, but not `ℓ`-periodic. -/
theorem id_hyps {ℓ H : ℝ} (hℓ : 0 < ℓ) (hH : 0 < H) :
    DifferentiableOn ℂ (fun z : ℂ => z) (strip H) ∧
      (∀ z₁ ∈ strip H, ∀ z₂ ∈ strip H, (fun z : ℂ => z) z₁ = (fun z : ℂ => z) z₂ → ∃ n : ℤ, z₁ - z₂ = n * ℓ) ∧
      ¬ ∀ z ∈ strip H, (fun z : ℂ => z) (z + ℓ) = (fun z : ℂ => z) z := by
  refine ⟨differentiableOn_id, fun z₁ _ z₂ _ h => ⟨0, ?_⟩, fun h => ?_⟩
  · have h' : z₁ = z₂ := h
    rw [h', sub_self, Int.cast_zero, zero_mul]
  · have hw : ((H / 2 : ℝ) : ℂ) * I ∈ strip H := by
      rw [mem_strip]
      simp only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, mul_one, add_zero]
      constructor <;> linarith
    have h1 : ((H / 2 : ℝ) : ℂ) * I + ℓ = ((H / 2 : ℝ) : ℂ) * I := h _ hw
    have h2 : (ℓ : ℂ) = 0 := by linear_combination h1
    exact hℓ.ne' (by exact_mod_cast h2)

/-- Without periodicity the conclusion of `long_cylinder` fails for `Z(z) = z` when `H ≥ 4ℓ`: `Z′ = 1` at `w = iH/2`
and at `w + ℓ/2` forces `Λ(w + ℓ/2) − Λ(w) ∈ 2πiℤ − πiε`, of norm at least `π`, against `‖Λ‖ ≤ 269 η(H/2)` at both. -/
theorem long_cylinder_needs_period {ℓ H : ℝ} (hℓ : 0 < ℓ) (hH : 4 * ℓ ≤ H) :
    ¬ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ lam₀ : ℂ, ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (strip H) ∧
      (∀ z ∈ strip H, deriv (fun z : ℂ => z) z = exp (lam₀ + 2 * π * I * ε * z / ℓ + Λ z)) ∧
      (∀ z : ℂ, ℓ ≤ z.im → z.im ≤ H - ℓ → ‖Λ z‖ + ℓ * ‖deriv Λ z‖ ≤ 269 * cylEta ℓ H z.im) := by
  rintro ⟨ε, hε, lam₀, Λ, -, hZ, hΛ⟩
  set w : ℂ := ((H / 2 : ℝ) : ℂ) * I with hw_def
  have hwim : w.im = H / 2 := by simp [hw_def]
  have hw : w ∈ strip H := by
    rw [mem_strip, hwim]
    constructor <;> linarith
  set w' : ℂ := w + ((ℓ / 2 : ℝ) : ℂ) with hw'_def
  have hw'im : w'.im = H / 2 := by simp [hw'_def, hwim]
  have hw' : w' ∈ strip H := add_real_mem_strip hw _
  have hd : deriv (fun z : ℂ => z) w' = deriv (fun z : ℂ => z) w := by
    rw [deriv_id'']
  rw [hZ w' hw', hZ w hw, Complex.exp_eq_exp_iff_exists_int] at hd
  obtain ⟨k, hk⟩ := hd
  have hℓ' : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ.ne'
  have hshift : 2 * π * I * (ε : ℂ) * w' / ℓ = 2 * π * I * ε * w / ℓ + π * I * ε := by
    rw [hw'_def]
    push_cast
    field_simp
  have hdiff : Λ w' - Λ w = (k : ℂ) * (2 * π * I) - π * I * ε := by
    rw [hshift] at hk
    linear_combination hk
  have hb1 : ‖Λ w'‖ ≤ 269 * cylEta ℓ H (H / 2) := by
    have := hΛ w' (by rw [hw'im]; linarith) (by rw [hw'im]; linarith)
    rw [hw'im] at this
    nlinarith [norm_nonneg (deriv Λ w'), hℓ.le]
  have hb2 : ‖Λ w‖ ≤ 269 * cylEta ℓ H (H / 2) := by
    have := hΛ w (by rw [hwim]; linarith) (by rw [hwim]; linarith)
    rw [hwim] at this
    nlinarith [norm_nonneg (deriv Λ w), hℓ.le]
  have heta := cylEta_half_le hℓ hH
  have hlow := norm_two_pi_I_mul_sub_ge (k := k) hε
  rw [← hdiff] at hlow
  have hup : ‖Λ w' - Λ w‖ ≤ ‖Λ w'‖ + ‖Λ w‖ := norm_sub_le _ _
  nlinarith [Real.pi_gt_three]

/-! ### The exact model with `ε = −1`: `q(z)⁻¹ = exp(−2πiz/ℓ) = qmap (-ℓ) z` -/

theorem qmap_neg (ℓ : ℝ) (z : ℂ) : qmap (-ℓ) z = (qmap ℓ z)⁻¹ := by
  rw [qmap, qmap, ← Complex.exp_neg, ofReal_neg, div_neg]

theorem qmap_neg_hyps {ℓ : ℝ} (hℓ : 0 < ℓ) (H : ℝ) :
    DifferentiableOn ℂ (qmap (-ℓ)) (strip H) ∧ (∀ z ∈ strip H, qmap (-ℓ) (z + ℓ) = qmap (-ℓ) z) ∧
      ∀ z₁ ∈ strip H, ∀ z₂ ∈ strip H, qmap (-ℓ) z₁ = qmap (-ℓ) z₂ → ∃ n : ℤ, z₁ - z₂ = n * ℓ :=
  ⟨fun z _ => (hasDerivAt_qmap (-ℓ) z).differentiableAt.differentiableWithinAt,
    fun z _ => by rw [qmap_neg, qmap_neg, qmap_add_period hℓ.ne'],
    fun z₁ _ z₂ _ h => qmap_inj_mod hℓ z₁ z₂ (by rwa [qmap_neg, qmap_neg, inv_inj] at h)⟩

theorem qmap_neg_conclusion {ℓ : ℝ} (hℓ : 0 < ℓ) (z : ℂ) :
    deriv (qmap (-ℓ)) z = exp (log (-(2 * π * I) / ℓ) + 2 * π * I * ((-1 : ℤ) : ℂ) * z / ℓ + 0) := by
  have hℓ' : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ.ne'
  have hc : -(2 * π * I : ℂ) / ℓ ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))
      I_ne_zero)) hℓ'
  rw [(hasDerivAt_qmap (-ℓ) z).deriv, add_zero, exp_add, exp_log hc, qmap]
  congr 1
  · rw [ofReal_neg, div_neg, neg_div]
  · congr 1
    rw [ofReal_neg, div_neg]
    push_cast
    ring

/-- `q(z)⁻¹` meets the conclusion of `long_cylinder` with `ε = −1`, `lam₀ = log(−2πi/ℓ)`, `Λ = 0`. -/
theorem qmap_neg_long_cylinder {ℓ : ℝ} (hℓ : 0 < ℓ) (H : ℝ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∃ lam₀ : ℂ, ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (strip H) ∧
      (∀ z ∈ strip H, deriv (qmap (-ℓ)) z = exp (lam₀ + 2 * π * I * ε * z / ℓ + Λ z)) ∧
      (∀ z : ℂ, ℓ ≤ z.im → z.im ≤ H - ℓ → ‖Λ z‖ + ℓ * ‖deriv Λ z‖ ≤ 269 * cylEta ℓ H z.im) :=
  ⟨-1, Or.inr rfl, log (-(2 * π * I) / ℓ), fun _ => 0, differentiableOn_const 0,
    fun z _ => qmap_neg_conclusion hℓ z, fun z _ _ => by
      simp only [norm_zero, deriv_const, mul_zero, add_zero]
      exact mul_nonneg (by norm_num) (cylEta_nonneg ℓ H z.im)⟩

/-- ... and not with `ε = 1` when `H ≥ 4ℓ`: `Z′(w + ℓ/4) = Z′(w) e^{−πi/2}` forces
`Λ(w + ℓ/4) − Λ(w) ∈ 2πiℤ − πi`, of norm at least `π`, against `‖Λ‖ ≤ 269 η(H/2)` at both points. -/
theorem qmap_neg_one_fails {ℓ H : ℝ} (hℓ : 0 < ℓ) (hH : 4 * ℓ ≤ H) :
    ¬ ∃ lam₀ : ℂ, ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (strip H) ∧
      (∀ z ∈ strip H, deriv (qmap (-ℓ)) z = exp (lam₀ + 2 * π * I * ((1 : ℤ) : ℂ) * z / ℓ + Λ z)) ∧
      (∀ z : ℂ, ℓ ≤ z.im → z.im ≤ H - ℓ → ‖Λ z‖ + ℓ * ‖deriv Λ z‖ ≤ 269 * cylEta ℓ H z.im) := by
  rintro ⟨lam₀, Λ, -, hZ, hΛ⟩
  set w : ℂ := ((H / 2 : ℝ) : ℂ) * I with hw_def
  have hwim : w.im = H / 2 := by simp [hw_def]
  have hw : w ∈ strip H := by
    rw [mem_strip, hwim]
    constructor <;> linarith
  set w' : ℂ := w + ((ℓ / 4 : ℝ) : ℂ) with hw'_def
  have hw'im : w'.im = H / 2 := by simp [hw'_def, hwim]
  have hw' : w' ∈ strip H := add_real_mem_strip hw _
  have hℓ' : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ.ne'
  have hq : qmap (-ℓ) w' = qmap (-ℓ) w * exp (-(π * I / 2)) := by
    rw [qmap, qmap, ← exp_add]
    congr 1
    rw [hw'_def]
    push_cast
    field_simp
    ring
  have hd : deriv (qmap (-ℓ)) w' = deriv (qmap (-ℓ)) w * exp (-(π * I / 2)) := by
    rw [(hasDerivAt_qmap _ w').deriv, (hasDerivAt_qmap _ w).deriv, hq]
    ring
  rw [hZ w' hw', hZ w hw, ← exp_add, Complex.exp_eq_exp_iff_exists_int] at hd
  obtain ⟨k, hk⟩ := hd
  have hshift : 2 * π * I * ((1 : ℤ) : ℂ) * w' / ℓ = 2 * π * I * ((1 : ℤ) : ℂ) * w / ℓ + π * I / 2 := by
    rw [hw'_def]
    push_cast
    field_simp
    ring
  have hdiff : Λ w' - Λ w = (k : ℂ) * (2 * π * I) - π * I * ((1 : ℤ) : ℂ) := by
    rw [hshift] at hk
    push_cast at hk ⊢
    linear_combination hk
  have hb1 : ‖Λ w'‖ ≤ 269 * cylEta ℓ H (H / 2) := by
    have := hΛ w' (by rw [hw'im]; linarith) (by rw [hw'im]; linarith)
    rw [hw'im] at this
    nlinarith [norm_nonneg (deriv Λ w'), hℓ.le]
  have hb2 : ‖Λ w‖ ≤ 269 * cylEta ℓ H (H / 2) := by
    have := hΛ w (by rw [hwim]; linarith) (by rw [hwim]; linarith)
    rw [hwim] at this
    nlinarith [norm_nonneg (deriv Λ w), hℓ.le]
  have heta := cylEta_half_le hℓ hH
  have hlow := norm_two_pi_I_mul_sub_ge (k := k) (ε := 1) (Or.inl rfl)
  rw [← hdiff] at hlow
  have hup : ‖Λ w' - Λ w‖ ≤ ‖Λ w'‖ + ‖Λ w‖ := norm_sub_le _ _
  nlinarith [Real.pi_gt_three]

end FixedSep.GermCylFix

end GermCylFix
