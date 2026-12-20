import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Real

namespace IdealPrime

/-- `cos` is strictly below its larger endpoint value inside any interval of `(0, 2π)`. -/
theorem cos_lt_max {x y z : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 2 * π) :
    cos y < max (cos x) (cos z) := by
  rcases le_or_gt y π with h | h
  · exact lt_max_of_lt_left (cos_lt_cos_of_nonneg_of_le_pi hx h hxy)
  · refine lt_max_of_lt_right ?_
    rw [← cos_two_pi_sub y, ← cos_two_pi_sub z]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

/-- `a cos θ − b sin θ` with `a, b > 0` is strictly below its larger endpoint value inside `[θ₁, θ₂]`,
`0 ≤ θ₁`, `θ₂ ≤ 3π/2`: it is `R cos (θ + φ)` with `0 < φ < π/2`. -/
theorem trig_lt_max {a b θ₁ θ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : 0 ≤ θ₁) (h12 : θ₁ < θ) (h23 : θ < θ₂)
    (h3 : θ₂ ≤ 3 * π / 2) :
    a * cos θ - b * sin θ < max (a * cos θ₁ - b * sin θ₁) (a * cos θ₂ - b * sin θ₂) := by
  set z : ℂ := ⟨a, b⟩
  have hc : ‖z‖ * cos (Complex.arg z) = a := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * sin (Complex.arg z) = b := Complex.norm_mul_sin_arg z
  have hφ0 : 0 < Complex.arg z := by
    rcases ((Complex.arg_nonneg_iff (z := z)).2 (show (0:ℝ) ≤ z.im from hb.le)).lt_or_eq with h | h
    · exact h
    · exfalso; have := hs; rw [← h, sin_zero, mul_zero] at this; linarith
  have hφ1 : Complex.arg z < π / 2 := by
    rcases lt_or_ge (Complex.arg z) (π / 2) with h | h
    · exact h
    · exfalso
      have : cos (Complex.arg z) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [Complex.arg_le_pi z])
      nlinarith [norm_nonneg z]
  have hR : 0 < ‖z‖ := by
    rcases (norm_nonneg z).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hc; linarith
  have key : ∀ θ, a * cos θ - b * sin θ = ‖z‖ * cos (θ + Complex.arg z) := fun θ => by
    rw [cos_add, ← hc, ← hs]; ring
  rw [key, key, key, ← mul_max_of_nonneg _ _ hR.le]
  exact mul_lt_mul_of_pos_left (cos_lt_max (by linarith) (by linarith) (by linarith) (by linarith)) hR

/-- The physical-branch bound: `(t² + r²)² < 2(1 + t²) r²` for `r² ∈ [1/(1 + t²), 1]`, `t² < 3/5`. -/
theorem branch_poly {T s : ℝ} (hT : 0 ≤ T) (hT1 : T < 3 / 5) (hs0 : 1 ≤ (1 + T) * s) (hs1 : s ≤ 1) :
    (T + s) ^ 2 < 2 * (1 + T) * s := by
  nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs0), mul_nonneg hT (sub_nonneg.2 hs1)]

/-- The diagonal polynomial `B(r, s) = r² + c²s² + rs(s² − c² − 1) ≤ 1` for `μ ≤ r ≤ s ≤ 1`, `cμ = 1`,
`c² < 8/5` (nw2560 line 26). -/
theorem diag_poly {c μ r s : ℝ} (hc1 : 1 < c) (hc2 : c ^ 2 < 8 / 5) (hcμ : c * μ = 1) (hμr : μ ≤ r) (hrs : r ≤ s)
    (hs1 : s ≤ 1) : r ^ 2 + c ^ 2 * s ^ 2 + r * s * (s ^ 2 - c ^ 2 - 1) ≤ 1 := by
  have hμ : 0 < μ := by nlinarith
  have hμ1 : μ < 1 := by nlinarith
  -- B(μ, 1) < 1: (c − 1)(c³ − c − 1) < 0
  have hB1 : μ ^ 2 + c ^ 2 - μ * c ^ 2 < 1 := by
    have h3 : c ^ 3 - c - 1 < 0 := by nlinarith
    have : c ^ 2 * (μ ^ 2 + c ^ 2 - μ * c ^ 2) < c ^ 2 * 1 := by
      have e : c ^ 2 * (μ ^ 2 + c ^ 2 - μ * c ^ 2) = 1 + c ^ 4 - c ^ 3 := by
        have : c ^ 2 * μ ^ 2 = 1 := by rw [← mul_pow, hcμ, one_pow]
        have : c ^ 4 * μ = c ^ 3 := by
          calc c ^ 4 * μ = c ^ 3 * (c * μ) := by ring
            _ = c ^ 3 := by rw [hcμ, mul_one]
        nlinarith
      rw [e]; nlinarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  -- B(μ, s) ≤ B(μ, 1)
  have hBs : μ ^ 2 + c ^ 2 * s ^ 2 + μ * s * (s ^ 2 - c ^ 2 - 1) ≤ 1 := by
    have e : (μ ^ 2 + c ^ 2 - μ * c ^ 2) - (μ ^ 2 + c ^ 2 * s ^ 2 + μ * s * (s ^ 2 - c ^ 2 - 1)) =
        (1 - s) * (c ^ 2 * (1 + s - μ) + μ * s * (1 + s)) := by ring
    have : 0 ≤ (1 - s) * (c ^ 2 * (1 + s - μ) + μ * s * (1 + s)) :=
      mul_nonneg (by linarith) (add_nonneg (mul_nonneg (sq_nonneg c) (by linarith))
        (mul_nonneg (mul_nonneg hμ.le (by linarith)) (by linarith)))
    linarith
  have hss : s ^ 2 + c ^ 2 * s ^ 2 + s * s * (s ^ 2 - c ^ 2 - 1) ≤ 1 := by
    have : s ^ 2 + c ^ 2 * s ^ 2 + s * s * (s ^ 2 - c ^ 2 - 1) = (s ^ 2) ^ 2 := by ring
    rw [this]
    have : s ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have key : (s - μ) * (r ^ 2 + c ^ 2 * s ^ 2 + r * s * (s ^ 2 - c ^ 2 - 1)) =
      (s - r) * (μ ^ 2 + c ^ 2 * s ^ 2 + μ * s * (s ^ 2 - c ^ 2 - 1)) +
        (r - μ) * (s ^ 2 + c ^ 2 * s ^ 2 + s * s * (s ^ 2 - c ^ 2 - 1)) - (s - μ) * (r - μ) * (s - r) := by ring
  rcases (sub_nonneg.2 (hμr.trans hrs)).lt_or_eq with h | h
  · have : (s - μ) * (r ^ 2 + c ^ 2 * s ^ 2 + r * s * (s ^ 2 - c ^ 2 - 1)) ≤ (s - μ) * 1 := by
      rw [key]
      nlinarith [mul_nonneg (mul_nonneg h.le (sub_nonneg.2 hμr)) (sub_nonneg.2 hrs),
        mul_le_mul_of_nonneg_left hBs (sub_nonneg.2 hrs), mul_le_mul_of_nonneg_left hss (sub_nonneg.2 hμr)]
    exact le_of_mul_le_mul_left this h
  · have e1 : s = μ := by linarith
    have e2 : r = μ := le_antisymm (hrs.trans e1.le) hμr
    rw [e2, e1]; rw [e1] at hss; exact hss

/-- The diagonal `U + V = π` (nw2560 lines 24–32): with `C = cos U`, the two cosine constraints give
`ρ²σ² + c²(ρ − σ)² + 2cρσ(σ − ρ)C ≤ 1`. -/
theorem diag_le {c μ t ρ σ C : ℝ} (hc : 0 < c) (ht : 0 < t) (hct : c ^ 2 = 1 + t ^ 2) (ht2 : t ^ 2 < 3 / 5) (hcμ : c * μ = 1)
    (hρ0 : μ ≤ ρ) (hρ1 : ρ ≤ 1) (hσ0 : μ ≤ σ) (hσ1 : σ ≤ 1)
    (h1 : 1 ≤ c ^ 2 + ρ ^ 2 + 2 * c * ρ * C) (h2 : 1 ≤ c ^ 2 + σ ^ 2 - 2 * c * σ * C) :
    ρ ^ 2 * σ ^ 2 + c ^ 2 * (ρ - σ) ^ 2 + 2 * c * ρ * σ * (σ - ρ) * C ≤ 1 := by
  have hc1 : 1 < c := by nlinarith [mul_pos ht ht]
  have hc2 : c ^ 2 < 8 / 5 := by linarith
  have hμ : 0 < μ := by nlinarith
  rcases le_total ρ σ with h | h
  · have := diag_poly hc1 hc2 hcμ hρ0 h hσ1
    have hm : 2 * c * ρ * σ * (σ - ρ) * C ≤ ρ * (σ - ρ) * (c ^ 2 + σ ^ 2 - 1) := by
      have : 0 ≤ ρ * (σ - ρ) := mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * c * σ * C ≤ c ^ 2 + σ ^ 2 - 1 by linarith) this]
    nlinarith
  · have := diag_poly hc1 hc2 hcμ hσ0 h hρ1
    have hm : 2 * c * ρ * σ * (σ - ρ) * C ≤ σ * (ρ - σ) * (c ^ 2 + ρ ^ 2 - 1) := by
      have : 0 ≤ σ * (ρ - σ) := mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left (show -(2 * c * ρ * C) ≤ c ^ 2 + ρ ^ 2 - 1 by linarith) this]
    nlinarith

/-- The upper corner (nw2560 line 34): with both cosine constraints tight, `F < 1`. -/
theorem corner_lt {c ρ σ Cρ Sρ Cσ Sσ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (eρ : 1 = c ^ 2 + ρ ^ 2 + 2 * c * ρ * Cρ) (eσ : 1 = c ^ 2 + σ ^ 2 + 2 * c * σ * Cσ)
    (hSρ : 0 < Sρ) (hSσ : 0 < Sσ) (pρ : Cρ ^ 2 + Sρ ^ 2 = 1) (pσ : Cσ ^ 2 + Sσ ^ 2 = 1)
    (hCρ : 2 * Cρ ^ 2 < 1) (hCσ : 2 * Cσ ^ 2 < 1) (hCρ0 : Cρ < 0) (hCσ0 : Cσ < 0) :
    c ^ 2 * σ ^ 2 + c ^ 2 * ρ ^ 2 + ρ ^ 2 * σ ^ 2 + 2 * c ^ 2 * ρ * σ * (Cρ * Cσ - Sρ * Sσ) +
      2 * c * ρ * σ ^ 2 * Cρ + 2 * c * ρ ^ 2 * σ * Cσ < 1 := by
  have hneg : Cρ * Cσ - Sρ * Sσ < 0 := by
    have h1 : 0 < Cρ * Cσ := mul_pos_of_neg_of_neg hCρ0 hCσ0
    have h2 : 0 < Sρ * Sσ := mul_pos hSρ hSσ
    have h3 : (Cρ * Cσ) ^ 2 < (Sρ * Sσ) ^ 2 := by nlinarith
    nlinarith
  have e : c ^ 2 * σ ^ 2 + c ^ 2 * ρ ^ 2 + ρ ^ 2 * σ ^ 2 + 2 * c ^ 2 * ρ * σ * (Cρ * Cσ - Sρ * Sσ) +
      2 * c * ρ * σ ^ 2 * Cρ + 2 * c * ρ ^ 2 * σ * Cσ =
      ρ ^ 2 + σ ^ 2 - ρ ^ 2 * σ ^ 2 + 2 * c ^ 2 * ρ * σ * (Cρ * Cσ - Sρ * Sσ) := by
    have a1 : 2 * c * ρ * σ ^ 2 * Cρ = σ ^ 2 * (1 - c ^ 2 - ρ ^ 2) := by linear_combination (-σ ^ 2) * eρ
    have a2 : 2 * c * ρ ^ 2 * σ * Cσ = ρ ^ 2 * (1 - c ^ 2 - σ ^ 2) := by linear_combination (-ρ ^ 2) * eσ
    rw [a1, a2]; ring
  rw [e]
  have : 0 < c ^ 2 * ρ * σ := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 (pow_le_one₀ hρ.le hρ1 : ρ ^ 2 ≤ 1))
    (sub_nonneg.2 (pow_le_one₀ hσ.le hσ1 : σ ^ 2 ≤ 1))]

/-- On a physical branch `cos U ≤ 0`, the constraint `|c + ρe^{iU}| ≥ 1` gives `2 cos² U < 1`. -/
theorem branch_cos {c t ρ U : ℝ} (hc : 0 < c) (ht : 0 < t) (hct : c ^ 2 = 1 + t ^ 2) (ht2 : t ^ 2 < 3 / 5)
    (hρ0 : 1 ≤ c ^ 2 * ρ ^ 2) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hcU : 1 ≤ c ^ 2 + ρ ^ 2 + 2 * c * ρ * cos U)
    (hneg : cos U ≤ 0) : 2 * cos U ^ 2 < 1 := by
  have hp := branch_poly (T := t ^ 2) (s := ρ ^ 2) (by positivity) ht2 (by rw [← hct]; exact hρ0)
    (pow_le_one₀ hρ.le hρ1)
  have h1 : 0 ≤ -(2 * c * ρ * cos U) := by
    have : 0 ≤ 2 * c * ρ := by positivity
    nlinarith
  have h2 : -(2 * c * ρ * cos U) ≤ t ^ 2 + ρ ^ 2 := by linarith
  have h3 : (2 * c * ρ * cos U) ^ 2 ≤ (t ^ 2 + ρ ^ 2) ^ 2 := by nlinarith
  have h4 : 0 < c ^ 2 * ρ ^ 2 := by positivity
  rw [← hct] at hp
  nlinarith

theorem one_le_mul_of_sq {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (h : 1 ≤ c ^ 2 * r ^ 2) : 1 ≤ c * r := by
  by_contra h'
  push Not at h'
  have : (c * r) ^ 2 < 1 := by nlinarith [mul_pos hc hr]
  nlinarith

/-- The physical branch: `U < 5π/4` and the constraint put `U` below `π`. -/
theorem branch_lt_pi {c t r W : ℝ} (hc : 0 < c) (ht : 0 < t) (hct : c ^ 2 = 1 + t ^ 2) (ht2 : t ^ 2 < 3 / 5)
    (hr0 : 1 ≤ c ^ 2 * r ^ 2) (hr : 0 < r) (hr1 : r ≤ 1) (hW1 : W < 5 * π / 4)
    (hcW : 1 ≤ c ^ 2 + r ^ 2 + 2 * c * r * cos W) : W < π := by
  by_contra hW
  push Not at hW
  have h1 : cos (π / 4) ≤ cos (W - π) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [cos_pi_div_four, cos_sub_pi] at h1
  have h2 := branch_cos hc ht hct ht2 hr0 hr hr1 hcW (by nlinarith [Real.sqrt_nonneg 2])
  have h3 : (√2 / 2) ^ 2 ≤ cos W ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h3
  linarith

/-- The upper end `U_ρ = arccos (−K_ρ)` of the physical range. -/
theorem upper_end {c t r : ℝ} (hc : 0 < c) (ht : 0 < t) (hct : c ^ 2 = 1 + t ^ 2) (ht2 : t ^ 2 < 3 / 5)
    (hr0 : 1 ≤ c ^ 2 * r ^ 2) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ W, 0 ≤ W ∧ W ≤ π ∧ 1 = c ^ 2 + r ^ 2 + 2 * c * r * cos W ∧ 0 < sin W ∧ cos W < 0 ∧
      2 * cos W ^ 2 < 1 ∧ ∀ X, 0 ≤ X → X ≤ π → 1 ≤ c ^ 2 + r ^ 2 + 2 * c * r * cos X → X ≤ W := by
  have h2cr : 0 < 2 * c * r := by positivity
  have hc1 : 1 < c ^ 2 := by nlinarith [mul_pos ht ht]
  obtain ⟨K, hKdef⟩ : ∃ K, K = (c ^ 2 + r ^ 2 - 1) / (2 * c * r) := ⟨_, rfl⟩
  have hKe : 2 * c * r * K = c ^ 2 + r ^ 2 - 1 := by rw [hKdef]; field_simp
  have hK0 : 0 < K := by rw [hKdef]; exact div_pos (by nlinarith) h2cr
  have hp := branch_poly (T := t ^ 2) (s := r ^ 2) (by positivity) ht2 (by rw [← hct]; exact hr0)
    (pow_le_one₀ hr.le hr1)
  rw [← hct] at hp
  have hK2 : 2 * K ^ 2 < 1 := by
    have e : (2 * c * r * K) ^ 2 = (t ^ 2 + r ^ 2) ^ 2 := by rw [hKe, hct]; ring
    have : 0 < c ^ 2 * r ^ 2 := by positivity
    nlinarith
  have hK1 : K < 1 := by nlinarith
  have hcos : cos (arccos (-K)) = -K := cos_arccos (by linarith) (by linarith)
  refine ⟨arccos (-K), arccos_nonneg _, arccos_le_pi _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcos]; linarith
  · rw [sin_arccos]; apply Real.sqrt_pos.2; nlinarith
  · rw [hcos]; linarith
  · rw [hcos]; nlinarith
  · intro X hX0 hXπ hcX
    by_contra hlt
    push Not at hlt
    have := cos_lt_cos_of_nonneg_of_le_pi (arccos_nonneg _) hXπ hlt
    rw [hcos] at this
    have : 2 * c * r * cos X < 2 * c * r * (-K) := mul_lt_mul_of_pos_left this h2cr
    linarith

theorem t_lt_rho {c t r : ℝ} (hct : c ^ 2 = 1 + t ^ 2) (ht2 : t ^ 2 < 3 / 5) (hr0 : 1 ≤ c ^ 2 * r ^ 2) :
    t ^ 2 < r ^ 2 := by
  by_contra h
  push Not at h
  rw [hct] at hr0
  have : (1 + t ^ 2) * r ^ 2 ≤ (1 + t ^ 2) * t ^ 2 := mul_le_mul_of_nonneg_left h (by positivity)
  nlinarith

/-- The endpoint comparison used twice: `P + k g < 1` from `g < max g₁ g₂`, `P + k g₁ ≤ 1`, `P + k g₂ ≤ 1`. -/
theorem lt_one_of_max {P k g g₁ g₂ : ℝ} (hk : 0 < k) (hg : g < max g₁ g₂) (h1 : P + k * g₁ ≤ 1)
    (h2 : P + k * g₂ ≤ 1) : P + k * g < 1 := by
  have hm : P + k * max g₁ g₂ ≤ 1 := by
    rcases le_total g₁ g₂ with h | h
    · rw [max_eq_right h]; exact h2
    · rw [max_eq_left h]; exact h1
  linarith [mul_lt_mul_of_pos_left hg hk]

/-- **The gained endpoint, in angles** (nw2560 lines 15–36): `U = u + α`, `V = w + α`, `c = √H`. -/
theorem gained_real {c t ρ σ U V : ℝ} (hc : 0 < c) (ht : 0 < t) (hct : c ^ 2 = 1 + t ^ 2) (ht2 : t ^ 2 < 3 / 5)
    (hρ0 : 1 ≤ c ^ 2 * ρ ^ 2) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hσ0 : 1 ≤ c ^ 2 * σ ^ 2) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hU0 : 0 ≤ U) (hU1 : U < 5 * π / 4) (hV0 : 0 ≤ V) (hV1 : V < 5 * π / 4)
    (hcU : 1 ≤ c ^ 2 + ρ ^ 2 + 2 * c * ρ * cos U) (hcV : 1 ≤ c ^ 2 + σ ^ 2 + 2 * c * σ * cos V)
    (hF : 1 ≤ c ^ 2 * σ ^ 2 + c ^ 2 * ρ ^ 2 + ρ ^ 2 * σ ^ 2 + 2 * c ^ 2 * ρ * σ * cos (U + V) +
      2 * c * ρ * σ ^ 2 * cos U + 2 * c * ρ ^ 2 * σ * cos V) : U + V ≤ π := by
  have hc1 : 1 < c ^ 2 := by nlinarith [mul_pos ht ht]
  have hcμ : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have hμρ : c⁻¹ ≤ ρ := by
    rw [inv_le_iff_one_le_mul₀ hc, mul_comm]; exact one_le_mul_of_sq hc hρ hρ0
  have hμσ : c⁻¹ ≤ σ := by
    rw [inv_le_iff_one_le_mul₀ hc, mul_comm]; exact one_le_mul_of_sq hc hσ hσ0
  have hUπ := branch_lt_pi hc ht hct ht2 hρ0 hρ hρ1 hU1 hcU
  have hVπ := branch_lt_pi hc ht hct ht2 hσ0 hσ hσ1 hV1 hcV
  obtain ⟨Uρ, hUρ0, hUρπ, eρ, hSρ, hCρ0, hCρ2, hUρmax⟩ := upper_end hc ht hct ht2 hρ0 hρ hρ1
  obtain ⟨Uσ, hUσ0, hUσπ, eσ, hSσ, hCσ0, hCσ2, hUσmax⟩ := upper_end hc ht hct ht2 hσ0 hσ hσ1
  have hUU : U ≤ Uρ := hUρmax U hU0 hUπ.le hcU
  have hVV : V ≤ Uσ := hUσmax V hV0 hVπ.le hcV
  have hk : 0 < 2 * c * ρ * σ := by positivity
  have htρ := t_lt_rho hct ht2 hρ0
  have htσ := t_lt_rho hct ht2 hσ0
  by_contra hUV
  push Not at hUV
  -- the diagonal `F (W, π − W) ≤ 1`, the corner `F (U_ρ, U_σ) < 1`
  have diag : ∀ W, 1 ≤ c ^ 2 + ρ ^ 2 + 2 * c * ρ * cos W → 1 ≤ c ^ 2 + σ ^ 2 - 2 * c * σ * cos W →
      c ^ 2 * σ ^ 2 + c ^ 2 * ρ ^ 2 + ρ ^ 2 * σ ^ 2 + 2 * c ^ 2 * ρ * σ * cos (W + (π - W)) +
        2 * c * ρ * σ ^ 2 * cos W + 2 * c * ρ ^ 2 * σ * cos (π - W) ≤ 1 := by
    intro W h1 h2
    have := diag_le hc ht hct ht2 hcμ hμρ hρ1 hμσ hσ1 h1 h2
    rw [add_sub_cancel, cos_pi, cos_pi_sub]
    linarith
  have corner := corner_lt hc hρ hρ1 hσ hσ1 eρ eσ hSρ hSσ (cos_sq_add_sin_sq _) (cos_sq_add_sin_sq _) hCρ2 hCσ2
    hCρ0 hCσ0
  -- the edge `U = U_ρ`, `π − U_ρ < V ≤ U_σ`
  have edge : ∀ V, π - Uρ < V → V ≤ Uσ →
      c ^ 2 * σ ^ 2 + c ^ 2 * ρ ^ 2 + ρ ^ 2 * σ ^ 2 + 2 * c ^ 2 * ρ * σ * cos (Uρ + V) +
        2 * c * ρ * σ ^ 2 * cos Uρ + 2 * c * ρ ^ 2 * σ * cos V < 1 := by
    intro V h1 h2
    have key : ∀ W, c ^ 2 * σ ^ 2 + c ^ 2 * ρ ^ 2 + ρ ^ 2 * σ ^ 2 + 2 * c ^ 2 * ρ * σ * cos (Uρ + W) +
        2 * c * ρ * σ ^ 2 * cos Uρ + 2 * c * ρ ^ 2 * σ * cos W =
        (c ^ 2 * σ ^ 2 + c ^ 2 * ρ ^ 2 + ρ ^ 2 * σ ^ 2 + 2 * c * ρ * σ ^ 2 * cos Uρ) +
          2 * c * ρ * σ * ((c * cos Uρ + ρ) * cos W - c * sin Uρ * sin W) := fun W => by
      rw [cos_add]; ring
    rcases h2.lt_or_eq with h2 | h2
    · have ha : 0 < c * cos Uρ + ρ := by
        have e : 2 * ρ * (c * cos Uρ + ρ) = ρ ^ 2 + 1 - c ^ 2 := by linear_combination -eρ
        exact pos_of_mul_pos_right (by rw [e]; linarith) (by linarith : (0:ℝ) ≤ 2 * ρ)
      have hlt := trig_lt_max ha (mul_pos hc hSρ) (by linarith) h1 h2 (by linarith [pi_pos])
      have d1 := diag Uρ eρ.le (by
        have : 2 * c * σ * cos Uρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hCρ0.le
        linarith)
      rw [key] at d1 ⊢
      have k1 := key Uσ
      rw [cos_add] at k1
      exact lt_one_of_max hk hlt d1 (by linarith)
    · rw [h2, cos_add]; exact corner
  -- the step at fixed `V`
  have keyU : ∀ W, c ^ 2 * σ ^ 2 + c ^ 2 * ρ ^ 2 + ρ ^ 2 * σ ^ 2 + 2 * c ^ 2 * ρ * σ * cos (W + V) +
      2 * c * ρ * σ ^ 2 * cos W + 2 * c * ρ ^ 2 * σ * cos V =
      (c ^ 2 * σ ^ 2 + c ^ 2 * ρ ^ 2 + ρ ^ 2 * σ ^ 2 + 2 * c * ρ ^ 2 * σ * cos V) +
        2 * c * ρ * σ * ((c * cos V + σ) * cos W - c * sin V * sin W) := fun W => by
    rw [cos_add]; ring
  rcases hUU.lt_or_eq with h | h
  · have ha : 0 < c * cos V + σ := by
      have e : 2 * σ * (c * cos V + σ) = 2 * c * σ * cos V + 2 * σ ^ 2 := by ring
      exact pos_of_mul_pos_right (by rw [e]; linarith) (by linarith : (0:ℝ) ≤ 2 * σ)
    have hb : 0 < c * sin V := mul_pos hc (sin_pos_of_pos_of_lt_pi (by linarith) hVπ)
    have hlt := trig_lt_max ha hb (by linarith) (show π - V < U by linarith) h (by linarith [pi_pos])
    have d1 := diag (π - V) (by
        have : cos U ≤ cos (π - V) := cos_le_cos_of_nonneg_of_le_pi (by linarith) hUπ.le (by linarith)
        have : 2 * c * ρ * cos U ≤ 2 * c * ρ * cos (π - V) := mul_le_mul_of_nonneg_left this (by positivity)
        linarith) (by rw [cos_pi_sub]; linarith)
    rw [sub_sub_cancel] at d1
    have e1 := edge V (by linarith) hVV
    have k1 := keyU (π - V)
    have k2 := keyU Uρ
    rw [keyU] at hF
    have := lt_one_of_max (P := c ^ 2 * σ ^ 2 + c ^ 2 * ρ ^ 2 + ρ ^ 2 * σ ^ 2 + 2 * c * ρ ^ 2 * σ * cos V)
      hk hlt (by linarith) (by linarith)
    linarith
  · rw [h] at hF hUV
    linarith [edge V (by linarith) hVV]

/-- A point `1 + ρ e^{iu}` of the upper half plane, read against `1 + it = c e^{iα}`. -/
theorem polar_shift {c t α : ℝ} (hcα : c * cos α = 1) (hsα : c * sin α = t) (A : ℂ) :
    c * ‖A - 1‖ * cos (Complex.arg (A - 1) + α) = (A.re - 1) - t * A.im ∧
      c * ‖A - 1‖ * sin (Complex.arg (A - 1) + α) = A.im + t * (A.re - 1) := by
  have ha : ‖A - 1‖ * cos (Complex.arg (A - 1)) = A.re - 1 := by rw [Complex.norm_mul_cos_arg]; simp
  have hb : ‖A - 1‖ * sin (Complex.arg (A - 1)) = A.im := by rw [Complex.norm_mul_sin_arg]; simp
  constructor
  · rw [cos_add]
    linear_combination (c * cos α) * ha - (c * sin α) * hb + (A.re - 1) * hcα - A.im * hsα
  · rw [sin_add]
    linear_combination (c * cos α) * hb + (c * sin α) * ha + A.im * hcα + (A.re - 1) * hsα

theorem norm_sub_one_sq (A : ℂ) : ‖A - 1‖ ^ 2 = (A.re - 1) ^ 2 + A.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

theorem upper_arg {A : ℂ} (hA : 0 ≤ A.im) : 0 ≤ Complex.arg (A - 1) :=
  Complex.arg_nonneg_iff.2 (by simpa using hA)

theorem gained_cU {c t ρ X x y : ℝ} (hct : c ^ 2 = 1 + t ^ 2) (hρ : ρ ^ 2 = (x - 1) ^ 2 + y ^ 2)
    (e1 : c * ρ * cos X = (x - 1) - t * y) (h : 1 ≤ x ^ 2 + (y - t) ^ 2) :
    1 ≤ c ^ 2 + ρ ^ 2 + 2 * c * ρ * cos X := by
  have : c ^ 2 + ρ ^ 2 + 2 * c * ρ * cos X = x ^ 2 + (y - t) ^ 2 := by
    rw [show 2 * c * ρ * cos X = 2 * (c * ρ * cos X) by ring, e1, hct, hρ]; ring
  linarith

theorem gained_F {c t ρ σ X Y x₁ y₁ x₂ y₂ : ℝ} (hct : c ^ 2 = 1 + t ^ 2)
    (hρ : ρ ^ 2 = (x₁ - 1) ^ 2 + y₁ ^ 2) (hσ : σ ^ 2 = (x₂ - 1) ^ 2 + y₂ ^ 2)
    (e1 : c * ρ * cos X = (x₁ - 1) - t * y₁) (e2 : c * ρ * sin X = y₁ + t * (x₁ - 1))
    (e3 : c * σ * cos Y = (x₂ - 1) - t * y₂) (e4 : c * σ * sin Y = y₂ + t * (x₂ - 1))
    (h : 1 ≤ (x₁ * x₂ - (y₁ - t) * (t - y₂) - (1 + t ^ 2)) ^ 2 + (x₁ * (t - y₂) + (y₁ - t) * x₂) ^ 2) :
    1 ≤ c ^ 2 * σ ^ 2 + c ^ 2 * ρ ^ 2 + ρ ^ 2 * σ ^ 2 + 2 * c ^ 2 * ρ * σ * cos (X + Y) +
      2 * c * ρ * σ ^ 2 * cos X + 2 * c * ρ ^ 2 * σ * cos Y := by
  have : c ^ 2 * σ ^ 2 + c ^ 2 * ρ ^ 2 + ρ ^ 2 * σ ^ 2 + 2 * c ^ 2 * ρ * σ * cos (X + Y) +
      2 * c * ρ * σ ^ 2 * cos X + 2 * c * ρ ^ 2 * σ * cos Y =
      c ^ 2 * σ ^ 2 + c ^ 2 * ρ ^ 2 + ρ ^ 2 * σ ^ 2 +
        2 * ((c * ρ * cos X) * (c * σ * cos Y) - (c * ρ * sin X) * (c * σ * sin Y)) +
        2 * σ ^ 2 * (c * ρ * cos X) + 2 * ρ ^ 2 * (c * σ * cos Y) := by
    rw [cos_add]; ring
  rw [this, e1, e2, e3, e4, hct, hρ, hσ]
  linarith

open ComplexConjugate in
theorem gained_normZ (t : ℝ) (A E : ℂ) :
    ‖(A - t * Complex.I) * (conj E + t * Complex.I) - (1 + t ^ 2)‖ ^ 2 =
      (A.re * E.re - (A.im - t) * (t - E.im) - (1 + t ^ 2)) ^ 2 + (A.re * (t - E.im) + (A.im - t) * E.re) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]
  ring

theorem norm_shift_sq (t : ℝ) (A : ℂ) : ‖A - t * Complex.I‖ ^ 2 = A.re ^ 2 + (A.im - t) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

open ComplexConjugate in
/-- **The gained endpoint** (nw2560 lines 11–36): the full chords `A − 1`, `E − 1` at a gained endpoint have
phases summing to at most `π − β`, `β/2 = arctan t`. -/
theorem gained_end {t : ℝ} (ht : 0 < t) (ht2 : t ^ 2 < 3 / 5) {A E : ℂ} (hA : 0 ≤ A.im) (hE : 0 ≤ E.im)
    (hA1 : ‖A - 1‖ ≤ 1) (hE1 : ‖E - 1‖ ≤ 1)
    (hA0 : 1 ≤ (1 + t ^ 2) * ‖A - 1‖ ^ 2) (hE0 : 1 ≤ (1 + t ^ 2) * ‖E - 1‖ ^ 2)
    (hAy : 1 ≤ ‖A - t * Complex.I‖) (hEx : 1 ≤ ‖E - t * Complex.I‖)
    (hF : 1 ≤ ‖(A - t * Complex.I) * (conj E + t * Complex.I) - (1 + t ^ 2)‖) :
    Complex.arg (A - 1) + Complex.arg (E - 1) ≤ π - 2 * arctan t := by
  set c := √(1 + t ^ 2) with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hct : c ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hcα : c * cos (arctan t) = 1 := by rw [cos_arctan, ← hcdef]; field_simp
  have hsα : c * sin (arctan t) = t := by rw [sin_arctan, ← hcdef]; field_simp
  have hα0 : 0 < arctan t := by rw [← arctan_zero]; exact arctan_strictMono ht
  have hα1 : arctan t < π / 4 := by rw [← arctan_one]; exact arctan_strictMono (by nlinarith)
  obtain ⟨eA1, eA2⟩ := polar_shift hcα hsα A
  obtain ⟨eE1, eE2⟩ := polar_shift hcα hsα E
  have hpos : ∀ z : ℂ, 1 ≤ (1 + t ^ 2) * ‖z‖ ^ 2 → 0 < ‖z‖ := fun z h => by
    by_contra h'
    push Not at h'
    have : ‖z‖ = 0 := le_antisymm h' (norm_nonneg _)
    rw [this] at h; norm_num at h
  have hAy2 : 1 ≤ A.re ^ 2 + (A.im - t) ^ 2 := by rw [← norm_shift_sq]; exact one_le_pow₀ hAy
  have hEx2 : 1 ≤ E.re ^ 2 + (E.im - t) ^ 2 := by rw [← norm_shift_sq]; exact one_le_pow₀ hEx
  have hF2 := one_le_pow₀ (n := 2) hF
  rw [gained_normZ] at hF2
  have key := gained_real (U := Complex.arg (A - 1) + arctan t) (V := Complex.arg (E - 1) + arctan t)
    hc ht hct ht2 (by rw [hct]; exact hA0) (hpos _ hA0) hA1 (by rw [hct]; exact hE0) (hpos _ hE0) hE1
    (by linarith [upper_arg hA]) (by linarith [Complex.arg_le_pi (A - 1), pi_pos])
    (by linarith [upper_arg hE]) (by linarith [Complex.arg_le_pi (E - 1), pi_pos])
    (gained_cU hct (norm_sub_one_sq A) eA1 hAy2) (gained_cU hct (norm_sub_one_sq E) eE1 hEx2)
    (gained_F hct (norm_sub_one_sq A) (norm_sub_one_sq E) eA1 eA2 eE1 eE2 hF2)
  linarith

theorem old_identity (η ζ u : ℝ) :
    cos η ^ 2 + cos ζ ^ 2 + 4 * cos η * cos u - 4 * cos ζ * cos (u + η + ζ) - 2 * cos η * cos ζ * cos (η + ζ) =
      sin (η + ζ) ^ 2 + 4 * sin (η + ζ) * sin (u + ζ) := by
  rw [cos_add (u + η), cos_add u, sin_add u, cos_add η, sin_add η, sin_add u]
  linear_combination (-cos η ^ 2 - 4 * cos η * cos u) * sin_sq_add_cos_sq ζ - cos ζ ^ 2 * sin_sq_add_cos_sq η

/-- **The old endpoint, in angles** (nw2560 lines 38–42), with `v = π − w`. -/
theorem old_real {ρ σ u v : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hu0 : 0 ≤ u)
    (hv1 : v ≤ π)
    (hd : (2 + ρ * cos u - σ * cos v) ^ 2 + (ρ * sin u - σ * sin v) ^ 2 ≤ 4) :
    π ≤ u + (π - v) + arccos ρ + arccos σ ∧ (ρ < 1 ∨ σ < 1 → π < u + (π - v) + arccos ρ + arccos σ) := by
  have hN : (2 + ρ * cos u - σ * cos v) ^ 2 + (ρ * sin u - σ * sin v) ^ 2 =
      4 + ρ ^ 2 + σ ^ 2 + 4 * ρ * cos u - 4 * σ * cos v - 2 * ρ * σ * cos (v - u) := by
    rw [cos_sub]; linear_combination ρ ^ 2 * sin_sq_add_cos_sq u + σ ^ 2 * sin_sq_add_cos_sq v
  rw [hN] at hd
  have id := old_identity (arccos ρ) (arccos σ) u
  rw [cos_arccos (by linarith) hρ1, cos_arccos (by linarith) hσ1] at id
  have hη0 := arccos_nonneg ρ
  have hζ0 := arccos_nonneg σ
  have hη1 : arccos ρ < π / 2 := arccos_lt_pi_div_two.2 hρ0
  have hζ1 : arccos σ < π / 2 := arccos_lt_pi_div_two.2 hσ0
  -- at `v ≥ v₀ = u + η + ζ` the norm is at least its value at `v₀`
  have base : u + arccos ρ + arccos σ ≤ v →
      4 + sin (arccos ρ + arccos σ) ^ 2 + 4 * sin (arccos ρ + arccos σ) * sin (u + arccos σ) ≤
        4 + ρ ^ 2 + σ ^ 2 + 4 * ρ * cos u - 4 * σ * cos v - 2 * ρ * σ * cos (v - u) := by
    intro h
    have c1 : cos v ≤ cos (u + arccos ρ + arccos σ) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith) hv1 h
    have c2 : cos (v - u) ≤ cos (arccos ρ + arccos σ) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left c1 (by linarith : (0:ℝ) ≤ 4 * σ)
    have := mul_le_mul_of_nonneg_left c2 (by positivity : (0:ℝ) ≤ 2 * ρ * σ)
    linarith
  have hs0 : 0 ≤ sin (arccos ρ + arccos σ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  constructor
  · by_contra h
    push Not at h
    have hv : u + arccos ρ + arccos σ < v := by linarith
    have c1 : cos v < cos (u + arccos ρ + arccos σ) := cos_lt_cos_of_nonneg_of_le_pi (by linarith) hv1 hv
    have c2 : cos (v - u) ≤ cos (arccos ρ + arccos σ) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have := mul_lt_mul_of_pos_left c1 (by linarith : (0:ℝ) < 4 * σ)
    have := mul_le_mul_of_nonneg_left c2 (by positivity : (0:ℝ) ≤ 2 * ρ * σ)
    have hs1 : 0 ≤ sin (u + arccos σ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    nlinarith [mul_nonneg hs0 hs1, sq_nonneg (sin (arccos ρ + arccos σ))]
  · intro hlt
    by_contra h
    push Not at h
    have hpos : 0 < arccos ρ + arccos σ := by
      rcases hlt with h' | h'
      · linarith [arccos_pos.2 h']
      · linarith [arccos_pos.2 h']
    have hs : 0 < sin (arccos ρ + arccos σ) := sin_pos_of_pos_of_lt_pi hpos (by linarith)
    have hs1 : 0 ≤ sin (u + arccos σ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have := base (by linarith)
    nlinarith [mul_nonneg hs0 hs1, pow_pos hs 2]

/-- **The old endpoint** (nw2560 lines 38–42): `P = A − 1`, `Q = A' + 1` are the first and last chunk chords at
an old cusp whose own side is `[−1, 1]`; `‖2 + P − Q‖ = ‖A' − A‖ ≤ 2`. -/
theorem old_end {P Q : ℂ} (hP : 0 ≤ P.im) (hP0 : 0 < ‖P‖) (hQ0 : 0 < ‖Q‖) (hP1 : ‖P‖ ≤ 1)
    (hQ1 : ‖Q‖ ≤ 1) (hd : ‖2 + P - Q‖ ≤ 2) :
    π ≤ Complex.arg P + (π - Complex.arg Q) + arccos ‖P‖ + arccos ‖Q‖ ∧
      (‖P‖ < 1 ∨ ‖Q‖ < 1 → π < Complex.arg P + (π - Complex.arg Q) + arccos ‖P‖ + arccos ‖Q‖) := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im] at h2
  rw [← Complex.norm_mul_cos_arg P, ← Complex.norm_mul_sin_arg P, ← Complex.norm_mul_cos_arg Q,
    ← Complex.norm_mul_sin_arg Q] at h2
  refine old_real hP0 hP1 hQ0 hQ1 (Complex.arg_nonneg_iff.2 hP) (Complex.arg_le_pi Q) ?_
  have e2 : (2 : ℂ).re = 2 := by norm_num
  have e0 : (2 : ℂ).im = 0 := by norm_num
  rw [e2, e0] at h2
  nlinarith [h2]

end IdealPrime
