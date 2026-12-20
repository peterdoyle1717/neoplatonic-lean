import IdealPrime.CrossChart

/-!
# The row window: the closing arithmetic

Second proof, nw3000 inputs 1–4 and §§1, 3, 4, as real inequalities (no definitions). The gain of the chord
transfer is `g(b) = (25 + 16 c_b)/21`, `c_b = (2/π) arcsin (b/2)`, written out in each statement.

* `ceiling` (Lemma B): ARM between the dropped mark 2 and the retained final mark of a last cap `5/2, 1/2` gives
  `q ≤ cos² (α/2) = (1 + cos α)/2`, so `α < 119/80`.
* `floor_mark` (input 1): ARM between the dropped first cap mark `1` and the front mark `b e^{is}` gives
  `q ≤ |b e^{is} − 1|²`, so `s > 1507/2000`, and `s > π/4` when `b ≤ 9/10`.
* `gain_mu`, `gain_nine`, `gain_quad`, `gain_one`: `g > 721/525` for `b ≥ μ`, `> 141/100` for `b ≥ 9/10`,
  `> 439/308` for `b ≥ 31/32`, `= 13/9` at `b = 1`.
* `next_floor` (Lemma Λ): `θ' ≥ g(b) s` after a floor `s` gives `θ' > 53/50`.
* `terminal_far` (§2): `|5/2 + e^{iα}/2 + 2 e^{i(α+u)}|² > 1` when `cos α, cos u ≥ 2q − 1`.
* `quad_q_le`, `half_bend_lt` (§1); `four_heads`, `last_head_lt` (§3); `no_rise` (§4).

The sine and cosine bounds beyond Mathlib's second order (`sin_le_quintic`, `cos_ge_sextic`, …) are proved by
monotonicity from `0`.
-/

namespace IdealPrime

open Real

/-- A function vanishing at `0` with nonnegative derivative on `[0, ∞)` is nonnegative there. -/
theorem nonneg_of_deriv {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hd : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hf y).deriv]; rw [interior_Ici] at hy; exact hd y (le_of_lt hy))
  have := hm (Set.self_mem_Ici) (Set.mem_Ici.2 hx) hx
  rwa [h0] at this

theorem sin_ge_cubic {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  have h := nonneg_of_deriv (f := fun x => sin x - x + x ^ 3 / 6) (f' := fun x => cos x - 1 + x ^ 2 / 2)
    (fun y => by
      convert ((hasDerivAt_sin y).sub (hasDerivAt_id' y)).add ((hasDerivAt_pow 3 y).div_const 6) using 1
      push_cast; ring)
    (by simp) (fun y _ => by linarith [one_sub_sq_div_two_le_cos (x := y)]) hx
  simp only at h; linarith

theorem cos_le_quartic {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x)
    (f' := fun x => -x + x ^ 3 / 6 + sin x)
    (fun y => by
      convert (((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 4 y).div_const 24)).sub (hasDerivAt_cos y) using 1
      push_cast; ring)
    (by simp) (fun y hy => by linarith [sin_ge_cubic hy]) hx
  simp only at h; linarith

theorem sin_le_quintic {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - sin x)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - cos x)
    (fun y => by
      convert (((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub (hasDerivAt_sin y) using 1
      push_cast; ring)
    (by simp) (fun y hy => by linarith [cos_le_quartic hy]) hx
  simp only at h; linarith

theorem cos_ge_sextic {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have h := nonneg_of_deriv (f := fun x => cos x - 1 + x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720)
    (f' := fun x => -sin x + x - x ^ 3 / 6 + x ^ 5 / 120)
    (fun y => by
      convert ((((hasDerivAt_cos y).sub (hasDerivAt_const y (1 : ℝ))).add
        ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 4 y).div_const 24)).add
        ((hasDerivAt_pow 6 y).div_const 720) using 1
      push_cast; ring)
    (by simp) (fun y hy => by linarith [sin_le_quintic hy]) hx
  simp only at h; linarith

/-- `cos (119/80) < 43/500`. -/
theorem cos_119_80_lt : cos (119 / 80) < 43 / 500 := by
  have hp := pi_lt_d4
  have hp3 := pi_gt_three
  rw [← sin_pi_div_two_sub]
  have := sin_le (x := π / 2 - 119 / 80) (by linarith)
  norm_num at hp ⊢; linarith

theorem ceiling_lt_half_pi : (119 / 80 : ℝ) < π / 2 := by linarith [pi_gt_three]

/-- **Lemma B, the ceiling** (nw3000 input 3). -/
theorem ceiling {q α : ℝ} (hq : 543 / 1000 < q) (hα : α ≤ π) (h : q ≤ (1 + cos α) / 2) :
    α < 119 / 80 := by
  by_contra hc
  push Not at hc
  have := cos_le_cos_of_nonneg_of_le_pi (by norm_num) hα hc
  linarith [cos_119_80_lt]

/-- **The shortcut floor** (nw3000 input 1, with the chord correlation of nw2970). -/
theorem floor_mark {q b s : ℝ} (hq : 543 / 1000 < q) (hb : q ≤ b ^ 2) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hs0 : 0 ≤ s) (hsπ : s ≤ π) (h : q ≤ b ^ 2 - 2 * b * cos s + 1) :
    1507 / 2000 < s ∧ (b ≤ 9 / 10 → π / 4 < s) := by
  have hb7 : 7 / 10 < b := by nlinarith
  constructor
  · by_contra hc
    push Not at hc
    have h1 := cos_le_cos_of_nonneg_of_le_pi hs0 (by linarith [pi_gt_three]) hc
    have h2 := cos_ge_sextic (x := 1507 / 2000) (by norm_num)
    norm_num at h2
    -- `2 b cos s ≤ 1 + b² − q ≤ (2 − q) b`
    nlinarith
  · intro h9
    by_contra hc
    push Not at hc
    have h1 := cos_le_cos_of_nonneg_of_le_pi hs0 (by linarith [pi_gt_three]) hc
    rw [cos_pi_div_four] at h1
    have hs2 : (1267 / 900 : ℝ) < √2 := by
      rw [lt_sqrt (by norm_num)]; norm_num
    -- `1.8 (1 − q + b²) ≤ 2 b (1.81 − q)` on `[(1 − q)/0.9, 0.9]`
    nlinarith [mul_nonneg (sub_nonneg.2 h9) (show (0 : ℝ) ≤ b - (1 - q) / (9 / 10) by nlinarith)]

/-- `y₀ < arcsin (b/2)` from `sin y₀ < b/2`. -/
theorem lt_arcsin_of_sin_lt {y b : ℝ} (hy0 : -(π / 2) ≤ y) (hy : y ≤ π / 2) (hb : b / 2 ≤ 1)
    (h : sin y < b / 2) : y < arcsin (b / 2) := by
  have := arcsin_lt_arcsin (neg_one_le_sin y) h hb
  rwa [arcsin_sin hy0 hy] at this

/-- `g(b) > 721/525` for `b ≥ μ`. -/
theorem gain_mu {q b : ℝ} (hq : 543 / 1000 < q) (hb : q ≤ b ^ 2) (hb0 : 0 < b) (hb2 : b ≤ 2) :
    721 / 525 < (25 + 16 * (2 / π * arcsin (b / 2))) / 21 := by
  have hp := pi_lt_d4
  have hp' := pi_gt_d2
  norm_num at hp hp'
  have hy := sin_le_quintic (x := 12 / 100 * π) (by positivity)
  have hs : sin (12 / 100 * π) < b / 2 := by
    have hu : (12 / 100 * π) - (12 / 100 * π) ^ 3 / 6 + (12 / 100 * π) ^ 5 / 120 < 3682 / 10000 := by
      have a1 : (12 / 100 * π) ^ 3 > (3768 / 10000) ^ 3 := by
        apply pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      have a2 : (12 / 100 * π) ^ 5 < (377 / 1000) ^ 5 := by
        apply pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
      norm_num at a1 a2 ⊢; linarith
    nlinarith
  have := lt_arcsin_of_sin_lt (y := 12 / 100 * π) (by linarith) (by linarith) (by linarith) hs
  have h2 := mul_lt_mul_of_pos_left this (show 0 < 2 / π by positivity)
  have e : 2 / π * (12 / 100 * π) = 24 / 100 := by field_simp; ring
  linarith

/-- `g(b) > 141/100` for `b ≥ 9/10`. -/
theorem gain_nine {b : ℝ} (hb : 9 / 10 ≤ b) (hb2 : b ≤ 2) :
    141 / 100 < (25 + 16 * (2 / π * arcsin (b / 2))) / 21 := by
  have hp := pi_lt_d4
  have hp' := pi_gt_d2
  norm_num at hp hp'
  have hy := sin_le_quintic (x := 145 / 1000 * π) (by positivity)
  have hs : sin (145 / 1000 * π) < b / 2 := by
    have a1 : (145 / 1000 * π) ^ 3 > (4553 / 10000) ^ 3 := by
      apply pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have a2 : (145 / 1000 * π) ^ 5 < (4556 / 10000) ^ 5 := by
      apply pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    norm_num at a1 a2 ⊢; linarith
  have := lt_arcsin_of_sin_lt (y := 145 / 1000 * π) (by linarith) (by linarith) (by linarith) hs
  have h2 := mul_lt_mul_of_pos_left this (show 0 < 2 / π by positivity)
  have e : 2 / π * (145 / 1000 * π) = 29 / 100 := by field_simp; ring
  linarith

/-- `g(b) > 439/308` for `b ≥ 31/32`. -/
theorem gain_quad {b : ℝ} (hb : 31 / 32 ≤ b) (hb2 : b ≤ 2) :
    439 / 308 < (25 + 16 * (2 / π * arcsin (b / 2))) / 21 := by
  have hp := pi_lt_d4
  norm_num at hp
  have hs : sin (1519 / 9856 * π) < b / 2 := by
    have := sin_lt (x := 1519 / 9856 * π) (by positivity)
    linarith
  have := lt_arcsin_of_sin_lt (y := 1519 / 9856 * π) (by linarith [pi_pos]) (by linarith [pi_pos])
    (by linarith) hs
  have h2 := mul_lt_mul_of_pos_left this (show 0 < 2 / π by positivity)
  have e : 2 / π * (1519 / 9856 * π) = 1519 / 4928 := by field_simp; ring
  linarith

/-- `g(1) = 13/9`. -/
theorem gain_one : (25 + 16 * (2 / π * arcsin (1 / 2))) / 21 = 13 / 9 := by
  have : arcsin (1 / 2) = π / 6 := by
    rw [← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  rw [this]
  field_simp
  ring

/-- **Lemma Λ** (nw2970): after a shortcut obeying the mark floor, the next physical angle `θ' ≥ g(b) s`
exceeds `53/50`. -/
theorem next_floor {q b s θ' : ℝ} (hq : 543 / 1000 < q) (hb : q ≤ b ^ 2) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hs0 : 0 ≤ s) (hsπ : s ≤ π) (h : q ≤ b ^ 2 - 2 * b * cos s + 1)
    (hθ : (25 + 16 * (2 / π * arcsin (b / 2))) / 21 * s ≤ θ') : 53 / 50 < θ' := by
  obtain ⟨hf, hf9⟩ := floor_mark hq hb hb0 hb1 hs0 hsπ h
  rcases le_or_gt b (9 / 10) with h9 | h9
  · have hg := gain_mu hq hb hb0 (by linarith)
    have hs := hf9 h9
    have hp := pi_gt_d2
    have : 31 / 40 < s := by norm_num at hp; linarith
    nlinarith
  · have hg := gain_nine h9.le (by linarith)
    nlinarith

/-- **The terminal corner** (nw3000 §2): `|5/2 + e^{iα}/2 + 2 e^{i(α+u)}|² > 1` when both bends are under the
ceiling `cos ≥ 2q − 1`. -/
theorem terminal_far {q α u : ℝ} (hq : 543 / 1000 < q) (hq1 : q ≤ 1) (hα0 : 0 ≤ α) (hα : α ≤ π) (hu0 : 0 ≤ u)
    (hu : u ≤ π) (hcα : 2 * q - 1 ≤ cos α) (hcu : 2 * q - 1 ≤ cos u) :
    1 < (5 / 2 + cos α / 2 + 2 * cos (α + u)) ^ 2 + (sin α / 2 + 2 * sin (α + u)) ^ 2 := by
  set c := 2 * q - 1 with hc
  have hc0 : 43 / 500 < c := by rw [hc]; linarith
  have hc1 : c ≤ 1 := by rw [hc]; linarith
  set H := arccos c with hH
  have hαH : α ≤ H := by
    rw [← arccos_cos hα0 hα]; exact arccos_le_arccos hcα
  have huH : u ≤ H := by
    rw [← arccos_cos hu0 hu]; exact arccos_le_arccos hcu
  have hH2 : H < π / 2 := arccos_lt_pi_div_two.2 (by linarith)
  have hcos : cos (2 * H) ≤ cos (α + u) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  rw [cos_two_mul, hH, cos_arccos (by linarith) hc1] at hcos
  have hu' : cos u = cos (α + u) * cos α + sin (α + u) * sin α := by
    rw [← cos_sub]; ring_nf
  nlinarith [sin_sq_add_cos_sq α, sin_sq_add_cos_sq (α + u)]

/-- §1: a quad half-bend `t = tan δ ≥ 1/4` would force `q ≤ 13/25`. -/
theorem quad_q_le {q t x y : ℝ} (hx1 : 1 / 2 < x) (hx2 : x < 5 / 2) (hy0 : 0 ≤ y) (hy : y ≤ 3 / 4 - 4 / 5 * t)
    (ht : 1 / 4 ≤ t) (h1 : q * (1 + t ^ 2) ≤ (x - 1) ^ 2 + y ^ 2) (h2 : q * (1 + t ^ 2) ≤ (x - 2) ^ 2 + y ^ 2) :
    q ≤ 13 / 25 := by
  have hy' : y ^ 2 ≤ (11 / 20) ^ 2 := pow_le_pow_left₀ hy0 (by linarith) 2
  have hd : q * (1 + t ^ 2) ≤ 1 / 4 + (11 / 20) ^ 2 := by
    rcases le_or_gt x (3 / 2) with h | h
    · nlinarith
    · nlinarith
  by_contra hc
  push Not at hc
  nlinarith

/-- §1: `tan δ < 1/4` gives `δ < 49/200` and `cos δ > 31/32`. -/
theorem half_bend_lt {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < π / 2) (ht : tan δ < 1 / 4) :
    δ < 49 / 200 ∧ 31 / 32 < cos δ := by
  have hc : 0 < cos δ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hδ⟩
  have hs : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith)
  rw [tan_eq_sin_div_cos, div_lt_iff₀ hc] at ht
  constructor
  · by_contra h
    push Not at h
    have hs1 := sin_ge_cubic (x := 49 / 200) (by norm_num)
    have hc1 := cos_le_quartic (x := 49 / 200) (by norm_num)
    -- `tan` is monotone: `sin (49/200) cos δ ≤ sin δ cos (49/200)`
    have hm : sin (49 / 200) * cos δ ≤ sin δ * cos (49 / 200) := by
      have := sin_sub δ (49 / 200)
      have h0 : 0 ≤ sin (δ - 49 / 200) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
      linarith
    have hc2 : 0 < cos (49 / 200) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
    norm_num at hs1 hc1
    nlinarith
  · have := sin_sq_add_cos_sq δ
    nlinarith

/-- §3: four heads overshoot. -/
theorem four_heads {θ₂ θ₃ θ₄ g₂ g₃ δ₂ δ₃ : ℝ} (h2 : 53 / 50 < θ₂) (hg₂ : 439 / 308 < g₂) (hg₃ : 439 / 308 < g₃)
    (hδ₂ : δ₂ < 49 / 200) (hδ₃ : δ₃ < 49 / 200) (h3 : g₂ * (θ₂ - δ₂) ≤ θ₃) (h4 : g₃ * (θ₃ - δ₃) ≤ θ₄) :
    1029 / 800 < θ₄ := by
  have e3 : 71557 / 61600 < θ₃ := by nlinarith
  nlinarith

/-- §3: the last head stays under the window. -/
theorem last_head_lt {θ α δ : ℝ} (hθ : θ ≤ 7 * α / 10 + δ) (hα : α < 119 / 80) (hδ : δ < 49 / 200) :
    θ < 1029 / 800 := by linarith

/-- §4: no initial rise through `2, 5, 13`. -/
theorem no_rise {s₁ s₂ t₁ t₂ s g θ : ℝ} (hs₁ : 3 / 4 < s₁) (ht₁ : s₁ ≤ 7 * t₁ / 10) (hs₂ : 3 / 4 < s₂)
    (ht₂ : s₂ ≤ 7 * t₂ / 10) (hE : t₁ / 2 + 3 * t₂ / 5 ≤ s) (hg : 721 / 525 < g) (hθ : g * s ≤ θ)
    (hH : θ < 119 / 80) : False := by
  have : 33 / 28 < s := by linarith
  nlinarith

end IdealPrime
