import IdealPrime.Causal

/-!
# The half-dominant phase bound

Second proof, package R (nw2930 reserved-half-dominant-phase, Sol nw2940 §1). A convex arc whose first side, in
direction `0`, is at least as long as the rest of the arc: if the later sides have lengths `w k` summing to `W` and
directions `φ k ∈ [0, 2π]`, and the chord `V` lies in the closed upper half-plane, then its phase `ω = arg V`
satisfies `2 W ω ≤ ∑ w k φ k`. With `W = 1/2` this is the weighted-mean bound `ω ≤ ∑ w k φ k`. The proof is the
tangent line of `sin` at `ω`, valid on `[−ω, 2π − ω]` (`sin_le_tangent`, by the mean value theorem).
-/

namespace IdealPrime

open Finset Real
open scoped Real

/-- The tangent line of `sin` at `ω ∈ [0, π/2)` lies above `sin` on `[−ω, 2π − ω]`. -/
theorem sin_le_tangent {ω t : ℝ} (hω0 : 0 ≤ ω) (hω : ω < π / 2) (ht1 : -ω ≤ t) (ht2 : t ≤ 2 * π - ω) :
    sin t ≤ sin ω + cos ω * (t - ω) := by
  have hcω : 0 ≤ cos ω := cos_nonneg_of_mem_Icc ⟨by linarith, hω.le⟩
  have hsω : 0 ≤ sin ω := sin_nonneg_of_nonneg_of_le_pi hω0 (by linarith)
  rcases lt_trichotomy t ω with h | h | h
  · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
      (fun x _ => hasDerivAt_sin x)
    have hξc : cos ω ≤ cos ξ := by
      rw [← cos_abs ξ]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2 ⟨by linarith [hξ.1], hξ.2.le⟩)
    have hne : ω - t ≠ 0 := by linarith
    have : sin ω - sin t = cos ξ * (ω - t) := by rw [e]; field_simp
    nlinarith
  · subst h; simp
  · by_cases htπ : t ≤ π
    · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
        (fun x _ => hasDerivAt_sin x)
      have hξc : cos ξ ≤ cos ω := cos_le_cos_of_nonneg_of_le_pi hω0 (by linarith [hξ.2]) hξ.1.le
      have hne : t - ω ≠ 0 := by linarith
      have : sin t - sin ω = cos ξ * (t - ω) := by rw [e]; field_simp
      nlinarith
    · push Not at htπ
      have h2 := sin_nonpos_of_nonpos_of_neg_pi_le (x := t - 2 * π) (by linarith) (by linarith)
      rw [sin_sub_two_pi] at h2
      nlinarith

/-- **The half-dominant phase bound.** A chord `V = ℓ₀ + ∑ w k e^{i φ k}` with `ℓ₀ ≥ W = ∑ w k`, `φ k ∈ [0, 2π]`,
`Im V ≥ 0` and `V ≠ 0` has `2 W arg V ≤ ∑ w k φ k`. -/
theorem phase_le {n : ℕ} {ℓ₀ : ℝ} {w φ : ℕ → ℝ} {V : ℂ} (hw : ∀ k ∈ range n, 0 ≤ w k)
    (hφ : ∀ k ∈ range n, 0 ≤ φ k ∧ φ k ≤ 2 * π) (hℓ : ∑ k ∈ range n, w k ≤ ℓ₀)
    (hre : V.re = ℓ₀ + ∑ k ∈ range n, w k * cos (φ k)) (him : V.im = ∑ k ∈ range n, w k * sin (φ k))
    (hV : V ≠ 0) (hV0 : 0 ≤ V.im) :
    2 * (∑ k ∈ range n, w k) * Complex.arg V ≤ ∑ k ∈ range n, w k * φ k := by
  set W := ∑ k ∈ range n, w k with hW
  set ω := Complex.arg V with hωdef
  have hω0 : 0 ≤ ω := Complex.arg_nonneg_iff.2 hV0
  have hre0 : 0 ≤ V.re := by
    have : ∑ k ∈ range n, w k * (1 + cos (φ k)) ≥ 0 :=
      sum_nonneg fun k hk => mul_nonneg (hw k hk) (by linarith [neg_one_le_cos (φ k)])
    simp only [mul_add, mul_one, sum_add_distrib] at this
    linarith
  have hc := Complex.norm_mul_cos_arg V
  have hs := Complex.norm_mul_sin_arg V
  have hnV : 0 < ‖V‖ := norm_pos_iff.2 hV
  -- `cos ω > 0`: otherwise `Re V = 0`, which forces every later side backwards and `V = 0`
  have hωπ : ω < π / 2 := by
    have hle : ω ≤ π / 2 := Complex.arg_le_pi_div_two_iff.2 (Or.inl hre0)
    refine lt_of_le_of_ne hle fun heq => hV ?_
    have hr : V.re = 0 := by rw [← hc, ← hωdef, heq, cos_pi_div_two, mul_zero]
    have hsum : ∑ k ∈ range n, w k * (1 + cos (φ k)) = 0 := by
      simp only [mul_add, mul_one, sum_add_distrib]
      have : 0 ≤ ∑ k ∈ range n, w k * (1 + cos (φ k)) :=
        sum_nonneg fun k hk => mul_nonneg (hw k hk) (by linarith [neg_one_le_cos (φ k)])
      simp only [mul_add, mul_one, sum_add_distrib] at this
      linarith
    have hterm := (sum_eq_zero_iff_of_nonneg fun k hk =>
      mul_nonneg (hw k hk) (by linarith [neg_one_le_cos (φ k)])).1 hsum
    have hi : V.im = 0 := by
      rw [him]
      refine sum_eq_zero fun k hk => ?_
      have h0 := hterm k hk
      rcases mul_eq_zero.1 h0 with h | h
      · rw [h, zero_mul]
      · have hc1 : cos (φ k) = -1 := by linarith
        have : sin (φ k) ^ 2 = 0 := by nlinarith [sin_sq_add_cos_sq (φ k)]
        rw [pow_eq_zero_iff two_ne_zero |>.1 this, mul_zero]
    exact Complex.ext hr hi
  have hcω : 0 < cos ω := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hωπ⟩
  have hsω : 0 ≤ sin ω := sin_nonneg_of_nonneg_of_le_pi hω0 (by linarith [pi_pos])
  -- `Im (e^{-iω} V) = 0`
  have hrot : V.im * cos ω - V.re * sin ω = 0 := by
    rw [← hc, ← hs, ← hωdef]; ring
  have hsum : ∑ k ∈ range n, w k * sin (φ k - ω) = ℓ₀ * sin ω := by
    simp only [sin_sub, mul_sub, sum_sub_distrib]
    rw [show ∑ k ∈ range n, w k * (sin (φ k) * cos ω) = V.im * cos ω by rw [him, sum_mul]; congr 1; ext k; ring,
      show ∑ k ∈ range n, w k * (cos (φ k) * sin ω) = (V.re - ℓ₀) * sin ω by
        rw [hre, add_sub_cancel_left, sum_mul]; congr 1; ext k; ring]
    linarith
  have htan : ∑ k ∈ range n, w k * sin (φ k - ω) ≤
      ∑ k ∈ range n, w k * (sin ω + cos ω * (φ k - ω - ω)) :=
    sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (sin_le_tangent hω0 hωπ (by linarith [(hφ k hk).1]) (by linarith [(hφ k hk).2])) (hw k hk)
  have hexp : ∑ k ∈ range n, w k * (sin ω + cos ω * (φ k - ω - ω)) =
      W * sin ω + cos ω * (∑ k ∈ range n, w k * φ k - 2 * W * ω) := by
    have e : ∀ k, w k * (sin ω + cos ω * (φ k - ω - ω)) = sin ω * w k + cos ω * (w k * φ k) - 2 * ω * cos ω * w k :=
      fun k => by ring
    rw [sum_congr rfl (fun k _ => e k), sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← hW]
    ring
  have h1 : 0 ≤ cos ω * (∑ k ∈ range n, w k * φ k - 2 * W * ω) := by nlinarith
  by_contra hneg
  push Not at hneg
  have := mul_neg_of_pos_of_neg hcω (by linarith : ∑ k ∈ range n, w k * φ k - 2 * W * ω < 0)
  linarith

end IdealPrime
