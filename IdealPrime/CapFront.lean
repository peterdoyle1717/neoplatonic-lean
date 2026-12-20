import IdealPrime.CapPlane

/-!
# The cap against a half-unit front

Second proof, package R (Sol nw2950 §2). At a head whose front is a `112` face with apex at the tail, the side of
the cusp polygon before the tail is a straight half-unit side `½ e^{iθ}`, `θ` the physical incoming angle, and the
rest of the complementary arc has length `5/2`, so `|V − ½ e^{iθ}| ≤ 5/2`. Then `θ ≤ τ` (`pt_front`).
-/

namespace IdealPrime

open Finset Real
open scoped Real

/-- A point right of the imaginary axis, in the upper half-plane and on the right of the direction `τ ∈ [0, π)`, has
`arg ≤ τ`. -/
theorem arg_le_of_cross {V : ℂ} {τ : ℝ} (hre : 0 < V.re) (him : 0 ≤ V.im) (hτ0 : 0 ≤ τ)
    (hc : 0 ≤ V.re * sin τ - V.im * cos τ) : Complex.arg V ≤ τ := by
  have hψ1 : Complex.arg V < π / 2 := by
    rcases (Complex.arg_le_pi_div_two_iff.2 (Or.inl hre.le)).lt_or_eq with h | h
    · exact h
    · have := Complex.norm_mul_cos_arg V
      rw [h, cos_pi_div_two, mul_zero] at this; linarith
  have hcos := Complex.norm_mul_cos_arg V
  have hsin := Complex.norm_mul_sin_arg V
  have hn : 0 < ‖V‖ := by
    have := Complex.abs_re_le_norm V
    rw [abs_of_pos hre] at this; linarith
  set ψ := Complex.arg V
  have hψ0 : 0 ≤ ψ := Complex.arg_nonneg_iff.2 him
  by_contra hlt
  push Not at hlt
  have hs : sin (τ - ψ) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [pi_pos])
  have e : V.re * sin τ - V.im * cos τ = ‖V‖ * sin (τ - ψ) := by rw [← hcos, ← hsin, sin_sub]; ring
  have := mul_neg_of_pos_of_neg hn hs
  linarith

/-- Strict version of `dot_anti`. -/
theorem dot_strict {V : ℂ} {a x : ℝ} (hV : V ≠ 0) (ha : Complex.arg V ≤ a) (hax : a < x)
    (hx : x ≤ Complex.arg V + π) :
    V.re * cos x + V.im * sin x < V.re * cos a + V.im * sin a := by
  have hc := Complex.norm_mul_cos_arg V
  have hs := Complex.norm_mul_sin_arg V
  set ψ := Complex.arg V
  have e : ∀ u, V.re * cos u + V.im * sin u = ‖V‖ * cos (u - ψ) := fun u => by
    rw [← hc, ← hs, cos_sub]; ring
  rw [e, e]
  exact mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))
    (norm_pos_iff.2 hV)

/-- The cap endpoint is right of the direction `τ`: `Re V sin τ − Im V cos τ = h sin τ + ∑ ℓ k sin (τ − t k) ≥ 0`. -/
theorem cap_cross {n : ℕ} {ℓ t : ℕ → ℝ} {h τ : ℝ} {V : ℂ} (hh : 0 ≤ h) (hℓ : ∀ k ∈ range n, 0 ≤ ℓ k)
    (ht : ∀ k ∈ range n, 0 ≤ t k ∧ t k ≤ τ) (hτ0 : 0 ≤ τ) (hτπ : τ ≤ π)
    (hre : V.re = h + ∑ k ∈ range n, ℓ k * cos (t k)) (him : V.im = ∑ k ∈ range n, ℓ k * sin (t k)) :
    0 ≤ V.re * sin τ - V.im * cos τ := by
  have e : V.re * sin τ - V.im * cos τ = h * sin τ + ∑ k ∈ range n, ℓ k * sin (τ - t k) := by
    rw [hre, him, add_mul, sum_mul, sum_mul]
    have : ∀ k, ℓ k * sin (τ - t k) = ℓ k * cos (t k) * sin τ - ℓ k * sin (t k) * cos τ := fun k => by
      rw [sin_sub]; ring
    rw [sum_congr rfl (fun k _ => this k), sum_sub_distrib]; ring
  rw [e]
  have h1 : 0 ≤ h * sin τ := mul_nonneg hh (sin_nonneg_of_nonneg_of_le_pi hτ0 hτπ)
  have h2 : 0 ≤ ∑ k ∈ range n, ℓ k * sin (τ - t k) := sum_nonneg fun k hk => mul_nonneg (hℓ k hk)
    (sin_nonneg_of_nonneg_of_le_pi (by linarith [(ht k hk).2]) (by linarith [(ht k hk).1]))
  linarith

/-- **The physical front at a `P_t` head** (Sol nw2950 §2): `|V − ½ e^{iθ}| ≤ 5/2` with `θ ∈ [0, π]` forces
`θ ≤ τ`. -/
theorem pt_front {n : ℕ} {ℓ t : ℕ → ℝ} {h τ θ : ℝ} {V : ℂ} (hh : 5 / 2 ≤ h)
    (hℓ : ∀ k ∈ range n, 0 ≤ ℓ k) (hsum : ∑ k ∈ range n, ℓ k = 3 - h)
    (ht : ∀ k ∈ range n, 0 ≤ t k ∧ t k ≤ τ) (hτ0 : 0 ≤ τ)
    (hre : V.re = h + ∑ k ∈ range n, ℓ k * cos (t k)) (him : V.im = ∑ k ∈ range n, ℓ k * sin (t k))
    (hθ : θ ≤ π) (hfeas : (V.re - 1 / 2 * cos θ) ^ 2 + (V.im - 1 / 2 * sin θ) ^ 2 ≤ 25 / 4) : θ ≤ τ := by
  have hr0 : 0 ≤ 3 - h := hsum ▸ sum_nonneg hℓ
  rcases le_or_gt π τ with hτπ | hτπ
  · linarith
  obtain ⟨hre1, him0, -, -⟩ := cap_facts hℓ hsum ht hτπ.le hre him
  have hReV : 2 ≤ V.re := by nlinarith [neg_one_le_cos τ]
  by_contra hcon
  push Not at hcon
  rcases hτ0.lt_or_eq with hτ | hτ
  swap
  · -- `τ = 0`: `V = 3`, so `cos θ ≥ 1`
    have hzero : ∀ k ∈ range n, t k = 0 := fun k hk => le_antisymm (by linarith [(ht k hk).2]) (ht k hk).1
    have hV1 : V.re = 3 := by
      rw [hre, sum_congr rfl (fun k hk => by rw [hzero k hk, cos_zero, mul_one]), hsum]; ring
    have hV2 : V.im = 0 := by
      rw [him, sum_congr rfl (fun k hk => by rw [hzero k hk, sin_zero, mul_zero])]; simp
    rw [hV1, hV2] at hfeas
    have hx1 : cos θ < cos 0 := cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ (by linarith)
    rw [cos_zero] at hx1
    nlinarith [sin_sq_add_cos_sq θ]
  -- `arg V ≤ τ < θ`: the point `½ e^{iθ}` is farther from `V` than `½ e^{iτ}`
  have hV0 : V ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hReV; linarith
  have harg := arg_le_of_cross (by linarith) him0 hτ0 (cap_cross (by linarith) hℓ ht hτ0 hτπ.le hre him)
  have hdot := dot_strict hV0 harg hcon (by linarith [Complex.arg_nonneg_iff.2 him0])
  -- support at `z = h − (½ − r) e^{iτ}`
  have hsupp : ∀ m, 0 ≤ m → m ≤ τ → 0 ≤ (h + (3 - h) * cos τ - 1 / 2 * cos τ) * sin m -
      ((3 - h) * sin τ - 1 / 2 * sin τ) * cos m := by
    intro m hm0 hm
    have e : (h + (3 - h) * cos τ - 1 / 2 * cos τ) * sin m - ((3 - h) * sin τ - 1 / 2 * sin τ) * cos m =
        h * sin m + (1 / 2 - (3 - h)) * sin (τ - m) := by rw [sin_sub]; ring
    rw [e]
    have := mul_nonneg (by linarith : (0:ℝ) ≤ h) (sin_nonneg_of_nonneg_of_le_pi hm0 (by linarith))
    have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 2 - (3 - h))
      (sin_nonneg_of_nonneg_of_le_pi (x := τ - m) (by linarith) (by linarith))
    linarith
  have hsup := cap_support hℓ hsum ht (by linarith [pi_pos]) hsupp
  have e1 : h + (3 - h) * cos τ - 1 / 2 * cos τ + (∑ k ∈ range n, ℓ k * cos (t k) - (3 - h) * cos τ) =
      V.re - 1 / 2 * cos τ := by rw [hre]; ring
  have e2 : (3 - h) * sin τ - 1 / 2 * sin τ + (∑ k ∈ range n, ℓ k * sin (t k) - (3 - h) * sin τ) =
      V.im - 1 / 2 * sin τ := by rw [him]; ring
  rw [e1, e2] at hsup
  -- `|z|² ≥ (h − (½ − r))² = 25/4`
  have hz : 25 / 4 ≤ (h + (3 - h) * cos τ - 1 / 2 * cos τ) ^ 2 + ((3 - h) * sin τ - 1 / 2 * sin τ) ^ 2 := by
    have e : (h + (3 - h) * cos τ - 1 / 2 * cos τ) ^ 2 + ((3 - h) * sin τ - 1 / 2 * sin τ) ^ 2 =
        (h - (h - 5 / 2)) ^ 2 + 2 * h * (h - 5 / 2) * (1 - cos τ) +
          (h - 5 / 2) ^ 2 * (sin τ ^ 2 + cos τ ^ 2 - 1) := by ring
    rw [e, sin_sq_add_cos_sq, sub_self, mul_zero, add_zero]
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 2 * h) (by linarith : (0:ℝ) ≤ h - 5 / 2))
      (by linarith [cos_le_one τ] : (0:ℝ) ≤ 1 - cos τ)
    nlinarith
  have e3 : ∀ u, (V.re - 1 / 2 * cos u) ^ 2 + (V.im - 1 / 2 * sin u) ^ 2 =
      V.re ^ 2 + V.im ^ 2 - (V.re * cos u + V.im * sin u) + 1 / 4 * (sin u ^ 2 + cos u ^ 2) := fun u => by ring
  rw [e3, sin_sq_add_cos_sq] at hfeas hsup
  linarith

end IdealPrime
