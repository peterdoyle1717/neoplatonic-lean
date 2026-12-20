import IdealPrime.Phase

/-!
# The cap in the plane: support and the seven-tenths front bound

Second proof, package R (Sol nw2940 §2). A head's cap, in the chart at the head with its tail at `0` and its long
side along the positive axis, ends at `V = h + ∑ ℓ k e^{i t k}` with `h ≥ 5/2`, `∑ ℓ k = r = 3 − h` and directions
`t k ∈ [0, τ]`, `τ` the cap's turning.

`cap_support` (the support reduction): if `z` is such that `t ↦ Re(z̄ e^{it})` decreases on `[0, τ]` (stated as
`Re z sin m − Im z cos m ≥ 0` on `[0, τ]`), then `|z + (U − r e^{iτ})| ≥ |z|`, so moving every tail direction to
`τ` brings the endpoint nearer to a point. `seven_tenths`: a front point `b e^{ix}` with `2/3 < b ≤ 1`,
`x ≤ π` and `|V − b e^{ix}| ≤ 2` has `x ≤ 7τ/10`.
-/

namespace IdealPrime

open Finset Real
open scoped Real

/-- `sin (a u) ≥ a sin u` for `a ∈ [0, 1]`, `u ∈ [0, π]` (concavity). -/
theorem mul_sin_le_sin_mul {a u : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hu0 : 0 ≤ u) (huπ : u ≤ π) :
    a * sin u ≤ sin (a * u) := by
  have := strictConcaveOn_sin_Icc.concaveOn.2 (x := u) (y := 0) ⟨hu0, huπ⟩ ⟨le_rfl, pi_pos.le⟩ ha0
    (by linarith : 0 ≤ 1 - a) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, sin_zero] at this
  exact this

/-- The support step at one direction: if `Re z sin m − Im z cos m ≥ 0` on `[0, τ]`, then
`Re(z̄ e^{iτ}) ≤ Re(z̄ e^{it})` for `t ∈ [0, τ]`. -/
theorem support_point {zr zi t τ : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hτ : τ ≤ 2 * π)
    (hsupp : ∀ m, 0 ≤ m → m ≤ τ → 0 ≤ zr * sin m - zi * cos m) :
    zr * cos τ + zi * sin τ ≤ zr * cos t + zi * sin t := by
  set m := (t + τ) / 2
  set d := (τ - t) / 2
  have e1 : t = m - d := by simp only [m, d]; ring
  have e2 : τ = m + d := by simp only [m, d]; ring
  have hd : 0 ≤ sin d := sin_nonneg_of_nonneg_of_le_pi (by simp only [d]; linarith) (by simp only [d]; linarith)
  have hs := hsupp m (by simp only [m]; linarith) (by simp only [m]; linarith)
  have key : zr * cos t + zi * sin t - (zr * cos τ + zi * sin τ) =
      2 * sin d * (zr * sin m - zi * cos m) := by
    rw [e1, e2, cos_sub, cos_add, sin_sub, sin_add]; ring
  nlinarith [mul_nonneg hd hs]

/-- **The support reduction.** With `U = ∑ ℓ k e^{i t k}` and `V_* − P = z`, the point `V − P = z + (U − r e^{iτ})`
is at least as far from `0` as `z`. -/
theorem cap_support {n : ℕ} {ℓ t : ℕ → ℝ} {r τ zr zi : ℝ} (hℓ : ∀ k ∈ range n, 0 ≤ ℓ k)
    (hsum : ∑ k ∈ range n, ℓ k = r) (ht : ∀ k ∈ range n, 0 ≤ t k ∧ t k ≤ τ) (hτ : τ ≤ 2 * π)
    (hsupp : ∀ m, 0 ≤ m → m ≤ τ → 0 ≤ zr * sin m - zi * cos m) :
    zr ^ 2 + zi ^ 2 ≤ (zr + (∑ k ∈ range n, ℓ k * cos (t k) - r * cos τ)) ^ 2 +
      (zi + (∑ k ∈ range n, ℓ k * sin (t k) - r * sin τ)) ^ 2 := by
  have hcross : 0 ≤ zr * (∑ k ∈ range n, ℓ k * cos (t k) - r * cos τ) +
      zi * (∑ k ∈ range n, ℓ k * sin (t k) - r * sin τ) := by
    have e : zr * (∑ k ∈ range n, ℓ k * cos (t k) - r * cos τ) +
        zi * (∑ k ∈ range n, ℓ k * sin (t k) - r * sin τ) =
        ∑ k ∈ range n, ℓ k * ((zr * cos (t k) + zi * sin (t k)) - (zr * cos τ + zi * sin τ)) := by
      have ek : ∀ k, ℓ k * ((zr * cos (t k) + zi * sin (t k)) - (zr * cos τ + zi * sin τ)) =
          zr * (ℓ k * cos (t k)) + zi * (ℓ k * sin (t k)) - (zr * cos τ + zi * sin τ) * ℓ k :=
        fun k => by ring
      rw [sum_congr rfl (fun k _ => ek k), sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hsum]
      ring
    rw [e]
    exact sum_nonneg fun k hk => mul_nonneg (hℓ k hk)
      (by linarith [support_point (ht k hk).1 (ht k hk).2 hτ hsupp])
  nlinarith [sq_nonneg (∑ k ∈ range n, ℓ k * cos (t k) - r * cos τ),
    sq_nonneg (∑ k ∈ range n, ℓ k * sin (t k) - r * sin τ)]

/-- The tail is no longer than its length: `|∑ ℓ k e^{i t k}|² ≤ (∑ ℓ k)²`. -/
theorem tail_norm_le {n : ℕ} {ℓ t : ℕ → ℝ} (hℓ : ∀ k ∈ range n, 0 ≤ ℓ k) :
    (∑ k ∈ range n, ℓ k * cos (t k)) ^ 2 + (∑ k ∈ range n, ℓ k * sin (t k)) ^ 2 ≤
      (∑ k ∈ range n, ℓ k) ^ 2 := by
  set U : ℂ := ∑ k ∈ range n, (ℓ k : ℂ) * ⟨cos (t k), sin (t k)⟩
  have hre : U.re = ∑ k ∈ range n, ℓ k * cos (t k) := by simp [U, Complex.re_sum]
  have him : U.im = ∑ k ∈ range n, ℓ k * sin (t k) := by simp [U, Complex.im_sum]
  have hn : ‖U‖ ≤ ∑ k ∈ range n, ℓ k := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hℓ k hk)]
    have : ‖(⟨cos (t k), sin (t k)⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
      simp only; nlinarith [sin_sq_add_cos_sq (t k)]
    rw [this, mul_one]
  have h2 : U.re ^ 2 + U.im ^ 2 = ‖U‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← hre, ← him, h2]
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2

/-- A point in the open right half-plane with `0 ≤ Im ≤ c Re` has `arg ≤ c`. -/
theorem arg_le_of_im_le {V : ℂ} {c : ℝ} (hre : 0 < V.re) (him : 0 ≤ V.im) (hc : V.im ≤ c * V.re) :
    Complex.arg V ≤ c := by
  have h0 : 0 ≤ Complex.arg V := Complex.arg_nonneg_iff.2 him
  have h1 : Complex.arg V < π / 2 := by
    rcases (Complex.arg_le_pi_div_two_iff.2 (Or.inl hre.le)).lt_or_eq with h | h
    · exact h
    · exfalso
      have := Complex.norm_mul_cos_arg V
      rw [h, cos_pi_div_two, mul_zero] at this
      linarith
  have ht := le_tan h0 h1
  rw [Complex.tan_arg] at ht
  exact ht.trans ((div_le_iff₀ hre).2 hc)

/-- Moving the test direction away from `arg V` (within `π`) moves `e^{ix}` away from `V`. -/
theorem dot_anti {V : ℂ} {a x : ℝ} (ha : Complex.arg V ≤ a) (hax : a ≤ x) (hx : x ≤ Complex.arg V + π) :
    V.re * cos x + V.im * sin x ≤ V.re * cos a + V.im * sin a := by
  have hc := Complex.norm_mul_cos_arg V
  have hs := Complex.norm_mul_sin_arg V
  set ψ := Complex.arg V
  have e : ∀ u, V.re * cos u + V.im * sin u = ‖V‖ * cos (u - ψ) := fun u => by
    rw [← hc, ← hs, cos_sub]; ring
  rw [e, e]
  exact mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith))
    (norm_nonneg _)

/-- `cos (2a) = 1 − 2 sin² a`. -/
theorem cos_eq_one_sub_two_sin_sq (a : ℝ) : cos (2 * a) = 1 - 2 * sin a ^ 2 := by
  rw [cos_two_mul]; nlinarith [sin_sq_add_cos_sq a]

/-- Facts about the cap endpoint: `Re V ≥ h + r cos τ`, `0 ≤ Im V ≤ r τ`, `|V − h| ≤ r`. -/
theorem cap_facts {n : ℕ} {ℓ t : ℕ → ℝ} {h r τ : ℝ} {V : ℂ} (hℓ : ∀ k ∈ range n, 0 ≤ ℓ k)
    (hsum : ∑ k ∈ range n, ℓ k = r) (ht : ∀ k ∈ range n, 0 ≤ t k ∧ t k ≤ τ) (hτπ : τ ≤ π)
    (hre : V.re = h + ∑ k ∈ range n, ℓ k * cos (t k)) (him : V.im = ∑ k ∈ range n, ℓ k * sin (t k)) :
    h + r * cos τ ≤ V.re ∧ 0 ≤ V.im ∧ V.im ≤ r * τ ∧ (V.re - h) ^ 2 + V.im ^ 2 ≤ r ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hre, ← hsum, sum_mul]
    have := sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (cos_le_cos_of_nonneg_of_le_pi (ht k hk).1 hτπ (ht k hk).2) (hℓ k hk)
    linarith
  · rw [him]
    exact sum_nonneg fun k hk => mul_nonneg (hℓ k hk) (sin_nonneg_of_nonneg_of_le_pi (ht k hk).1 (by linarith [(ht k hk).2]))
  · rw [him, ← hsum, sum_mul]
    exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      ((sin_le (ht k hk).1).trans (ht k hk).2) (hℓ k hk)
  · have := tail_norm_le (t := t) hℓ
    rw [hsum] at this
    rw [hre, him]; ring_nf; ring_nf at this; linarith

/-- The algebraic core of the seven-tenths excess: with `c = 1 − 2u²`, `C = 1 − 2v²`, `cC + sS = 1 − 2w²`,
`v ≥ 7u/10`, `w ≥ 3u/10`, `u > 0`, the point `h + (3 − h)e^{iτ} − e^{i x0}` is farther than `2` from `0`. -/
theorem excess_core {h s S u v w : ℝ} (hh : 5 / 2 ≤ h) (hcs : s ^ 2 + (1 - 2 * u ^ 2) ^ 2 = 1)
    (hCS : S ^ 2 + (1 - 2 * v ^ 2) ^ 2 = 1) (hD : (1 - 2 * u ^ 2) * (1 - 2 * v ^ 2) + s * S = 1 - 2 * w ^ 2)
    (hv : 7 / 10 * u ≤ v) (hw : 3 / 10 * u ≤ w) (hu : 0 < u) (hDC : 1 - 2 * v ^ 2 ≤ 1 - 2 * w ^ 2) :
    4 < (h + (3 - h) * (1 - 2 * u ^ 2) - (1 - 2 * v ^ 2)) ^ 2 + ((3 - h) * s - S) ^ 2 := by
  have key : (h + (3 - h) * (1 - 2 * u ^ 2) - (1 - 2 * v ^ 2)) ^ 2 + ((3 - h) * s - S) ^ 2 =
      4 + (10 * v ^ 2 + 2 * w ^ 2 - 5 * u ^ 2) +
        2 * (h - 5 / 2) * (2 * u ^ 2 * (h - 1 / 2) + ((1 - 2 * w ^ 2) - (1 - 2 * v ^ 2))) := by
    linear_combination (3 - h) ^ 2 * hcs + hCS - 2 * (3 - h) * hD
  rw [key]
  have h1 : 0 ≤ 2 * (h - 5 / 2) * (2 * u ^ 2 * (h - 1 / 2) + ((1 - 2 * w ^ 2) - (1 - 2 * v ^ 2))) := by
    have : 0 ≤ 2 * u ^ 2 * (h - 1 / 2) := by have := sq_nonneg u; nlinarith
    exact mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (by linarith : 0 ≤ v - 7 / 10 * u) (by linarith : 0 ≤ v + 7 / 10 * u),
    mul_nonneg (by linarith : 0 ≤ w - 3 / 10 * u) (by linarith : 0 ≤ w + 3 / 10 * u), mul_pos hu hu]

/-- The seven-tenths excess: for `5/2 ≤ h ≤ 3` and `0 < τ < 2π/3`, `|h + (3 − h)e^{iτ} − e^{7iτ/10}| > 2`. -/
theorem seven_excess {h τ : ℝ} (hh : 5 / 2 ≤ h) (hτ : 0 < τ) (hτ2 : τ < 2 * π / 3) :
    4 < (h + (3 - h) * cos τ - cos (7 / 10 * τ)) ^ 2 + ((3 - h) * sin τ - sin (7 / 10 * τ)) ^ 2 := by
  have hτπ : τ ≤ π := by linarith [pi_pos]
  have hc : cos τ = 1 - 2 * sin (τ / 2) ^ 2 := by rw [← cos_eq_one_sub_two_sin_sq]; congr 1; ring
  have hC : cos (7 / 10 * τ) = 1 - 2 * sin (7 / 20 * τ) ^ 2 := by
    rw [← cos_eq_one_sub_two_sin_sq]; congr 1; ring
  have hD : cos τ * cos (7 / 10 * τ) + sin τ * sin (7 / 10 * τ) = 1 - 2 * sin (3 / 20 * τ) ^ 2 := by
    rw [← cos_sub, ← cos_eq_one_sub_two_sin_sq]; congr 1; ring
  have hDC : cos (7 / 10 * τ) ≤ cos (3 / 10 * τ) :=
    cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hD' : cos (3 / 10 * τ) = 1 - 2 * sin (3 / 20 * τ) ^ 2 := by rw [← cos_eq_one_sub_two_sin_sq]; congr 1; ring
  have hv := mul_sin_le_sin_mul (a := 7 / 10) (u := τ / 2) (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hw := mul_sin_le_sin_mul (a := 3 / 10) (u := τ / 2) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rw [show 7 / 10 * (τ / 2) = 7 / 20 * τ by ring] at hv
  rw [show 3 / 10 * (τ / 2) = 3 / 20 * τ by ring] at hw
  have hu : 0 < sin (τ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcs := sin_sq_add_cos_sq τ
  have hCS := sin_sq_add_cos_sq (7 / 10 * τ)
  rw [hc, hC] at hD
  rw [hc] at hcs ⊢
  rw [hC] at hCS ⊢
  rw [hC, hD'] at hDC
  exact excess_core hh hcs hCS hD hv hw hu hDC

/-- Seven-tenths, the large span `τ ≥ 2π/3`: `cos x ≥ b/5 > cos (7π/15)`. -/
theorem seven_large {h r b x : ℝ} {V : ℂ} (hh : 5 / 2 ≤ h) (hr : r = 3 - h) (hr0 : 0 ≤ r) (hb : 2 / 3 < b)
    (hb1 : b ≤ 1) (hx : x ≤ π) (hB : (V.re - h) ^ 2 + V.im ^ 2 ≤ r ^ 2)
    (hfeas : (V.re - b * cos x) ^ 2 + (V.im - b * sin x) ^ 2 ≤ 4) : x < 7 * π / 15 := by
  have hsc := sin_sq_add_cos_sq x
  set A : ℂ := ⟨V.re - b * cos x, V.im - b * sin x⟩
  set B : ℂ := ⟨V.re - h, V.im⟩
  have hA : ‖A‖ ≤ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]; simp only [A]; nlinarith
  have hBn : ‖B‖ ≤ r := by
    rw [← sq_le_sq₀ (norm_nonneg _) hr0, Complex.sq_norm, Complex.normSq_apply]; simp only [B]; nlinarith
  have hAB := norm_sub_le A B
  have hAB2 : ‖A - B‖ ^ 2 ≤ (2 + r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hAB2
  simp only [A, B, Complex.sub_re, Complex.sub_im] at hAB2
  have h1 : 2 * h * b * cos x ≥ 10 * h - 25 + b ^ 2 := by rw [hr] at hAB2; nlinarith
  have h2 : 10 * h - 25 + b ^ 2 ≥ 2 * h * b * (b / 5) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ h - 5 / 2) (by nlinarith : 0 ≤ 10 - 2 * b ^ 2 / 5)]
  have hcos : 2 / 15 < cos x := by
    have hhb : 0 < 2 * h * b := by positivity
    nlinarith
  have h715 : cos (7 * π / 15) < 2 / 15 := by
    rw [show 7 * π / 15 = π / 2 - π / 30 by ring, cos_pi_div_two_sub]
    have := sin_lt (show 0 < π / 30 by positivity)
    linarith [pi_le_four]
  by_contra hc
  push Not at hc
  have := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hc
  linarith

/-- The support condition for a point `z` with `Re z ≥ 1`, `−1 ≤ Im z ≤ 0`, at a direction `m` with `sin m ≥ 0`,
`cos m ≥ −1/2`. -/
theorem supp_check {zr zi m : ℝ} (hzr : 1 ≤ zr) (hzi : zi ≤ 0) (hzi1 : -1 ≤ zi) (hsm : 0 ≤ sin m)
    (hcm : -1 / 2 ≤ cos m) : 0 ≤ zr * sin m - zi * cos m := by
  rcases le_or_gt 0 (cos m) with hc | hc
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ zr) hsm, mul_nonneg (by linarith : (0:ℝ) ≤ -zi) hc]
  · have hs2 : 1 / 2 ≤ sin m := by nlinarith [sin_sq_add_cos_sq m]
    nlinarith [mul_le_mul hzr hs2 (by norm_num) (by linarith),
      mul_le_mul (by linarith : -zi ≤ 1) (by linarith : -cos m ≤ 1 / 2) (by linarith) (by norm_num)]

/-- **Seven-tenths** (Sol nw2940 §2): a front point `b e^{ix}` with `2/3 < b ≤ 1`, `0 ≤ x < π/2` within `2` of the
cap endpoint has `x ≤ 7τ/10` (Sol's `x < π/2` is not needed: `x ≤ π`, the front point being on the polygon's
side of the long side). -/
theorem seven_tenths {n : ℕ} {ℓ t : ℕ → ℝ} {h τ b x : ℝ} {V : ℂ} (hh : 5 / 2 ≤ h)
    (hℓ : ∀ k ∈ range n, 0 ≤ ℓ k) (hsum : ∑ k ∈ range n, ℓ k = 3 - h)
    (ht : ∀ k ∈ range n, 0 ≤ t k ∧ t k ≤ τ) (hτ0 : 0 ≤ τ)
    (hre : V.re = h + ∑ k ∈ range n, ℓ k * cos (t k)) (him : V.im = ∑ k ∈ range n, ℓ k * sin (t k))
    (hb : 2 / 3 < b) (hb1 : b ≤ 1) (hx : x ≤ π)
    (hfeas : (V.re - b * cos x) ^ 2 + (V.im - b * sin x) ^ 2 ≤ 4) : x ≤ 7 / 10 * τ := by
  have hr0 : 0 ≤ 3 - h := hsum ▸ sum_nonneg hℓ
  have hsc := sin_sq_add_cos_sq x
  by_cases hbig : 2 * π / 3 ≤ τ
  · have hB : (V.re - h) ^ 2 + V.im ^ 2 ≤ (3 - h) ^ 2 := by
      have := tail_norm_le (t := t) hℓ
      rw [hsum] at this
      rw [hre, him]; ring_nf; ring_nf at this; linarith
    have := seven_large hh rfl hr0 hb hb1 hx hB hfeas
    linarith
  push Not at hbig
  have hτπ : τ ≤ π := by linarith [pi_pos]
  obtain ⟨hre1, him0, him1, -⟩ := cap_facts hℓ hsum ht hτπ hre him
  have hcτ : -1 / 2 ≤ cos τ := by
    have := cos_le_cos_of_nonneg_of_le_pi hτ0 (by linarith [pi_pos]) hbig.le
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at this
    linarith
  have hr12 : 3 - h ≤ 1 / 2 := by linarith
  have hReV : 9 / 4 ≤ V.re := by nlinarith
  rcases hτ0.lt_or_eq with hτ | hτ
  swap
  · -- `τ = 0`: the cap is the straight segment to `3`
    have hzero : ∀ k ∈ range n, t k = 0 := fun k hk => le_antisymm (by linarith [(ht k hk).2]) (ht k hk).1
    have hV1 : V.re = 3 := by
      rw [hre, sum_congr rfl (fun k hk => by rw [hzero k hk, cos_zero, mul_one]), hsum]; ring
    have hV2 : V.im = 0 := by
      rw [him, sum_congr rfl (fun k hk => by rw [hzero k hk, sin_zero, mul_zero])]; simp
    rw [hV1, hV2] at hfeas
    rw [← hτ, mul_zero]
    by_contra hpos
    push Not at hpos
    have hx1 : cos x < cos 0 := cos_lt_cos_of_nonneg_of_le_pi le_rfl hx hpos
    rw [cos_zero] at hx1
    nlinarith [mul_lt_mul_of_pos_left hx1 (by linarith : (0:ℝ) < b), mul_nonneg (by linarith : 0 ≤ 1 - b)
      (by linarith : 0 ≤ 5 - b)]
  by_contra hcon
  push Not at hcon
  -- the feasible front direction has projection `P ≥ 1`, so `|V − e^{ix}|² ≤ 4`
  have hfe : V.re ^ 2 + V.im ^ 2 - 2 * b * (V.re * cos x + V.im * sin x) + b ^ 2 ≤ 4 := by nlinarith
  have hP : 1 ≤ V.re * cos x + V.im * sin x := by nlinarith
  have hQ1 : V.re ^ 2 + V.im ^ 2 - 2 * (V.re * cos x + V.im * sin x) + 1 ≤ 4 := by nlinarith
  -- `arg V ≤ 2τ/9 ≤ 7τ/10`, so the test direction may be lowered to `7τ/10`
  have harg : Complex.arg V ≤ 7 / 10 * τ :=
    (arg_le_of_im_le (by linarith) him0 (by nlinarith : V.im ≤ 2 / 9 * τ * V.re)).trans (by linarith)
  have hdot := dot_anti harg hcon.le (by linarith [Complex.arg_nonneg_iff.2 him0, pi_pos])
  -- the support reduction at `z = h + r e^{iτ} − e^{7iτ/10}`
  have hsin7 : 7 / 10 * sin τ ≤ sin (7 / 10 * τ) := mul_sin_le_sin_mul (by norm_num) (by norm_num) hτ0 hτπ
  have hsτ : 0 ≤ sin τ := sin_nonneg_of_nonneg_of_le_pi hτ0 hτπ
  have hzre : 1 ≤ h + (3 - h) * cos τ - cos (7 / 10 * τ) := by
    have := mul_nonneg hr0 (by linarith : 0 ≤ cos τ + 1 / 2)
    linarith [cos_le_one (7 / 10 * τ)]
  have hzim : (3 - h) * sin τ - sin (7 / 10 * τ) ≤ 0 := by
    have := mul_le_mul_of_nonneg_right (by linarith : 3 - h ≤ 7 / 10) hsτ
    linarith
  have hzim1 : -1 ≤ (3 - h) * sin τ - sin (7 / 10 * τ) := by
    have := mul_nonneg hr0 hsτ
    linarith [sin_le_one (7 / 10 * τ)]
  have hsupp : ∀ m, 0 ≤ m → m ≤ τ → 0 ≤ (h + (3 - h) * cos τ - cos (7 / 10 * τ)) * sin m -
      ((3 - h) * sin τ - sin (7 / 10 * τ)) * cos m := by
    intro m hm0 hm
    have hsm : 0 ≤ sin m := sin_nonneg_of_nonneg_of_le_pi hm0 (by linarith)
    have hcm : -1 / 2 ≤ cos m := by
      have := cos_le_cos_of_nonneg_of_le_pi hm0 (by linarith [pi_pos]) (hm.trans hbig.le)
      rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at this
      linarith
    exact supp_check hzre hzim hzim1 hsm hcm
  have hsup := cap_support hℓ hsum ht (by linarith [pi_pos]) hsupp
  have hex := seven_excess hh hτ hbig
  have e1 : h + (3 - h) * cos τ - cos (7 / 10 * τ) + (∑ k ∈ range n, ℓ k * cos (t k) - (3 - h) * cos τ) =
      V.re - cos (7 / 10 * τ) := by rw [hre]; ring
  have e2 : (3 - h) * sin τ - sin (7 / 10 * τ) + (∑ k ∈ range n, ℓ k * sin (t k) - (3 - h) * sin τ) =
      V.im - sin (7 / 10 * τ) := by rw [him]; ring
  rw [e1, e2] at hsup
  have hsc7 := sin_sq_add_cos_sq (7 / 10 * τ)
  have e3 : (V.re - cos (7 / 10 * τ)) ^ 2 + (V.im - sin (7 / 10 * τ)) ^ 2 = V.re ^ 2 + V.im ^ 2 -
      2 * (V.re * cos (7 / 10 * τ) + V.im * sin (7 / 10 * τ)) + (sin (7 / 10 * τ) ^ 2 + cos (7 / 10 * τ) ^ 2) := by
    ring
  linarith

end IdealPrime
