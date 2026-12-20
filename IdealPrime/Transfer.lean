import IdealPrime.CapFront

/-!
# The chord transfer

Second proof, package R (nw2930 §B, Sol nw2940 §3; nw3000 input 4). In the cap frame of a head (tail `Y = 0`, long
side along the positive real axis, cap endpoint `V`, cap turning `τ`, remaining cap length `r = 3 − h`), the
complementary arc runs back from `V` to `Y` through two retained marks `M`, `W`. Read from `Y`, the chain is
`V = b e^{ix} + ℓ e^{iβ_m} + a e^{iβ_b}`: the front chord `YW` of length `b` at the shortcut angle `x`, the middle
chord, and the back chord `MV` in direction `β_b`. Then
`τ − β_b ≥ c x + (1 − (1 + c) r / 3) τ` with `c = (2/π) arcsin (b/2)` (`chord_transfer`). The angle `τ − β_b` is the
angle at `V` between the cap's last side and the back chord, so it bounds the physical angle there from below.

Ingredients: `arcsin (k sin t)` is concave on `[0, π/2]` (`arcsin_sin_ge`); the back angle of a three-chord chain
of total length `≥ 2` (`chain_back`); the strengthened phase bound `(ℓ₀ + W) arg V ≤ ∑ w φ` (`phase_strong`).
-/

namespace IdealPrime

open Finset Real Set
open scoped Real

/-- On `[0, π/2]`, `t ↦ arcsin (k sin t)` lies above its chord: `(2/π) arcsin k · t ≤ arcsin (k sin t)`. -/
theorem arcsin_sin_ge {k t : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (ht0 : 0 ≤ t) (ht : t ≤ π / 2) :
    2 / π * arcsin k * t ≤ arcsin (k * sin t) := by
  set f : ℝ → ℝ := fun t => arcsin (k * sin t) with hf
  have hne : ∀ s, k * sin s ≠ -1 ∧ k * sin s ≠ 1 := fun s => by
    have h1 := abs_sin_le_one s
    have h2 : |k * sin s| < 1 := by
      rw [abs_mul, abs_of_nonneg hk0]
      calc k * |sin s| ≤ k * 1 := mul_le_mul_of_nonneg_left h1 hk0
        _ < 1 := by linarith
    constructor <;> intro h <;> rw [h] at h2 <;> norm_num at h2
  have hd : ∀ s, HasDerivAt f (1 / √(1 - (k * sin s) ^ 2) * (k * cos s)) s := fun s =>
    by
      have h := (hasDerivAt_arcsin (x := k * sin s) (hne s).1 (hne s).2).comp s ((hasDerivAt_sin s).const_mul k)
      exact h
  have hconc : ConcaveOn ℝ (Icc 0 (π / 2)) f := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
      ?_
    rw [interior_Icc]
    intro s1 hs1 s2 hs2 hle
    rw [(hd s1).deriv, (hd s2).deriv]
    have hc1 : 0 ≤ cos s1 := cos_nonneg_of_mem_Icc ⟨by linarith [hs1.1, pi_pos], hs1.2.le⟩
    have hc2 : 0 ≤ cos s2 := cos_nonneg_of_mem_Icc ⟨by linarith [hs2.1, pi_pos], hs2.2.le⟩
    have hcc : cos s2 ≤ cos s1 := cos_le_cos_of_nonneg_of_le_pi hs1.1.le (by linarith [hs2.2, pi_pos]) hle
    have hB : ∀ s, 0 < 1 - (k * sin s) ^ 2 := fun s => by
      have := abs_sin_le_one s
      have : (k * sin s) ^ 2 ≤ k ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg k) (sin_sq_le_one s)
      nlinarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
      div_le_div_iff₀ (Real.sqrt_pos.2 (hB s2)) (Real.sqrt_pos.2 (hB s1))]
    have hA1 : 0 ≤ k * cos s1 := mul_nonneg hk0 hc1
    have hA2 : 0 ≤ k * cos s2 := mul_nonneg hk0 hc2
    rw [← Real.sqrt_sq hA1, ← Real.sqrt_sq hA2, ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    have e1 := sin_sq_add_cos_sq s1
    have e2 := sin_sq_add_cos_sq s2
    have hsq : cos s2 ^ 2 ≤ cos s1 ^ 2 := pow_le_pow_left₀ hc2 hcc 2
    have hk2 : k ^ 2 ≤ 1 := by nlinarith
    have : (k * cos s2) ^ 2 * (1 - (k * sin s1) ^ 2) - (k * cos s1) ^ 2 * (1 - (k * sin s2) ^ 2) =
        k ^ 2 * (1 - k ^ 2) * (cos s2 ^ 2 - cos s1 ^ 2) := by
      have : sin s1 ^ 2 = 1 - cos s1 ^ 2 := by linarith
      have : sin s2 ^ 2 = 1 - cos s2 ^ 2 := by linarith
      simp only [mul_pow, *]; ring
    nlinarith [mul_nonneg (sq_nonneg k) (by linarith : (0:ℝ) ≤ 1 - k ^ 2)]
  have hpi := pi_pos
  have hmem0 : (0:ℝ) ∈ Icc 0 (π / 2) := ⟨le_rfl, by linarith⟩
  have hmem1 : π / 2 ∈ Icc 0 (π / 2) := ⟨by linarith, le_rfl⟩
  have := hconc.2 hmem0 hmem1 (show (0:ℝ) ≤ 1 - 2 / π * t by
      rw [sub_nonneg, div_mul_eq_mul_div, div_le_one hpi]; linarith)
    (show (0:ℝ) ≤ 2 / π * t by positivity) (by ring)
  have e : (1 - 2 / π * t) * (0:ℝ) + 2 / π * t * (π / 2) = t := by field_simp; ring
  simp only [smul_eq_mul] at this
  rw [e] at this
  simp only [hf, sin_zero, mul_zero, arcsin_zero, sin_pi_div_two, mul_one] at this
  linarith

/-- `cos x > 0` and `|x| < 3π/2` give `|x| < π/2`. -/
theorem lt_pi_div_two_of_cos_pos {x : ℝ} (hc : 0 < cos x) (hlo : -(3 * π / 2) < x) (hhi : x < 3 * π / 2) :
    -(π / 2) < x ∧ x < π / 2 := by
  constructor
  · by_contra h
    push Not at h
    have := cos_nonpos_of_pi_div_two_le_of_le (x := -x) (by linarith) (by linarith)
    rw [cos_neg] at this; linarith
  · by_contra h
    push Not at h
    have := cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
    linarith

/-- **The back angle of a chord chain** (nw2930 §B1). A chain `b e^{i u_f} + ℓ e^{i u_m} + a e^{i u_b} = D` (real)
with `0 < b ≤ 1`, `ℓ, a ∈ [0, 1]`, `D ≥ 2`, directions `u_b ≤ u_m ≤ u_f` in `(−3π/2, 3π/2)`, has
`(2/π) arcsin (b/2) · u_f ≤ −u_b`. -/
theorem chain_back {a ℓ b D uf um ub : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hl : 0 ≤ ℓ)
    (hl1 : ℓ ≤ 1) (hD : 2 ≤ D) (hc : b * cos uf + ℓ * cos um + a * cos ub = D)
    (hs : b * sin uf + ℓ * sin um + a * sin ub = 0) (h1 : ub ≤ um) (h2 : um ≤ uf) (hlo : -(3 * π / 2) < ub)
    (hhi : uf < 3 * π / 2) : 2 / π * arcsin (b / 2) * uf ≤ -ub := by
  have hpi := pi_pos
  -- the front direction has positive cosine
  have hcf : 0 < cos uf := by
    by_contra hneg
    push Not at hneg
    have hm1 : ℓ * cos um ≤ ℓ := mul_le_of_le_one_right hl (cos_le_one um)
    have hb1' : a * cos ub ≤ a := mul_le_of_le_one_right ha (cos_le_one ub)
    have hbf : b * cos uf ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb0.le hneg
    have hl1' : ℓ = 1 := by linarith
    have ha1' : a = 1 := by linarith
    subst hl1' ha1'
    have hcm : cos um = 1 := by linarith
    have hcb : cos ub = 1 := by linarith
    have hcf0 : cos uf = 0 := by
      have : b * cos uf = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have hsm : sin um = 0 := by
      have := sin_sq_add_cos_sq um
      rw [hcm] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have hsb : sin ub = 0 := by
      have := sin_sq_add_cos_sq ub
      rw [hcb] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have hsf : sin uf = 0 := by
      rw [hsm, hsb] at hs
      rcases mul_eq_zero.1 (by linarith : b * sin uf = 0) with h | h
      · linarith
      · exact h
    have := sin_sq_add_cos_sq uf
    rw [hsf, hcf0] at this; norm_num at this
  obtain ⟨hf1, hf2⟩ := lt_pi_div_two_of_cos_pos hcf (by linarith) hhi
  have hc0 : 0 ≤ 2 / π * arcsin (b / 2) := by
    have := arcsin_nonneg.2 (by linarith : (0:ℝ) ≤ b / 2)
    positivity
  have hc1 : 2 / π * arcsin (b / 2) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hpi]; linarith [arcsin_le_pi_div_two (b / 2)]
  rcases le_or_gt ub (-(π / 2)) with hb | hb
  · -- a back direction at least a right angle down
    rcases le_or_gt 0 uf with hu | hu
    · have := mul_le_of_le_one_left hu hc1
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos hc0 hu.le
      linarith
  have hm1 : -(π / 2) < um := by linarith
  have hm2 : um < π / 2 := by linarith
  have sbm : sin ub ≤ sin um := sin_le_sin_of_le_of_le_pi_div_two hb.le hm2.le h1
  have smf : sin um ≤ sin uf := sin_le_sin_of_le_of_le_pi_div_two hm1.le hf2.le h2
  have huf : 0 ≤ uf := by
    by_contra hneg
    push Not at hneg
    have hsn := sin_neg_of_neg_of_neg_pi_lt hneg (by linarith)
    have := mul_le_mul_of_nonneg_left smf hl
    have := mul_le_mul_of_nonneg_left (sbm.trans smf) ha
    have := mul_neg_of_pos_of_neg hb0 hsn
    have := mul_nonpos_of_nonneg_of_nonpos hl hsn.le
    have := mul_nonpos_of_nonneg_of_nonpos ha hsn.le
    linarith
  have hub : ub ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hsp := sin_pos_of_pos_of_lt_pi hpos (by linarith)
    have := mul_le_mul_of_nonneg_left sbm hl
    have := mul_le_mul_of_nonneg_left (sbm.trans smf) hb0.le
    have := mul_pos hb0 hsp
    have := mul_nonneg hl hsp.le
    have := mul_nonneg ha hsp.le
    linarith
  have hsb0 : sin ub ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le hub (by linarith)
  have hkey : b / 2 * sin uf ≤ sin (-ub) := by
    rw [sin_neg]
    have := mul_le_mul_of_nonneg_left sbm hl
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℝ) ≤ 2 - a - ℓ) hsb0
    linarith
  have hsf : 0 ≤ sin uf := sin_nonneg_of_nonneg_of_le_pi huf (by linarith)
  have harc : arcsin (b / 2 * sin uf) ≤ -ub :=
    (arcsin_le_iff_le_sin ⟨by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ b / 2) hsf],
      by linarith [mul_le_mul_of_nonneg_left (sin_le_one uf) (by linarith : (0:ℝ) ≤ b / 2)]⟩
      ⟨by linarith, by linarith⟩).2 hkey
  have := arcsin_sin_ge (k := b / 2) (by linarith) (by linarith) huf hf2.le
  linarith

/-- **The strengthened phase bound.** Under the hypotheses of `phase_le`, `(ℓ₀ + W) arg V ≤ ∑ w k φ k`. -/
theorem phase_strong {n : ℕ} {ℓ₀ : ℝ} {w φ : ℕ → ℝ} {V : ℂ} (hw : ∀ k ∈ range n, 0 ≤ w k)
    (hφ : ∀ k ∈ range n, 0 ≤ φ k ∧ φ k ≤ 2 * π) (hℓ : ∑ k ∈ range n, w k ≤ ℓ₀)
    (hre : V.re = ℓ₀ + ∑ k ∈ range n, w k * cos (φ k)) (him : V.im = ∑ k ∈ range n, w k * sin (φ k))
    (hV : V ≠ 0) (hV0 : 0 ≤ V.im) :
    (ℓ₀ + ∑ k ∈ range n, w k) * Complex.arg V ≤ ∑ k ∈ range n, w k * φ k := by
  set W := ∑ k ∈ range n, w k with hW
  set ω := Complex.arg V with hωdef
  have hω0 : 0 ≤ ω := Complex.arg_nonneg_iff.2 hV0
  have hpos : ∀ k ∈ range n, 0 ≤ w k * (1 + cos (φ k)) := fun k hk =>
    mul_nonneg (hw k hk) (by linarith [neg_one_le_cos (φ k)])
  have hre0 : 0 ≤ V.re := by
    have := sum_nonneg hpos
    simp only [mul_add, mul_one, sum_add_distrib] at this
    linarith
  have hc := Complex.norm_mul_cos_arg V
  have hs := Complex.norm_mul_sin_arg V
  -- `ω < π/2`: otherwise `Re V = 0`, forcing `V = 0`
  have hωπ : ω < π / 2 := by
    refine lt_of_le_of_ne (Complex.arg_le_pi_div_two_iff.2 (Or.inl hre0)) fun heq => hV ?_
    have hr : V.re = 0 := by rw [← hc, ← hωdef, heq, cos_pi_div_two, mul_zero]
    have hsum : ∑ k ∈ range n, w k * (1 + cos (φ k)) = 0 := by
      have := sum_nonneg hpos
      simp only [mul_add, mul_one, sum_add_distrib] at this ⊢
      linarith
    have hterm := (sum_eq_zero_iff_of_nonneg hpos).1 hsum
    have hi : V.im = 0 := by
      rw [him]
      refine sum_eq_zero fun k hk => ?_
      rcases mul_eq_zero.1 (hterm k hk) with h | h
      · rw [h, zero_mul]
      · have : sin (φ k) ^ 2 = 0 := by nlinarith [sin_sq_add_cos_sq (φ k)]
        rw [pow_eq_zero_iff two_ne_zero |>.1 this, mul_zero]
    exact Complex.ext hr hi
  have hcω : 0 < cos ω := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hωπ⟩
  have hsum : ∑ k ∈ range n, w k * sin (φ k - ω) = ℓ₀ * sin ω := by
    have hrot : V.im * cos ω - V.re * sin ω = 0 := by rw [← hc, ← hs, ← hωdef]; ring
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
  -- `sin ω ≥ ω cos ω`
  have htw : ω * cos ω ≤ sin ω := by
    have := le_tan hω0 hωπ
    rw [tan_eq_sin_div_cos, le_div_iff₀ hcω] at this
    exact this
  have hWℓ : 0 ≤ ℓ₀ - W := by linarith
  have h1 : cos ω * ((ℓ₀ - W) * ω) ≤ cos ω * (∑ k ∈ range n, w k * φ k - 2 * W * ω) := by
    nlinarith [mul_le_mul_of_nonneg_left htw hWℓ]
  have := le_of_mul_le_mul_left h1 hcω
  linarith

/-- **The chord transfer** (nw2930 §B, Sol nw2940 §3). In the cap frame, with the complementary chain
`V = b e^{ix} + ℓ e^{iβ_m} + a e^{iβ_b}` (`0 < b ≤ 1`, `ℓ, a ∈ [0, 1]`, `β_b ≤ β_m ≤ x ≤ π`, `β_b ≥ τ − π`),
`c x + (1 − (1 + c)(3 − h)/3) τ ≤ τ − β_b` with `c = (2/π) arcsin (b/2)`. -/
theorem chord_transfer {n : ℕ} {ℓ t : ℕ → ℝ} {h τ b x ℓm βm a βb : ℝ} {V : ℂ} (hh : 5 / 2 ≤ h)
    (hℓ : ∀ k ∈ range n, 0 ≤ ℓ k) (hsum : ∑ k ∈ range n, ℓ k = 3 - h)
    (ht : ∀ k ∈ range n, 0 ≤ t k ∧ t k ≤ τ) (hτ0 : 0 ≤ τ) (hτ2 : τ ≤ 2 * π)
    (hre : V.re = h + ∑ k ∈ range n, ℓ k * cos (t k)) (him : V.im = ∑ k ∈ range n, ℓ k * sin (t k))
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hl : 0 ≤ ℓm) (hl1 : ℓm ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hcre : V.re = b * cos x + ℓm * cos βm + a * cos βb) (hcim : V.im = b * sin x + ℓm * sin βm + a * sin βb)
    (h1 : βb ≤ βm) (h2 : βm ≤ x) (hx : x ≤ π) (hβ : τ - π ≤ βb) :
    2 / π * arcsin (b / 2) * x + (1 - (1 + 2 / π * arcsin (b / 2)) * (3 - h) / 3) * τ ≤ τ - βb := by
  have hpi := pi_pos
  set c := 2 / π * arcsin (b / 2) with hcdef
  have hc0 : 0 ≤ c := by
    have := arcsin_nonneg.2 (by linarith : (0:ℝ) ≤ b / 2)
    positivity
  -- `Re V ≥ 2h − 3 ≥ 2`
  have hReV : 2 ≤ V.re := by
    have : -(3 - h) ≤ ∑ k ∈ range n, ℓ k * cos (t k) := by
      rw [← hsum, ← sum_neg_distrib]
      exact sum_le_sum fun k hk => by nlinarith [neg_one_le_cos (t k), hℓ k hk]
    linarith
  have hV0 : V ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hReV; linarith
  have hD : 2 ≤ ‖V‖ := hReV.trans (Complex.re_le_norm V)
  have hc := Complex.norm_mul_cos_arg V
  have hs := Complex.norm_mul_sin_arg V
  set ω := Complex.arg V with hωdef
  have hω : -(π / 2) < ω ∧ ω < π / 2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by linarith)))
  -- the chain rotated by `−ω`
  have hrc : b * cos (x - ω) + ℓm * cos (βm - ω) + a * cos (βb - ω) = ‖V‖ := by
    simp only [cos_sub]
    have : b * (cos x * cos ω + sin x * sin ω) + ℓm * (cos βm * cos ω + sin βm * sin ω) +
        a * (cos βb * cos ω + sin βb * sin ω) = V.re * cos ω + V.im * sin ω := by rw [hcre, hcim]; ring
    rw [this, ← hc, ← hs]
    linear_combination ‖V‖ * sin_sq_add_cos_sq ω
  have hrs : b * sin (x - ω) + ℓm * sin (βm - ω) + a * sin (βb - ω) = 0 := by
    simp only [sin_sub]
    have : b * (sin x * cos ω - cos x * sin ω) + ℓm * (sin βm * cos ω - cos βm * sin ω) +
        a * (sin βb * cos ω - cos βb * sin ω) = V.im * cos ω - V.re * sin ω := by rw [hcre, hcim]; ring
    rw [this, ← hc, ← hs]; ring
  have hback := chain_back hb0 hb1 ha ha1 hl hl1 hD hrc hrs (by linarith) (by linarith) (by linarith)
    (by linarith)
  -- `3 ω ≤ (3 − h) τ`
  have hph : 3 * ω ≤ (3 - h) * τ := by
    rcases le_or_gt 0 V.im with him0 | him0
    · have hle : ∑ k ∈ range n, ℓ k * t k ≤ ∑ k ∈ range n, ℓ k * τ :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (ht k hk).2 (hℓ k hk)
      have := phase_strong (ℓ₀ := h) hℓ (fun k hk => ⟨(ht k hk).1, (ht k hk).2.trans hτ2⟩)
        (by linarith) hre him hV0 him0
      rw [← sum_mul, hsum] at hle
      rw [hsum] at this
      linarith
    · have : ω < 0 := Complex.arg_neg_iff.2 him0
      have hr0 : 0 ≤ 3 - h := hsum ▸ sum_nonneg hℓ
      have := mul_nonneg hr0 hτ0
      linarith
  have := mul_le_mul_of_nonneg_left hph (by linarith : (0:ℝ) ≤ 1 + c)
  nlinarith

/-- A point right of the imaginary axis and weakly right of the direction `δ ≥ 0` has `arg ≤ δ`. -/
theorem arg_le_of_rot {Z : ℂ} {δ : ℝ} (hre : 0 < Z.re) (hδ : 0 ≤ δ) (hc : Z.im * cos δ - Z.re * sin δ ≤ 0) :
    Complex.arg Z ≤ δ := by
  have hψ := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have hcos := Complex.norm_mul_cos_arg Z
  have hsin := Complex.norm_mul_sin_arg Z
  have hn : 0 < ‖Z‖ := norm_pos_iff.2 fun h0 => by rw [h0, Complex.zero_re] at hre; exact lt_irrefl _ hre
  by_contra hlt
  push Not at hlt
  have hs : 0 < sin (Complex.arg Z - δ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have e : Z.im * cos δ - Z.re * sin δ = ‖Z‖ * sin (Complex.arg Z - δ) := by
    rw [← hcos, ← hsin, sin_sub]; ring
  have := mul_pos hn hs
  linarith

/-- `sin θ − sin (θ − δ) ≤ 2 h sin δ` for `h ≥ 5/2`, `0 ≤ δ ≤ π − 1/2`: half-angle form, with
`cos (δ/2) ≥ sin (1/4) > 1/5`. -/
theorem sin_sub_sin_le {h θ δ : ℝ} (hh : 5 / 2 ≤ h) (hδ0 : 0 ≤ δ) (hδ : δ ≤ π - 1 / 2) :
    sin θ - sin (θ - δ) ≤ 2 * h * sin δ := by
  have hpi := pi_pos
  have e1 : sin θ - sin (θ - δ) = 2 * cos (θ - δ / 2) * sin (δ / 2) := by
    have a1 := sin_add (θ - δ / 2) (δ / 2)
    have a2 := sin_sub (θ - δ / 2) (δ / 2)
    rw [show θ - δ / 2 + δ / 2 = θ by ring] at a1
    rw [show θ - δ / 2 - δ / 2 = θ - δ by ring] at a2
    rw [a1, a2]; ring
  have e2 : 2 * h * sin δ = 2 * (2 * h * cos (δ / 2) * sin (δ / 2)) := by
    rw [show δ = 2 * (δ / 2) by ring, sin_two_mul, show 2 * (δ / 2) / 2 = δ / 2 by ring]; ring
  have hs2 : 0 ≤ sin (δ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hc2 : 1 / 5 ≤ cos (δ / 2) := by
    have h14 : 1 / 5 < sin (1 / 4) := by
      have := sin_gt_sub_cube (x := 1 / 4) (by norm_num) (by norm_num)
      norm_num at this ⊢; linarith
    have e : sin (1 / 4) = cos (π / 2 - 1 / 4) := (cos_pi_div_two_sub _).symm
    have hcc : cos (π / 2 - 1 / 4) ≤ cos (δ / 2) :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    linarith
  have h1 : 1 ≤ 2 * h * cos (δ / 2) := by
    have := mul_nonneg (sub_nonneg.2 hh) (by linarith : (0:ℝ) ≤ cos (δ / 2))
    have e : 2 * h * cos (δ / 2) = 2 * ((h - 5 / 2) * cos (δ / 2)) + 5 * cos (δ / 2) := by ring
    linarith
  have key := mul_le_mul_of_nonneg_right ((cos_le_one (θ - δ / 2)).trans h1) hs2
  rw [e1, e2]
  linarith

/-- **Physical nondecrease at a `P_t` head** (nw2950 reserved note, for every `h ≥ 5/2`). In the cap frame, the
half-unit front side `D = ½ e^{iθ}` and `Z = V − D` with `|Z| ≤ 5/2` (the rest of the complementary arc), if
`θ ∈ [0, π]`, `θ ≤ τ` and `τ − θ ≤ π − 1/2`, then `arg Z ≤ τ − θ`. With `y ≥ τ − arg Z` this is `y ≥ θ`. -/
theorem pt_nondec {n : ℕ} {ℓ t : ℕ → ℝ} {h τ θ : ℝ} {V Z : ℂ} (hh : 5 / 2 ≤ h)
    (hℓ : ∀ k ∈ range n, 0 ≤ ℓ k) (hsum : ∑ k ∈ range n, ℓ k = 3 - h)
    (ht : ∀ k ∈ range n, 0 ≤ t k ∧ t k ≤ τ)
    (hre : V.re = h + ∑ k ∈ range n, ℓ k * cos (t k)) (him : V.im = ∑ k ∈ range n, ℓ k * sin (t k))
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ π) (hθτ : θ ≤ τ) (hδ : τ - θ ≤ π - 1 / 2)
    (hZre : Z.re = V.re - 1 / 2 * cos θ) (hZim : Z.im = V.im - 1 / 2 * sin θ)
    (hZ : Z.re ^ 2 + Z.im ^ 2 ≤ 25 / 4) : Complex.arg Z ≤ τ - θ := by
  have hpi := pi_pos
  have hr0 : 0 ≤ 3 - h := hsum ▸ sum_nonneg hℓ
  have hU0 := tail_norm_le (t := t) hℓ
  rw [hsum] at hU0
  have hsd : ∀ δ, ∑ k ∈ range n, ℓ k * sin (t k - δ) =
      (∑ k ∈ range n, ℓ k * sin (t k)) * cos δ - (∑ k ∈ range n, ℓ k * cos (t k)) * sin δ := fun δ => by
    have ek : ∀ k, ℓ k * sin (t k - δ) = ℓ k * sin (t k) * cos δ - ℓ k * cos (t k) * sin δ := fun k => by
      rw [sin_sub]; ring
    rw [sum_congr rfl (fun k _ => ek k), sum_sub_distrib, ← sum_mul, ← sum_mul]
  obtain ⟨Ur, hUr⟩ : ∃ x, x = ∑ k ∈ range n, ℓ k * cos (t k) := ⟨_, rfl⟩
  obtain ⟨Ui, hUi⟩ : ∃ x, x = ∑ k ∈ range n, ℓ k * sin (t k) := ⟨_, rfl⟩
  rw [← hUr] at hre hU0 hsd
  rw [← hUi] at him hU0 hsd
  have hU : Ur ^ 2 + Ui ^ 2 ≤ (3 - h) ^ 2 := hU0
  have hUr0 : -(3 - h) ≤ Ur := by nlinarith [sq_nonneg Ui]
  have hsθ : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have hcθ := cos_le_one θ
  have hZpos : 0 < Z.re := by rw [hZre, hre]; linarith
  rcases le_or_gt (π / 2) θ with hθ2 | hθ2
  · -- `θ ≥ π/2`: `Im Z ≤ 0`
    have hcn : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ2 (by linarith)
    have hZr : Z.re ≤ 5 / 2 := by nlinarith [sq_nonneg Z.im]
    have hUr1 : Ur ≤ 1 / 2 * cos θ := by rw [hZre, hre] at hZr; linarith
    have hsq : (1 / 2 * cos θ) ^ 2 ≤ Ur ^ 2 := by nlinarith
    have hUi : Ui ≤ 1 / 2 * sin θ := by
      by_contra hgt
      push Not at hgt
      have h1 : (1 / 2 * sin θ) ^ 2 < Ui ^ 2 := by nlinarith
      have := sin_sq_add_cos_sq θ
      nlinarith
    have : Complex.arg Z ≤ 0 := arg_le_of_rot hZpos le_rfl (by
      rw [cos_zero, sin_zero, hZim, him]; linarith)
    linarith
  -- `θ < π/2`: rotate by `δ = τ − θ`
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = τ - θ := ⟨_, rfl⟩
  rw [← hδdef] at hδ ⊢
  have hδ0 : 0 ≤ δ := by linarith
  have hsum_le : ∑ k ∈ range n, ℓ k * sin (t k - δ) ≤ (3 - h) * sin θ := by
    rw [← hsum, sum_mul]
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hℓ k hk)
    rcases le_or_gt (t k - δ) 0 with hneg | hpos
    · exact (sin_nonpos_of_nonpos_of_neg_pi_le hneg (by linarith [(ht k hk).1])).trans hsθ
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ2.le (by linarith [(ht k hk).2])
  have e : Z.im * cos δ - Z.re * sin δ =
      ∑ k ∈ range n, ℓ k * sin (t k - δ) - h * sin δ - 1 / 2 * sin (θ - δ) := by
    rw [hsd, hZre, hZim, hre, him, sin_sub]
    ring
  have hhalf := sin_sub_sin_le (θ := θ) hh hδ0 hδ
  have hsθδ : 0 ≤ sin δ := sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith)
  exact arg_le_of_rot hZpos hδ0 (by
    rw [e]
    have : (3 - h) * sin θ ≤ 1 / 2 * sin θ := mul_le_mul_of_nonneg_right (by linarith) hsθ
    linarith)

end IdealPrime
