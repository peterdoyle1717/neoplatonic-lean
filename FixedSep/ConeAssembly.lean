import FixedSep.Collar

/-!
# E1c, packet 6: the assembly about a cone point

Packet 5's collar about a cone point `o` of degree `d ≠ 6`, at the levels `L₁ = ⌈R⌉`, `L₂ = ⌊8R/√3⌋`, `L = L₂ + 2`,
`R = √(s/50)`: the trial `coneTrial`, the references `coneRef` and the loads `coneLoad`. With `s = 50 w²⁴`
(`R = w¹²`), `w ≥ 2`, `2r₁ ≤ w` and `32768 H ≤ w`, `H = 2304 C + 36`, the matching's edge bound is `η ≤ H/w²¹`
(`log L₂ ≤ 12 w`, and its denominator is at least `R^{2p}/3`, `p = 6/d`), every hypothesis of packet 5 holds, and
E1C-PLAN §1's owed facts follow (`cone_assembly`): the trial is `qOut` from `3R` on; the references are the chord
angles on faces with every corner from `3R` on; on every face meeting the ball of radius `3R + 1` the references sum
to `π` and the trial's sines are at least `min(τ, 3/32)`; the squared trial-minus-reference sum over those faces, at
most `6 · 380 (3R + 2)²` of them, is at most `109440 H'²/w¹⁸`, `H' = 1088 H + 49152`; within `3R + 1` the reference
defect is the load, which vanishes off `2R − 1 < r < 3R + 1`; and against every row of sine margin `τ'` the load has
dual size at most `97280 (64 H + 24576)/(w³ τ')`. As `s → ∞`, uniformly over nets, both go to zero
(`cone_assembly_tendsto`, with `s₀` chosen from `d`, the corner row's `τ`, `C`, `r₁` and the target, before the net).
These explicit bounds, `O(R^{−3/2})` and `O(R^{−1/4})`, are cruder than the construction's: `log L₂ ≤ 12 w =
12 R^{1/12}` replaces `log³L₂` in `η` by `1728 R^{1/4}`, and the terms of order `R^{−2}` enter as multiples of
`w^{−21} = R^{−7/4}`; E4 uses only that they tend to `0` (E1C-PLAN §1).

The math desk's note 1 on E1c's plan: E1c's departures from fixed-base §4 make the cones' share of `e`
`O(K^{−1/4} log³K)`, not the proof's `K^{−1/2} log³K`, so the Lean proof gives `e → 0`, not the proof's rate.

* `coneTrial`, `coneRef`, `coneLoad`: the collar at packet 6's levels;
* `cone_levels`, `cone_denom`, `matchEta_cone_le`, `collarEps_le`, `cone_scale`, `cone_bounds`, `cone_sq_le`,
  `cone_dual_le`: the levels and the constants;
* `length_faces_near_le`, `sum_sq_near_le`, `sum_abs_le_near`: sums over the faces and vertices near a cone point;
* `cone_assembly`, `cone_assembly_tendsto`: the assembly.
-/

set_option autoImplicit false

namespace FixedSep.ConeAssembly

noncomputable section

open FixedSep Net Set BlendLoad ConeNet OuterFan Matching NetDiscs CornerRow ConeLab Collar
open scoped Real ENNReal

variable {N : Net}

/-! ## The collar at packet 6's levels -/

/-- The trial about `o` at scale `s`: `collarTrial` at `R = √(s/50)`, `L₁ = ⌈R⌉`, `L = ⌊8R/√3⌋ + 2`. -/
def coneTrial (N : Net) (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (o : Fin N.V) (q : ConeLabel → ℝ) (s : ℝ) :
    Fin N.V → ℝ :=
  collarTrial N hN f o q ⌈√(s / 50)⌉₊ (⌊8 * √(s / 50) / √3⌋₊ + 2) (√(s / 50))

/-- The references about `o` at scale `s`: `collarRef` at `coneTrial`'s levels. -/
def coneRef (N : Net) (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (o : Fin N.V) (q : ConeLabel → ℝ) (s : ℝ) :
    Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ :=
  collarRef N hN f o q ⌈√(s / 50)⌉₊ (⌊8 * √(s / 50) / √3⌋₊ + 2) (√(s / 50))

/-- The loads about `o` at scale `s`: `collarLoad` at `coneTrial`'s levels. -/
def coneLoad (N : Net) (hN : N.ClosedOriented) (f : N.FlatPt → ℂ) (o : Fin N.V) (q : ConeLabel → ℝ) (s : ℝ) :
    Fin N.V → ℝ :=
  collarLoad N hN f o q ⌈√(s / 50)⌉₊ (⌊8 * √(s / 50) / √3⌋₊ + 2) (√(s / 50))

/-! ## The levels and the constants -/

/-- The levels at `R = √(s/50) ≥ 338`: `2 ≤ L₁`, `R ≤ L₁ ≤ 2R − 1`, `L₁ ≤ L₂`, `2(3R + 1)/√3 + 1 ≤ L₂ ≤ 5R` and
`2L ≤ 2(s/50) − 161 + √3/3`, for `L₁ = ⌈R⌉`, `L₂ = ⌊8R/√3⌋`, `L = L₂ + 2`. -/
theorem cone_levels {s : ℝ} (hs : 328050 ≤ s) (hR : 338 ≤ √(s / 50)) :
    2 ≤ ⌈√(s / 50)⌉₊ ∧ √(s / 50) ≤ ⌈√(s / 50)⌉₊ ∧ (⌈√(s / 50)⌉₊ : ℝ) ≤ 2 * √(s / 50) - 1 ∧
      ⌈√(s / 50)⌉₊ ≤ ⌊8 * √(s / 50) / √3⌋₊ ∧ 2 * (3 * √(s / 50) + 1) / √3 + 1 ≤ ⌊8 * √(s / 50) / √3⌋₊ ∧
      (⌊8 * √(s / 50) / √3⌋₊ : ℝ) ≤ 5 * √(s / 50) ∧
      2 * ((⌊8 * √(s / 50) / √3⌋₊ + 2 : ℕ) : ℝ) ≤ 2 * (s / 50) - 162 + 1 + √3 / 3 := by
  set R := √(s / 50) with hRdef
  have hRR : R * R = s / 50 := Real.mul_self_sqrt (by linarith)
  have h3 : (1 : ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have h3' : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h85 : (8 : ℝ) / 5 ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hc1 := Nat.le_ceil R
  have hc2 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ R)
  have hx0 : 0 ≤ 8 * R / √3 := by positivity
  have hf1 := Nat.floor_le hx0
  have hf2 := Nat.lt_floor_add_one (8 * R / √3)
  have hdiv : 2 * (3 * R + 1) / √3 + 2 ≤ 8 * R / √3 := by
    rw [div_add' _ _ _ (by positivity)]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hdiv2 : 8 * R / √3 ≤ 8 * R := div_le_self (by linarith) h3
  have hdiv5 : 8 * R / √3 ≤ 5 * R := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h85 (by linarith : (0 : ℝ) ≤ R)]
  have hdivR : 3 * R + 1 ≤ 2 * (3 * R + 1) / √3 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h3'.le (by linarith : (0 : ℝ) ≤ 3 * R + 1)]
  have hRR' : R * 338 ≤ R * R := mul_le_mul_of_nonneg_left hR (by linarith)
  refine ⟨?_, hc1, by linarith, ?_, by linarith, by linarith, ?_⟩
  · have : (2 : ℝ) ≤ ⌈R⌉₊ := by linarith
    exact_mod_cast this
  · have : (⌈R⌉₊ : ℝ) ≤ ⌊8 * R / √3⌋₊ := by linarith
    exact_mod_cast this
  · push_cast
    linarith

/-- The matching's denominator at `R ≥ 338`, `1 ≤ p ≤ 3/2`, `0 ≤ L₂ ≤ 5R`: `(2R² − 162)^p/p − L₂^p/p − (L₂ + 1)^{p−1}`
is at least `R^p R^p/3`, and `(L₂ + 1)^{p−1} ≤ 6 R^p/R`. -/
theorem cone_denom {p R L₂ : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 3 / 2) (hR : 338 ≤ R) (hL₂0 : 0 ≤ L₂)
    (hL₂ : L₂ ≤ 5 * R) :
    R ^ p * R ^ p / 3 ≤ (2 * (R * R) - 162) ^ p / p - L₂ ^ p / p - (L₂ + 1) ^ (p - 1) ∧
      (L₂ + 1) ^ (p - 1) ≤ 6 * R ^ p / R := by
  have hR0 : 0 < R := by linarith
  have hp0 : 0 < p := by linarith
  have hA0 : 0 < R ^ p := Real.rpow_pos_of_pos hR0 p
  have hAR : R ≤ R ^ p := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ R) hp1
    rwa [Real.rpow_one] at this
  have h1 : R ^ p * R ^ p ≤ (2 * (R * R) - 162) ^ p := by
    rw [← Real.mul_rpow hR0.le hR0.le]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) hp0.le
  have h5 : (5 : ℝ) ^ p ≤ 25 :=
    calc (5 : ℝ) ^ p ≤ 5 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 25 := by rw [Real.rpow_two]; norm_num
  have h2 : L₂ ^ p ≤ 25 * R ^ p :=
    calc L₂ ^ p ≤ (5 * R) ^ p := Real.rpow_le_rpow hL₂0 hL₂ hp0.le
      _ = 5 ^ p * R ^ p := Real.mul_rpow (by norm_num) hR0.le
      _ ≤ 25 * R ^ p := mul_le_mul_of_nonneg_right h5 hA0.le
  have h6 : (6 : ℝ) ^ (p - 1) ≤ 6 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6) (by linarith : p - 1 ≤ 1)
    rwa [Real.rpow_one] at this
  have h3 : (L₂ + 1) ^ (p - 1) ≤ 6 * R ^ p / R :=
    calc (L₂ + 1) ^ (p - 1) ≤ (6 * R) ^ (p - 1) := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      _ = 6 ^ (p - 1) * (R ^ p / R) := by rw [Real.mul_rpow (by norm_num) hR0.le, Real.rpow_sub_one hR0.ne']
      _ ≤ 6 * (R ^ p / R) := mul_le_mul_of_nonneg_right h6 (div_nonneg hA0.le hR0.le)
      _ = 6 * R ^ p / R := by ring
  refine ⟨?_, h3⟩
  have hAA : 338 * R ^ p ≤ R ^ p * R ^ p := mul_le_mul_of_nonneg_right (hR.trans hAR) hA0.le
  have hY : 0 ≤ (2 * (R * R) - 162) ^ p - L₂ ^ p := by linarith
  have hYp : 2 * ((2 * (R * R) - 162) ^ p - L₂ ^ p) / 3 ≤ ((2 * (R * R) - 162) ^ p - L₂ ^ p) / p := by
    rw [div_le_div_iff₀ (by norm_num) hp0]
    nlinarith [mul_le_mul_of_nonneg_left hp2 hY]
  have e : (2 * (R * R) - 162) ^ p / p - L₂ ^ p / p = ((2 * (R * R) - 162) ^ p - L₂ ^ p) / p := by ring
  have h6R : 6 * R ^ p / R ≤ 6 * R ^ p / 338 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hR
  linarith


/-- The matching's edge bound at packet 6's levels, `w ≥ 2`, `d ∈ {4, 5}`, `w¹² ≤ L₁`, `1 ≤ L₂ ≤ 5 w¹²`, at
`T = (2 w²⁴ − 162)^p/p`, `p = 6/d`: the denominator is positive and `0 ≤ η ≤ (2304 C + 36)/w²¹`. -/
theorem matchEta_cone_le {d : ℕ} (hd : d = 4 ∨ d = 5) {C : ℝ} (hC : 0 ≤ C) {w : ℝ} (hw : 2 ≤ w) {L₁ L₂ : ℕ}
    (hL₁ : w ^ 12 ≤ L₁) (hL₂1 : 1 ≤ L₂) (hL₂ : (L₂ : ℝ) ≤ 5 * w ^ 12) :
    0 < (2 * w ^ 24 - 162) ^ (6 / d : ℝ) / (6 / d) - (L₂ : ℝ) ^ (6 / d : ℝ) / (6 / d) -
        ((L₂ : ℝ) + 1) ^ (6 / d - 1 : ℝ) ∧
      0 ≤ matchEta d C ((2 * w ^ 24 - 162) ^ (6 / d : ℝ) / (6 / d)) L₁ L₂ ∧
      matchEta d C ((2 * w ^ 24 - 162) ^ (6 / d : ℝ) / (6 / d)) L₁ L₂ ≤ (2304 * C + 36) / w ^ 21 := by
  unfold matchEta
  have hp1 : (1 : ℝ) ≤ 6 / d := by rcases hd with rfl | rfl <;> norm_num
  have hp2 : (6 / d : ℝ) ≤ 3 / 2 := by rcases hd with rfl | rfl <;> norm_num
  have hw0 : 0 < w := by linarith
  have hw0' : w ≠ 0 := hw0.ne'
  have hw1 : 1 ≤ w := by linarith
  have hw12 : 4096 ≤ w ^ 12 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hw 12
    norm_num at this
    linarith
  have hW0 : 0 < w ^ 12 := pow_pos hw0 12
  have e24 : w ^ 24 = w ^ 12 * w ^ 12 := by ring
  have hL₂0 : (0 : ℝ) ≤ L₂ := Nat.cast_nonneg _
  obtain ⟨hD, hZ⟩ := cone_denom hp1 hp2 (by linarith : (338 : ℝ) ≤ w ^ 12) hL₂0 hL₂
  rw [← e24] at hD
  have hA0 : 0 < (w ^ 12) ^ (6 / d : ℝ) := Real.rpow_pos_of_pos hW0 _
  have hA0' : (w ^ 12) ^ (6 / d : ℝ) ≠ 0 := hA0.ne'
  have hAR : w ^ 12 ≤ (w ^ 12) ^ (6 / d : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ w ^ 12) hp1
    rwa [Real.rpow_one] at this
  have hDpos : 0 < (w ^ 12) ^ (6 / d : ℝ) * (w ^ 12) ^ (6 / d : ℝ) / 3 := by positivity
  have hden := hDpos.trans_le hD
  have hL₂r : (1 : ℝ) ≤ L₂ := by exact_mod_cast hL₂1
  have hlog0 : 0 ≤ Real.log L₂ := Real.log_nonneg hL₂r
  refine ⟨hden, add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (pow_nonneg hlog0 3))
    (by positivity)) (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)) hden.le), ?_⟩
  have hlog : Real.log L₂ ≤ 12 * w := by
    have h1 : Real.log L₂ ≤ Real.log (5 * w ^ 12) := Real.log_le_log (by linarith) hL₂
    have h2 : Real.log (5 * w ^ 12) = Real.log 5 + 12 * Real.log w := by
      rw [Real.log_mul (by norm_num) hW0.ne', Real.log_pow]
      norm_num
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    have h4 := Real.log_le_sub_one_of_pos hw0
    linarith
  have hlog3 : Real.log L₂ ^ 3 ≤ (12 * w) ^ 3 := pow_le_pow_left₀ hlog0 hlog 3
  have hL₁2 : (w ^ 12) ^ 2 ≤ (L₁ : ℝ) ^ 2 := pow_le_pow_left₀ hW0.le hL₁ 2
  have hT1 : 4 * C * Real.log L₂ ^ 3 / (3 * (L₁ : ℝ) ^ 2) ≤ 2304 * C / w ^ 21 :=
    calc 4 * C * Real.log L₂ ^ 3 / (3 * (L₁ : ℝ) ^ 2) ≤ 4 * C * (12 * w) ^ 3 / (3 * (w ^ 12) ^ 2) :=
          div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hC) (pow_nonneg (by linarith) 3))
            (mul_le_mul_of_nonneg_left hlog3 (mul_nonneg (by norm_num) hC))
            (mul_pos (by norm_num) (pow_pos hW0 2)) (by linarith)
      _ = 2304 * C / w ^ 21 := by field_simp; ring
  have hT2 : 2 * ((L₂ : ℝ) + 1) ^ (6 / d - 1 : ℝ) / ((2 * w ^ 24 - 162) ^ (6 / d : ℝ) / (6 / d) -
      (L₂ : ℝ) ^ (6 / d : ℝ) / (6 / d) - ((L₂ : ℝ) + 1) ^ (6 / d - 1 : ℝ)) ≤ 36 / w ^ 21 :=
    calc _ ≤ 2 * (6 * (w ^ 12) ^ (6 / d : ℝ) / w ^ 12) /
          ((w ^ 12) ^ (6 / d : ℝ) * (w ^ 12) ^ (6 / d : ℝ) / 3) :=
          div_le_div₀ (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hA0.le) hW0.le))
            (by linarith) hDpos hD
      _ = 36 / ((w ^ 12) ^ (6 / d : ℝ) * w ^ 12) := by field_simp; ring
      _ ≤ 36 / (w ^ 12 * w ^ 12) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos hW0 hW0) (mul_le_mul_of_nonneg_right hAR hW0.le)
      _ ≤ 36 / w ^ 21 :=
          div_le_div_of_nonneg_left (by norm_num) (pow_pos hw0 21)
            (by rw [← e24]; exact pow_le_pow_right₀ hw1 (by norm_num))
  calc _ ≤ 2304 * C / w ^ 21 + 36 / w ^ 21 := add_le_add hT1 hT2
    _ = (2304 * C + 36) / w ^ 21 := by ring

/-- `qOut`'s angle bound at `R = √(s/50) ≥ 22`: `collarEps s ≤ 24576/R²`, since `ρ = (2R − 9 − √3)/3 ≥ R/2`. -/
theorem collarEps_le {s : ℝ} (hR : 22 ≤ √(s / 50)) : collarEps s ≤ 24576 / (√(s / 50) * √(s / 50)) := by
  unfold collarEps
  set R := √(s / 50) with hRdef
  have h3' : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hR0 : R ≠ 0 := (by linarith : (0 : ℝ) < R).ne'
  have hρ : R / 2 ≤ (2 * R - 9 - √3) / 3 := by linarith
  calc 6144 / ((2 * R - 9 - √3) / 3) ^ 2 ≤ 6144 / (R / 2) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by linarith) hρ 2)
    _ = 24576 / (R * R) := by field_simp; ring

/-- The scale `s = 50 w²⁴`, `w ≥ 2`: `R = √(s/50) = w¹² ≥ 338`, `s ≥ 328050` and `collarEps s ≤ 24576/w²¹`. -/
theorem cone_scale {s w : ℝ} (hs : s = 50 * w ^ 24) (hw : 2 ≤ w) :
    √(s / 50) = w ^ 12 ∧ 338 ≤ √(s / 50) ∧ 328050 ≤ s ∧ collarEps s ≤ 24576 / w ^ 21 := by
  have hw0 : 0 < w := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hw12 : 4096 ≤ w ^ 12 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hw 12
    norm_num at this
    linarith
  have e24 : w ^ 24 = w ^ 12 * w ^ 12 := by ring
  have hRw : √(s / 50) = w ^ 12 := by
    rw [hs, show 50 * w ^ 24 / 50 = w ^ 12 * w ^ 12 by ring]
    exact Real.sqrt_mul_self (pow_nonneg hw0.le 12)
  have hR : 338 ≤ √(s / 50) := by rw [hRw]; linarith
  refine ⟨hRw, hR, ?_, ?_⟩
  · have := mul_le_mul hw12 hw12 (by norm_num) (pow_nonneg hw0.le 12)
    rw [hs, e24]
    linarith
  · have h1 := collarEps_le (by linarith : (22 : ℝ) ≤ √(s / 50))
    rw [hRw, ← e24] at h1
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) (pow_pos hw0 21) (pow_le_pow_right₀ hw1 (by norm_num)))

/-- The levels' constants at `s = 50 w²⁴`, `w ≥ 2`, `2r₁ ≤ w`, `32768 H ≤ w`, `H = 2304 C + 36`, for `R ≤ L₁`,
`L₂ ≤ 5R`, `d ≤ 5`, `0 ≤ η ≤ H/w²¹` and `ε ≤ 24576/w²¹`, `R = √(s/50)`: `r₁ ≤ √3 L₁/2`; packet 5's smallness
`2η + (L₂ − L₁ + d L₂) η/R ≤ 1/1024`; and its per-corner error bound is at most `(1088 H + 49152)/w²¹`. -/
theorem cone_bounds {d : ℕ} (hd : d ≤ 5) {C r₁ s w η ε : ℝ} (hs : s = 50 * w ^ 24) (hw : 2 ≤ w)
    (hwr : 2 * r₁ ≤ w) (hwC : 32768 * (2304 * C + 36) ≤ w) {L₁ L₂ : ℕ} (hRL₁ : √(s / 50) ≤ L₁)
    (hL₂5 : (L₂ : ℝ) ≤ 5 * √(s / 50)) (hη0 : 0 ≤ η) (hη : η ≤ (2304 * C + 36) / w ^ 21)
    (hε : ε ≤ 24576 / w ^ 21) :
    r₁ ≤ √3 / 2 * L₁ ∧
      2 * η + ((L₂ - L₁ + d * L₂ : ℕ) : ℝ) * η / √(s / 50) ≤ 1 / 1024 ∧
      32 * (2 * η + ((L₂ - L₁ + d * L₂ : ℕ) : ℝ) * η / √(s / 50)) + (64 * η + ε) + ε ≤
        (1088 * (2304 * C + 36) + 49152) / w ^ 21 := by
  obtain ⟨hRw, hR, -, -⟩ := cone_scale hs hw
  have hw0 : 0 < w := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hR0 : 0 < √(s / 50) := by linarith
  have hwR : w ≤ √(s / 50) := by rw [hRw]; exact le_self_pow₀ hw1 (by norm_num)
  have h3 : (1 : ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have hr₁ : r₁ ≤ √3 / 2 * L₁ := by
    nlinarith [mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg L₁ : (0 : ℝ) ≤ L₁)]
  have hn : ((L₂ - L₁ + d * L₂ : ℕ) : ℝ) ≤ 30 * √(s / 50) := by
    have h1 : L₂ - L₁ + d * L₂ ≤ 6 * L₂ := by
      have : d * L₂ ≤ 5 * L₂ := Nat.mul_le_mul_right _ hd
      omega
    have h2 : ((L₂ - L₁ + d * L₂ : ℕ) : ℝ) ≤ 6 * L₂ := by exact_mod_cast h1
    linarith
  have hG : ((L₂ - L₁ + d * L₂ : ℕ) : ℝ) * η / √(s / 50) ≤ 30 * η := by
    rw [div_le_iff₀ hR0]
    nlinarith [mul_le_mul_of_nonneg_right hn hη0]
  have hKw : (2304 * C + 36) / w ^ 21 ≤ 1 / 32768 := by
    rw [div_le_div_iff₀ (pow_pos hw0 21) (by norm_num)]
    have : w ≤ w ^ 21 := le_self_pow₀ hw1 (by norm_num)
    linarith
  refine ⟨hr₁, by linarith, ?_⟩
  have e : (1088 * (2304 * C + 36) + 49152) / w ^ 21 =
      1088 * ((2304 * C + 36) / w ^ 21) + 2 * (24576 / w ^ 21) := by ring
  linarith

/-- The squared errors' bound at `s = 50 w²⁴`, `w ≥ 2`: `6 · 380 (3R + 2)² · 3 (H'/w²¹)² ≤ 109440 H'²/w¹⁸`,
`H' = 1088 H + 49152`, `H = 2304 C + 36`, `R = √(s/50) = w¹²`. -/
theorem cone_sq_le {C s w : ℝ} (hs : s = 50 * w ^ 24) (hw : 2 ≤ w) :
    6 * (380 * (3 * √(s / 50) + 1 + 1) ^ 2) * (3 * ((1088 * (2304 * C + 36) + 49152) / w ^ 21) ^ 2) ≤
      109440 * (1088 * (2304 * C + 36) + 49152) ^ 2 / w ^ 18 := by
  obtain ⟨hRw, hR, -, -⟩ := cone_scale hs hw
  have hw0' : w ≠ 0 := (by linarith : (0 : ℝ) < w).ne'
  have hR' : (338 : ℝ) ≤ w ^ 12 := by rw [← hRw]; exact hR
  have h32 : (3 * √(s / 50) + 1 + 1) ^ 2 ≤ 16 * w ^ 24 := by
    rw [hRw, show w ^ 24 = w ^ 12 * w ^ 12 by ring]
    nlinarith [hR']
  calc _ ≤ 6 * (380 * (16 * w ^ 24)) * (3 * ((1088 * (2304 * C + 36) + 49152) / w ^ 21) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 109440 * (1088 * (2304 * C + 36) + 49152) ^ 2 / w ^ 18 := by
        field_simp
        ring

/-- The load's dual-size bound at `s = 50 w²⁴`, `w ≥ 2`, `L₂ ≤ 5R`, `0 ≤ η ≤ H/w²¹`, `0 ≤ ε ≤ 24576/w²¹`:
`√(3L₂) · 380 (3R + 2)² · (4/R)(64η + ε) ≤ 97280 (64 H + 24576)/w³`, `H = 2304 C + 36`, `R = √(s/50) = w¹²`. -/
theorem cone_dual_le {C s w η ε : ℝ} (hs : s = 50 * w ^ 24) (hw : 2 ≤ w) {L₂ : ℕ}
    (hL₂5 : (L₂ : ℝ) ≤ 5 * √(s / 50)) (hη0 : 0 ≤ η) (hη : η ≤ (2304 * C + 36) / w ^ 21) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 24576 / w ^ 21) :
    √(3 * (L₂ : ℝ)) * (380 * (3 * √(s / 50) + 1 + 1) ^ 2 * (4 / √(s / 50) * (64 * η + ε))) ≤
      97280 * (64 * (2304 * C + 36) + 24576) / w ^ 3 := by
  obtain ⟨hRw, hR, -, -⟩ := cone_scale hs hw
  have hw0' : w ≠ 0 := (by linarith : (0 : ℝ) < w).ne'
  have hR' : (338 : ℝ) ≤ w ^ 12 := by rw [← hRw]; exact hR
  have h32 : (3 * √(s / 50) + 1 + 1) ^ 2 ≤ 16 * w ^ 24 := by
    rw [hRw, show w ^ 24 = w ^ 12 * w ^ 12 by ring]
    nlinarith [hR']
  have hsq : √(3 * (L₂ : ℝ)) ≤ 4 * w ^ 6 := by
    have h1 : 3 * (L₂ : ℝ) ≤ (4 * w ^ 6) ^ 2 := by
      rw [show (4 * w ^ 6) ^ 2 = 16 * w ^ 12 by ring]
      rw [hRw] at hL₂5
      linarith
    calc √(3 * (L₂ : ℝ)) ≤ √((4 * w ^ 6) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 4 * w ^ 6 := Real.sqrt_sq (by positivity)
  have hB : 4 / √(s / 50) * (64 * η + ε) ≤ 4 * (64 * (2304 * C + 36) + 24576) / w ^ 33 := by
    have h1 : 64 * η + ε ≤ (64 * (2304 * C + 36) + 24576) / w ^ 21 := by
      have e : (64 * (2304 * C + 36) + 24576) / w ^ 21 = 64 * ((2304 * C + 36) / w ^ 21) + 24576 / w ^ 21 := by
        ring
      linarith
    rw [hRw]
    calc 4 / w ^ 12 * (64 * η + ε) ≤ 4 / w ^ 12 * ((64 * (2304 * C + 36) + 24576) / w ^ 21) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * (64 * (2304 * C + 36) + 24576) / w ^ 33 := by field_simp
  have hb0 : 0 ≤ 4 / √(s / 50) * (64 * η + ε) :=
    mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
  have hcnt : 380 * (3 * √(s / 50) + 1 + 1) ^ 2 ≤ 380 * (16 * w ^ 24) := by linarith
  calc √(3 * (L₂ : ℝ)) * (380 * (3 * √(s / 50) + 1 + 1) ^ 2 * (4 / √(s / 50) * (64 * η + ε))) ≤
        4 * w ^ 6 * (380 * (16 * w ^ 24) * (4 * (64 * (2304 * C + 36) + 24576) / w ^ 33)) :=
        mul_le_mul hsq (mul_le_mul hcnt hB hb0 (by positivity)) (mul_nonneg (by positivity) hb0)
          (by positivity)
    _ = 97280 * (64 * (2304 * C + 36) + 24576) / w ^ 3 := by
        field_simp
        ring

/-! ## Sums near a cone point -/

/-- At most `6 · 380 (D + 1)²` faces of `N` have a corner within `D` of a cone point `o`: at most `380 (D + 1)²`
vertices are within `D` of a cone point (`card_le_dist_cone`), each a corner of at most `6` faces
(`length_filter_touch_le`). -/
theorem length_faces_near_le (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hs : 16 ≤ s) {o : Fin N.V} (ho : N.deg o ≠ 6) {D : ℝ} (hD : 0 ≤ D) :
    ((N.faces.filter fun g => decide (∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤
      ENNReal.ofReal D)).length : ℝ) ≤ 6 * (380 * (D + 1) ^ 2) := by
  set S := Finset.univ.filter fun x => edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) ≤ ENNReal.ofReal D with hS
  have e : (N.faces.filter fun g => decide (∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤
      ENNReal.ofReal D)) = N.faces.filter fun g => decide (∃ j, N.faceVertex g j ∈ S) := by
    refine List.filter_congr fun g _ => ?_
    exact decide_eq_decide.2 (by simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and])
  have h1 := TubeNet.length_filter_touch_le hP.1 S
  have h2 : ∑ y ∈ S, N.deg y ≤ S.card * 6 := by
    have := Finset.sum_le_card_nsmul S N.deg 6 fun y _ => by
      rcases deg_mem hP hV y with h | h | h <;> omega
    simpa using this
  have h3 : S ⊆ Finset.univ.filter fun x => ∃ c, N.deg c ≠ 6 ∧
      edist (N.vtxPt hP.1 x) (N.vtxPt hP.1 c) ≤ ENNReal.ofReal D := by
    intro x hx
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨o, ho, by rwa [edist_comm]⟩
  have h4 := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card h3)
  have h5 := VertexCount.card_le_dist_cone hP hV hsep hs hD
  rw [e]
  have h6 : ((N.faces.filter fun g => decide (∃ j, N.faceVertex g j ∈ S)).length : ℝ) ≤ S.card * 6 := by
    exact_mod_cast h1.trans h2
  linarith

/-- Angle errors at most `E` on the faces with a corner within `D` of a cone point `o`: their squares, summed over
those faces, are at most `6 · 380 (D + 1)² · 3E²`. -/
theorem sum_sq_near_le (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hs : 16 ≤ s) {o : Fin N.V} (ho : N.deg o ≠ 6) {D : ℝ} (hD : 0 ≤ D) {t : Fin N.V → ℝ}
    {θ : Fin N.V × Fin N.V × Fin N.V → Fin 3 → ℝ} {E : ℝ}
    (hE : ∀ g ∈ N.faces, (∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal D) →
      ∀ j, |N.angle t g j - θ g j| ≤ E) :
    (N.faces.map fun g => if ∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal D
      then ∑ j, (N.angle t g j - θ g j) ^ 2 else 0).sum ≤ 6 * (380 * (D + 1) ^ 2) * (3 * E ^ 2) := by
  have hle : ∀ g ∈ N.faces,
      (if ∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal D
        then ∑ j, (N.angle t g j - θ g j) ^ 2 else 0) ≤
      (if ∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal D
        then 3 * E ^ 2 else 0) := by
    intro g hg
    split_ifs with hga
    · calc ∑ j, (N.angle t g j - θ g j) ^ 2 ≤ ∑ _j : Fin 3, E ^ 2 :=
            Finset.sum_le_sum fun j _ => sq_le_sq' (abs_le.1 (hE g hg hga j)).1 (abs_le.1 (hE g hg hga j)).2
        _ = 3 * E ^ 2 := by simp
    · exact le_rfl
  refine (lsum_le_lsum hle).trans ((TubeNet.sum_map_ite_const _ _ _).trans_le ?_)
  exact mul_le_mul_of_nonneg_right (length_faces_near_le hP hV hsep hs ho hD) (by positivity)

/-- A function on the vertices, bounded by `b` and vanishing from flat distance `D` on from a cone point `o`, has
absolute sum at most `380 (D + 1)² b` (`card_le_dist_cone`). -/
theorem sum_abs_le_near (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hs : 16 ≤ s) {o : Fin N.V} (ho : N.deg o ≠ 6) {D : ℝ} (hD : 0 ≤ D) {x : Fin N.V → ℝ} {b : ℝ}
    (hb : ∀ v, |x v| ≤ b) (hx : ∀ v, D ≤ (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v)).toReal → x v = 0) :
    ∑ v, |x v| ≤ 380 * (D + 1) ^ 2 * b := by
  have hoff : ∀ v ∉ Finset.univ.filter (fun y => ∃ c, N.deg c ≠ 6 ∧
      edist (N.vtxPt hP.1 y) (N.vtxPt hP.1 c) ≤ ENNReal.ofReal D), |x v| = 0 := by
    intro v hv
    rw [abs_eq_zero]
    refine hx v ?_
    have h1 : ¬ edist (N.vtxPt hP.1 v) (N.vtxPt hP.1 o) ≤ ENNReal.ofReal D :=
      fun h => hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, o, ho, h⟩)
    rw [not_le, edist_comm, ← ofReal_toReal_edist hP] at h1
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD).1 h1).le
  have hsum : ∑ v, |x v| ≤ ((Finset.univ.filter fun y => ∃ c, N.deg c ≠ 6 ∧
      edist (N.vtxPt hP.1 y) (N.vtxPt hP.1 c) ≤ ENNReal.ofReal D).card : ℝ) * b := by
    rw [← Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hoff v hv, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v _ => hb v
  exact hsum.trans (mul_le_mul_of_nonneg_right (VertexCount.card_le_dist_cone hP hV hsep hs hD)
    ((abs_nonneg _).trans (hb o)))
/-! ## The assembly -/

/-- **The assembly about a cone point** (E1C-PLAN §1), explicit: for a cone point `o` of degree `d ≠ 6`, a corner row
`q` of degree `d` with sine margin `τ` and tail constants `C ≥ 0`, `r₁`, and `s = 50 w²⁴` with `w ≥ 2`, `2r₁ ≤ w`,
`32768 H ≤ w`, `H = 2304 C + 36`, `R = √(s/50)`:
- the trial is `qOut` at every vertex at least `3R` from `o`;
- the references are `f`'s chord angles on every face with every corner at least `3R` from `o`;
- on every face with a corner within `3R + 1` of `o`, the references sum to `π` and the trial's sines are at least
  `min τ (3/32)`;
- the trial's squared angle errors against the references on those faces sum to at most `109440 H'²/w¹⁸`,
  `H' = 1088 H + 49152`;
- within `3R + 1` of `o` the references' corner sum minus `2π` is the load;
- the load vanishes within `2R − 1` of `o` and from `3R + 1` on;
- against every row of sine margin `τ' > 0` the load has dual size at most `97280 (64 H + 24576)/(w³ τ')`. -/
theorem cone_assembly (hP : N.IsPrimeSixNet) (hV : 5 ≤ N.V) {h₀ : Fin N.V} {Z : N.FlatPt ≃ₜ OnePoint ℂ}
    {f : N.FlatPt → ℂ} (hU : IsUniformizer hP h₀ Z f) {s : ℝ} (hsep : N.FlatConeSeparated s)
    (hfar : ∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀))
    {o : Fin N.V} (ho : N.deg o ≠ 6) {q : ConeLabel → ℝ} (hq : IsCornerRow (N.deg o) q) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ∀ P : ConeLabel, 1 ≤ P.2.1 → ∀ j i, τ ≤ Real.sin (labAngle q (coneFace (N.deg o) P j) i))
    {C r₁ : ℝ} (hC : 0 ≤ C)
    (htail : ∀ P : ConeLabel, 1 ≤ P.2.1 → r₁ ≤ coneR P → ∀ j : Fin 6,
      |cornerDev (N.deg o) q (coneNbr (N.deg o) j P) - cornerDev (N.deg o) q P| ≤
        C * Real.log (coneR P) ^ 3 / coneR P ^ 2)
    {w : ℝ} (hs : s = 50 * w ^ 24) (hw : 2 ≤ w) (hwr : 2 * r₁ ≤ w) (hwC : 32768 * (2304 * C + 36) ≤ w) :
    (∀ x, ENNReal.ofReal (3 * √(s / 50)) ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) →
      coneTrial N hP.1 f o q s x = DiscBound.qOut hP.1 f x) ∧
    (∀ g : Fin N.V × Fin N.V × Fin N.V,
      (∀ k, ENNReal.ofReal (3 * √(s / 50)) ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g k))) →
      ∀ j, coneRef N hP.1 f o q s g j = chordAngle (fun v => f (N.vtxPt hP.1 v)) g j) ∧
    (∀ g ∈ N.faces,
      (∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) →
      ∑ j, coneRef N hP.1 f o q s g j = π ∧
        ∀ j, min τ (3 / 32) ≤ Real.sin (N.angle (coneTrial N hP.1 f o q s) g j)) ∧
    (N.faces.map fun g =>
      if ∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)
      then ∑ j, (N.angle (coneTrial N hP.1 f o q s) g j - coneRef N hP.1 f o q s g j) ^ 2 else 0).sum ≤
      109440 * (1088 * (2304 * C + 36) + 49152) ^ 2 / w ^ 18 ∧
    (∀ v, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) ≤ ENNReal.ofReal (3 * √(s / 50) + 1) →
      cornerStar N (coneRef N hP.1 f o q s) v - 2 * π = coneLoad N hP.1 f o q s v) ∧
    (∀ v, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) ≤ ENNReal.ofReal (2 * √(s / 50) - 1) ∨
        ENNReal.ofReal (3 * √(s / 50) + 1) ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) →
      coneLoad N hP.1 f o q s v = 0) ∧
    ∀ (q' : Fin N.V → ℝ) (free : Finset (Fin N.V)) (τ' : ℝ), 0 < τ' → N.SineMargin q' τ' →
      N.DualLe free q' (coneLoad N hP.1 f o q s) (97280 * (64 * (2304 * C + 36) + 24576) / (w ^ 3 * τ')) := by
  obtain ⟨hRw, hR, hsb, hε⟩ := cone_scale hs hw
  have hR0 : 0 < √(s / 50) := by linarith
  have hd45 : N.deg o = 4 ∨ N.deg o = 5 := by
    rcases deg_mem hP hV o with h | h | h
    exacts [Or.inl h, Or.inr h, absurd h ho]
  have hd5 : N.deg o ≤ 5 := by rcases hd45 with h | h <;> omega
  -- the levels
  obtain ⟨hL₁, hRL₁, hL₁R, hL₁₂, hL₂R, hL₂5, hLM⟩ := cone_levels hsb hR
  unfold coneTrial coneRef coneLoad
  generalize ⌈√(s / 50)⌉₊ = L₁ at hL₁ hRL₁ hL₁R hL₁₂ ⊢
  generalize ⌊8 * √(s / 50) / √3⌋₊ = L₂ at hL₁₂ hL₂R hL₂5 hLM ⊢
  have hL : L₂ + 1 < L₂ + 2 := by omega
  have hL₂1 : 1 ≤ L₂ := by
    have : (1 : ℝ) ≤ L₂ := by
      have : 0 ≤ 2 * (3 * √(s / 50) + 1) / √3 := by positivity
      linarith
    exact_mod_cast this
  -- the constants
  have hη := matchEta_cone_le hd45 hC hw (L₁ := L₁) (L₂ := L₂) (by rw [← hRw]; exact hRL₁) hL₂1
    (by rw [← hRw]; exact hL₂5)
  have e162 : 2 * (s / 50) - 162 = 2 * w ^ 24 - 162 := by rw [hs]; ring
  have hT : 0 < (2 * (s / 50) - 162) ^ N.coneExp o / N.coneExp o - (L₂ : ℝ) ^ N.coneExp o / N.coneExp o -
      ((L₂ : ℝ) + 1) ^ (N.coneExp o - 1) := by
    unfold Net.coneExp
    rw [e162]
    exact hη.1
  have hη0 : 0 ≤ collarEta N o C s L₁ L₂ := by
    unfold collarEta Net.coneExp
    rw [e162]
    exact hη.2.1
  have hηle : collarEta N o C s L₁ L₂ ≤ (2304 * C + 36) / w ^ 21 := by
    unfold collarEta Net.coneExp
    rw [e162]
    exact hη.2.2
  have hε0 : 0 ≤ collarEps s := by unfold collarEps; positivity
  obtain ⟨hr₁, hsmall, hE⟩ := cone_bounds hd5 hs hw hwr hwC hRL₁ hL₂5 hη0 hηle hε
  -- each face near `o`
  have hface : ∀ g ∈ N.faces,
      (∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) →
      ∑ j, collarRef N hP.1 f o q L₁ (L₂ + 2) (√(s / 50)) g j = π ∧
      (∀ j, min τ (3 / 32) ≤ Real.sin (N.angle (collarTrial N hP.1 f o q L₁ (L₂ + 2) (√(s / 50))) g j)) ∧
      ∀ j, |N.angle (collarTrial N hP.1 f o q L₁ (L₂ + 2) (√(s / 50))) g j -
        collarRef N hP.1 f o q L₁ (L₂ + 2) (√(s / 50)) g j| ≤ (1088 * (2304 * C + 36) + 49152) / w ^ 21 := by
    rintro g hg ⟨a, ha⟩
    have H := fun j => collar_face hP hV hU hsb hsep hfar ho hR hq hτ0 hτ hC htail hL₁ hr₁ hL hLM hT hL₁R hL₂R
      hsmall hg ha j
    refine ⟨?_, fun j => (H j).2.2.1, fun j => (H j).2.2.2.1.trans hE⟩
    unfold collarRef
    exact sum_blendRef (H 0).2.1 (Or.inr (H 0).1)
  refine ⟨fun x hx => ?_, fun g hg j => ?_, fun g hg hga => ⟨(hface g hg hga).1, (hface g hg hga).2.1⟩,
    (sum_sq_near_le hP hV hsep (by linarith) ho (by positivity) fun g hg hga => (hface g hg hga).2.2).trans
      (cone_sq_le hs hw),
    fun v hv => collar_defect hP hV hU hsb hsep hfar ho hq hL hL₂R hLM (√(s / 50)) hv, fun v hv => ?_,
    fun q' free τ' hτ' hq' => ?_⟩
  · -- the trial is `qOut` from `3R` on
    have h3 : 3 * √(s / 50) ≤ (edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x)).toReal := by
      rw [← ofReal_toReal_edist hP] at hx
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hx
    have h0 : collarChi N hP.1 o (√(s / 50)) x = 0 := collarWeight_eq_zero hR0 h3
    simp only [collarTrial, blendRow, h0, zero_mul, add_zero]
  · -- the references are the chord angles where every corner is from `3R` on
    have h0 : ∀ k, collarChi N hP.1 o (√(s / 50)) (N.faceVertex g k) = 0 := fun k => by
      have hk := hg k
      rw [← ofReal_toReal_edist hP] at hk
      exact collarWeight_eq_zero hR0 ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hk)
    simp only [collarRef, blendRef, meanBlend_const h0, zero_mul, add_zero]
  · -- the load vanishes within `2R − 1` and from `3R + 1` on
    refine collarLoad_eq_zero hP f o q L₁ (L₂ + 2) hR0 ?_
    rcases hv with hv | hv
    · exact Or.inl (ENNReal.toReal_le_of_le_ofReal (by linarith) hv)
    · refine Or.inr ?_
      rw [← ofReal_toReal_edist hP] at hv
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hv
  · -- the load's dual size
    have hBb : ∀ v, |collarLoad N hP.1 f o q L₁ (L₂ + 2) (√(s / 50)) v| ≤
        4 / √(s / 50) * (64 * collarEta N o C s L₁ L₂ + collarEps s) :=
      abs_collarLoad_le hP hV hU hsb hsep hfar ho hR hq hτ0 hτ hC htail hL₁ hr₁ hL hLM hT hL₁R hL₂R hsmall
    have hS := sum_abs_le_near hP hV hsep (by linarith) ho (D := 3 * √(s / 50) + 1) (by positivity) hBb
      fun v hv => collarLoad_eq_zero hP f o q L₁ (L₂ + 2) hR0 (Or.inr hv)
    refine dualLe_mono (dualLe_collarLoad hP hV hU hsb hsep hfar ho hq hτ0 hτ hL hL₂R hLM hτ' hq') ?_
    calc √(3 * (L₂ : ℝ)) * (∑ v, |collarLoad N hP.1 f o q L₁ (L₂ + 2) (√(s / 50)) v|) / τ' ≤
          √(3 * (L₂ : ℝ)) * (380 * (3 * √(s / 50) + 1 + 1) ^ 2 *
            (4 / √(s / 50) * (64 * collarEta N o C s L₁ L₂ + collarEps s))) / τ' :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg _)) hτ'.le
      _ ≤ 97280 * (64 * (2304 * C + 36) + 24576) / w ^ 3 / τ' :=
          div_le_div_of_nonneg_right (cone_dual_le hs hw hL₂5 hη0 hηle hε0 hε) hτ'.le
      _ = 97280 * (64 * (2304 * C + 36) + 24576) / (w ^ 3 * τ') := by rw [div_div]

/-- **The assembly about a cone point as `s → ∞`** (E1C-PLAN §1, the desk's existential constants): for `d ≠ 6` and a
corner row `q` of degree `d` there is `τ > 0` (the row's sine margin, capped at `3/32`) such that for every `δ > 0`
there is `s₀`, chosen before the net, with: for every net with its uniformizer, `s ≥ s₀` and every cone point `o` of
degree `d`, the conclusions of `cone_assembly` hold with margin `τ`, the squared errors summing to at most `δ` and the
load's dual size at most `δ/τ'` against every row of sine margin `τ'`. -/
theorem cone_assembly_tendsto {d : ℕ} (hd : d ≠ 6) {q : ConeLabel → ℝ} (hq : IsCornerRow d q) :
    ∃ τ > 0, ∀ δ > 0, ∃ s₀ : ℝ, ∀ (N : Net) (hP : N.IsPrimeSixNet), 5 ≤ N.V → ∀ (h₀ : Fin N.V)
      (Z : N.FlatPt ≃ₜ OnePoint ℂ) (f : N.FlatPt → ℂ), IsUniformizer hP h₀ Z f → ∀ s : ℝ, s₀ ≤ s →
      N.FlatConeSeparated s →
      (∀ c : Fin N.V, N.deg c ≠ 6 → ENNReal.ofReal (s / 8) ≤ edist (N.vtxPt hP.1 c) (N.vtxPt hP.1 h₀)) →
      ∀ o : Fin N.V, N.deg o = d →
      (∀ x, ENNReal.ofReal (3 * √(s / 50)) ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 x) →
        coneTrial N hP.1 f o q s x = DiscBound.qOut hP.1 f x) ∧
      (∀ g : Fin N.V × Fin N.V × Fin N.V,
        (∀ k, ENNReal.ofReal (3 * √(s / 50)) ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g k))) →
        ∀ j, coneRef N hP.1 f o q s g j = chordAngle (fun v => f (N.vtxPt hP.1 v)) g j) ∧
      (∀ g ∈ N.faces,
        (∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)) →
        ∑ j, coneRef N hP.1 f o q s g j = π ∧ ∀ j, τ ≤ Real.sin (N.angle (coneTrial N hP.1 f o q s) g j)) ∧
      (N.faces.map fun g =>
        if ∃ a, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 (N.faceVertex g a)) ≤ ENNReal.ofReal (3 * √(s / 50) + 1)
        then ∑ j, (N.angle (coneTrial N hP.1 f o q s) g j - coneRef N hP.1 f o q s g j) ^ 2 else 0).sum ≤ δ ∧
      (∀ v, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) ≤ ENNReal.ofReal (3 * √(s / 50) + 1) →
        cornerStar N (coneRef N hP.1 f o q s) v - 2 * π = coneLoad N hP.1 f o q s v) ∧
      (∀ v, edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) ≤ ENNReal.ofReal (2 * √(s / 50) - 1) ∨
          ENNReal.ofReal (3 * √(s / 50) + 1) ≤ edist (N.vtxPt hP.1 o) (N.vtxPt hP.1 v) →
        coneLoad N hP.1 f o q s v = 0) ∧
      ∀ (q' : Fin N.V → ℝ) (free : Finset (Fin N.V)) (τ' : ℝ), 0 < τ' → N.SineMargin q' τ' →
        N.DualLe free q' (coneLoad N hP.1 f o q s) (δ / τ') := by
  obtain ⟨τq, hτq0, hτq⟩ := hq.sine
  obtain ⟨C, r₁, hr₁2, htail⟩ := hq.tail
  obtain ⟨C', hC', htail'⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ P : ConeLabel, 1 ≤ P.2.1 → r₁ ≤ coneR P → ∀ j : Fin 6,
      |cornerDev d q (coneNbr d j P) - cornerDev d q P| ≤ C' * Real.log (coneR P) ^ 3 / coneR P ^ 2 := by
    refine ⟨max C 0, le_max_right _ _, fun P hP1 hPr j => (htail P hP1 hPr j).trans ?_⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (Real.log_nonneg (by linarith)) 3)) (sq_nonneg _)
  refine ⟨min τq (3 / 32), lt_min hτq0 (by norm_num), fun δ hδ => ?_⟩
  obtain ⟨W, hW2, hWr, hWC, hWd, hWg⟩ : ∃ W : ℝ, 2 ≤ W ∧ 2 * r₁ ≤ W ∧ 32768 * (2304 * C' + 36) ≤ W ∧
      109440 * (1088 * (2304 * C' + 36) + 49152) ^ 2 / δ ≤ W ∧
      97280 * (64 * (2304 * C' + 36) + 24576) / δ ≤ W :=
    ⟨max 2 (max (2 * r₁) (max (32768 * (2304 * C' + 36)) (max (109440 * (1088 * (2304 * C' + 36) + 49152) ^ 2 / δ)
        (97280 * (64 * (2304 * C' + 36) + 24576) / δ)))),
      le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _),
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)⟩
  refine ⟨50 * W ^ 24, fun N hP hV h₀ Z f hU s hs hsep hfar o hdo => ?_⟩
  subst hdo
  have hW0 : 0 ≤ W := by linarith
  have hs0 : 0 ≤ s / 50 := by
    have : 0 ≤ 50 * W ^ 24 := by positivity
    linarith
  obtain ⟨w, hw24, hw0⟩ : ∃ w : ℝ, w ^ 24 = s / 50 ∧ 0 ≤ w :=
    ⟨_, Real.rpow_inv_natCast_pow hs0 (by norm_num), Real.rpow_nonneg hs0 _⟩
  have hWw : W ≤ w := by
    rw [← pow_le_pow_iff_left₀ hW0 hw0 (by norm_num : (24 : ℕ) ≠ 0), hw24]
    linarith
  have hw2 : 2 ≤ w := hW2.trans hWw
  have hwpos : 0 < w := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hsw : s = 50 * w ^ 24 := by rw [hw24]; ring
  obtain ⟨ha, hb, hc, hdd, he, hf, hg⟩ := cone_assembly hP hV hU hsep hfar hd hq hτq0 hτq hC' htail' hsw hw2
    (hWr.trans hWw) (hWC.trans hWw)
  refine ⟨ha, hb, hc, hdd.trans ?_, he, hf, fun q' free τ' hτ' hq' => dualLe_mono (hg q' free τ' hτ' hq') ?_⟩
  · have h18 : w ≤ w ^ 18 := le_self_pow₀ hw1 (by norm_num)
    have h1 := (div_le_iff₀ hδ).1 (hWd.trans hWw)
    refine (div_le_iff₀ (pow_pos hwpos 18)).2 ?_
    nlinarith [mul_le_mul_of_nonneg_left h18 hδ.le]
  · have h3 : w ≤ w ^ 3 := le_self_pow₀ hw1 (by norm_num)
    have h1 := (div_le_iff₀ hδ).1 (hWg.trans hWw)
    have hA : 97280 * (64 * (2304 * C' + 36) + 24576) ≤ δ * w ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left h3 hδ.le]
    calc 97280 * (64 * (2304 * C' + 36) + 24576) / (w ^ 3 * τ') =
          97280 * (64 * (2304 * C' + 36) + 24576) / w ^ 3 / τ' := by rw [div_div]
      _ ≤ δ / τ' := div_le_div_of_nonneg_right ((div_le_iff₀ (pow_pos hwpos 3)).2 hA) hτ'.le

end

end FixedSep.ConeAssembly
