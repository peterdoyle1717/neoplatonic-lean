import IdealPrime.OwnFace

/-!
# F1: the long own side

`notes/g1-specs/2026-11-05-idealprime-localization.md` §5 (audit change 4). In F1 the own side has length `5/2`, from
the integer end `A` (a kept spoke) to the half-integer end `C`. In the frame `A = −1`, `m₁ = 1`, `C = 3/2`,
`W = s + ih`, `m₂ = 3/2 + u + iv`, the across vertex `c` and the arm bound at `m₂` give `u ≥ q − 1/2` (`f1_u`), the
angle budget gives `s² + h² ≤ 1/2` and `γ + δ ≥ π/3`, and the plane core (`f1_core`) gives `γ + δ < π/3`.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset ComplexConjugate
open scoped Real

noncomputable section

/-! ## The plane core -/

/-- F1, fact 4: the across vertex `z_c = a + ib` (`H|z_c + 1|² = 4`, `4H|z_c − 3/2|² = 1`, `b ≥ 0`) and the arm bound
at the mark `3/2 + u + iv` push the mark past `3/2 + q − 1/2`. -/
theorem f1_u {q H a b u v : ℝ} (hq : 543 / 1000 < q) (hHq : q ≤ H) (hH1 : H ≤ 1) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (huv : u ^ 2 + v ^ 2 ≤ 1 / 4) (hA : H * ((a + 1) ^ 2 + b ^ 2) = 4) (hB : 4 * H * ((a - 3 / 2) ^ 2 + b ^ 2) = 1)
    (harm : q ≤ H * ((3 / 2 + u - a) ^ 2 + (v - b) ^ 2)) : q - 1 / 2 ≤ u := by
  have ha : H * a = 3 / 4 + H / 4 := by linear_combination (4 * hA - hB) / 20
  have hz : H * (a ^ 2 + b ^ 2) = 5 / 2 - 3 * H / 2 := by linear_combination hA - 2 * ha
  have hHb : 0 ≤ H * b * v := mul_nonneg (mul_nonneg (by linarith) hb) hv
  have e : H * ((3 / 2 + u - a) ^ 2 + (v - b) ^ 2) =
      H * (u ^ 2 + v ^ 2) + (5 * H - 3) * u / 2 + 1 / 4 - 2 * (H * b * v) := by
    linear_combination (-(3 + 2 * u)) * ha + hz
  rw [e] at harm
  have hHuv : H * (u ^ 2 + v ^ 2) ≤ H * (1 / 4) := mul_le_mul_of_nonneg_left huv (by linarith)
  have hu2 : -(1 / 2) ≤ u :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg v] : u ^ 2 ≤ (1 / 2) ^ 2) (by norm_num)).1
  rcases lt_or_ge H (3 / 5) with hH | hH3'
  · -- `H < 3/5`: the arm bound would give `q ≤ 1 - H ≤ 1 - q`
    have := mul_nonneg (show (0 : ℝ) ≤ 3 - 5 * H by linarith) (show (0 : ℝ) ≤ u + 1 / 2 by linarith)
    linarith
  have hH3 : 0 ≤ 5 * H - 3 := by linarith
  by_contra hc; push Not at hc
  rcases le_or_gt u 0 with hu | hu
  · have : (5 * H - 3) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hH3 hu
    linarith
  · have : (5 * H - 3) * u ≤ 2 * u := mul_le_mul_of_nonneg_right (by linarith) hu.le
    linarith

theorem sqrt3_gt : (1.732 : ℝ) < √3 := by
  rw [show (1.732 : ℝ) = √(1.732 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `sδ (1 + √3 g) < cδ (√3 − g)` from `sδ² (4 + 4g²) < (√3 − g)²`. -/
theorem delta_bound {sd cd g : ℝ} (hcd : 0 ≤ cd) (hsc : sd ^ 2 + cd ^ 2 = 1) (hg1 : g < 1)
    (hlt : sd ^ 2 * (4 + 4 * g ^ 2) < (√3 - g) ^ 2) : sd * (1 + √3 * g) < cd * (√3 - g) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < √3 - g := by linarith [sqrt3_gt]
  have hr : 0 ≤ cd * (√3 - g) := mul_nonneg hcd hp.le
  have : (sd * (1 + √3 * g)) ^ 2 < (cd * (√3 - g)) ^ 2 := by
    have hc2 : cd ^ 2 = 1 - sd ^ 2 := by linarith
    have e : (cd * (√3 - g)) ^ 2 - (sd * (1 + √3 * g)) ^ 2 = (√3 - g) ^ 2 - sd ^ 2 * (4 + 4 * g ^ 2) := by
      have : (cd * (√3 - g)) ^ 2 - (sd * (1 + √3 * g)) ^ 2 =
          cd ^ 2 * (√3 - g) ^ 2 - sd ^ 2 * (1 + 2 * √3 * g + √3 ^ 2 * g ^ 2) := by ring
      rw [this, hc2, h3]; ring_nf; rw [h3]; ring
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hr this

/-- The sine of `γ + δ − π/3`, times `2|W − A||m₂ − W|`, from `cross ≤ g · dot` and the `δ` bound. -/
theorem sine_neg {cr dt sd cd g : ℝ} (hdt : 0 < dt) (hsd : 0 ≤ sd) (hcd : 0 ≤ cd) (hcr : cr ≤ g * dt)
    (hδ : sd * (1 + √3 * g) < cd * (√3 - g)) : cr * (cd + √3 * sd) + dt * (sd - √3 * cd) < 0 := by
  have hcp : 0 ≤ cd + √3 * sd := add_nonneg hcd (mul_nonneg (Real.sqrt_nonneg 3) hsd)
  calc cr * (cd + √3 * sd) + dt * (sd - √3 * cd) ≤ g * dt * (cd + √3 * sd) + dt * (sd - √3 * cd) := by
        linarith [mul_le_mul_of_nonneg_right hcr hcp]
    _ = dt * (sd * (1 + √3 * g) - cd * (√3 - g)) := by ring
    _ < 0 := mul_neg_of_pos_of_neg hdt (by linarith)

/-- Fact 5 and the frame bounds. -/
theorem f1_bounds {q s h u v : ℝ} (hq : 543 / 1000 < q) (hu : q - 1 / 2 ≤ u) (huv : u ^ 2 + v ^ 2 ≤ 1 / 4)
    (h1 : 1 ≤ (1 - s) ^ 2 + h ^ 2) (hA : 1 ≤ (1 + s) ^ 2 + h ^ 2)
    (hA' : q * ((1 + s) ^ 2 + h ^ 2) ≤ 1) (hdot : s ^ 2 + h ^ 2 ≤ 1 / 2) :
    s ≤ 0.2105 ∧ -1 / 4 ≤ s ∧ 0.043 < u ∧ v ≤ 1 / 2 ∧ h ≤ 3 / 4 := by
  have hq0 : 0 < q := by linarith
  have hs_up : 4 * s * q ≤ 1 - q := by
    have e : q * ((1 + s) ^ 2 + h ^ 2) - q * ((1 - s) ^ 2 + h ^ 2) = 4 * s * q := by ring
    have := mul_le_mul_of_nonneg_left h1 hq0.le
    linarith
  refine ⟨?_, ?_, by linarith, ?_, ?_⟩
  · by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_right hc hq0
    linarith
  · nlinarith
  · have : v ^ 2 ≤ (1 / 2) ^ 2 := by linarith [sq_nonneg u]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) this
  · have : h ^ 2 ≤ (3 / 4) ^ 2 := by linarith [sq_nonneg s]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) this

/-- F1, facts 5–7 in the `S`-frame (`A = −1`, `m₁ = 1`, `m₂ = 3/2 + u + iv`, `W = s + ih`): with
`dot = ⟨W − A, m₂ − W⟩ > 0` and `cross = (W − A) × (m₂ − W)`, and `δ` of sine `sd ≤ 1/|m₂ − W|`, cosine `cd ≥ 0`,
the sine of `γ + δ − π/3` (`γ` the angle of `m₂ − W` from `W − A`) is negative. -/
theorem f1_core {q s h u v sd cd : ℝ} (hq : 543 / 1000 < q) (hu : q - 1 / 2 ≤ u) (huv : u ^ 2 + v ^ 2 ≤ 1 / 4)
    (hv : 0 ≤ v) (hh : 0 ≤ h) (h1 : 1 ≤ (1 - s) ^ 2 + h ^ 2) (hA : 1 ≤ (1 + s) ^ 2 + h ^ 2)
    (hA' : q * ((1 + s) ^ 2 + h ^ 2) ≤ 1) (hdot : s ^ 2 + h ^ 2 ≤ 1 / 2)
    (hsd : 0 ≤ sd) (hcd : 0 ≤ cd) (hsc : sd ^ 2 + cd ^ 2 = 1)
    (hsdd : sd ^ 2 * ((3 / 2 + u - s) ^ 2 + (v - h) ^ 2) ≤ 1) :
    0 < (1 + s) * (3 / 2 + u - s) + h * (v - h) ∧
    ((1 + s) * (v - h) - h * (3 / 2 + u - s)) * (cd + √3 * sd) +
      ((1 + s) * (3 / 2 + u - s) + h * (v - h)) * (sd - √3 * cd) < 0 := by
  obtain ⟨hs3, hs4, hu8, hv2, hh2⟩ := f1_bounds hq hu huv h1 hA hA' hdot
  have h3l := sqrt3_gt
  generalize hX : 3 / 2 + u - s = X at hsdd ⊢
  generalize hY : v - h = Y at hsdd ⊢
  have hXl : 1.3325 ≤ X := by linarith
  have h1s : 3 / 4 ≤ 1 + s := by linarith
  have hYl : -(3 / 4) ≤ Y := by linarith
  have hdotp : 0 < (1 + s) * X + h * Y := by
    have e1 : 3 / 4 * 1.3325 ≤ (1 + s) * X := mul_le_mul h1s hXl (by norm_num) (by linarith)
    have e2 : -(1 / 2) ≤ h * Y := by
      have : h * Y = h * v - h ^ 2 := by rw [← hY]; ring
      have := mul_nonneg hh hv
      linarith [sq_nonneg s]
    linarith
  refine ⟨hdotp, ?_⟩
  have hsdX : sd ^ 2 * X ^ 2 ≤ 1 := by
    have := mul_nonneg (sq_nonneg sd) (sq_nonneg Y)
    linarith [show sd ^ 2 * (X ^ 2 + Y ^ 2) = sd ^ 2 * X ^ 2 + sd ^ 2 * Y ^ 2 by ring]
  rcases lt_or_ge h (1 / 5) with hh5 | hh5
  · -- `g = 1/3`
    have hs2 : s < 0.0203 := by
      by_contra hc; push Not at hc
      have e1 : 0 ≤ 1 - s := by linarith
      have e2 : 1 - s ≤ 0.9797 := by linarith
      have e3 : (1 - s) ^ 2 ≤ 0.9797 ^ 2 := pow_le_pow_left₀ e1 e2 2
      have e4 : h ^ 2 < (1 / 5) ^ 2 := pow_lt_pow_left₀ hh5 hh (by norm_num)
      linarith
    have hX2 : 1.5227 ≤ X := by linarith
    have hXX : 1.5227 ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by norm_num) hX2 2
    refine sine_neg (g := 1 / 3) hdotp hsd hcd ?_ (delta_bound hcd hsc (by norm_num) ?_)
    · have e1 : (1 + s) * (Y - X / 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have e2 : 0 ≤ h * (X + Y / 3) := mul_nonneg hh (by linarith)
      linarith
    · have e1 : sd ^ 2 * 1.5227 ^ 2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hXX (sq_nonneg sd)) hsdX
      have e2 : 1.3986 < √3 - 1 / 3 := by linarith
      have e3 : 1.3986 ^ 2 < (√3 - 1 / 3) ^ 2 := pow_lt_pow_left₀ e2 (by norm_num) (by norm_num)
      norm_num at e1 e3 ⊢
      linarith
  · -- `g = 1/10`
    have hXX : 1.3325 ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by norm_num) hXl 2
    refine sine_neg (g := 1 / 10) hdotp hsd hcd ?_ (delta_bound hcd hsc (by norm_num) ?_)
    · have e2 : 1.25 * h ≤ h * (X + Y / 10) := by
        have : 1.25 ≤ X + Y / 10 := by linarith
        have := mul_le_mul_of_nonneg_left this hh
        linarith
      rcases le_or_gt (Y - X / 10) 0 with hn | hn
      · have e1 : (1 + s) * (Y - X / 10) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hn
        linarith
      · have e1 : (1 + s) * (Y - X / 10) ≤ 1.22 * (Y - X / 10) := mul_le_mul_of_nonneg_right (by linarith) hn.le
        have : Y - X / 10 ≤ 0.3668 - h := by linarith
        linarith
    · have e1 : sd ^ 2 * 1.3325 ^ 2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hXX (sq_nonneg sd)) hsdX
      have e2 : 1.632 < √3 - 1 / 10 := by linarith
      have e3 : 1.632 ^ 2 < (√3 - 1 / 10) ^ 2 := pow_lt_pow_left₀ e2 (by norm_num) (by norm_num)
      norm_num at e1 e3 ⊢
      linarith


/-- **The plane core with its angles**: `dot = r cos γ`, `cross = r sin γ` (the angle of `m₂ − W` from `W − A`), `δ` the
angle of the chunk after `m₂`, with `π/3 ≤ γ + δ`, `γ ≤ π/3`, `0 ≤ δ ≤ π/3`, against the frame facts. -/
theorem f1_angles {q H s h u v a b r γ δ : ℝ} (hq : 543 / 1000 < q) (hHq : q ≤ H) (hH1 : H ≤ 1) (hb : 0 ≤ b)
    (hv : 0 ≤ v) (huv : u ^ 2 + v ^ 2 ≤ 1 / 4) (hA : H * ((a + 1) ^ 2 + b ^ 2) = 4)
    (hB : 4 * H * ((a - 3 / 2) ^ 2 + b ^ 2) = 1) (harm : q ≤ H * ((3 / 2 + u - a) ^ 2 + (v - b) ^ 2))
    (hh : 0 ≤ h) (h1 : 1 ≤ (1 - s) ^ 2 + h ^ 2) (hAW : 1 ≤ (1 + s) ^ 2 + h ^ 2)
    (hA' : q * ((1 + s) ^ 2 + h ^ 2) ≤ 1) (hdot : s ^ 2 + h ^ 2 ≤ 1 / 2) (hr : 0 < r)
    (hcos : (1 + s) * (3 / 2 + u - s) + h * (v - h) = r * Real.cos γ)
    (hsin : (1 + s) * (v - h) - h * (3 / 2 + u - s) = r * Real.sin γ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ π / 3) (hsdd : Real.sin δ ^ 2 * ((3 / 2 + u - s) ^ 2 + (v - h) ^ 2) ≤ 1)
    (hγ : γ ≤ π / 3) (hγδ : π / 3 ≤ γ + δ) : False := by
  have hpi := Real.pi_pos
  have hu := f1_u hq hHq hH1 hb hv huv hA hB harm
  have hsd : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith)
  have hcd : 0 ≤ Real.cos δ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  obtain ⟨-, hlt⟩ := f1_core hq hu huv hv hh h1 hAW hA' hdot hsd hcd (Real.sin_sq_add_cos_sq δ) hsdd
  rw [hcos, hsin] at hlt
  have e : r * Real.sin γ * (Real.cos δ + √3 * Real.sin δ) + r * Real.cos γ * (Real.sin δ - √3 * Real.cos δ) =
      2 * r * Real.sin (γ + δ - π / 3) := by
    rw [Real.sin_sub, Real.sin_add, Real.cos_add, Real.sin_pi_div_three, Real.cos_pi_div_three]; ring
  rw [e] at hlt
  have : 0 ≤ Real.sin (γ + δ - π / 3) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * r) this
  linarith


/-! ## The frame of the own side -/

/-- In a unit frame `e`, read with orientation `ε = ±1`: dot products are kept. -/
theorem edir_dot {ε : ℝ} (hε : ε ^ 2 = 1) {e : ℂ} (he : ‖e‖ = 1) (w w' : ℂ) :
    (ε * dot w e) * (ε * dot w' e) + cross e w * cross e w' = dot w w' := by
  have h := sq_norm_eq e
  rw [he] at h
  simp only [dot, cross]
  linear_combination ((w.re * e.re + w.im * e.im) * (w'.re * e.re + w'.im * e.im)) * hε -
    (w.re * w'.re + w.im * w'.im) * h

/-- … and cross products are multiplied by `ε`. -/
theorem edir_cross (ε : ℝ) {e : ℂ} (he : ‖e‖ = 1) (w w' : ℂ) :
    (ε * dot w e) * cross e w' - cross e w * (ε * dot w' e) = ε * cross w w' := by
  have h := sq_norm_eq e
  rw [he] at h
  simp only [dot, cross]
  linear_combination (-ε * (w.re * w'.im - w.im * w'.re)) * h

/-- The frame reading of a point of the chart: `A ↦ −1`, `A + ε e ↦ 0`. -/
def sx (ε : ℝ) (A e P : ℂ) : ℝ := ε * dot (P - A) e - 1

def sy (A e P : ℂ) : ℝ := cross e (P - A)

theorem sx_sub (ε : ℝ) (A e P Q : ℂ) : sx ε A e P - sx ε A e Q = ε * dot (P - Q) e := by
  simp only [sx, dot, Complex.sub_re, Complex.sub_im]; ring

theorem sy_sub (A e P Q : ℂ) : sy A e P - sy A e Q = cross e (P - Q) := by
  simp only [sy, cross, Complex.sub_re, Complex.sub_im]; ring

theorem edir_dist {ε : ℝ} (hε : ε ^ 2 = 1) {e : ℂ} (he : ‖e‖ = 1) (A P Q : ℂ) :
    (sx ε A e P - sx ε A e Q) ^ 2 + (sy A e P - sy A e Q) ^ 2 = ‖P - Q‖ ^ 2 := by
  rw [sx_sub, sy_sub, sq, sq, edir_dot hε he, sq_norm_eq]; simp only [dot]; ring

theorem sx_line {ε : ℝ} (hε : ε ^ 2 = 1) {e : ℂ} (he : ‖e‖ = 1) (A : ℂ) (t : ℝ) :
    sx ε A e (A + ((ε * t : ℝ) : ℂ) * e) = t - 1 := by
  have h := sq_norm_eq e
  rw [he] at h
  simp only [sx, dot, add_sub_cancel_left, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination t * hε - ε ^ 2 * t * h

theorem sy_line (A e : ℂ) (t : ℝ) : sy A e (A + (t : ℂ) * e) = 0 := by
  simp only [sy, cross, add_sub_cancel_left, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring


/-- **F1 in the chart** (`W = 0`): the own side `A → m₁ → C` along `ε e` (`ε = 1` when the polygon runs `A → C`,
`ε = −1` when it runs `C → A`), `W`, `m₂` and `z_c` on its left; the data of `f1_angles` read in the frame. -/
theorem f1_frame {ε q H r γ δ : ℝ} (hε : ε ^ 2 = 1) {A e m1 C m2 zc : ℂ} (he : ‖e‖ = 1)
    (hm1 : m1 = A + ((ε * 2 : ℝ) : ℂ) * e) (hC : C = A + ((ε * (5 / 2) : ℝ) : ℂ) * e)
    (hq : 543 / 1000 < q) (hHq : q ≤ H) (hH1 : H ≤ 1)
    (hzc : 0 ≤ cross e (zc - A)) (hm2 : 0 ≤ cross e (m2 - A)) (hW : 0 ≤ cross e (0 - A))
    (hm2C : ‖m2 - C‖ ≤ 1 / 2) (hcA : H * ‖zc - A‖ ^ 2 = 4) (hcC : 4 * H * ‖zc - C‖ ^ 2 = 1)
    (harm : q ≤ H * ‖m2 - zc‖ ^ 2) (hm1f : 1 ≤ ‖m1‖) (hAf : 1 ≤ ‖A‖) (hAq : q * ‖A‖ ^ 2 ≤ 1)
    (hdot : dot A m1 ≤ -1 / 2) (hr : 0 < r) (hcos : dot (-A) m2 = r * Real.cos γ)
    (hsin : ε * cross (-A) m2 = r * Real.sin γ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ π / 3)
    (hsdd : Real.sin δ ^ 2 * ‖m2‖ ^ 2 ≤ 1) (hγ : γ ≤ π / 3) (hγδ : π / 3 ≤ γ + δ) : False := by
  have sxA : sx ε A e A = -1 := by simp [sx, dot]
  have syA : sy A e A = 0 := by simp [sy, cross]
  have sxm1 : sx ε A e m1 = 1 := by
    rw [hm1, show ε * 2 = ε * (2 : ℝ) from rfl, sx_line hε he]; norm_num
  have sym1 : sy A e m1 = 0 := by rw [hm1, sy_line]
  have sxC : sx ε A e C = 3 / 2 := by rw [hC, sx_line hε he]; norm_num
  have syC : sy A e C = 0 := by rw [hC, sy_line]
  have d := edir_dist hε he A
  have dm2C := d m2 C
  have dzA := d zc A
  have dzC := d zc C
  have dmz := d m2 zc
  have dm1 := d m1 0
  have dA := d A 0
  have dm2 := d m2 0
  rw [sxC, syC] at dm2C
  rw [sxA, syA] at dzA
  rw [sxC, syC] at dzC
  rw [sxm1, sym1, sub_zero] at dm1
  rw [sxA, syA, sub_zero] at dA
  rw [sub_zero] at dm2
  have fdot : (sx ε A e A - sx ε A e 0) * (sx ε A e m1 - sx ε A e 0) +
      (sy A e A - sy A e 0) * (sy A e m1 - sy A e 0) = dot A m1 := by
    rw [sx_sub, sx_sub, sy_sub, sy_sub, edir_dot hε he]; simp
  have fcos : (sx ε A e 0 - sx ε A e A) * (sx ε A e m2 - sx ε A e 0) +
      (sy A e 0 - sy A e A) * (sy A e m2 - sy A e 0) = dot (-A) m2 := by
    rw [sx_sub, sx_sub, sy_sub, sy_sub, edir_dot hε he]; simp
  have fsin : (sx ε A e 0 - sx ε A e A) * (sy A e m2 - sy A e 0) -
      (sy A e 0 - sy A e A) * (sx ε A e m2 - sx ε A e 0) = ε * cross (-A) m2 := by
    rw [sx_sub, sx_sub, sy_sub, sy_sub, edir_cross ε he]; simp
  rw [sxA, syA, sxm1, sym1] at fdot
  rw [sxA, syA] at fcos fsin
  have n2C : ‖m2 - C‖ ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hm2C 2; norm_num at this; linarith
  have nm1 : 1 ≤ ‖m1‖ ^ 2 := by have := pow_le_pow_left₀ zero_le_one hm1f 2; rwa [one_pow] at this
  have nA : 1 ≤ ‖A‖ ^ 2 := by have := pow_le_pow_left₀ zero_le_one hAf 2; rwa [one_pow] at this
  have hW' : 0 ≤ sy A e 0 := hW
  have hzc' : 0 ≤ sy A e zc := hzc
  have hm2' : 0 ≤ sy A e m2 := hm2
  clear hm1 hC hm2C hm1f hAf sxA syA sxm1 sym1 sxC syC d hW hzc hm2
  generalize sx ε A e 0 = s0 at *
  generalize sy A e 0 = h0 at *
  generalize sx ε A e m2 = x2 at *
  generalize sy A e m2 = y2 at *
  generalize sx ε A e zc = xc at *
  generalize sy A e zc = yc at *
  have e1 : (x2 - 3 / 2) ^ 2 + y2 ^ 2 = ‖m2 - C‖ ^ 2 := by rw [← dm2C]; ring
  have e2 : (xc + 1) ^ 2 + yc ^ 2 = ‖zc - A‖ ^ 2 := by rw [← dzA]; ring
  have e3 : (xc - 3 / 2) ^ 2 + yc ^ 2 = ‖zc - C‖ ^ 2 := by rw [← dzC]; ring
  have e4 : (3 / 2 + (x2 - 3 / 2) - xc) ^ 2 + (y2 - yc) ^ 2 = ‖m2 - zc‖ ^ 2 := by rw [← dmz]; ring
  have e5 : (1 - s0) ^ 2 + h0 ^ 2 = ‖m1‖ ^ 2 := by rw [← dm1]; ring
  have e6 : (1 + s0) ^ 2 + h0 ^ 2 = ‖A‖ ^ 2 := by rw [← dA]; ring
  have e7 : (3 / 2 + (x2 - 3 / 2) - s0) ^ 2 + (y2 - h0) ^ 2 = ‖m2‖ ^ 2 := by rw [← dm2]; ring
  refine f1_angles (s := s0) (h := h0) (u := x2 - 3 / 2) (v := y2) (a := xc) (b := yc) hq hHq hH1 hzc' hm2'
    (by rw [e1]; exact n2C) (by rw [e2]; exact hcA) (by rw [e3]; exact hcC) (by rw [e4]; exact harm) hW'
    (by rw [e5]; exact nm1) (by rw [e6]; exact nA) (by rw [e6]; exact hAq) (by linarith) hr
    (by linear_combination fcos + hcos) (by linear_combination fsin + hsin) hδ0 hδ (by rw [e7]; exact hsdd) hγ hγδ


/-! ## The polygon at a closest pair, centred at the other end -/

theorem sample_sub (c : ℕ → ℂ) (κ : ℕ → ℤ) (g : ℂ) (k : ℕ) :
    sample (fun j => c j - g) κ k = sample c κ k - g := by
  simp only [sample, onSide]; ring

theorem SampleData.untranslate {c : ℕ → ℂ} {κ : ℕ → ℤ} {n M : ℕ} {g : ℂ}
    (hd : SampleData (fun j => c j - g) κ n M) (hin : ∀ j, 0 < orient (c j) (c (j + 1)) 0) :
    SampleData c κ n M where
  pos := hd.pos
  mono := hd.mono
  start := hd.start
  kper := hd.kper
  cper := fun j => sub_left_inj.1 (hd.cper j)
  cv := fun j i => by have := hd.cv j i; simp only [orient_translate] at this; exact this
  inside := hin
  inj := fun j j' hj hj' h => hd.inj j j' hj hj' (by simp only [h])

variable {N : Net} {R : RivinWitness N} {e₁ e₂ : Fin 4 → ℝ}

/-- **The cusp polygon at `x` around `y`** (`cusp_from` translated back by its inside point): for `y ≠ x` closer than
a net edge, in a cusp frame at `x` with `chart y = 0`, the sampled polygon of the corners `cpt F₀ j` from the start
face, its steps `1/ρ`, its `deg x` unit marks per turn, and the arm bound at mark `j` against every `v ≠ x`. -/
theorem closest_polygon (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) {x y : Fin N.V} (hyx : y ≠ x)
    (hxy : (x, y) ∈ N.dedges) (hL : N.linkCycleB x = true) (hq : -mink (R.vec x) (R.vec y) < 1)
    (hF : CuspFrame (R.vec x) ((-mink (R.vec x) (R.vec y))⁻¹ • R.vec y) e₁ e₂) :
    ∃ (F₀ : TFace R) (Y₀ : Z2), F₀.labs.1 = x ∧ det2 F₀.pts.1 Y₀ = 1 ∧ R.lab Y₀ = y ∧
      fanB F₀ Y₀ 1 < 0 ∧ 0 ≤ fanB F₀ Y₀ 0 ∧
      SampleData (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (nper R x) (N.deg x * rhoF F₀) ∧
      (∀ k, ‖sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (k + 1) - sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) k‖ =
        1 / rhoF F₀) ∧
      MarksD (sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀)) (N.deg x * rhoF F₀) (fun j => rhoF F₀ * j) (N.deg x) ∧
      ∀ j v, v ≠ x → -mink (R.vec (N.linkIter x y j)) (R.vec v) ≤
        ht (R.vec x) (R.vec v) * ‖sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (rhoF F₀ * j) -
          chart (R.vec x) e₁ e₂ (R.vec v)‖ ^ 2 := by
  have hy0 : chart (R.vec x) e₁ e₂ (R.vec y) = 0 := by
    have hq0 : 0 < -mink (R.vec x) (R.vec y) := neg_mink_pos R hyx.symm
    have := chart_smul_m hF (-mink (R.vec x) (R.vec y))
    rwa [smul_inv_smul₀ hq0.ne'] at this
  have hdeg : N.deg x ≠ 0 := by
    obtain ⟨z, hz⟩ := exists_linkArcs_of_dedge hN hxy
    rw [← length_linkArcs hN]; exact (List.length_pos_of_mem hz).ne'
  obtain ⟨F₀, Y₀, hx, hXY, hlY, hb1, hb0⟩ := exists_start (R := R) hN hL hxy hdeg
  obtain ⟨g, hd, -, hstep, hm, -, harm⟩ := cusp_from hN hP hF F₀ Y₀ hx hXY hb0
  subst hx
  have hin : ∀ j, 0 < orient (cpt F₀ e₁ e₂ j) (cpt F₀ e₁ e₂ (j + 1)) 0 := fun j => by
    rw [← hy0]
    have := face_orient_y hF hP (fseq F₀ j) (fseq_x F₀ j) hyx hq
    rwa [fseq_far] at this
  have hs : sample (fun j => cpt F₀ e₁ e₂ j - g) (kposD F₀ Y₀) =
      fun k => sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) k - g := funext (sample_sub _ _ g)
  rw [hs] at hstep hm harm
  refine ⟨F₀, Y₀, rfl, hXY, hlY, hb1, hb0, hd.untranslate hin, fun k => ?_, ?_, fun j v hv => ?_⟩
  · have := hstep k; simp only [sub_sub_sub_cancel_right] at this; exact this
  · refine ⟨hm.mono, hm.periodic, fun j => ?_⟩
    have := hm.unit j; simp only [arcLen, sub_sub_sub_cancel_right] at this ⊢; exact this
  · have := harm j v hv; simp only [sub_sub_sub_cancel_right] at this; rw [← hlY]; exact this

/-- A sample on the side `j` is the point of `sidePt` at fan coordinate `−k/ρ`. -/
theorem sample_sidePt (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {n M : ℕ}
    (hd : SampleData (cpt F₀ e₁ e₂) (kposD F₀ Y₀) n M) {j k : ℕ} (h1 : kposD F₀ Y₀ j ≤ k)
    (h2 : (k : ℤ) ≤ kposD F₀ Y₀ (j + 1)) :
    sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) k = sidePt F₀ Y₀ e₁ e₂ j (-(k : ℝ) / rhoF F₀) := by
  have hκ := kposD_eq F₀ hXY
  have hρ : (0 : ℝ) < rhoF F₀ := by exact_mod_cast rhoF_pos F₀ hXY
  have hlt := fanB_lt F₀ hXY j
  have ht : (((((k : ℤ) - kposD F₀ Y₀ j : ℤ)) : ℝ) / ((kposD F₀ Y₀ (j + 1) - kposD F₀ Y₀ j : ℤ) : ℝ)) =
      (-(k : ℝ) / rhoF F₀ - fanB F₀ Y₀ j) / (fanB F₀ Y₀ (j + 1) - fanB F₀ Y₀ j) := by
    push_cast; rw [hκ, hκ]
    have h1 : fanB F₀ Y₀ (j + 1) - fanB F₀ Y₀ j ≠ 0 := by linarith
    have h1' : -(rhoF F₀ : ℝ) * fanB F₀ Y₀ (j + 1) - -(rhoF F₀ : ℝ) * fanB F₀ Y₀ j ≠ 0 := by
      have : -(rhoF F₀ : ℝ) * fanB F₀ Y₀ (j + 1) - -(rhoF F₀ : ℝ) * fanB F₀ Y₀ j =
        -(rhoF F₀ : ℝ) * (fanB F₀ Y₀ (j + 1) - fanB F₀ Y₀ j) := by ring
      rw [this]; exact mul_ne_zero (by linarith) h1
    rw [div_eq_div_iff h1' h1]
    field_simp
    ring
  rw [hd.sample_eq j k h1 h2, onSide, sidePt, tpar, ht]
  rfl

/-- The mark `i` on the side `j` (fan coordinate `−i` between the side's ends). -/
theorem mark_sidePt (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {n M : ℕ}
    (hd : SampleData (cpt F₀ e₁ e₂) (kposD F₀ Y₀) n M) {i j : ℕ} (h1 : fanB F₀ Y₀ (j + 1) ≤ -(i : ℝ))
    (h2 : -(i : ℝ) ≤ fanB F₀ Y₀ j) :
    sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (rhoF F₀ * i) = sidePt F₀ Y₀ e₁ e₂ j (-(i : ℝ)) := by
  have hκ := kposD_eq F₀ hXY
  have hρ : (0 : ℝ) < rhoF F₀ := by exact_mod_cast rhoF_pos F₀ hXY
  rw [sample_sidePt F₀ hXY hd]
  · congr 1; push_cast; field_simp
  · have : (kposD F₀ Y₀ j : ℝ) ≤ ((rhoF F₀ * i : ℕ) : ℝ) := by rw [hκ]; push_cast; nlinarith
    exact_mod_cast this
  · have : ((rhoF F₀ * i : ℕ) : ℝ) ≤ (kposD F₀ Y₀ (j + 1) : ℝ) := by rw [hκ]; push_cast; nlinarith
    exact_mod_cast this

/-- The side `j` along its unit direction: `sidePt j σ = cpt j + (fanB j − σ) e`. -/
theorem sidePt_dir (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {m : Fin 4 → ℝ}
    (hF : CuspFrame (R.vec F₀.labs.1) m e₁ e₂) (j : ℕ) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ∀ σ, sidePt F₀ Y₀ e₁ e₂ j σ = cpt F₀ e₁ e₂ j + ((fanB F₀ Y₀ j - σ : ℝ) : ℂ) * e := by
  have hlt := fanB_lt F₀ hXY j
  have hL := sidePt_len F₀ hXY hF j hlt.le
  rw [sidePt_right F₀ hXY] at hL
  have h0 : sidePt F₀ Y₀ e₁ e₂ j (fanB F₀ Y₀ j) = cpt F₀ e₁ e₂ j := by simp [sidePt, cpt]
  rw [h0] at hL
  have hd : (0 : ℝ) < fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1) := by linarith
  refine ⟨((fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1))⁻¹ : ℝ) * (cpt F₀ e₁ e₂ (j + 1) - cpt F₀ e₁ e₂ j), ?_, fun σ => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hd).le]
    have hL' : ‖cpt F₀ e₁ e₂ (j + 1) - cpt F₀ e₁ e₂ j‖ = fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1) := hL
    rw [hL']; field_simp
  · simp only [sidePt, cpt]
    have hne : fanB F₀ Y₀ (j + 1) - fanB F₀ Y₀ j ≠ 0 := by linarith
    have hne' : fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1) ≠ 0 := by linarith
    congr 1
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    field_simp
    ring


/-! ## The angle budget -/

theorem cos_two_thirds {θ : ℝ} (h1 : 2 * π / 3 ≤ θ) (h2 : θ ≤ π) : Real.cos θ ≤ -1 / 2 := by
  have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) h2 h1
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at this
  linarith

/-- `sin δ · |m| ≤ 1` for consecutive marks `m → m'` (or `m' → m`), `δ` the angle between them. -/
theorem sin_mark_le {m m' : ℂ} {δ : ℝ} (hm' : 1 ≤ ‖m'‖) (hd : ‖m - m'‖ ≤ 1)
    (hc : cross (m - m') m' = ‖m‖ * ‖m'‖ * Real.sin δ ∨ cross m' (m - m') = ‖m‖ * ‖m'‖ * Real.sin δ) :
    Real.sin δ ^ 2 * ‖m‖ ^ 2 ≤ 1 := by
  have l1 := lagrange (m - m') m'
  have l2 := lagrange m' (m - m')
  have hd2 : ‖m - m'‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (m - m')]
  have hp : 0 < ‖m'‖ ^ 2 := by nlinarith
  have key : (‖m‖ * ‖m'‖ * Real.sin δ) ^ 2 ≤ ‖m'‖ ^ 2 := by
    rcases hc with h | h
    · rw [← h]; nlinarith [sq_nonneg (dot (m - m') m'), mul_le_mul_of_nonneg_right hd2 hp.le]
    · rw [← h]; nlinarith [sq_nonneg (dot m' (m - m')), mul_le_mul_of_nonneg_left hd2 hp.le]
  have : ‖m'‖ ^ 2 * (Real.sin δ ^ 2 * ‖m‖ ^ 2) ≤ ‖m'‖ ^ 2 * 1 := by nlinarith
  exact le_of_mul_le_mul_left this hp

section Budget

variable {b : ℕ → ℂ} {M : ℕ} {idx : ℕ → ℕ} (hb : ConvexAround b M) (hm : MarksD b M idx 6)
  (hfar : ∀ i, i % 6 ≠ 0 → 1 ≤ ‖b (idx i)‖)
include hb hm hfar

theorem chunk_le (i : ℕ) (h1 : i % 6 ≠ 0) (h2 : (i + 1) % 6 ≠ 0) :
    ang b (idx (i + 1)) - ang b (idx i) ≤ π / 3 :=
  (hb.sweep_third (hm.mono.monotone (Nat.le_succ i)) (hm.unit i).le (hfar i h1) (hfar (i + 1) h2)).1

theorem pair_lt (i : ℕ) (h1 : i % 6 ≠ 0) (h2 : (i + 2) % 6 ≠ 0) :
    ang b (idx (i + 2)) - ang b (idx i) < π := by
  have ht := hb.marks_turn hm i
  have hle := hb.ang_mono (hm.mono.monotone (show i + 2 ≤ i + 6 by omega))
  exact hb.sweep_two (hm.mono.monotone (Nat.le_succ i)) (hm.mono.monotone (Nat.le_succ (i + 1)))
    (hm.unit i).le (hm.unit (i + 1)).le (hfar i h1) (hfar (i + 2) h2) (by linarith [Real.pi_pos])

omit hm hfar in
theorem dot_marks (i j : ℕ) :
    dot (b (idx i)) (b (idx j)) = ‖b (idx i)‖ * ‖b (idx j)‖ * Real.cos (ang b (idx j) - ang b (idx i)) := by
  rw [hb.polar_ang (idx i), hb.polar_ang (idx j), dot_polar, ← hb.polar_ang, ← hb.polar_ang]

omit hm hfar in
theorem cross_marks (i j : ℕ) :
    cross (b (idx i)) (b (idx j)) = ‖b (idx i)‖ * ‖b (idx j)‖ * Real.sin (ang b (idx j) - ang b (idx i)) := by
  rw [hb.polar_ang (idx i), hb.polar_ang (idx j), cross_polar, ← hb.polar_ang, ← hb.polar_ang]

include hb hm hfar in
/-- **The budget, the polygon running `A → m₀ → m₁ → C`** (`A` the mark `5`, `m₂` the mark `8`). -/
theorem angles_fwd :
    dot (b (idx 5)) (b (idx 7)) ≤ -1 / 2 ∧ ∃ r γ δ : ℝ, 0 < r ∧ dot (-b (idx 5)) (b (idx 8)) = r * Real.cos γ ∧
      1 * cross (-b (idx 5)) (b (idx 8)) = r * Real.sin γ ∧ 0 ≤ δ ∧ δ ≤ π / 3 ∧
      Real.sin δ ^ 2 * ‖b (idx 8)‖ ^ 2 ≤ 1 ∧ γ ≤ π / 3 ∧ π / 3 ≤ γ + δ := by
  have hpi := Real.pi_pos
  have c7 := chunk_le hb hm hfar 7 (by norm_num) (by norm_num)
  have c8 := chunk_le hb hm hfar 8 (by norm_num) (by norm_num)
  have c9 := chunk_le hb hm hfar 9 (by norm_num) (by norm_num)
  have c10 := chunk_le hb hm hfar 10 (by norm_num) (by norm_num)
  have p5 := pair_lt hb hm hfar 5 (by norm_num) (by norm_num)
  have ht := hb.marks_turn hm 5
  have m89 := hb.ang_mono (hm.mono.monotone (show 8 ≤ 9 by norm_num))
  have f5 := hfar 5 (by norm_num)
  have f7 := hfar 7 (by norm_num)
  have f8 := hfar 8 (by norm_num)
  have f9 := hfar 9 (by norm_num)
  norm_num at c7 c8 c9 c10 p5 ht
  refine ⟨?_, ‖b (idx 5)‖ * ‖b (idx 8)‖, ang b (idx 8) - ang b (idx 5) - π, ang b (idx 9) - ang b (idx 8),
    by positivity, ?_, ?_, by linarith, by linarith, ?_, by linarith, by linarith⟩
  · rw [dot_marks hb]
    have hc := cos_two_thirds (θ := ang b (idx 7) - ang b (idx 5)) (by linarith) (by linarith)
    have h1 : 1 ≤ ‖b (idx 5)‖ * ‖b (idx 7)‖ := by nlinarith
    nlinarith
  · have : dot (-b (idx 5)) (b (idx 8)) = -dot (b (idx 5)) (b (idx 8)) := by
      simp only [dot, Complex.neg_re, Complex.neg_im]; ring
    rw [this, dot_marks hb, Real.cos_sub_pi]; ring
  · have : cross (-b (idx 5)) (b (idx 8)) = -cross (b (idx 5)) (b (idx 8)) := by
      simp only [cross, Complex.neg_re, Complex.neg_im]; ring
    rw [this, cross_marks hb, Real.sin_sub_pi]; ring
  · refine sin_mark_le f9 ?_ (Or.inl ?_)
    · have := norm_sub_le_arcLen b (hm.mono.monotone (show 8 ≤ 9 by norm_num))
      rw [hm.unit 8, norm_sub_rev] at this; exact this
    · have : cross (b (idx 8) - b (idx 9)) (b (idx 9)) = cross (b (idx 8)) (b (idx 9)) := by
        simp only [cross, Complex.sub_re, Complex.sub_im]; ring
      rw [this, cross_marks hb]

include hb hm hfar in
/-- **The budget, the polygon running `C → m₁ → m₀ → A`** (`A` the mark `7`, `m₁` the mark `5`, `m₂` the mark `4`). -/
theorem angles_bwd :
    dot (b (idx 7)) (b (idx 5)) ≤ -1 / 2 ∧ ∃ r γ δ : ℝ, 0 < r ∧ dot (-b (idx 7)) (b (idx 4)) = r * Real.cos γ ∧
      (-1) * cross (-b (idx 7)) (b (idx 4)) = r * Real.sin γ ∧ 0 ≤ δ ∧ δ ≤ π / 3 ∧
      Real.sin δ ^ 2 * ‖b (idx 4)‖ ^ 2 ≤ 1 ∧ γ ≤ π / 3 ∧ π / 3 ≤ γ + δ := by
  have hpi := Real.pi_pos
  have c1 := chunk_le hb hm hfar 1 (by norm_num) (by norm_num)
  have c2 := chunk_le hb hm hfar 2 (by norm_num) (by norm_num)
  have c3 := chunk_le hb hm hfar 3 (by norm_num) (by norm_num)
  have c4 := chunk_le hb hm hfar 4 (by norm_num) (by norm_num)
  have p5 := pair_lt hb hm hfar 5 (by norm_num) (by norm_num)
  have ht := hb.marks_turn hm 1
  have m34 := hb.ang_mono (hm.mono.monotone (show 3 ≤ 4 by norm_num))
  have f3 := hfar 3 (by norm_num)
  have f4 := hfar 4 (by norm_num)
  have f5 := hfar 5 (by norm_num)
  have f7 := hfar 7 (by norm_num)
  norm_num at c1 c2 c3 c4 p5 ht
  refine ⟨?_, ‖b (idx 7)‖ * ‖b (idx 4)‖, ang b (idx 7) - ang b (idx 4) - π, ang b (idx 4) - ang b (idx 3),
    by positivity, ?_, ?_, by linarith, by linarith, ?_, by linarith, by linarith⟩
  · rw [dot_marks hb]
    have hc := cos_two_thirds (θ := ang b (idx 7) - ang b (idx 5)) (by linarith) (by linarith)
    rw [show ang b (idx 5) - ang b (idx 7) = -(ang b (idx 7) - ang b (idx 5)) by ring, Real.cos_neg]
    have h1 : 1 ≤ ‖b (idx 7)‖ * ‖b (idx 5)‖ := by nlinarith
    nlinarith
  · have : dot (-b (idx 7)) (b (idx 4)) = -dot (b (idx 7)) (b (idx 4)) := by
      simp only [dot, Complex.neg_re, Complex.neg_im]; ring
    rw [this, dot_marks hb, Real.cos_sub_pi,
      show ang b (idx 4) - ang b (idx 7) = -(ang b (idx 7) - ang b (idx 4)) by ring, Real.cos_neg]; ring
  · have : (-1) * cross (-b (idx 7)) (b (idx 4)) = cross (b (idx 7)) (b (idx 4)) := by
      simp only [cross, Complex.neg_re, Complex.neg_im]; ring
    rw [this, cross_marks hb, Real.sin_sub_pi,
      show ang b (idx 4) - ang b (idx 7) = -(ang b (idx 7) - ang b (idx 4)) by ring, Real.sin_neg]
  · refine sin_mark_le f3 ?_ (Or.inr ?_)
    · have := norm_sub_le_arcLen b (hm.mono.monotone (show 3 ≤ 4 by norm_num))
      rw [hm.unit 3] at this; exact this
    · have : cross (b (idx 3)) (b (idx 4) - b (idx 3)) = cross (b (idx 3)) (b (idx 4)) := by
        simp only [cross, Complex.sub_re, Complex.sub_im]; ring
      rw [this, cross_marks hb]; ring

end Budget

/-! ## F1 excluded -/

theorem fanCoord_comb {X Y₀ : Z2} (hXY : det2 X Y₀ = 1) (a b : ℤ) :
    fanCoord X Y₀ (a • Y₀ - b • X) = (b : ℝ) / a := by
  simp only [fanCoord, det2_Y_comb, det2_X_comb, hXY, mul_one]

theorem orient_dir (A e P : ℂ) (t t' : ℝ) :
    orient (A + (t : ℂ) * e) (A + (t' : ℂ) * e) P = (t' - t) * cross e (P - A) := by
  simp only [orient, cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im]; ring

theorem cross_nonneg_of_orient {A e P : ℂ} {t t' : ℝ} (htt : t < t')
    (h : 0 ≤ orient (A + (t : ℂ) * e) (A + (t' : ℂ) * e) P) : 0 ≤ cross e (P - A) := by
  rw [orient_dir] at h
  exact (mul_nonneg_iff_of_pos_left (by linarith)).1 h

set_option maxHeartbeats 1000000 in
/-- **F1 is impossible**: at a closest pair `x y` (`deg x = 6`, `5/8 < q < 1`), the start face of the fan at `x`
around `y` is neither F1 nor F1'. -/
theorem f1_false (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hsmall : ∀ t ∈ R.T, SmallT R t) {y : Fin N.V} (F₀ : TFace R) (hyx : y ≠ F₀.labs.1)
    (hdx : N.deg F₀.labs.1 = 6)
    (hq : 543 / 1000 < -mink (R.vec F₀.labs.1) (R.vec y)) (hq1 : -mink (R.vec F₀.labs.1) (R.vec y) < 1)
    (hmin : ∀ u v, u ≠ v → -mink (R.vec F₀.labs.1) (R.vec y) ≤ -mink (R.vec u) (R.vec v))
    (hF : CuspFrame (R.vec F₀.labs.1) ((-mink (R.vec F₀.labs.1) (R.vec y))⁻¹ • R.vec y) e₁ e₂)
    {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (hlY : R.lab Y₀ = y)
    (hd : SampleData (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (nper R F₀.labs.1) (N.deg F₀.labs.1 * rhoF F₀))
    (hstep : ∀ k, ‖sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (k + 1) - sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) k‖ =
      1 / rhoF F₀)
    (hm : MarksD (sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀)) (N.deg F₀.labs.1 * rhoF F₀) (fun j => rhoF F₀ * j)
      (N.deg F₀.labs.1))
    (harm : ∀ j v, v ≠ F₀.labs.1 → -mink (R.vec (N.linkIter F₀.labs.1 y j)) (R.vec v) ≤
      ht (R.vec F₀.labs.1) (R.vec v) * ‖sample (cpt F₀ e₁ e₂) (kposD F₀ Y₀) (rhoF F₀ * j) -
        chart (R.vec F₀.labs.1) e₁ e₂ (R.vec v)‖ ^ 2)
    (hcase : (F₀.pts.2.1 = (2 : ℤ) • Y₀ - (3 : ℤ) • F₀.pts.1 ∧ F₀.pts.2.2 = (-1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1) ∨
      (F₀.pts.2.1 = (1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1 ∧ F₀.pts.2.2 = (-2 : ℤ) • Y₀ - (3 : ℤ) • F₀.pts.1)) :
    False := by
  set x := F₀.labs.1 with hxdef
  set q := -mink (R.vec x) (R.vec y) with hqdef
  have hq0 : 0 < q := by linarith
  have hH := hingeCmp_of_poly hP
  have hlX : R.lab F₀.pts.1 = x := F₀.lab_pts.1
  have hy0 : chart (R.vec x) e₁ e₂ (R.vec y) = 0 := by
    have := chart_smul_m hF q
    rwa [smul_inv_smul₀ hq0.ne'] at this
  set z : Fin N.V → ℂ := fun v => chart (R.vec x) e₁ e₂ (R.vec v) with hzdef
  set H : Fin N.V → ℝ := fun v => ht (R.vec x) (R.vec v) with hHdef
  have hmk : ∀ u v, u ≠ x → v ≠ x → -mink (R.vec u) (R.vec v) = H u * H v * ‖z u - z v‖ ^ 2 :=
    fun u v hu hv => hF.neg_mink_chart (R.null u) (R.null v) (ht_pos R hu).ne' (ht_pos R hv).ne'
  have hHy : H y = q := by simp only [hHdef, ht]; rw [mink_comm]
  have hHle : ∀ v, (x, v) ∈ N.dedges → H v ≤ 1 := fun v hv => by
    have := edge_upper hH hN (hL x) hv (by rw [hdx]; norm_num)
    simp only [hHdef, ht]; rw [mink_comm]; exact this
  have hHq : ∀ v, v ≠ x → q ≤ H v := fun v hv => hmin v x hv
  have hupper : ∀ u v, (u, v) ∈ N.dedges → -mink (R.vec u) (R.vec v) ≤ 1 := fun u v huv =>
    edge_upper hH hN (hL u) huv (deg_ne_zero_of_dedge hN huv)
  set nn : ℕ → Fin N.V := fun j => N.linkIter x y j with hndef
  have hn_arc : ∀ j, (nn j, nn (j + 1)) ∈ N.linkArcs x := fun j => by
    have := line_arc (R := R) hN hXY j; rwa [hlX, hlY] at this
  have hnx : ∀ j, nn j ≠ x := fun j => ((ne_of_mem_linkArcs hN (hn_arc j)).1).symm
  have hne : ∀ i j, i % 6 ≠ j % 6 → nn i ≠ nn j := fun i j hij => by
    have := line_ne (R := R) hN hXY (by rw [hlX]; exact hL x) (by rw [hlX]; exact hdx) hij
    rwa [hlX, hlY] at this
  have hn0 : nn 0 = y := by simp [hndef, Net.linkIter]
  set c := cpt F₀ e₁ e₂ with hcdef
  set κ := kposD F₀ Y₀ with hκdef
  set ρ := rhoF F₀ with hρdef
  set b := sample c κ with hbdef
  rw [hdx] at hd hm
  have hb := hd.convexAround
  have hρ : 0 < ρ := rhoF_pos F₀ hXY
  have hρr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hκ := kposD_eq F₀ hXY
  have hfar : ∀ i, i % 6 ≠ 0 → 1 ≤ ‖b (ρ * i)‖ := by
    intro i hi
    have h1 := harm i y hyx
    rw [hy0, sub_zero] at h1
    have h2 := hmin _ _ (show nn i ≠ y from hn0 ▸ hne i 0 (by simpa using hi))
    have h3 : q ≤ q * ‖b (ρ * i)‖ ^ 2 := by
      have e : ht (R.vec x) (R.vec y) = q := hHy
      rw [e] at h1; linarith
    have : 1 ≤ ‖b (ρ * i)‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (b (ρ * i))]
  set n := nper R x with hndef'
  have hper0 : fanB F₀ Y₀ n = fanB F₀ Y₀ 0 - 6 := by
    have := fanB_period F₀ hXY 0; rw [zero_add, hdx] at this; exact_mod_cast this
  have hper1 : fanB F₀ Y₀ (n + 1) = fanB F₀ Y₀ 1 - 6 := by
    have := fanB_period F₀ hXY 1; rw [add_comm 1, hdx] at this; exact_mod_cast this
  have hf0 : fanB F₀ Y₀ 0 = fanCoord F₀.pts.1 Y₀ F₀.pts.2.1 := rfl
  have hf1 : fanB F₀ Y₀ 1 = fanCoord F₀.pts.1 Y₀ F₀.pts.2.2 := fanB_succ F₀ 0
  obtain ⟨e, he, hside⟩ := sidePt_dir F₀ hXY hF n
  have hcn : c n = c 0 := by have := hd.cper 0; rwa [zero_add] at this
  have hcn1 : c (n + 1) = c 1 := by have := hd.cper 1; rwa [add_comm 1 n] at this
  have hc0 : c 0 = z F₀.labs.2.1 := rfl
  have hc1 : c 1 = z F₀.labs.2.2 := by
    show chart _ _ _ (R.vec (ell F₀ 1)) = chart _ _ _ (R.vec F₀.labs.2.2)
    rw [← fseq_far F₀ 0]; rfl
  have hcR : sidePt F₀ Y₀ e₁ e₂ n (fanB F₀ Y₀ (n + 1)) = c (n + 1) := sidePt_right F₀ hXY n
  have hcL : sidePt F₀ Y₀ e₁ e₂ n (fanB F₀ Y₀ n) = c n := by simp [sidePt, hcdef, cpt]
  have hHB : H F₀.labs.2.1 = (det2 F₀.pts.1 F₀.pts.2.1 : ℝ) ^ 2 := (F₀.heights (PEq.refl _)).1
  have hHC : H F₀.labs.2.2 = (det2 F₀.pts.1 F₀.pts.2.2 : ℝ) ^ 2 := (F₀.heights (PEq.refl _)).2
  obtain ⟨hBx, -, hCx⟩ := F₀.labs_ne
  have hlB : R.lab F₀.pts.2.1 = F₀.labs.2.1 := F₀.lab_pts.2.1
  have hlC : R.lab F₀.pts.2.2 = F₀.labs.2.2 := F₀.lab_pts.2.2
  have hside_or : ∀ v, v ≠ x → 0 ≤ orient (c n) (c (n + 1)) (z v) := fun v hv => by
    have := face_orient hF hP (fseq F₀ n) (fseq_x F₀ n) hv
    rwa [fseq_far] at this
  obtain ⟨J, μ, ν, hμ, hν, hs, hBJ, hCJ, lB, lC⟩ := across_face hsmall F₀
  have hJ := eq_of_coords hXY (V := J) rfl rfl
  have hl1 : R.lab ((-1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1) = nn 1 := by
    have e : (-1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1 = -(Y₀ + ((1 : ℕ) : ℤ) • F₀.pts.1) := by
      simp only [Nat.cast_one, neg_smul, one_smul]; abel
    rw [e, R.farey.neg, lab_line hN hXY 1, hlX, hlY]
  have hl5 : R.lab ((1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1) = nn 5 := by
    set W := (1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1 with hW
    have hXW : det2 F₀.pts.1 W = 1 := by rw [hW, det2_X_comb, hXY]; norm_num
    have h1 : R.lab (W + ((1 : ℕ) : ℤ) • F₀.pts.1) = y := by
      rw [← hlY]; congr 1; rw [hW]; simp only [Nat.cast_one, one_smul]; abel
    rw [lab_line hN hXW 1, hlX] at h1
    have hp := line_period (R := R) hN hXW (by rw [hlX]; exact hL x) (by rw [hlX]; exact hdx) 0
    rw [hlX] at hp
    show R.lab W = N.linkIter x y 5
    rw [← h1, ← linkIter_add, show 1 + 5 = 0 + 6 from rfl, hp]; rfl
  have hl5' : R.lab ((-1 : ℤ) • Y₀ - (-1 : ℤ) • F₀.pts.1) = nn 5 := by
    rw [← hl5, ← R.farey.neg]; congr 1; simp only [neg_smul, one_smul]; abel
  have h60 : nn 6 = y := by
    have := line_period (R := R) hN hXY (by rw [hlX]; exact hL x) (by rw [hlX]; exact hdx) 0
    rw [hlX, hlY] at this; rw [← hn0]; exact this
  have hcoord : ∀ a b : ℤ, det2 F₀.pts.1 (a • Y₀ - b • F₀.pts.1) = a := fun a b => by
    rw [det2_X_comb, hXY, mul_one]
  have hfb : ∀ i : ℕ, fanB F₀ Y₀ (n + 1) ≤ -(i : ℝ) → -(i : ℝ) ≤ fanB F₀ Y₀ n →
      b (ρ * i) = c n + ((fanB F₀ Y₀ n + i : ℝ) : ℂ) * e := fun i h1 h2 => by
    have h := mark_sidePt F₀ hXY hd h1 h2
    rw [hside, sub_neg_eq_add] at h; exact h
  have hkn : ∀ k : ℕ, (kposD F₀ Y₀ n : ℝ) ≤ k → (k : ℝ) ≤ kposD F₀ Y₀ (n + 1) →
      b k = c n + ((fanB F₀ Y₀ n + k / ρ : ℝ) : ℂ) * e := fun k h1 h2 => by
    have h := sample_sidePt F₀ hXY hd (j := n) (k := k) (by exact_mod_cast h1) (by exact_mod_cast h2)
    rw [hside] at h; refine h.trans ?_; congr 3; ring
  have hcorner : ∀ j, fanB F₀ Y₀ j ≤ 0 → ∃ k : ℕ, (k : ℝ) = -(ρ : ℝ) * fanB F₀ Y₀ j ∧ b k = c j :=
      fun j hj => by
    have h0 : 0 ≤ κ j := by
      have : (0 : ℝ) ≤ κ j := by rw [hκdef, hκ j]; nlinarith
      exact_mod_cast this
    exact ⟨(κ j).toNat, by rw [← hκ j]; exact_mod_cast Int.toNat_of_nonneg h0, hd.sample_corner j h0⟩
  have hzy : z y = 0 := hy0
  have hfar' : ∀ i, i % 6 ≠ 0 → 1 ≤ ‖b ((fun j => ρ * j) i)‖ := hfar
  have hρ0 : (ρ : ℝ) ≠ 0 := hρr.ne'
  rcases hcase with ⟨hB, hC⟩ | ⟨hB, hC⟩
  · -- F1: the polygon runs `C' = c n → m₁ → A = c (n+1)`
    have hb0 : fanB F₀ Y₀ 0 = 3 / 2 := by rw [hf0, hB, fanCoord_comb hXY]; norm_num
    have hb1 : fanB F₀ Y₀ 1 = -1 := by rw [hf1, hC, fanCoord_comb hXY]; norm_num
    have hbn : fanB F₀ Y₀ n = -9 / 2 := by rw [hper0, hb0]; norm_num
    have hbn1 : fanB F₀ Y₀ (n + 1) = -7 := by rw [hper1, hb1]; norm_num
    set A := c (n + 1) with hAdef
    have hA : z F₀.labs.2.2 = A := by rw [hcn1, hc1]
    have hCz : z F₀.labs.2.1 = c n := by rw [hcn, hc0]
    have hCn : c n = A + (((-1 : ℝ) * (5 / 2) : ℝ) : ℂ) * e := by
      have h := hside (fanB F₀ Y₀ (n + 1))
      rw [hcR, hbn, hbn1] at h
      rw [h]; push_cast; ring
    have hb7 : b (ρ * 7) = A := by
      rw [hfb 7 (by rw [hbn1]; norm_num) (by rw [hbn]; norm_num), hbn, hCn]; push_cast; ring
    have hb5 : b (ρ * 5) = A + (((-1 : ℝ) * 2 : ℝ) : ℂ) * e := by
      rw [hfb 5 (by rw [hbn1]; norm_num) (by rw [hbn]; norm_num), hbn, hCn]; push_cast; ring
    have hm2C : ‖b (ρ * 4) - c n‖ ≤ 1 / 2 := by
      obtain ⟨k1, hk1, hbk1⟩ := hcorner n (by rw [hbn]; norm_num)
      rw [hbn] at hk1
      have hle : ρ * 4 ≤ k1 := by
        have : ((ρ * 4 : ℕ) : ℝ) ≤ (k1 : ℝ) := by rw [hk1]; push_cast; nlinarith
        exact_mod_cast this
      have := arc_le hstep hle
      rw [← hbk1, norm_sub_rev]; refine this.trans (le_of_eq ?_)
      rw [hk1]; push_cast; field_simp; ring
    have horient : ∀ P, 0 ≤ orient (c n) (c (n + 1)) P → 0 ≤ cross e (P - A) := fun P h => by
      rw [hCn] at h
      exact cross_nonneg_of_orient (A := A) (t := -1 * (5 / 2)) (t' := 0) (by norm_num)
        (by rw [Complex.ofReal_zero, zero_mul, add_zero]; exact h)
    have hm2 : 0 ≤ cross e (b (ρ * 4) - A) := by
      have hsub : ((ρ * 7 - 1 : ℕ) : ℝ) = 7 * ρ - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hb71 : b (ρ * 7 - 1) = A + ((-(1 / ρ) : ℝ) : ℂ) * e := by
        rw [hkn (ρ * 7 - 1) (by rw [hκ, hbn, hsub]; nlinarith) (by rw [hκ, hbn1, hsub]; nlinarith), hbn, hCn,
          hsub]
        have : (-9 / 2 + (7 * ρ - 1) / ρ : ℝ) = 5 / 2 - 1 / ρ := by field_simp; ring
        rw [this]; push_cast; ring
      have h : 0 ≤ orient (b (ρ * 7 - 1)) (b (ρ * 7 - 1 + 1)) (b (ρ * 4)) := hb.convex _ _
      rw [show ρ * 7 - 1 + 1 = ρ * 7 by omega, hb71, hb7] at h
      exact cross_nonneg_of_orient (A := A) (t := -(1 / ρ)) (t' := 0)
        (by have := one_div_pos.2 hρr; linarith) (by rw [Complex.ofReal_zero, zero_mul, add_zero]; exact h)
    have hs5 : det2 F₀.pts.2.1 F₀.pts.2.2 = 5 := by rw [hB, hC, det2_comb, hXY]; norm_num
    rw [hs5] at hs
    rw [hJ, hB, det2_comb, hXY] at hBJ
    rw [hJ, hC, det2_comb, hXY] at hCJ
    have hJ' : J = (-1 : ℤ) • Y₀ - (-1 : ℤ) • F₀.pts.1 := by
      rcases small_five hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha : det2 F₀.pts.1 J = -1 := by omega
        have hb' : det2 Y₀ J = -1 := by omega
        rw [hJ, ha, hb']
      · exfalso; omega
    have hμ1 : μ = 1 := by rcases small_five hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hν2 : ν = 2 := by rcases small_five hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hlJ : R.lab J = nn 5 := by rw [hJ']; exact hl5'
    rw [hlJ, hμ1] at lB
    rw [hlJ, hν2] at lC
    rw [hB, hcoord] at hHB
    rw [hC, hcoord] at hHC
    have hcA : H (nn 5) * ‖z (nn 5) - A‖ ^ 2 = 4 := by
      have h := hmk F₀.labs.2.2 (nn 5) hCx (hnx 5)
      rw [lC, hHC, hA, norm_sub_rev] at h; push_cast at h; linarith
    have hcC : 4 * H (nn 5) * ‖z (nn 5) - c n‖ ^ 2 = 1 := by
      have h := hmk F₀.labs.2.1 (nn 5) hBx.symm (hnx 5)
      rw [lB, hHB, hCz, norm_sub_rev] at h; push_cast at h; linarith
    have harm' : q ≤ H (nn 5) * ‖b (ρ * 4) - z (nn 5)‖ ^ 2 :=
      le_trans (hmin (nn 4) (nn 5) (hne 4 5 (by norm_num))) (harm 4 (nn 5) (hnx 5))
    have hAq : q * ‖A‖ ^ 2 ≤ 1 := by
      have h := hmk F₀.labs.2.2 y hCx hyx
      rw [hzy, sub_zero, hA, hHC, hHy] at h
      have hl : F₀.labs.2.2 = nn 1 := by rw [← hlC, hC, hl1]
      have he : (y, F₀.labs.2.2) ∈ N.dedges := by
        have := (dedges_of_mem_linkArcs (hn_arc 0)).2.1; rw [hl, ← hn0]; exact this
      have := hupper _ _ he
      rw [mink_comm] at this
      push_cast at h; linarith
    obtain ⟨hdot, r, γ, δ, hr, hcos, hsin, hδ0, hδ, hsdd, hγ, hγδ⟩ := angles_bwd hb hm hfar'
    change dot (b (ρ * 7)) (b (ρ * 5)) ≤ -1 / 2 at hdot
    change dot (-b (ρ * 7)) (b (ρ * 4)) = r * Real.cos γ at hcos
    change (-1) * cross (-b (ρ * 7)) (b (ρ * 4)) = r * Real.sin γ at hsin
    change Real.sin δ ^ 2 * ‖b (ρ * 4)‖ ^ 2 ≤ 1 at hsdd
    rw [hb7] at hdot hcos hsin
    have hW := horient 0 (hd.inside n).le
    have hzc := horient _ (hside_or (nn 5) (hnx 5))
    exact f1_frame (ε := -1) (by norm_num) he hb5 hCn hq (hHq _ (hnx 5))
      (hHle _ (dedges_of_mem_linkArcs (hn_arc 5)).1) hzc hm2 hW hm2C hcA hcC harm'
      (hfar 5 (by norm_num)) (hb7 ▸ hfar 7 (by norm_num)) hAq hdot hr hcos hsin hδ0 hδ hsdd hγ hγδ
  · -- F1': the polygon runs `A = c n → m₁ → C' = c (n+1)`
    have hb0 : fanB F₀ Y₀ 0 = 1 := by rw [hf0, hB, fanCoord_comb hXY]; norm_num
    have hb1 : fanB F₀ Y₀ 1 = -3 / 2 := by rw [hf1, hC, fanCoord_comb hXY]; norm_num
    have hbn : fanB F₀ Y₀ n = -5 := by rw [hper0, hb0]; norm_num
    have hbn1 : fanB F₀ Y₀ (n + 1) = -15 / 2 := by rw [hper1, hb1]; norm_num
    set A := c n with hAdef
    have hA : z F₀.labs.2.1 = A := by rw [hcn, hc0]
    have hC' : c (n + 1) = A + (((1 : ℝ) * (5 / 2) : ℝ) : ℂ) * e := by
      rw [← hcR, hside, hbn, hbn1]; (norm_num; rfl)
    have hCz : z F₀.labs.2.2 = c (n + 1) := by rw [hcn1, hc1]
    have hb5 : b (ρ * 5) = A := by
      rw [hfb 5 (by rw [hbn1]; norm_num) (by rw [hbn]; norm_num), hbn]; norm_num
    have hb7 : b (ρ * 7) = A + (((1 : ℝ) * 2 : ℝ) : ℂ) * e := by
      rw [hfb 7 (by rw [hbn1]; norm_num) (by rw [hbn]; norm_num), hbn]; norm_num
    have hm2C : ‖b (ρ * 8) - c (n + 1)‖ ≤ 1 / 2 := by
      obtain ⟨k1, hk1, hbk1⟩ := hcorner (n + 1) (by rw [hbn1]; norm_num)
      rw [hbn1] at hk1
      have hle : k1 ≤ ρ * 8 := by
        have : (k1 : ℝ) ≤ ((ρ * 8 : ℕ) : ℝ) := by rw [hk1]; push_cast; nlinarith
        exact_mod_cast this
      have := arc_le hstep hle
      rw [← hbk1]; refine this.trans (le_of_eq ?_)
      rw [hk1]; push_cast; field_simp; ring
    have horient : ∀ P, 0 ≤ orient (c n) (c (n + 1)) P → 0 ≤ cross e (P - A) := fun P h => by
      rw [hC'] at h
      exact cross_nonneg_of_orient (A := A) (t := 0) (t' := 1 * (5 / 2)) (by norm_num)
        (by rw [Complex.ofReal_zero, zero_mul, add_zero]; exact h)
    have hm2 : 0 ≤ cross e (b (ρ * 8) - A) := by
      have hb51 : b (ρ * 5 + 1) = A + ((1 / ρ : ℝ) : ℂ) * e := by
        rw [hkn (ρ * 5 + 1) (by rw [hκ, hbn]; push_cast; nlinarith) (by rw [hκ, hbn1]; push_cast; nlinarith), hbn]
        have : (-5 + ((ρ * 5 + 1 : ℕ) : ℝ) / ρ) = 1 / ρ := by push_cast; field_simp; ring
        rw [this]
      have h : 0 ≤ orient (b (ρ * 5)) (b (ρ * 5 + 1)) (b (ρ * 8)) := hb.convex _ _
      rw [hb5, hb51] at h
      exact cross_nonneg_of_orient (A := A) (t := 0) (t' := 1 / ρ) (by positivity)
        (by rw [Complex.ofReal_zero, zero_mul, add_zero]; exact h)
    have hs5 : det2 F₀.pts.2.1 F₀.pts.2.2 = 5 := by rw [hB, hC, det2_comb, hXY]; norm_num
    rw [hs5] at hs
    rw [hJ, hB, det2_comb, hXY] at hBJ
    rw [hJ, hC, det2_comb, hXY] at hCJ
    have hJ' : J = (-1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1 := by
      rcases small_five hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; omega
      · have ha : det2 F₀.pts.1 J = -1 := by omega
        have hb' : det2 Y₀ J = 1 := by omega
        rw [hJ, ha, hb']
    have hμ2 : μ = 2 := by rcases small_five hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hν1 : ν = 1 := by rcases small_five hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hlJ : R.lab J = nn 1 := by rw [hJ']; exact hl1
    rw [hlJ, hμ2] at lB
    rw [hlJ, hν1] at lC
    rw [hB, hcoord] at hHB
    rw [hC, hcoord] at hHC
    have hcA : H (nn 1) * ‖z (nn 1) - A‖ ^ 2 = 4 := by
      have h := hmk F₀.labs.2.1 (nn 1) hBx.symm (hnx 1)
      rw [lB, hHB, hA, norm_sub_rev] at h; push_cast at h; linarith
    have hcC : 4 * H (nn 1) * ‖z (nn 1) - c (n + 1)‖ ^ 2 = 1 := by
      have h := hmk F₀.labs.2.2 (nn 1) hCx (hnx 1)
      rw [lC, hHC, hCz, norm_sub_rev] at h; push_cast at h; linarith
    have harm' : q ≤ H (nn 1) * ‖b (ρ * 8) - z (nn 1)‖ ^ 2 :=
      le_trans (hmin (nn 8) (nn 1) (hne 8 1 (by norm_num))) (harm 8 (nn 1) (hnx 1))
    have hAq : q * ‖A‖ ^ 2 ≤ 1 := by
      have h := hmk F₀.labs.2.1 y hBx.symm hyx
      rw [hzy, sub_zero, hA, hHB, hHy] at h
      have hl : F₀.labs.2.1 = nn 5 := by rw [← hlB, hB, hl5]
      have he := (dedges_of_mem_linkArcs (hn_arc 5)).2.1
      rw [h60, ← hl] at he
      have := hupper _ _ he
      push_cast at h; linarith
    obtain ⟨hdot, r, γ, δ, hr, hcos, hsin, hδ0, hδ, hsdd, hγ, hγδ⟩ := angles_fwd hb hm hfar'
    change dot (b (ρ * 5)) (b (ρ * 7)) ≤ -1 / 2 at hdot
    change dot (-b (ρ * 5)) (b (ρ * 8)) = r * Real.cos γ at hcos
    change 1 * cross (-b (ρ * 5)) (b (ρ * 8)) = r * Real.sin γ at hsin
    change Real.sin δ ^ 2 * ‖b (ρ * 8)‖ ^ 2 ≤ 1 at hsdd
    rw [hb5] at hdot hcos hsin
    have hW := horient 0 (hd.inside n).le
    have hzc := horient _ (hside_or (nn 1) (hnx 1))
    exact f1_frame (ε := 1) (by norm_num) he hb7 hC' hq (hHq _ (hnx 1))
      (hHle _ (dedges_of_mem_linkArcs (hn_arc 1)).1) hzc hm2 hW hm2C hcA hcC harm'
      (hfar 7 (by norm_num)) (hb5 ▸ hfar 5 (by norm_num)) hAq hdot hr hcos hsin hδ0 hδ hsdd hγ hγδ

end

end IdealPrime
