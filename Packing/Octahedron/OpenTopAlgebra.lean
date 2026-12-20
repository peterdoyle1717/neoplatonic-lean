import Packing.Octahedron.CompletionAlgebra
import Mathlib

/-!
# Open-top algebra (Section 6.1, (6.3a)–(6.4a))

Local endpoint variables at the edge `e = uv` with opposite pairs
`(u,U), (v,V), (a,b)`: `S_0 = x_u + x_U`, `S_1 = x_v + x_V`, `S_a = x_a + x_b`,
`A_e = S_a - S_0`, `B_e = S_a - S_1`, `T_e = x_u + x_v`, `C_e = x_u x_v + 1`,
`η = 2 - q_e`, and the lower-fold completion coordinate
`w_e = A_e B_e/(2 q_e) - S_0 S_1/2`.  The pairs enter the quartic as
`(S_0, S_1, S_a)` with differences `(x_u - x_U, x_v - x_V, x_a - x_b)`.

* (6.3c): the three `R_i(w_e)`.
* (6.3b): `F(w_e) q_e C_0 C_1 = R_0 R_1 R_2 K_e²`, modulo the fold relation
  `(x_a - x_b)² = η (2 S_a T_e + 4 C_e - η T_e²)`, which enters only through
  `δ_2²`.
* (6.3d), (6.3e): the two sign expansions of `K_e`, free identities after the
  displayed substitutions.
* (6.4), (6.4a): the `A_e = 0` tie with `η = 2`: the quartic is
  `2 (RS + 2w)² (-RS + 2R x_v - S² - 2S x_v - 4w)²`, and the root differences.
-/

namespace Packing.Octahedron

noncomputable section

/-- `w_e = A_e B_e/(2 q_e) - S_0 S_1/2`. -/
def openTopWe (S0 S1 Sa q : ℝ) : ℝ := (Sa - S0) * (Sa - S1) / (2 * q) - S0 * S1 / 2

/-- `C_0 = η(S_0+S_1) - 2(S_0+S_a)` with `η = 2 - q`. -/
def openTopC0 (S0 S1 Sa q : ℝ) : ℝ := (2 - q) * (S0 + S1) - 2 * (S0 + Sa)

/-- `C_1 = η(S_0+S_1) - 2(S_1+S_a)`. -/
def openTopC1 (S0 S1 Sa q : ℝ) : ℝ := (2 - q) * (S0 + S1) - 2 * (S1 + Sa)

/-- `K_e` of (6.3a). -/
def openTopK (xu xv S0 S1 Sa q : ℝ) : ℝ :=
  2 * (Sa - S0) * (Sa - S1) +
    q * ((Sa - S0) * (Sa + 2 * xu) + (Sa - S1) * (Sa + 2 * xv) - 2 * (Sa - S0) * (Sa - S1)) +
    q ^ 2 * (xu + xv) * (S0 + S1)

/-- (6.3c): `R_0(w_e) = -A_e C_0 / q_e`. -/
theorem R0_at_openTopWe (S0 S1 Sa q : ℝ) (hq : q ≠ 0) :
    R0 S0 S1 Sa (openTopWe S0 S1 Sa q) = -((Sa - S0) * openTopC0 S0 S1 Sa q) / q := by
  unfold R0 wWall0 eTwo openTopWe openTopC0
  field_simp
  ring

/-- (6.3c): `R_1(w_e) = -B_e C_1 / q_e`. -/
theorem R1_at_openTopWe (S0 S1 Sa q : ℝ) (hq : q ≠ 0) :
    R1 S0 S1 Sa (openTopWe S0 S1 Sa q) = -((Sa - S1) * openTopC1 S0 S1 Sa q) / q := by
  unfold R1 wWall1 eTwo openTopWe openTopC1
  field_simp
  ring

/-- (6.3c): `R_2(w_e) = A_e B_e (2 - q_e) / q_e`. -/
theorem R2_at_openTopWe (S0 S1 Sa q : ℝ) (hq : q ≠ 0) :
    R2 S0 S1 Sa (openTopWe S0 S1 Sa q) = (Sa - S0) * (Sa - S1) * (2 - q) / q := by
  unfold R2 wWall2 eTwo openTopWe
  field_simp
  ring

/-- The core of (6.3b): with the fold relation for `δ_2²`,
`q_e⁴ F(w_e) = A_e² B_e² (2 - q_e) K_e²`. -/
theorem quartic_at_openTopWe_core (xu xU xv xV Sa q d2 : ℝ) (hq : q ≠ 0)
    (hfold : d2 ^ 2 =
      (2 - q) * (2 * Sa * (xu + xv) + 4 * (xu * xv + 1) - (2 - q) * (xu + xv) ^ 2)) :
    quartic (xu + xU) (xv + xV) Sa (xu - xU) (xv - xV) d2 (openTopWe (xu + xU) (xv + xV) Sa q) *
        q ^ 4 =
      (Sa - (xu + xU)) ^ 2 * (Sa - (xv + xV)) ^ 2 * (2 - q) *
        openTopK xu xv (xu + xU) (xv + xV) Sa q ^ 2 := by
  unfold quartic
  rw [hfold]
  unfold L0 L1 L2 R0 R1 R2 wWall0 wWall1 wWall2 eTwo openTopWe openTopK
  field_simp
  ring

/-- (6.3b): `F(w_e) q_e C_0 C_1 = R_0(w_e) R_1(w_e) R_2(w_e) K_e²`. -/
theorem quartic_at_openTopWe (xu xU xv xV Sa q d2 : ℝ) (hq : q ≠ 0)
    (hfold : d2 ^ 2 =
      (2 - q) * (2 * Sa * (xu + xv) + 4 * (xu * xv + 1) - (2 - q) * (xu + xv) ^ 2)) :
    quartic (xu + xU) (xv + xV) Sa (xu - xU) (xv - xV) d2 (openTopWe (xu + xU) (xv + xV) Sa q) *
        q * openTopC0 (xu + xU) (xv + xV) Sa q * openTopC1 (xu + xU) (xv + xV) Sa q =
      R0 (xu + xU) (xv + xV) Sa (openTopWe (xu + xU) (xv + xV) Sa q) *
        R1 (xu + xU) (xv + xV) Sa (openTopWe (xu + xU) (xv + xV) Sa q) *
        R2 (xu + xU) (xv + xV) Sa (openTopWe (xu + xU) (xv + xV) Sa q) *
        openTopK xu xv (xu + xU) (xv + xV) Sa q ^ 2 := by
  have hcore := quartic_at_openTopWe_core xu xU xv xV Sa q d2 hq hfold
  rw [R0_at_openTopWe _ _ _ _ hq, R1_at_openTopWe _ _ _ _ hq, R2_at_openTopWe _ _ _ _ hq]
  have hq4 : q ^ 4 ≠ 0 := pow_ne_zero 4 hq
  have hF : quartic (xu + xU) (xv + xV) Sa (xu - xU) (xv - xV) d2
      (openTopWe (xu + xU) (xv + xV) Sa q) =
      (Sa - (xu + xU)) ^ 2 * (Sa - (xv + xV)) ^ 2 * (2 - q) *
        openTopK xu xv (xu + xU) (xv + xV) Sa q ^ 2 / q ^ 4 := by
    rw [eq_div_iff hq4]; exact hcore
  rw [hF]
  field_simp

/-- (6.3d): for `S_0 = S_a + b_0 + d`, `S_1 = S_a + b_0`, with
`c_0 = 2 b_0 - q (S_0 + S_1)` and `h_0 = S_a - (2 - q) T_e - 2`,
`2 (1 - q) K_e` is the displayed sum. -/
theorem openTopK_low (xu xv Sa b0 d q : ℝ) :
    2 * (1 - q) * openTopK xu xv (Sa + b0 + d) (Sa + b0) Sa q =
      (2 * b0 - q * ((Sa + b0 + d) + (Sa + b0))) ^ 2 +
      2 * (2 * b0 - q * ((Sa + b0 + d) + (Sa + b0))) * d +
      2 * (2 * b0 - q * ((Sa + b0 + d) + (Sa + b0))) * q *
        ((Sa - (2 - q) * (xu + xv) - 2) + (xu + xv) + 2) +
      d ^ 2 * q * (2 - q) +
      2 * d * q * ((Sa - (2 - q) * (xu + xv) - 2) + q * xu + (2 - q) * xv + 2) := by
  unfold openTopK; ring

/-- In the (6.3d) case, `c_0 = C_0`. -/
theorem openTopC0_low (Sa b0 d q : ℝ) :
    openTopC0 (Sa + b0 + d) (Sa + b0) Sa q = 2 * b0 - q * ((Sa + b0 + d) + (Sa + b0)) := by
  unfold openTopC0; ring

/-- (6.3e): for `S_0 = S_a + a_0`, `S_1 = S_a - b_0`, `q_e = -t`, with
`c_0 = 2 b_0 - t (S_0 + S_1)` and `h_0 = S_a - (2 + t) T_e - 2`,
`-(t + 2) K_e` is the displayed sum. -/
theorem openTopK_mid (xu xv Sa a0 b0 t : ℝ) :
    -(t + 2) * openTopK xu xv (Sa + a0) (Sa - b0) Sa (-t) =
      2 * (xu + xv) ^ 2 * t ^ 3 * (t + 2) + 4 * (xu + xv) * t ^ 3 * (xv + 2) +
      8 * t ^ 2 * (xv + 1) * ((xu + xv) + 1) +
      2 * a0 ^ 2 * t * (t + 1) +
      a0 * (4 * (xu + xv) * t ^ 3 + (6 * xu + 10 * xv + 8) * t ^ 2 + 4 * (xv + 1) * t +
        2 * (2 * b0 - t * ((Sa + a0) + (Sa - b0))) * (t + 1) +
        2 * (Sa - (2 + t) * (xu + xv) - 2) * t * (2 * t + 1)) +
      (2 * b0 - t * ((Sa + a0) + (Sa - b0))) * t *
        (2 * (xu + xv) * (t + 1) + (Sa - (2 + t) * (xu + xv) - 2) + 2 * xv + 2) +
      2 * (Sa - (2 + t) * (xu + xv) - 2) ^ 2 * t ^ 2 +
      4 * (Sa - (2 + t) * (xu + xv) - 2) * t ^ 2 * ((xu + xv) * (t + 1) + xv + 2) := by
  unfold openTopK; ring

/-- In the (6.3e) case, `c_0 = -C_0`. -/
theorem openTopC0_mid (Sa a0 b0 t : ℝ) :
    openTopC0 (Sa + a0) (Sa - b0) Sa (-t) = -(2 * b0 - t * ((Sa + a0) + (Sa - b0))) := by
  unfold openTopC0; ring

/-! ## The `A_e = 0` tie (6.4) -/

/-- (6.4): pairs `(S, R, S)`, differences `(2x_u - S, 2x_v - R, δ_2)` with the
`η = 2` fold relation for `δ_2²`. -/
theorem quartic_tie_fold (xu xv S R d2 w : ℝ)
    (hfold : d2 ^ 2 = 2 * (2 * S * (xu + xv) + 4 * (xu * xv + 1) - 2 * (xu + xv) ^ 2)) :
    quartic S R S (2 * xu - S) (2 * xv - R) d2 w =
      2 * (R * S + 2 * w) ^ 2 * (-(R * S) + 2 * R * xv - S ^ 2 - 2 * S * xv - 4 * w) ^ 2 := by
  unfold quartic
  rw [hfold]
  unfold L0 L1 L2 R0 R1 R2 wWall0 wWall1 wWall2 eTwo
  ring

/-- (6.4a): the roots `w_0 = -RS/2` and `w_* = (-RS + 2R x_v - S² - 2S x_v)/4`. -/
def tieFoldWStar (xv S R : ℝ) : ℝ := (-(R * S) + 2 * R * xv - S ^ 2 - 2 * S * xv) / 4

theorem tieFold_root0 (S R : ℝ) : R * S + 2 * (-(R * S) / 2) = 0 := by ring

theorem tieFold_rootStar (xv S R : ℝ) :
    -(R * S) + 2 * R * xv - S ^ 2 - 2 * S * xv - 4 * tieFoldWStar xv S R = 0 := by
  unfold tieFoldWStar; ring

/-- `w_* - w_0 = (R - S)(S + 2x_v)/4`. -/
theorem tieFold_star_sub_w0 (xv S R : ℝ) :
    tieFoldWStar xv S R - (-(R * S) / 2) = (R - S) * (S + 2 * xv) / 4 := by
  unfold tieFoldWStar; ring

/-- The `R`-pair wall for pair sums `(S, R, S)` is `(R² - 2RS - S²)/4`. -/
theorem tieFold_wWall1 (S R : ℝ) : wWall1 S R S = (R ^ 2 - 2 * R * S - S ^ 2) / 4 := by
  unfold wWall1 eTwo; ring

/-- `w_* - (R² - 2RS - S²)/4 = (R - S)(2x_v - R)/4`. -/
theorem tieFold_star_sub_wall1 (xv S R : ℝ) :
    tieFoldWStar xv S R - (R ^ 2 - 2 * R * S - S ^ 2) / 4 = (R - S) * (2 * xv - R) / 4 := by
  unfold tieFoldWStar; ring

/-- With the `η = 2` selector `S - 2(x_u + x_v) - 2 > 0` and `x_u, x_v > 1`,
both roots of (6.4) lie at or below `w_top`: if `S ≥ R` then `w_* ≤ w_0`,
and if `R > S` then `w_* < (R² - 2RS - S²)/4`. -/
theorem tieFold_roots_le_top (xu xv S R : ℝ) (hxu : 1 < xu) (hxv : 1 < xv)
    (hsel : 0 < S - 2 * (xu + xv) - 2) :
    (S ≥ R → tieFoldWStar xv S R ≤ -(R * S) / 2) ∧
    (R > S → tieFoldWStar xv S R < (R ^ 2 - 2 * R * S - S ^ 2) / 4) := by
  constructor
  · intro hSR
    have h := tieFold_star_sub_w0 xv S R
    have hxv : 0 < S + 2 * xv := by linarith
    have : (R - S) * (S + 2 * xv) / 4 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hxv.le
    linarith
  · intro hRS
    have h := tieFold_star_sub_wall1 xv S R
    have : 2 * xv - R < 0 := by linarith
    have : (R - S) * (2 * xv - R) / 4 < 0 := by
      apply div_neg_of_neg_of_pos _ (by norm_num)
      exact mul_neg_of_pos_of_neg (by linarith) this
    linarith

/-! ## The sign of `K_e` in the three orderings of `S_a` -/

/-- `K_e = 2A_eB_e + q(A_e S_1 + B_e S_0 + 2A_e x_u + 2B_e x_v) + q² T_e (S_0+S_1)`. -/
theorem openTopK_eq (xu xv S0 S1 Sa q : ℝ) :
    openTopK xu xv S0 S1 Sa q =
      2 * (Sa - S0) * (Sa - S1) +
        q * ((Sa - S0) * S1 + (Sa - S1) * S0 + 2 * (Sa - S0) * xu + 2 * (Sa - S1) * xv) +
        q ^ 2 * (xu + xv) * (S0 + S1) := by
  unfold openTopK; ring

/-- `S_a > max(S_0, S_1)`: `K_e > 0`. -/
theorem openTopK_pos_high (xu xv S0 S1 Sa q : ℝ) (hA : 0 < Sa - S0) (hB : 0 < Sa - S1)
    (hq : 0 < q) (hxu : 0 < xu) (hxv : 0 < xv) (hS0 : 0 < S0) (hS1 : 0 < S1) :
    0 < openTopK xu xv S0 S1 Sa q := by
  rw [openTopK_eq]
  positivity

/-- `S_a < min(S_0, S_1)`, (6.3d): with `c_0 > 0`, `h_0 > 0`, `d ≥ 0`,
`0 ≤ q ≤ 2`, `x_u, x_v > 0`, the right side of (6.3d) is positive, so
`(1 - q) K_e > 0`. -/
theorem openTopK_low_sign (xu xv Sa b0 d q : ℝ)
    (hc0 : 0 < 2 * b0 - q * ((Sa + b0 + d) + (Sa + b0)))
    (hh0 : 0 < Sa - (2 - q) * (xu + xv) - 2) (hd : 0 ≤ d) (hq0 : 0 ≤ q) (hq2 : q ≤ 2)
    (hxu : 0 < xu) (hxv : 0 < xv) :
    0 < 2 * (1 - q) * openTopK xu xv (Sa + b0 + d) (Sa + b0) Sa q := by
  rw [openTopK_low]
  set c0 := 2 * b0 - q * ((Sa + b0 + d) + (Sa + b0)) with hc0def
  set h0 := Sa - (2 - q) * (xu + xv) - 2 with hh0def
  have h2q : 0 ≤ 2 - q := by linarith
  have t1 : 0 < c0 ^ 2 := by positivity
  have t2 : 0 ≤ 2 * c0 * d := by positivity
  have t3 : 0 ≤ 2 * c0 * q * (h0 + (xu + xv) + 2) := by positivity
  have t4 : 0 ≤ d ^ 2 * q * (2 - q) := by positivity
  have t5 : 0 ≤ 2 * d * q * (h0 + q * xu + (2 - q) * xv + 2) := by
    have : 0 ≤ h0 + q * xu + (2 - q) * xv + 2 := by positivity
    positivity
  linarith

/-- `S_a < min(S_0, S_1)` and `q_e < 1`: `K_e > 0`. -/
theorem openTopK_pos_low (xu xv Sa b0 d q : ℝ)
    (hc0 : 0 < 2 * b0 - q * ((Sa + b0 + d) + (Sa + b0)))
    (hh0 : 0 < Sa - (2 - q) * (xu + xv) - 2) (hd : 0 ≤ d) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hxu : 0 < xu) (hxv : 0 < xv) :
    0 < openTopK xu xv (Sa + b0 + d) (Sa + b0) Sa q := by
  have h := openTopK_low_sign xu xv Sa b0 d q hc0 hh0 hd hq0 (by linarith) hxu hxv
  have h1 : 0 < 2 * (1 - q) := by linarith
  exact pos_of_mul_pos_right h h1.le

/-- `S_a < min(S_0, S_1)` and `q_e > 1`: `K_e < 0`. -/
theorem openTopK_neg_low (xu xv Sa b0 d q : ℝ)
    (hc0 : 0 < 2 * b0 - q * ((Sa + b0 + d) + (Sa + b0)))
    (hh0 : 0 < Sa - (2 - q) * (xu + xv) - 2) (hd : 0 ≤ d) (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hxu : 0 < xu) (hxv : 0 < xv) :
    openTopK xu xv (Sa + b0 + d) (Sa + b0) Sa q < 0 := by
  have h := openTopK_low_sign xu xv Sa b0 d q hc0 hh0 hd (by linarith) hq2 hxu hxv
  have h1 : 2 * (1 - q) < 0 := by linarith
  exact neg_of_mul_pos_right h h1.le

/-- `S_0 > S_a > S_1`, (6.3e): with `t > 0`, `a_0, b_0 > 0`, `c_0 > 0`,
`h_0 > 0`, `x_u, x_v > 0`, the right side of (6.3e) is positive, so
`K_e < 0`. -/
theorem openTopK_neg_mid (xu xv Sa a0 b0 t : ℝ) (ht : 0 < t) (ha0 : 0 < a0)
    (hc0 : 0 < 2 * b0 - t * ((Sa + a0) + (Sa - b0)))
    (hh0 : 0 < Sa - (2 + t) * (xu + xv) - 2) (hxu : 0 < xu) (hxv : 0 < xv) :
    openTopK xu xv (Sa + a0) (Sa - b0) Sa (-t) < 0 := by
  have hid := openTopK_mid xu xv Sa a0 b0 t
  set c0 := 2 * b0 - t * ((Sa + a0) + (Sa - b0)) with hc0def
  set h0 := Sa - (2 + t) * (xu + xv) - 2 with hh0def
  have hpos : 0 < 2 * (xu + xv) ^ 2 * t ^ 3 * (t + 2) + 4 * (xu + xv) * t ^ 3 * (xv + 2) +
      8 * t ^ 2 * (xv + 1) * ((xu + xv) + 1) +
      2 * a0 ^ 2 * t * (t + 1) +
      a0 * (4 * (xu + xv) * t ^ 3 + (6 * xu + 10 * xv + 8) * t ^ 2 + 4 * (xv + 1) * t +
        2 * c0 * (t + 1) + 2 * h0 * t * (2 * t + 1)) +
      c0 * t * (2 * (xu + xv) * (t + 1) + h0 + 2 * xv + 2) +
      2 * h0 ^ 2 * t ^ 2 +
      4 * h0 * t ^ 2 * ((xu + xv) * (t + 1) + xv + 2) := by positivity
  rw [← hid] at hpos
  have h1 : 0 < t + 2 := by linarith
  have h2 : 0 < (t + 2) * (-(openTopK xu xv (Sa + a0) (Sa - b0) Sa (-t))) := by
    linarith [hpos]
  have h3 : 0 < -(openTopK xu xv (Sa + a0) (Sa - b0) Sa (-t)) := pos_of_mul_pos_right h2 h1.le
  linarith

end

end Packing.Octahedron
