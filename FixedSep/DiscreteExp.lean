import FixedSep.Lattice

/-!
# Lemma P, part 2: the discrete exponential near `E`

Blueprint node E2 (G1 spec `notes/g1-specs/2026-10-17-fixedsep-discrete-exp.md`, revised after the
G1 audit of 2026-10-17 15:31), items 7–9 and item 10's corollary.

* scalar bounds: `|sinh t − t|, |sin t − t| ≤ (2/9)|t|³` and `|sinh t| ≤ (11/9)|t|` for `|t| ≤ 1`;
  the quartic remainder `hfun w = sinhSq w − ‖w‖²`, `|hfun w| ≤ (40/81)‖w‖⁴`, and its Lipschitz
  bound `(320/81) r³` in the coordinates;
* the reduction to one complex unknown `d` (`aOf`, `bOf`, the quadratic identities) and the map
  `T = Tmap` whose fixed points are the solutions of the modulus condition (`Tmap_eq_self_iff`);
* `T` maps the ball `‖d‖ ≤ κ²/2` into itself and is a `1/3`-contraction there, so it has a unique
  fixed point (a minimiser of `‖T d − d‖` on the compact ball);
* (7) `lemmaP`; (8) `lemmaP_rowAngle`; (9) `lemmaP_chordAngle`; (10) `lemmaP_chordExcess`.
-/

set_option autoImplicit false

namespace FixedSep

noncomputable section

open Complex

open scoped Real

/-! ## Scalar bounds -/

theorem abs_exp_sub_quad_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ 2 / 9 * |x| ^ 3 := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  have key : (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [key] at h
  have c : ((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℕ) * ((3 : ℕ) : ℝ)) = 2 / 9 := by
    norm_num [Nat.factorial]
  rw [c] at h
  linarith

theorem abs_sinh_sub_self_le {t : ℝ} (ht : |t| ≤ 1) : |Real.sinh t - t| ≤ 2 / 9 * |t| ^ 3 := by
  have e1 := abs_exp_sub_quad_le ht
  have e2 := abs_exp_sub_quad_le (x := -t) (by rwa [abs_neg])
  rw [abs_neg] at e2
  rw [Real.sinh_eq]
  have : (Real.exp t - Real.exp (-t)) / 2 - t =
      ((Real.exp t - (1 + t + t ^ 2 / 2)) - (Real.exp (-t) - (1 + -t + (-t) ^ 2 / 2))) / 2 := by
    ring
  rw [this, abs_div, abs_two]
  have := abs_sub (Real.exp t - (1 + t + t ^ 2 / 2)) (Real.exp (-t) - (1 + -t + (-t) ^ 2 / 2))
  linarith

theorem abs_sinh_le {t : ℝ} (ht : |t| ≤ 1) : |Real.sinh t| ≤ 11 / 9 * |t| := by
  have h := abs_sinh_sub_self_le ht
  have h3 : |t| ^ 3 ≤ |t| := by
    have := abs_nonneg t
    nlinarith [pow_le_one₀ this ht (n := 2)]
  have := abs_sub_abs_le_abs_sub (Real.sinh t) t
  linarith

theorem abs_sin_sub_self_le {t : ℝ} (ht : |t| ≤ 1) : |Real.sin t - t| ≤ 2 / 9 * |t| ^ 3 := by
  have h := Real.sin_bound ht
  have h4 : |t| ^ 4 ≤ |t| ^ 3 := by
    have := abs_nonneg t
    calc |t| ^ 4 = |t| ^ 3 * |t| := by ring
      _ ≤ |t| ^ 3 * 1 := by gcongr
      _ = |t| ^ 3 := by ring
  have h3 : |t ^ 3 / 6| = |t| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
  calc |Real.sin t - t| = |(Real.sin t - (t - t ^ 3 / 6)) - t ^ 3 / 6| := by ring_nf
    _ ≤ |Real.sin t - (t - t ^ 3 / 6)| + |t ^ 3 / 6| := abs_sub _ _
    _ ≤ |t| ^ 4 * (5 / 96) + |t| ^ 3 / 6 := by rw [h3]; gcongr
    _ ≤ 2 / 9 * |t| ^ 3 := by nlinarith [abs_nonneg t, pow_nonneg (abs_nonneg t) 3]

theorem sinh_sq_sub_sinh_sq (a b : ℝ) :
    Real.sinh a ^ 2 - Real.sinh b ^ 2 = Real.sinh (a + b) * Real.sinh (a - b) := by
  rw [Real.sinh_add, Real.sinh_sub]
  have ha := Real.cosh_sq a
  have hb := Real.cosh_sq b
  linear_combination (Real.sinh b ^ 2) * ha - (Real.sinh a ^ 2) * hb

theorem sin_sq_sub_sin_sq (a b : ℝ) :
    Real.sin a ^ 2 - Real.sin b ^ 2 = Real.sin (a + b) * Real.sin (a - b) := by
  rw [Real.sin_add, Real.sin_sub]
  have ha := Real.sin_sq_add_cos_sq a
  have hb := Real.sin_sq_add_cos_sq b
  linear_combination (Real.sin b ^ 2) * ha - (Real.sin a ^ 2) * hb

/-- The one-variable Lipschitz step: `f σ * f δ − σ δ` for an odd `f` with cubic defect. -/
theorem abs_prod_sub_le {f : ℝ → ℝ} {σ δ r : ℝ} (hσ : |σ| ≤ 2 * r) (hδ : |δ| ≤ 2 * r)
    (hr0 : 0 ≤ r) (hfσ : |f σ - σ| ≤ 2 / 9 * |σ| ^ 3) (hfδ : |f δ - δ| ≤ 2 / 9 * |δ| ^ 3)
    (hfδ' : |f δ| ≤ 11 / 9 * |δ|) :
    |f σ * f δ - σ * δ| ≤ 320 / 81 * r ^ 3 * |δ| := by
  have e : f σ * f δ - σ * δ = (f σ - σ) * f δ + σ * (f δ - δ) := by ring
  rw [e]
  have hσ0 := abs_nonneg σ
  have hδ0 := abs_nonneg δ
  have h1 : |(f σ - σ) * f δ| ≤ 2 / 9 * (2 * r) ^ 3 * (11 / 9 * |δ|) := by
    rw [abs_mul]
    gcongr
    exact hfσ.trans (by gcongr)
  have h2 : |σ * (f δ - δ)| ≤ (2 * r) * (2 / 9 * (2 * r) ^ 2 * |δ|) := by
    rw [abs_mul]
    gcongr
    calc |f δ - δ| ≤ 2 / 9 * |δ| ^ 3 := hfδ
      _ = 2 / 9 * |δ| ^ 2 * |δ| := by ring
      _ ≤ 2 / 9 * (2 * r) ^ 2 * |δ| := by gcongr
  calc _ ≤ |(f σ - σ) * f δ| + |σ * (f δ - δ)| := abs_add_le _ _
    _ ≤ 2 / 9 * (2 * r) ^ 3 * (11 / 9 * |δ|) + (2 * r) * (2 / 9 * (2 * r) ^ 2 * |δ|) :=
        add_le_add h1 h2
    _ = 320 / 81 * r ^ 3 * |δ| := by ring

theorem abs_sinhSq_part_sub_le {x y r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1 / 2) :
    |(Real.sinh x ^ 2 - x ^ 2) - (Real.sinh y ^ 2 - y ^ 2)| ≤ 320 / 81 * r ^ 3 * |x - y| := by
  have hr0 : 0 ≤ r := (abs_nonneg x).trans hx
  have hσ : |x + y| ≤ 2 * r := (abs_add_le x y).trans (by linarith)
  have hδ : |x - y| ≤ 2 * r := (abs_sub x y).trans (by linarith)
  have hσ1 : |x + y| ≤ 1 := hσ.trans (by linarith)
  have hδ1 : |x - y| ≤ 1 := hδ.trans (by linarith)
  have e : (Real.sinh x ^ 2 - x ^ 2) - (Real.sinh y ^ 2 - y ^ 2) =
      Real.sinh (x + y) * Real.sinh (x - y) - (x + y) * (x - y) := by
    rw [← sinh_sq_sub_sinh_sq]; ring
  rw [e]
  exact abs_prod_sub_le hσ hδ hr0 (abs_sinh_sub_self_le hσ1) (abs_sinh_sub_self_le hδ1)
    (abs_sinh_le hδ1)

theorem abs_sinSq_part_sub_le {x y r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1 / 2) :
    |(Real.sin x ^ 2 - x ^ 2) - (Real.sin y ^ 2 - y ^ 2)| ≤ 320 / 81 * r ^ 3 * |x - y| := by
  have hr0 : 0 ≤ r := (abs_nonneg x).trans hx
  have hσ : |x + y| ≤ 2 * r := (abs_add_le x y).trans (by linarith)
  have hδ : |x - y| ≤ 2 * r := (abs_sub x y).trans (by linarith)
  have hσ1 : |x + y| ≤ 1 := hσ.trans (by linarith)
  have hδ1 : |x - y| ≤ 1 := hδ.trans (by linarith)
  have e : (Real.sin x ^ 2 - x ^ 2) - (Real.sin y ^ 2 - y ^ 2) =
      Real.sin (x + y) * Real.sin (x - y) - (x + y) * (x - y) := by
    rw [← sin_sq_sub_sin_sq]; ring
  rw [e]
  refine abs_prod_sub_le hσ hδ hr0 (abs_sin_sub_self_le hσ1) (abs_sin_sub_self_le hδ1) ?_
  exact Real.abs_sin_le_abs.trans (by nlinarith [abs_nonneg (x - y)])

/-! ## `hfun = sinhSq − ‖·‖²` -/

/-- The quartic remainder `sinhSq w − ‖w‖²`. -/
def hfun (w : ℂ) : ℝ := sinhSq w - ‖w‖ ^ 2

theorem hfun_eq (w : ℂ) : hfun w = (Real.sinh w.re ^ 2 - w.re ^ 2) + (Real.sin w.im ^ 2 - w.im ^ 2) := by
  unfold hfun sinhSq
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem sinhSq_eq_add_hfun (w : ℂ) : sinhSq w = ‖w‖ ^ 2 + hfun w := by
  unfold hfun; ring

theorem abs_hfun_le {w : ℂ} (h1 : |w.re| ≤ 1) (h2 : |w.im| ≤ 1) : |hfun w| ≤ 40 / 81 * ‖w‖ ^ 4 := by
  rw [hfun_eq]
  set s := w.re
  set t := w.im
  have a1 := abs_sinh_sub_self_le h1
  have a2 := abs_sinh_le h1
  have b1 := abs_sin_sub_self_le h2
  have n4 : ‖w‖ ^ 4 = (s ^ 2 + t ^ 2) ^ 2 := by
    rw [show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring, Complex.sq_norm, Complex.normSq_apply]; ring
  have e1 : |Real.sinh s ^ 2 - s ^ 2| ≤ 40 / 81 * s ^ 4 := by
    rw [show Real.sinh s ^ 2 - s ^ 2 = (Real.sinh s - s) * (Real.sinh s + s) by ring, abs_mul]
    have : |Real.sinh s + s| ≤ 20 / 9 * |s| := by
      have := abs_add_le (Real.sinh s) s; linarith
    calc |Real.sinh s - s| * |Real.sinh s + s| ≤ (2 / 9 * |s| ^ 3) * (20 / 9 * |s|) := by
          gcongr
      _ = 40 / 81 * s ^ 4 := by
          rw [show s ^ 4 = |s| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]; ring
  have e2 : |Real.sin t ^ 2 - t ^ 2| ≤ 40 / 81 * t ^ 4 := by
    rw [show Real.sin t ^ 2 - t ^ 2 = (Real.sin t - t) * (Real.sin t + t) by ring, abs_mul]
    have : |Real.sin t + t| ≤ 20 / 9 * |t| := by
      have := abs_add_le (Real.sin t) t
      have := Real.abs_sin_le_abs (x := t)
      nlinarith [abs_nonneg t]
    calc |Real.sin t - t| * |Real.sin t + t| ≤ (2 / 9 * |t| ^ 3) * (20 / 9 * |t|) := by
          gcongr
      _ = 40 / 81 * t ^ 4 := by
          rw [show t ^ 4 = |t| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]; ring
  rw [n4]
  calc _ ≤ |Real.sinh s ^ 2 - s ^ 2| + |Real.sin t ^ 2 - t ^ 2| := abs_add_le _ _
    _ ≤ 40 / 81 * s ^ 4 + 40 / 81 * t ^ 4 := add_le_add e1 e2
    _ ≤ 40 / 81 * (s ^ 2 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg t]

theorem abs_re_add_abs_im_le (z : ℂ) : |z.re| + |z.im| ≤ 3 / 2 * ‖z‖ := by
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h0 := norm_nonneg z
  have ha := sq_abs z.re
  have hb := sq_abs z.im
  nlinarith [sq_nonneg (|z.re| - |z.im|), abs_nonneg z.re, abs_nonneg z.im]

/-- The Lipschitz bound for `hfun` (spec, internals of 7). -/
theorem abs_hfun_sub_le {w w' : ℂ} {r : ℝ} (h1 : |w.re| ≤ r) (h2 : |w.im| ≤ r) (h3 : |w'.re| ≤ r)
    (h4 : |w'.im| ≤ r) (hr : r ≤ 1 / 2) :
    |hfun w - hfun w'| ≤ 320 / 81 * r ^ 3 * (|w.re - w'.re| + |w.im - w'.im|) := by
  rw [hfun_eq, hfun_eq]
  have e1 := abs_sinhSq_part_sub_le h1 h3 hr
  have e2 := abs_sinSq_part_sub_le h2 h4 hr
  have e : (Real.sinh w.re ^ 2 - w.re ^ 2 + (Real.sin w.im ^ 2 - w.im ^ 2)) -
      (Real.sinh w'.re ^ 2 - w'.re ^ 2 + (Real.sin w'.im ^ 2 - w'.im ^ 2)) =
      ((Real.sinh w.re ^ 2 - w.re ^ 2) - (Real.sinh w'.re ^ 2 - w'.re ^ 2)) +
      ((Real.sin w.im ^ 2 - w.im ^ 2) - (Real.sin w'.im ^ 2 - w'.im ^ 2)) := by ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 320 / 81 * r ^ 3 * |w.re - w'.re| + 320 / 81 * r ^ 3 * |w.im - w'.im| := add_le_add e1 e2
    _ = _ := by ring

/-! ## The reduction to one complex unknown -/

/-- `uC = u1 + u2 ω`, the unit vector `c / ℓ`. -/
def uC (u1 u2 : ℝ) : ℂ := u1 + u2 * ω

theorem uC_re (u1 u2 : ℝ) : (uC u1 u2).re = u1 + u2 / 2 := by simp [uC]; ring
theorem uC_im (u1 u2 : ℝ) : (uC u1 u2).im = u2 * (√3 / 2) := by simp [uC]

theorem normSq_uC (u1 u2 : ℝ) : Complex.normSq (uC u1 u2) = u1 ^ 2 + u1 * u2 + u2 ^ 2 := by
  rw [Complex.normSq_apply, uC_re, uC_im]
  linear_combination (u2 ^ 2 / 4) * sqrt3_mul_self

theorem conj_uC_mul {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) :
    (starRingEnd ℂ) (uC u1 u2) * uC u1 u2 = 1 := by
  rw [mul_comm, Complex.mul_conj, normSq_uC, hu]; simp

theorem norm_uC {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) : ‖uC u1 u2‖ = 1 := by
  have h : ‖uC u1 u2‖ ^ 2 = 1 := by rw [Complex.sq_norm, normSq_uC, hu]
  have h0 := norm_nonneg (uC u1 u2)
  nlinarith

/-- `a(d) = conj uC (i − u2 d)`. -/
def aOf (u1 u2 : ℝ) (d : ℂ) : ℂ := (starRingEnd ℂ) (uC u1 u2) * (I - u2 * d)

/-- `b(d) = ω a(d) + d`. -/
def bOf (u1 u2 : ℝ) (d : ℂ) : ℂ := ω * aOf u1 u2 d + d

theorem closing_aOf_bOf {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (d : ℂ) :
    (u1 : ℂ) * aOf u1 u2 d + u2 * bOf u1 u2 d = I := by
  have h := conj_uC_mul hu
  have e : (u1 : ℂ) * aOf u1 u2 d + u2 * bOf u1 u2 d =
      uC u1 u2 * aOf u1 u2 d + u2 * d := by
    simp only [bOf, uC]; ring
  rw [e, aOf, ← mul_assoc, mul_comm (uC u1 u2), h]
  ring

theorem aOf_bOf_of_closing {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) {a b : ℂ}
    (h : (u1 : ℂ) * a + u2 * b = I) : aOf u1 u2 (b - ω * a) = a ∧ bOf u1 u2 (b - ω * a) = b := by
  have hc := conj_uC_mul hu
  have ha : aOf u1 u2 (b - ω * a) = a := by
    rw [aOf]
    have e : I - (u2 : ℂ) * (b - ω * a) = uC u1 u2 * a := by
      rw [← h]; simp only [uC]; ring
    rw [e, ← mul_assoc, hc, one_mul]
  refine ⟨ha, ?_⟩
  rw [bOf, ha]; ring

/-- `b(d) = conj uC (ω i + u1 d)`. -/
theorem bOf_eq {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (d : ℂ) :
    bOf u1 u2 d = (starRingEnd ℂ) (uC u1 u2) * (ω * I + u1 * d) := by
  have hc := conj_uC_mul hu
  have e : (starRingEnd ℂ) (uC u1 u2) * (ω * I + u1 * d) =
      (starRingEnd ℂ) (uC u1 u2) * (ω * I - ω * u2 * d) + ((starRingEnd ℂ) (uC u1 u2) * uC u1 u2) * d := by
    simp only [uC]; ring
  rw [e, hc, bOf, aOf]; ring

/-- `b(d) − a(d) = conj uC ((ω − 1) i + (u1 + u2) d)`. -/
theorem bOf_sub_aOf_eq {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (d : ℂ) :
    bOf u1 u2 d - aOf u1 u2 d = (starRingEnd ℂ) (uC u1 u2) * ((ω - 1) * I + (u1 + u2) * d) := by
  rw [bOf_eq hu, aOf]; ring

theorem normSq_I_sub (u2 : ℝ) (d : ℂ) :
    ‖I - (u2 : ℂ) * d‖ ^ 2 = 1 - 2 * u2 * d.im + u2 ^ 2 * ‖d‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp; ring

theorem normSq_ωI_add (u1 : ℝ) (d : ℂ) :
    ‖ω * I + (u1 : ℂ) * d‖ ^ 2 = 1 - √3 * u1 * d.re + u1 * d.im + u1 ^ 2 * ‖d‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp [ω]
  linear_combination (1 / 4 : ℝ) * sqrt3_mul_self

theorem normSq_ω1I_add (w : ℝ) (d : ℂ) :
    ‖(ω - 1) * I + (w : ℂ) * d‖ ^ 2 = 1 - √3 * w * d.re - w * d.im + w ^ 2 * ‖d‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp [ω]
  linear_combination (1 / 4 : ℝ) * sqrt3_mul_self

theorem norm_aOf_sq {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (d : ℂ) :
    ‖aOf u1 u2 d‖ ^ 2 = 1 - 2 * u2 * d.im + u2 ^ 2 * ‖d‖ ^ 2 := by
  rw [aOf, norm_mul, Complex.norm_conj, norm_uC hu, one_mul, normSq_I_sub]

theorem norm_bOf_sq {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (d : ℂ) :
    ‖bOf u1 u2 d‖ ^ 2 = 1 - √3 * u1 * d.re + u1 * d.im + u1 ^ 2 * ‖d‖ ^ 2 := by
  rw [bOf_eq hu, norm_mul, Complex.norm_conj, norm_uC hu, one_mul, normSq_ωI_add]

theorem norm_bOf_sub_aOf_sq {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (d : ℂ) :
    ‖bOf u1 u2 d - aOf u1 u2 d‖ ^ 2 =
      1 - √3 * (u1 + u2) * d.re - (u1 + u2) * d.im + (u1 + u2) ^ 2 * ‖d‖ ^ 2 := by
  rw [bOf_sub_aOf_eq hu, norm_mul, Complex.norm_conj, norm_uC hu, one_mul]
  have := normSq_ω1I_add (u1 + u2) d
  push_cast at this
  exact this

/-- First quadratic identity. -/
theorem quad_one {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (d : ℂ) :
    ‖bOf u1 u2 d‖ ^ 2 - ‖aOf u1 u2 d‖ ^ 2 =
      -√3 * u1 * d.re + (u1 + 2 * u2) * d.im + (u1 ^ 2 - u2 ^ 2) * ‖d‖ ^ 2 := by
  rw [norm_bOf_sq hu, norm_aOf_sq hu]; ring

/-- Second quadratic identity. -/
theorem quad_two {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (d : ℂ) :
    ‖bOf u1 u2 d - aOf u1 u2 d‖ ^ 2 - ‖bOf u1 u2 d‖ ^ 2 =
      -√3 * u2 * d.re - (2 * u1 + u2) * d.im + (2 * u1 * u2 + u2 ^ 2) * ‖d‖ ^ 2 := by
  rw [norm_bOf_sub_aOf_sq hu, norm_bOf_sq hu]; ring

/-! ## The map `T` -/

/-- `−L⁻¹ (w1, w2)`. -/
def Tvec (u1 u2 w1 w2 : ℝ) : ℂ :=
  ⟨((2 * u1 + u2) * w1 + (u1 + 2 * u2) * w2) / (2 * √3), (u1 * w2 - u2 * w1) / 2⟩

theorem Tvec_sub (u1 u2 w1 w2 w1' w2' : ℝ) :
    Tvec u1 u2 w1 w2 - Tvec u1 u2 w1' w2' = Tvec u1 u2 (w1 - w1') (w2 - w2') := by
  apply Complex.ext <;> simp [Tvec] <;> ring

theorem norm_Tvec_sq {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (w1 w2 : ℝ) :
    ‖Tvec u1 u2 w1 w2‖ ^ 2 = (w1 ^ 2 + w1 * w2 + w2 ^ 2) / 3 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Tvec]
  have h3 : √3 ≠ 0 := sqrt3_pos.ne'
  field_simp
  have := sqrt3_sq
  linear_combination (4 * (w1 ^ 2 + w1 * w2 + w2 ^ 2) * 3) * hu -
    (6 * u1 * u2 * w1 * w2 - 3 * u1 ^ 2 * w2 ^ 2 - 3 * u2 ^ 2 * w1 ^ 2 + 4 * w1 * w2 + 4 * w1 ^ 2 +
      4 * w2 ^ 2) * this

theorem norm_Tvec_le {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) {w1 w2 M : ℝ}
    (h1 : |w1| ≤ M) (h2 : |w2| ≤ M) : ‖Tvec u1 u2 w1 w2‖ ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans h1
  have hsq : ‖Tvec u1 u2 w1 w2‖ ^ 2 ≤ M ^ 2 := by
    rw [norm_Tvec_sq hu]
    have a1 : w1 ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have a2 : w2 ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have a3 : w1 * w2 ≤ M ^ 2 := by
      have := abs_mul_abs_self w1
      calc w1 * w2 ≤ |w1 * w2| := le_abs_self _
        _ = |w1| * |w2| := abs_mul _ _
        _ ≤ M * M := mul_le_mul h1 h2 (abs_nonneg _) hM
        _ = M ^ 2 := by ring
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hM two_ne_zero).1 hsq

/-- First component of `v(d)`. -/
def vOne (u1 u2 κ : ℝ) (d : ℂ) : ℝ :=
  (u1 ^ 2 - u2 ^ 2) * ‖d‖ ^ 2 +
    4 / κ ^ 2 * (hfun ((κ : ℂ) * bOf u1 u2 d / 2) - hfun ((κ : ℂ) * aOf u1 u2 d / 2))

/-- Second component of `v(d)`. -/
def vTwo (u1 u2 κ : ℝ) (d : ℂ) : ℝ :=
  (2 * u1 * u2 + u2 ^ 2) * ‖d‖ ^ 2 +
    4 / κ ^ 2 * (hfun ((κ : ℂ) * (bOf u1 u2 d - aOf u1 u2 d) / 2) - hfun ((κ : ℂ) * bOf u1 u2 d / 2))

/-- The map `T d = −L⁻¹ v(d)`. -/
def Tmap (u1 u2 κ : ℝ) (d : ℂ) : ℂ := Tvec u1 u2 (vOne u1 u2 κ d) (vTwo u1 u2 κ d)

theorem Tvec_eq_iff {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (w1 w2 : ℝ) (d : ℂ) :
    Tvec u1 u2 w1 w2 = d ↔ (-√3 * u1 * d.re + (u1 + 2 * u2) * d.im + w1 = 0 ∧
      -√3 * u2 * d.re - (2 * u1 + u2) * d.im + w2 = 0) := by
  have h3 : (2 * √3) ≠ 0 := by positivity
  rw [Complex.ext_iff]
  simp only [Tvec]
  rw [div_eq_iff h3, div_eq_iff two_ne_zero]
  constructor
  · rintro ⟨E1, E2⟩
    constructor
    · linear_combination (u1 / 2) * E1 - ((u1 + 2 * u2) / 2) * E2 - w1 * hu
    · linear_combination (u2 / 2) * E1 + ((2 * u1 + u2) / 2) * E2 - w2 * hu
  · rintro ⟨G1, G2⟩
    constructor
    · linear_combination (2 * u1 + u2) * G1 + (u1 + 2 * u2) * G2 + 2 * √3 * d.re * hu
    · linear_combination u1 * G2 - u2 * G1 + 2 * d.im * hu

theorem norm_ofReal_mul_div_two (κ : ℝ) (z : ℂ) : ‖(κ : ℂ) * z / 2‖ = |κ| * ‖z‖ / 2 := by
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]; simp

theorem sinhSq_kappa (κ : ℝ) (z : ℂ) :
    sinhSq ((κ : ℂ) * z / 2) = κ ^ 2 / 4 * ‖z‖ ^ 2 + hfun ((κ : ℂ) * z / 2) := by
  rw [sinhSq_eq_add_hfun, norm_ofReal_mul_div_two, div_pow, mul_pow, sq_abs]; ring

theorem modulus_one_eq {u1 u2 κ : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (hκ : κ ≠ 0) (d : ℂ) :
    sinhSq ((κ : ℂ) * bOf u1 u2 d / 2) - sinhSq ((κ : ℂ) * aOf u1 u2 d / 2) =
      κ ^ 2 / 4 * (-√3 * u1 * d.re + (u1 + 2 * u2) * d.im + vOne u1 u2 κ d) := by
  rw [sinhSq_kappa, sinhSq_kappa, vOne]
  have q := quad_one hu d
  have hk : κ ^ 2 / 4 * (4 / κ ^ 2) = 1 := by field_simp
  linear_combination (κ ^ 2 / 4) * q -
    (hfun ((κ : ℂ) * bOf u1 u2 d / 2) - hfun ((κ : ℂ) * aOf u1 u2 d / 2)) * hk

theorem modulus_two_eq {u1 u2 κ : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (hκ : κ ≠ 0) (d : ℂ) :
    sinhSq ((κ : ℂ) * (bOf u1 u2 d - aOf u1 u2 d) / 2) - sinhSq ((κ : ℂ) * bOf u1 u2 d / 2) =
      κ ^ 2 / 4 * (-√3 * u2 * d.re - (2 * u1 + u2) * d.im + vTwo u1 u2 κ d) := by
  rw [sinhSq_kappa, sinhSq_kappa, vTwo]
  have q := quad_two hu d
  have hk : κ ^ 2 / 4 * (4 / κ ^ 2) = 1 := by field_simp
  linear_combination (κ ^ 2 / 4) * q -
    (hfun ((κ : ℂ) * (bOf u1 u2 d - aOf u1 u2 d) / 2) - hfun ((κ : ℂ) * bOf u1 u2 d / 2)) * hk

/-- Fixed points of `T` are exactly the solutions of the two modulus equations. -/
theorem Tmap_eq_self_iff {u1 u2 κ : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (hκ : κ ≠ 0) (d : ℂ) :
    Tmap u1 u2 κ d = d ↔
      (sinhSq ((κ : ℂ) * bOf u1 u2 d / 2) = sinhSq ((κ : ℂ) * aOf u1 u2 d / 2) ∧
        sinhSq ((κ : ℂ) * (bOf u1 u2 d - aOf u1 u2 d) / 2) = sinhSq ((κ : ℂ) * bOf u1 u2 d / 2)) := by
  have hk : κ ^ 2 / 4 ≠ 0 := by positivity
  have e1 := modulus_one_eq hu hκ d
  have e2 := modulus_two_eq hu hκ d
  rw [Tmap, Tvec_eq_iff hu]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, mul_zero, sub_eq_zero] at e1
    rw [h2, mul_zero, sub_eq_zero] at e2
    exact ⟨e1, e2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, sub_self, eq_comm, mul_eq_zero] at e1
    rw [h2, sub_self, eq_comm, mul_eq_zero] at e2
    exact ⟨e1.resolve_left hk, e2.resolve_left hk⟩

/-! ## Coefficient bounds -/

theorem abs_le_six_fifths_of {x y : ℝ} (h : x ^ 2 + x * y + y ^ 2 = 1) : |x| ≤ 6 / 5 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x + 2 * y)]

theorem u_bounds {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) :
    |u1| ≤ 6 / 5 ∧ |u2| ≤ 6 / 5 ∧ |u1 + u2| ≤ 6 / 5 ∧ |u1 ^ 2 - u2 ^ 2| ≤ 6 / 5 ∧
      |2 * u1 * u2 + u2 ^ 2| ≤ 6 / 5 ∧ |u1| + |u2| ≤ 2 := by
  refine ⟨abs_le_six_fifths_of hu, abs_le_six_fifths_of (x := u2) (y := u1) (by linear_combination hu),
    abs_le_six_fifths_of (x := u1 + u2) (y := -u2) (by linear_combination hu), ?_, ?_, ?_⟩
  · have h : (u1 ^ 2 - u2 ^ 2) ^ 2 + (u1 ^ 2 - u2 ^ 2) * (2 * u1 * u2 + u2 ^ 2) +
        (2 * u1 * u2 + u2 ^ 2) ^ 2 = 1 := by
      have : (u1 ^ 2 - u2 ^ 2) ^ 2 + (u1 ^ 2 - u2 ^ 2) * (2 * u1 * u2 + u2 ^ 2) +
          (2 * u1 * u2 + u2 ^ 2) ^ 2 = (u1 ^ 2 + u1 * u2 + u2 ^ 2) ^ 2 := by ring
      rw [this, hu]; norm_num
    exact abs_le_six_fifths_of h
  · have h : (2 * u1 * u2 + u2 ^ 2) ^ 2 + (2 * u1 * u2 + u2 ^ 2) * (u1 ^ 2 - u2 ^ 2) +
        (u1 ^ 2 - u2 ^ 2) ^ 2 = 1 := by
      have : (2 * u1 * u2 + u2 ^ 2) ^ 2 + (2 * u1 * u2 + u2 ^ 2) * (u1 ^ 2 - u2 ^ 2) +
          (u1 ^ 2 - u2 ^ 2) ^ 2 = (u1 ^ 2 + u1 * u2 + u2 ^ 2) ^ 2 := by ring
      rw [this, hu]; norm_num
    exact abs_le_six_fifths_of h
  · rcases le_total 0 u1 with h1 | h1 <;> rcases le_total 0 u2 with h2 | h2 <;>
      simp only [abs_of_nonneg, abs_of_nonpos, h1, h2] <;> nlinarith [sq_nonneg (u1 - u2), sq_nonneg (u1 + u2)]

/-! ## The arguments of `hfun` -/

theorem aOf_sub {u1 u2 : ℝ} (d d' : ℂ) :
    aOf u1 u2 d - aOf u1 u2 d' = -((starRingEnd ℂ) (uC u1 u2) * u2 * (d - d')) := by
  simp only [aOf]; ring

theorem bOf_sub {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (d d' : ℂ) :
    bOf u1 u2 d - bOf u1 u2 d' = (starRingEnd ℂ) (uC u1 u2) * u1 * (d - d') := by
  rw [bOf_eq hu, bOf_eq hu]; ring

theorem baOf_sub {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (d d' : ℂ) :
    (bOf u1 u2 d - aOf u1 u2 d) - (bOf u1 u2 d' - aOf u1 u2 d') =
      (starRingEnd ℂ) (uC u1 u2) * (u1 + u2 : ℝ) * (d - d') := by
  rw [bOf_sub_aOf_eq hu, bOf_sub_aOf_eq hu]; push_cast; ring

theorem norm_conj_uC_mul {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (t : ℝ) (z : ℂ) :
    ‖(starRingEnd ℂ) (uC u1 u2) * t * z‖ = |t| * ‖z‖ := by
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_uC hu, Complex.norm_real, Real.norm_eq_abs, one_mul]

/-- The three arguments of `hfun` move by at most `(6/5) ‖d − d'‖`. -/
theorem args_sub_le {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (d d' : ℂ) :
    ‖aOf u1 u2 d - aOf u1 u2 d'‖ ≤ 6 / 5 * ‖d - d'‖ ∧
      ‖bOf u1 u2 d - bOf u1 u2 d'‖ ≤ 6 / 5 * ‖d - d'‖ ∧
      ‖(bOf u1 u2 d - aOf u1 u2 d) - (bOf u1 u2 d' - aOf u1 u2 d')‖ ≤ 6 / 5 * ‖d - d'‖ := by
  obtain ⟨h1, h2, h12, -⟩ := u_bounds hu
  have n0 := norm_nonneg (d - d')
  refine ⟨?_, ?_, ?_⟩
  · rw [aOf_sub, norm_neg, norm_conj_uC_mul hu]; gcongr
  · rw [bOf_sub hu, norm_conj_uC_mul hu]; gcongr
  · rw [baOf_sub hu, norm_conj_uC_mul hu]; gcongr

theorem args_zero {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) :
    ‖aOf u1 u2 0‖ = 1 ∧ ‖bOf u1 u2 0‖ = 1 ∧ ‖bOf u1 u2 0 - aOf u1 u2 0‖ = 1 := by
  have h0 : ∀ x : ℝ, 0 ≤ x → x ^ 2 = 1 → x = 1 := fun x hx h => by nlinarith
  refine ⟨h0 _ (norm_nonneg _) ?_, h0 _ (norm_nonneg _) ?_, h0 _ (norm_nonneg _) ?_⟩
  · rw [norm_aOf_sq hu]; simp
  · rw [norm_bOf_sq hu]; simp
  · rw [norm_bOf_sub_aOf_sq hu]; simp

/-- The three arguments have norm at most `1 + (6/5) ‖d‖`. -/
theorem args_le {u1 u2 : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (d : ℂ) :
    ‖aOf u1 u2 d‖ ≤ 1 + 6 / 5 * ‖d‖ ∧ ‖bOf u1 u2 d‖ ≤ 1 + 6 / 5 * ‖d‖ ∧
      ‖bOf u1 u2 d - aOf u1 u2 d‖ ≤ 1 + 6 / 5 * ‖d‖ := by
  obtain ⟨z1, z2, z3⟩ := args_zero hu
  obtain ⟨s1, s2, s3⟩ := args_sub_le hu d 0
  rw [sub_zero] at s1 s2 s3
  refine ⟨?_, ?_, ?_⟩
  · have := norm_sub_norm_le (aOf u1 u2 d) (aOf u1 u2 0); linarith
  · have := norm_sub_norm_le (bOf u1 u2 d) (bOf u1 u2 0); linarith
  · have := norm_sub_norm_le (bOf u1 u2 d - aOf u1 u2 d) (bOf u1 u2 0 - aOf u1 u2 0); linarith

/-- One `hfun` step of the contraction. -/
theorem hfun_step {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 4) {z z' : ℂ} (hz : ‖z‖ ≤ 83 / 80)
    (hz' : ‖z'‖ ≤ 83 / 80) {D : ℝ} (hzz : ‖z - z'‖ ≤ 6 / 5 * D) :
    |hfun ((κ : ℂ) * z / 2) - hfun ((κ : ℂ) * z' / 2)| ≤ 1 / 2 * κ ^ 4 * D := by
  set r := 83 / 160 * κ with hr
  have hr12 : r ≤ 1 / 2 := by rw [hr]; linarith
  have hw : ∀ y : ℂ, ‖y‖ ≤ 83 / 80 → ‖(κ : ℂ) * y / 2‖ ≤ r := fun y hy => by
    rw [norm_ofReal_mul_div_two, abs_of_pos hκ0, hr]
    have := mul_le_mul_of_nonneg_left hy hκ0.le
    linarith
  have c1 := (Complex.abs_re_le_norm ((κ : ℂ) * z / 2)).trans (hw z hz)
  have c2 := (Complex.abs_im_le_norm ((κ : ℂ) * z / 2)).trans (hw z hz)
  have c3 := (Complex.abs_re_le_norm ((κ : ℂ) * z' / 2)).trans (hw z' hz')
  have c4 := (Complex.abs_im_le_norm ((κ : ℂ) * z' / 2)).trans (hw z' hz')
  have hL := abs_hfun_sub_le c1 c2 c3 c4 hr12
  have hdiff : ‖(κ : ℂ) * z / 2 - (κ : ℂ) * z' / 2‖ ≤ κ / 2 * (6 / 5 * D) := by
    rw [show (κ : ℂ) * z / 2 - (κ : ℂ) * z' / 2 = (κ : ℂ) * (z - z') / 2 by ring,
      norm_ofReal_mul_div_two, abs_of_pos hκ0]
    have := mul_le_mul_of_nonneg_left hzz hκ0.le
    linarith
  have hco := abs_re_add_abs_im_le ((κ : ℂ) * z / 2 - (κ : ℂ) * z' / 2)
  rw [Complex.sub_re, Complex.sub_im] at hco
  have hr0 : 0 ≤ r := by positivity
  calc _ ≤ 320 / 81 * r ^ 3 * (|((κ : ℂ) * z / 2).re - ((κ : ℂ) * z' / 2).re| +
        |((κ : ℂ) * z / 2).im - ((κ : ℂ) * z' / 2).im|) := hL
    _ ≤ 320 / 81 * r ^ 3 * (3 / 2 * (κ / 2 * (6 / 5 * D))) := by
        gcongr
        exact hco.trans (by gcongr)
    _ = 320 / 81 * (83 / 160) ^ 3 * (9 / 10) * κ ^ 4 * D := by rw [hr]; ring
    _ ≤ 1 / 2 * κ ^ 4 * D := by
        have hD : 0 ≤ D := by
          have := norm_nonneg (z - z'); linarith
        gcongr
        norm_num

/-! ## The contraction -/

theorem abs_sq_norm_sub_le {d d' : ℂ} {ρ : ℝ} (hd : ‖d‖ ≤ ρ) (hd' : ‖d'‖ ≤ ρ) :
    |‖d‖ ^ 2 - ‖d'‖ ^ 2| ≤ 2 * ρ * ‖d - d'‖ := by
  rw [show ‖d‖ ^ 2 - ‖d'‖ ^ 2 = (‖d‖ + ‖d'‖) * (‖d‖ - ‖d'‖) by ring, abs_mul,
    abs_of_nonneg (by positivity)]
  have := abs_norm_sub_norm_le d d'
  have h0 := abs_nonneg (‖d‖ - ‖d'‖)
  calc (‖d‖ + ‖d'‖) * |‖d‖ - ‖d'‖| ≤ (2 * ρ) * ‖d - d'‖ := by
        apply mul_le_mul (by linarith) this h0 (by linarith [norm_nonneg d])
    _ = 2 * ρ * ‖d - d'‖ := by ring

theorem args_ball {u1 u2 κ : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (hκ : κ ≤ 1 / 4)
    (hκ0 : 0 < κ) {d : ℂ} (hd : ‖d‖ ≤ κ ^ 2 / 2) :
    ‖aOf u1 u2 d‖ ≤ 83 / 80 ∧ ‖bOf u1 u2 d‖ ≤ 83 / 80 ∧ ‖bOf u1 u2 d - aOf u1 u2 d‖ ≤ 83 / 80 := by
  have hκ2 : κ ^ 2 ≤ 1 / 16 := by nlinarith
  obtain ⟨a1, a2, a3⟩ := args_le hu d
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The `1/3` Lipschitz bound for the two components of `v`. -/
theorem v_sub_le {u1 u2 κ : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (hκ0 : 0 < κ)
    (hκ : κ ≤ 1 / 4) {d d' : ℂ} (hd : ‖d‖ ≤ κ ^ 2 / 2) (hd' : ‖d'‖ ≤ κ ^ 2 / 2) :
    |vOne u1 u2 κ d - vOne u1 u2 κ d'| ≤ 1 / 3 * ‖d - d'‖ ∧
      |vTwo u1 u2 κ d - vTwo u1 u2 κ d'| ≤ 1 / 3 * ‖d - d'‖ := by
  obtain ⟨-, -, -, hα1, hα2, -⟩ := u_bounds hu
  have hκ2 : κ ^ 2 ≤ 1 / 16 := by nlinarith
  obtain ⟨a1, a2, a3⟩ := args_ball hu hκ hκ0 hd
  obtain ⟨a1', a2', a3'⟩ := args_ball hu hκ hκ0 hd'
  obtain ⟨s1, s2, s3⟩ := args_sub_le hu d d'
  have hA := hfun_step hκ0 hκ a1 a1' s1
  have hB := hfun_step hκ0 hκ a2 a2' s2
  have hC := hfun_step hκ0 hκ a3 a3' s3
  have hsq := abs_sq_norm_sub_le hd hd'
  set D := ‖d - d'‖
  have hD : 0 ≤ D := norm_nonneg _
  have hk4 : 0 ≤ 4 / κ ^ 2 := by positivity
  have hk : 4 / κ ^ 2 * (1 / 2 * κ ^ 4 * D + 1 / 2 * κ ^ 4 * D) = 4 * κ ^ 2 * D := by
    field_simp; ring
  have key : ∀ α X Y X' Y' : ℝ, |α| ≤ 6 / 5 → |X - X'| ≤ 1 / 2 * κ ^ 4 * D →
      |Y - Y'| ≤ 1 / 2 * κ ^ 4 * D →
      |(α * ‖d‖ ^ 2 + 4 / κ ^ 2 * (X - Y)) - (α * ‖d'‖ ^ 2 + 4 / κ ^ 2 * (X' - Y'))| ≤ 1 / 3 * D := by
    intro α X Y X' Y' hα hX hY
    have e : (α * ‖d‖ ^ 2 + 4 / κ ^ 2 * (X - Y)) - (α * ‖d'‖ ^ 2 + 4 / κ ^ 2 * (X' - Y')) =
        α * (‖d‖ ^ 2 - ‖d'‖ ^ 2) + 4 / κ ^ 2 * ((X - X') - (Y - Y')) := by ring
    rw [e]
    have t1 : |α * (‖d‖ ^ 2 - ‖d'‖ ^ 2)| ≤ 6 / 5 * (2 * (κ ^ 2 / 2) * D) := by
      rw [abs_mul]; exact mul_le_mul hα hsq (abs_nonneg _) (by norm_num)
    have t2 : |4 / κ ^ 2 * ((X - X') - (Y - Y'))| ≤
        4 / κ ^ 2 * (1 / 2 * κ ^ 4 * D + 1 / 2 * κ ^ 4 * D) := by
      rw [abs_mul, abs_of_nonneg hk4]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hX hY)) hk4
    rw [hk] at t2
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 6 / 5 * (2 * (κ ^ 2 / 2) * D) + 4 * κ ^ 2 * D := add_le_add t1 t2
      _ = 26 / 5 * κ ^ 2 * D := by ring
      _ ≤ 26 / 5 * (1 / 16) * D := by gcongr
      _ ≤ 1 / 3 * D := by nlinarith
  exact ⟨key _ _ _ _ _ hα1 hB hA, key _ _ _ _ _ hα2 hC hB⟩

theorem Tmap_sub_le {u1 u2 κ : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (hκ0 : 0 < κ)
    (hκ : κ ≤ 1 / 4) {d d' : ℂ} (hd : ‖d‖ ≤ κ ^ 2 / 2) (hd' : ‖d'‖ ≤ κ ^ 2 / 2) :
    ‖Tmap u1 u2 κ d - Tmap u1 u2 κ d'‖ ≤ 1 / 3 * ‖d - d'‖ := by
  obtain ⟨h1, h2⟩ := v_sub_le hu hκ0 hκ hd hd'
  rw [Tmap, Tmap, Tvec_sub]
  exact norm_Tvec_le hu h1 h2

theorem abs_hfun_unit {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 4) {z : ℂ} (hz : ‖z‖ = 1) :
    |hfun ((κ : ℂ) * z / 2)| ≤ 5 / 162 * κ ^ 4 := by
  have hn : ‖(κ : ℂ) * z / 2‖ = κ / 2 := by
    rw [norm_ofReal_mul_div_two, abs_of_pos hκ0, hz, mul_one]
  have h1 : |((κ : ℂ) * z / 2).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (by rw [hn]; linarith)
  have h2 : |((κ : ℂ) * z / 2).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (by rw [hn]; linarith)
  have := abs_hfun_le h1 h2
  rw [hn] at this
  calc _ ≤ 40 / 81 * (κ / 2) ^ 4 := this
    _ = 5 / 162 * κ ^ 4 := by ring

theorem norm_Tmap_zero_le {u1 u2 κ : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (hκ0 : 0 < κ)
    (hκ : κ ≤ 1 / 4) : ‖Tmap u1 u2 κ 0‖ ≤ 20 / 81 * κ ^ 2 := by
  obtain ⟨z1, z2, z3⟩ := args_zero hu
  have ha := abs_hfun_unit hκ0 hκ z1
  have hb := abs_hfun_unit hκ0 hκ z2
  have hc := abs_hfun_unit hκ0 hκ z3
  have hk4 : 0 ≤ 4 / κ ^ 2 := by positivity
  have hk : 4 / κ ^ 2 * (5 / 162 * κ ^ 4 + 5 / 162 * κ ^ 4) = 20 / 81 * κ ^ 2 := by
    field_simp; ring
  have key : ∀ X Y : ℝ, |X| ≤ 5 / 162 * κ ^ 4 → |Y| ≤ 5 / 162 * κ ^ 4 →
      |4 / κ ^ 2 * (X - Y)| ≤ 20 / 81 * κ ^ 2 := by
    intro X Y hX hY
    rw [abs_mul, abs_of_nonneg hk4, ← hk]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hX hY)) hk4
  apply norm_Tvec_le hu
  · simpa [vOne] using key _ _ hb ha
  · simpa [vTwo] using key _ _ hc hb

theorem Tmap_maps {u1 u2 κ : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (hκ0 : 0 < κ)
    (hκ : κ ≤ 1 / 4) {d : ℂ} (hd : ‖d‖ ≤ κ ^ 2 / 2) : ‖Tmap u1 u2 κ d‖ ≤ κ ^ 2 / 2 := by
  have h0 : ‖(0 : ℂ)‖ ≤ κ ^ 2 / 2 := by simp; positivity
  have h1 := Tmap_sub_le hu hκ0 hκ hd h0
  have h2 := norm_Tmap_zero_le hu hκ0 hκ
  rw [sub_zero] at h1
  have := norm_le_norm_add_norm_sub' (Tmap u1 u2 κ d) (Tmap u1 u2 κ 0)
  have hκ2 : 0 ≤ κ ^ 2 := by positivity
  nlinarith

@[fun_prop]
theorem continuous_hfun : Continuous hfun := by
  unfold hfun sinhSq; fun_prop

theorem Tvec_eq_ofReal (u1 u2 w1 w2 : ℝ) :
    Tvec u1 u2 w1 w2 = ((((2 * u1 + u2) * w1 + (u1 + 2 * u2) * w2) / (2 * √3) : ℝ) : ℂ) +
      (((u1 * w2 - u2 * w1) / 2 : ℝ) : ℂ) * I := by
  apply Complex.ext
  · simp only [Tvec, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]
    ring
  · simp only [Tvec, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    ring

theorem continuous_Tmap (u1 u2 κ : ℝ) : Continuous (Tmap u1 u2 κ) := by
  have hv1 : Continuous (vOne u1 u2 κ) := by unfold vOne bOf aOf; fun_prop
  have hv2 : Continuous (vTwo u1 u2 κ) := by unfold vTwo bOf aOf; fun_prop
  have : Tmap u1 u2 κ = fun d => Tvec u1 u2 (vOne u1 u2 κ d) (vTwo u1 u2 κ d) := rfl
  rw [this]
  simp only [Tvec_eq_ofReal]
  fun_prop

/-- The fixed point: a minimiser of `‖T d − d‖` on the compact ball. -/
theorem exists_Tmap_fixed {u1 u2 κ : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (hκ0 : 0 < κ)
    (hκ : κ ≤ 1 / 4) : ∃ d, ‖d‖ ≤ κ ^ 2 / 2 ∧ Tmap u1 u2 κ d = d := by
  set K := Metric.closedBall (0 : ℂ) (κ ^ 2 / 2)
  have hKc : IsCompact K := isCompact_closedBall 0 _
  have hK0 : (0 : ℂ) ∈ K := Metric.mem_closedBall_self (by positivity)
  have hcont : Continuous fun d => ‖Tmap u1 u2 κ d - d‖ :=
    ((continuous_Tmap u1 u2 κ).sub continuous_id).norm
  obtain ⟨ds, hdsK, hmin⟩ := hKc.exists_isMinOn ⟨0, hK0⟩ hcont.continuousOn
  have hds : ‖ds‖ ≤ κ ^ 2 / 2 := by simpa [K] using hdsK
  have hT : ‖Tmap u1 u2 κ ds‖ ≤ κ ^ 2 / 2 := Tmap_maps hu hκ0 hκ hds
  have hTK : Tmap u1 u2 κ ds ∈ K := by simpa [K] using hT
  have h1 := isMinOn_iff.mp hmin _ hTK
  have h2 := Tmap_sub_le hu hκ0 hκ hT hds
  refine ⟨ds, hds, ?_⟩
  have h3 : ‖Tmap u1 u2 κ ds - ds‖ = 0 := by
    have := norm_nonneg (Tmap u1 u2 κ ds - ds)
    simp only at h1
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp h3)

theorem Tmap_fixed_unique {u1 u2 κ : ℝ} (hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1) (hκ0 : 0 < κ)
    (hκ : κ ≤ 1 / 4) {d d' : ℂ} (hd : ‖d‖ ≤ κ ^ 2 / 2) (hd' : ‖d'‖ ≤ κ ^ 2 / 2)
    (h : Tmap u1 u2 κ d = d) (h' : Tmap u1 u2 κ d' = d') : d = d' := by
  have := Tmap_sub_le hu hκ0 hκ hd hd'
  rw [h, h'] at this
  have h0 := norm_nonneg (d - d')
  have : ‖d - d'‖ = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-! ## Item 7: Lemma P -/

theorem sinhSq_pos_of_norm {w : ℂ} (h0 : 0 < ‖w‖) (h1 : ‖w‖ ≤ 1) : 0 < sinhSq w := by
  have hr := (Complex.abs_re_le_norm w).trans h1
  have hi := (Complex.abs_im_le_norm w).trans h1
  have hh := abs_hfun_le hr hi
  rw [sinhSq_eq_add_hfun]
  have h2 : 0 < ‖w‖ ^ 2 := by positivity
  have h4 : ‖w‖ ^ 4 ≤ ‖w‖ ^ 2 := by
    have : ‖w‖ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have := neg_abs_le (hfun w)
  nlinarith

/-- The closeness of `(A, B)` to `(A_E, ω A_E)` bounds `A`, `B`, `B − A` between `κ ∓ κ³`. -/
theorem norms_of_close {A B AE : ℂ} {κ : ℝ} (hAE : ‖AE‖ = κ)
    (hc : ‖A - AE‖ + ‖B - ω * AE‖ ≤ κ ^ 3) :
    (κ - κ ^ 3 ≤ ‖A‖ ∧ ‖A‖ ≤ κ + κ ^ 3) ∧ (κ - κ ^ 3 ≤ ‖B‖ ∧ ‖B‖ ≤ κ + κ ^ 3) ∧
      (κ - κ ^ 3 ≤ ‖B - A‖ ∧ ‖B - A‖ ≤ κ + κ ^ 3) := by
  have hωAE : ‖ω * AE‖ = κ := by rw [norm_mul, norm_ω, one_mul, hAE]
  have hω1 : ‖ω * AE - AE‖ = κ := by
    rw [show ω * AE - AE = (ω - 1) * AE by ring, norm_mul, norm_ω_sub_one, one_mul, hAE]
  have n1 := norm_nonneg (A - AE)
  have n2 := norm_nonneg (B - ω * AE)
  have t1 := abs_le.1 ((abs_norm_sub_norm_le A AE).trans_eq rfl)
  have t2 := abs_le.1 (abs_norm_sub_norm_le B (ω * AE))
  have t3 := abs_le.1 (abs_norm_sub_norm_le (B - A) (ω * AE - AE))
  have t4 : ‖B - A - (ω * AE - AE)‖ ≤ ‖B - ω * AE‖ + ‖A - AE‖ := by
    rw [show B - A - (ω * AE - AE) = (B - ω * AE) - (A - AE) by ring]
    exact norm_sub_le _ _
  rw [hAE] at t1
  rw [hωAE] at t2
  rw [hω1] at t3
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem sinhSq_half_pos_of_close {A B AE : ℂ} {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 4)
    (hAE : ‖AE‖ = κ) (hc : ‖A - AE‖ + ‖B - ω * AE‖ ≤ κ ^ 3) : 0 < sinhSq (A / 2) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := norms_of_close hAE hc
  have hκ2 : κ ^ 2 < 1 := by nlinarith
  have hκ3 : κ ^ 3 < κ := by nlinarith
  apply sinhSq_pos_of_norm
  · rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
  · rw [norm_div]; simp only [Complex.norm_ofNat]; linarith

theorem modulusEq_neg {A B : ℂ} : ModulusEq (-A) (-B) ↔ ModulusEq A B := by
  unfold ModulusEq
  rw [show -A / 2 = -(A / 2) by ring, show -B / 2 = -(B / 2) by ring,
    show (-B - -A) / 2 = -((B - A) / 2) by ring, sinhSq_neg, sinhSq_neg, sinhSq_neg]

theorem expE_neg_one (mc nc : ℤ) : expE mc nc (-1) = -expE mc nc 1 := by
  simp only [expE]; push_cast; ring

/-- Lemma P for `ε = 1`. -/
theorem lemmaP_one {mc nc : ℤ} (hℓ : 8 * π ≤ ellOf mc nc) :
    ∃ A B : ℂ, (mc : ℂ) * A + nc * B = 2 * π * I * ((1 : ℝ) : ℂ) ∧ ModulusEq A B ∧
      0 < sinhSq (A / 2) ∧
      ‖A - expE mc nc 1‖ + ‖B - ω * expE mc nc 1‖ ≤ kappaOf mc nc ^ 3 ∧
      ∀ A' B' : ℂ, (mc : ℂ) * A' + nc * B' = 2 * π * I * ((1 : ℝ) : ℂ) → ModulusEq A' B' →
        ‖B' - ω * A'‖ ≤ kappaOf mc nc ^ 3 / 2 → A' = A ∧ B' = B := by
  have hπ := Real.pi_pos
  set ℓ := ellOf mc nc with hℓdef
  have hℓ0 : 0 < ℓ := by linarith
  have hsq : ℓ ^ 2 = (mc : ℝ) ^ 2 + mc * nc + nc ^ 2 := norm_latPt_sq mc nc
  set u1 : ℝ := mc / ℓ with hu1
  set u2 : ℝ := nc / ℓ with hu2
  have hu : u1 ^ 2 + u1 * u2 + u2 ^ 2 = 1 := by
    rw [hu1, hu2]; field_simp; linarith
  set κ := kappaOf mc nc with hκdef
  have hκe : κ = 2 * π / ℓ := rfl
  have hκ0 : 0 < κ := by rw [hκe]; positivity
  have hκ : κ ≤ 1 / 4 := by rw [hκe, div_le_iff₀ hℓ0]; linarith
  have hℓC : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ0.ne'
  have hκℓ : (κ : ℂ) * ℓ = 2 * π := by
    rw [hκe]; push_cast; field_simp
  have hmc : (mc : ℂ) = ℓ * u1 := by rw [hu1]; push_cast; field_simp
  have hnc : (nc : ℂ) = ℓ * u2 := by rw [hu2]; push_cast; field_simp
  have hlat : latPt mc nc = ℓ * uC u1 u2 := by
    simp only [latPt, uC]; rw [hmc, hnc]; ring
  have hcu := conj_uC_mul hu
  have huC0 : uC u1 u2 ≠ 0 := by
    intro h; rw [h, mul_zero] at hcu; exact zero_ne_one hcu
  have hAE : expE mc nc 1 = κ * aOf u1 u2 0 := by
    rw [expE, hlat, div_eq_iff (mul_ne_zero hℓC huC0), aOf, mul_zero, sub_zero]
    calc 2 * π * I * ((1 : ℝ) : ℂ) =
        ((κ : ℂ) * ℓ) * I * ((starRingEnd ℂ) (uC u1 u2) * uC u1 u2) := by
          rw [hκℓ, hcu]; push_cast; ring
      _ = _ := by ring
  have hκ3 : κ ^ 3 / 2 = κ * (κ ^ 2 / 2) := by ring
  obtain ⟨ds, hds, hfix⟩ := exists_Tmap_fixed hu hκ0 hκ
  have hAEn : ‖expE mc nc 1‖ = κ := norm_expE (Or.inl rfl)
  have hdist : ‖(κ : ℂ) * aOf u1 u2 ds - expE mc nc 1‖ +
      ‖(κ : ℂ) * bOf u1 u2 ds - ω * expE mc nc 1‖ ≤ κ ^ 3 := by
    obtain ⟨b1, b2, -, -, -, b12⟩ := u_bounds hu
    have e1 : (κ : ℂ) * aOf u1 u2 ds - expE mc nc 1 =
        -((starRingEnd ℂ) (uC u1 u2) * (κ * u2 : ℝ) * (ds - 0)) := by
      rw [hAE, ← mul_sub, aOf_sub]; push_cast; ring
    have e2 : (κ : ℂ) * bOf u1 u2 ds - ω * expE mc nc 1 =
        (starRingEnd ℂ) (uC u1 u2) * (κ * u1 : ℝ) * (ds - 0) := by
      have hb0 : bOf u1 u2 0 = ω * aOf u1 u2 0 := by rw [bOf, add_zero]
      rw [hAE, show ω * ((κ : ℂ) * aOf u1 u2 0) = κ * (ω * aOf u1 u2 0) by ring, ← hb0, ← mul_sub,
        bOf_sub hu]
      push_cast; ring
    rw [e1, e2, norm_neg, norm_conj_uC_mul hu, norm_conj_uC_mul hu, sub_zero, abs_mul, abs_mul,
      abs_of_pos hκ0]
    have hn := norm_nonneg ds
    calc κ * |u2| * ‖ds‖ + κ * |u1| * ‖ds‖ = κ * (|u1| + |u2|) * ‖ds‖ := by ring
      _ ≤ κ * 2 * (κ ^ 2 / 2) := by gcongr
      _ = κ ^ 3 := by ring
  refine ⟨κ * aOf u1 u2 ds, κ * bOf u1 u2 ds, ?_, ?_, ?_, hdist, ?_⟩
  · -- closing
    have h := closing_aOf_bOf hu ds
    rw [hmc, hnc]
    calc (ℓ : ℂ) * u1 * (κ * aOf u1 u2 ds) + ℓ * u2 * (κ * bOf u1 u2 ds) =
        (κ * ℓ) * (u1 * aOf u1 u2 ds + u2 * bOf u1 u2 ds) := by ring
      _ = 2 * π * I * ((1 : ℝ) : ℂ) := by rw [h, hκℓ]; push_cast; ring
  · -- the modulus condition
    obtain ⟨m1, m2⟩ := (Tmap_eq_self_iff hu hκ0.ne' ds).1 hfix
    refine ⟨m1.symm, ?_⟩
    rw [← mul_sub]; exact m2.symm
  · exact sinhSq_half_pos_of_close hκ0 hκ hAEn hdist
  · -- local uniqueness
    intro A' B' hcl hM hball
    have hκC : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ0.ne'
    obtain ⟨a', rfl⟩ : ∃ a', A' = κ * a' := ⟨A' / κ, by field_simp⟩
    obtain ⟨b', rfl⟩ : ∃ b', B' = κ * b' := ⟨B' / κ, by field_simp⟩
    have hcl' : (u1 : ℂ) * a' + u2 * b' = I := by
      have h2π : (2 * π : ℂ) ≠ 0 := by
        have : (2 * π : ℝ) ≠ 0 := by positivity
        exact_mod_cast this
      apply mul_left_cancel₀ h2π
      calc (2 * π : ℂ) * ((u1 : ℂ) * a' + u2 * b') = (κ * ℓ) * ((u1 : ℂ) * a' + u2 * b') := by
            rw [hκℓ]
        _ = (mc : ℂ) * (κ * a') + nc * (κ * b') := by rw [hmc, hnc]; ring
        _ = 2 * π * I := by rw [hcl]; push_cast; ring
    obtain ⟨ha, hb⟩ := aOf_bOf_of_closing hu hcl'
    have hd' : ‖b' - ω * a'‖ ≤ κ ^ 2 / 2 := by
      rw [show (κ : ℂ) * b' - ω * (κ * a') = κ * (b' - ω * a') by ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ0, hκ3] at hball
      exact le_of_mul_le_mul_left hball hκ0
    have hfix' : Tmap u1 u2 κ (b' - ω * a') = b' - ω * a' := by
      rw [Tmap_eq_self_iff hu hκ0.ne', ha, hb]
      obtain ⟨m1, m2⟩ := hM
      refine ⟨m1.symm, ?_⟩
      rw [mul_sub]; exact m2.symm
    have hdd := Tmap_fixed_unique hu hκ0 hκ hd' hds hfix' hfix
    exact ⟨by rw [← ha, hdd], by rw [← hb, hdd]⟩

/-- Item 7, Lemma P: for `ℓ ≥ 8π` there is a unique `(A, B)` near `(A_E, ω A_E)` with the closing
and modulus conditions; `‖A − A_E‖ + ‖B − ω A_E‖ ≤ κ³`, and it is the only solution with
`‖B' − ω A'‖ ≤ κ³/2`. -/
theorem lemmaP {mc nc : ℤ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hℓ : 8 * π ≤ ellOf mc nc) :
    ∃ A B : ℂ, (mc : ℂ) * A + nc * B = 2 * π * I * ε ∧ ModulusEq A B ∧ 0 < sinhSq (A / 2) ∧
      ‖A - expE mc nc ε‖ + ‖B - ω * expE mc nc ε‖ ≤ kappaOf mc nc ^ 3 ∧
      ∀ A' B' : ℂ, (mc : ℂ) * A' + nc * B' = 2 * π * I * ε → ModulusEq A' B' →
        ‖B' - ω * A'‖ ≤ kappaOf mc nc ^ 3 / 2 → A' = A ∧ B' = B := by
  obtain ⟨A, B, hcl, hM, hS, hd, hU⟩ := lemmaP_one hℓ
  rcases hε with rfl | rfl
  · exact ⟨A, B, hcl, hM, hS, hd, hU⟩
  · refine ⟨-A, -B, ?_, modulusEq_neg.2 hM, ?_, ?_, ?_⟩
    · rw [show (mc : ℂ) * -A + nc * -B = -((mc : ℂ) * A + nc * B) by ring, hcl]; push_cast; ring
    · rw [neg_div, sinhSq_neg]; exact hS
    · rw [expE_neg_one, show -A - -expE mc nc 1 = -(A - expE mc nc 1) by ring,
        show -B - ω * -expE mc nc 1 = -(B - ω * expE mc nc 1) by ring, norm_neg, norm_neg]
      exact hd
    · intro A' B' hcl' hM' hb'
      have h := hU (-A') (-B')
        (by rw [show (mc : ℂ) * -A' + nc * -B' = -((mc : ℂ) * A' + nc * B') by ring, hcl']
            push_cast; ring)
        (modulusEq_neg.2 hM')
        (by rw [show -B' - ω * -A' = -(B' - ω * A') by ring, norm_neg]; exact hb')
      obtain ⟨h1, h2⟩ := h
      exact ⟨by rw [← h1, neg_neg], by rw [← h2, neg_neg]⟩

/-! ## Item 8: angles of the linear row -/

theorem faceVertex_triNet (j : Fin 3) : triNet.faceVertex (0, 1, 2) j = j := by
  fin_cases j <;> rfl

/-- (12) on the one-face net with base `0`: a row whose corner values oscillate by at most
`B ≤ 3/64` has angles within `(8/√3) B` of `π/3` and sines at least `3√3/8`. -/
theorem rowAngle_bounds_of_osc {q : ℤ × ℤ → ℝ} {F : LatFace} {B : ℝ}
    (hB : ∀ j k, |q (corner F j) - q (corner F k)| ≤ B) (hBτ : B ≤ 3 / 64) (j : Fin 3) :
    |rowAngle q F j - π / 3| ≤ 8 / √3 * B ∧ 3 * √3 / 8 ≤ Real.sin (rowAngle q F j) := by
  have hτ : (0 : ℝ) < √3 / 2 := by positivity
  have hf : ∀ j, √3 / 2 ≤ Real.sin (triNet.angle 0 (0, 1, 2) j) := fun j =>
    (sin_angle_zero (N := triNet) _ j).ge
  let φ : Fin triNet.V → ℝ := fun i => q (corner F i)
  have hB' : ∀ j k, |φ (triNet.faceVertex (0, 1, 2) j) - φ (triNet.faceVertex (0, 1, 2) k)| ≤ B := by
    intro j k; fin_cases j <;> fin_cases k <;> exact hB _ _
  have hBτ' : B ≤ (√3 / 2) ^ 2 / 16 := by rw [div_pow, sqrt3_sq]; linarith
  obtain ⟨h1, h2⟩ := face_margin_persist (N := triNet) (s := 1) hτ hf hB' hBτ'
    ⟨zero_le_one, le_rfl⟩
  have e : (0 : Fin triNet.V → ℝ) + (1 : ℝ) • φ = fun i => q (corner F i) := by
    funext i; simp [φ]
  rw [e] at h1 h2
  rw [rowAngle_eq_triNet]
  constructor
  · have := h2 j
    rw [angle_zero] at this
    calc _ ≤ 4 / (√3 / 2) * 1 * B := this
      _ = 8 / √3 * B := by field_simp; ring
  · calc 3 * √3 / 8 = 3 * (√3 / 2) / 4 := by ring
      _ ≤ _ := h1 j

theorem isLatFace_upFace_zero : IsLatFace (upFace 0 0) := ⟨0, 0, Or.inl rfl⟩
theorem isLatFace_downFace_zero : IsLatFace (downFace 0 0) := ⟨0, 0, Or.inr rfl⟩

/-- The oscillation of the linear row on the two faces at the origin. -/
theorem rowX_osc {A B : ℂ} {M : ℝ} (hA : |A.re| ≤ M) (hB : |B.re| ≤ M) (hBA : |B.re - A.re| ≤ M)
    {F : LatFace} (hF : F = upFace 0 0 ∨ F = downFace 0 0) (j k : Fin 3) :
    |rowX A B (corner F j) - rowX A B (corner F k)| ≤ M / 2 := by
  rw [abs_le] at hA hB hBA
  rw [abs_le]
  rcases hF with rfl | rfl <;> fin_cases j <;> fin_cases k <;>
    simp [corner, upFace, downFace, rowX] <;> first | (constructor <;> linarith) | linarith

/-- Item 8: the angles of the linear row are within `(4/√3)(κ + κ³)` of `π/3`, with sines at least
`3√3/8` (no modulus condition). -/
theorem lemmaP_rowAngle {mc nc : ℤ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hℓ : 32 * π ≤ ellOf mc nc)
    {A B : ℂ} (hc : ‖A - expE mc nc ε‖ + ‖B - ω * expE mc nc ε‖ ≤ kappaOf mc nc ^ 3)
    {F : LatFace} (hF : IsLatFace F) (j : Fin 3) :
    |rowAngle (rowX A B) F j - π / 3| ≤ 4 / √3 * (kappaOf mc nc + kappaOf mc nc ^ 3) ∧
      3 * √3 / 8 ≤ Real.sin (rowAngle (rowX A B) F j) := by
  have hπ := Real.pi_pos
  set κ := kappaOf mc nc with hκdef
  have hℓ0 : 0 < ellOf mc nc := by linarith
  have hκ0 : 0 < κ := by rw [hκdef, kappaOf]; positivity
  have hκ : κ ≤ 1 / 16 := by rw [hκdef, kappaOf, div_le_iff₀ hℓ0]; linarith
  obtain ⟨⟨-, hA⟩, ⟨-, hB⟩, ⟨-, hBA⟩⟩ := norms_of_close (norm_expE hε) hc
  have hAr := (Complex.abs_re_le_norm A).trans hA
  have hBr := (Complex.abs_re_le_norm B).trans hB
  have hBAr : |B.re - A.re| ≤ κ + κ ^ 3 := by
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hBA
  rw [← hκdef] at hA hB hBA hAr hBr
  have hκ2 : κ ^ 2 ≤ 1 / 256 := by nlinarith
  have hκ3 : κ ^ 3 ≤ κ / 256 := by
    calc κ ^ 3 = κ * κ ^ 2 := by ring
      _ ≤ κ * (1 / 256) := by gcongr
      _ = κ / 256 := by ring
  have hosc : (κ + κ ^ 3) / 2 ≤ 3 / 64 := by linarith
  have key : ∀ F0 : LatFace, (F0 = upFace 0 0 ∨ F0 = downFace 0 0) →
      |rowAngle (rowX A B) F0 j - π / 3| ≤ 4 / √3 * (κ + κ ^ 3) ∧
        3 * √3 / 8 ≤ Real.sin (rowAngle (rowX A B) F0 j) := by
    intro F0 hF0
    obtain ⟨h1, h2⟩ := rowAngle_bounds_of_osc (rowX_osc hAr hBr hBAr hF0) hosc j
    exact ⟨h1.trans_eq (by ring), h2⟩
  obtain ⟨p, r, rfl | rfl⟩ := hF
  · rw [upFace_eq_trans, rowAngle_rowX_transFace]; exact key _ (Or.inl rfl)
  · rw [downFace_eq_trans, rowAngle_rowX_transFace]; exact key _ (Or.inr rfl)

/-! ## Item 9: chord angles near `P` -/

theorem norm_exp_sub_exp_eq (X Y : ℂ) :
    ‖Complex.exp X - Complex.exp Y‖ = Real.exp Y.re * ‖Complex.exp (X - Y) - 1‖ := by
  have e : Complex.exp X - Complex.exp Y = Complex.exp Y * (Complex.exp (X - Y) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; ring
  rw [e, norm_mul, Complex.norm_exp]

theorem abs_log_sub_log_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have ha0 : 0 < a := hm.trans_le ha
  have hb0 : 0 < b := hm.trans_le hb
  have h1 : Real.log a - Real.log b ≤ |a - b| / m := by
    rw [← Real.log_div ha0.ne' hb0.ne']
    calc Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (a - b) / b := by field_simp
      _ ≤ |a - b| / b := by gcongr; exact le_abs_self _
      _ ≤ |a - b| / m := by gcongr
  have h2 : Real.log b - Real.log a ≤ |a - b| / m := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    calc Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (b - a) / a := by field_simp
      _ ≤ |a - b| / a := by gcongr; rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ |a - b| / m := by gcongr
  rw [abs_le]; constructor <;> linarith

theorem exp_le_of_le_fifteenth {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 15) : Real.exp x ≤ 107 / 100 := by
  have h := abs_exp_sub_quad_le (x := x) (by rw [abs_of_nonneg hx0]; linarith)
  rw [abs_of_nonneg hx0] at h
  have := (abs_le.1 h).2
  nlinarith

theorem norm_exp_sub_one_ge {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖x‖ - ‖x‖ ^ 2 ≤ ‖Complex.exp x - 1‖ := by
  have e := Complex.norm_exp_sub_one_sub_id_le hx
  have t : ‖x‖ ≤ ‖Complex.exp x - 1‖ + ‖Complex.exp x - 1 - x‖ := by
    have := norm_sub_le (Complex.exp x - 1) (Complex.exp x - 1 - x)
    rwa [show Complex.exp x - 1 - (Complex.exp x - 1 - x) = x by ring] at this
  linarith

/-- The log-side closeness of one chord side `‖e^X − e^Y‖` under a perturbation of `(X, Y)`. -/
theorem log_side_close {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 16) {X Y X' Y' : ℂ}
    (hlo : κ - κ ^ 3 ≤ ‖X - Y‖) (hhi : ‖X - Y‖ ≤ κ + κ ^ 3)
    (hΔ : ‖(X' - Y') - (X - Y)‖ ≤ κ ^ 3) (hY : |(Y' - Y).re| ≤ κ ^ 3) :
    0 < ‖Complex.exp X - Complex.exp Y‖ ∧ 0 < ‖Complex.exp X' - Complex.exp Y'‖ ∧
      |Real.log ‖Complex.exp X' - Complex.exp Y'‖ - Real.log ‖Complex.exp X - Complex.exp Y‖| ≤
        5 / 2 * κ ^ 2 := by
  have hκ2 : κ ^ 2 ≤ 1 / 256 := by nlinarith
  have hκ3 : κ ^ 3 ≤ κ / 256 := by
    calc κ ^ 3 = κ * κ ^ 2 := by ring
      _ ≤ κ * (1 / 256) := by gcongr
      _ = κ / 256 := by ring
  have hκ3' : κ ^ 3 ≤ κ ^ 2 / 16 := by
    calc κ ^ 3 = κ ^ 2 * κ := by ring
      _ ≤ κ ^ 2 * (1 / 16) := by gcongr
      _ = κ ^ 2 / 16 := by ring
  have hc0 : 0 ≤ κ ^ 3 := by positivity
  set Δ := X - Y with hΔdef
  set Δ' := X' - Y' with hΔ'def
  have hd := abs_le.1 ((abs_norm_sub_norm_le Δ' Δ).trans hΔ)
  -- both exponents have norm in `[κ − 2κ³, κ + 2κ³]`
  have lowb : ∀ x : ℂ, κ - 2 * κ ^ 3 ≤ ‖x‖ → ‖x‖ ≤ κ + 2 * κ ^ 3 →
      9 / 10 * κ ≤ ‖Complex.exp x - 1‖ := by
    intro x h1 h2
    have hx1 : ‖x‖ ≤ 1 := by linarith
    have e := norm_exp_sub_one_ge hx1
    have hm : (κ - 2 * κ ^ 3) * (1 - (κ + 2 * κ ^ 3)) ≤ ‖x‖ * (1 - ‖x‖) :=
      mul_le_mul h1 (by linarith) (by linarith) (norm_nonneg _)
    have hp : 9 / 10 * κ ≤ (κ - 2 * κ ^ 3) * (1 - (κ + 2 * κ ^ 3)) := by
      have h6 : 0 ≤ κ ^ 6 := by positivity
      have h4 : 0 ≤ κ ^ 4 := by positivity
      nlinarith
    nlinarith
  have ht := lowb Δ (by linarith) (by linarith)
  have ht' := lowb Δ' (by linarith) (by linarith)
  set t := ‖Complex.exp Δ - 1‖
  set t' := ‖Complex.exp Δ' - 1‖
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have ht0' : 0 < t' := lt_of_lt_of_le (by positivity) ht'
  -- the two moduli differ by at most `(107/50) κ³`
  have hdiff : |t' - t| ≤ 107 / 50 * κ ^ 3 := by
    have h1 : |t' - t| ≤ ‖Complex.exp Δ' - Complex.exp Δ‖ := by
      have := abs_norm_sub_norm_le (Complex.exp Δ' - 1) (Complex.exp Δ - 1)
      rwa [show Complex.exp Δ' - 1 - (Complex.exp Δ - 1) = Complex.exp Δ' - Complex.exp Δ by ring]
        at this
    rw [norm_exp_sub_exp_eq] at h1
    have h2 : Real.exp Δ.re ≤ 107 / 100 := by
      calc Real.exp Δ.re ≤ Real.exp ‖Δ‖ :=
            Real.exp_le_exp.2 ((le_abs_self _).trans (Complex.abs_re_le_norm _))
        _ ≤ 107 / 100 := exp_le_of_le_fifteenth (norm_nonneg _) (by linarith)
    have h3 : ‖Complex.exp (Δ' - Δ) - 1‖ ≤ 2 * κ ^ 3 :=
      (Complex.norm_exp_sub_one_le (hΔ.trans (by linarith))).trans (by linarith)
    calc |t' - t| ≤ Real.exp Δ.re * ‖Complex.exp (Δ' - Δ) - 1‖ := h1
      _ ≤ 107 / 100 * (2 * κ ^ 3) := mul_le_mul h2 h3 (norm_nonneg _) (by norm_num)
      _ = 107 / 50 * κ ^ 3 := by ring
  have hlog : |Real.log t' - Real.log t| ≤ 107 / 45 * κ ^ 2 := by
    have hm : 0 < 9 / 10 * κ := by positivity
    calc |Real.log t' - Real.log t| ≤ |t' - t| / (9 / 10 * κ) := abs_log_sub_log_le hm ht' ht
      _ ≤ 107 / 50 * κ ^ 3 / (9 / 10 * κ) := by gcongr
      _ = 107 / 45 * κ ^ 2 := by field_simp; ring
  have e1 : ‖Complex.exp X - Complex.exp Y‖ = Real.exp Y.re * t := norm_exp_sub_exp_eq X Y
  have e2 : ‖Complex.exp X' - Complex.exp Y'‖ = Real.exp Y'.re * t' := norm_exp_sub_exp_eq X' Y'
  refine ⟨by rw [e1]; positivity, by rw [e2]; positivity, ?_⟩
  rw [e1, e2, Real.log_mul (Real.exp_pos _).ne' ht0'.ne', Real.log_mul (Real.exp_pos _).ne' ht0.ne',
    Real.log_exp, Real.log_exp]
  rw [Complex.sub_re] at hY
  calc |Y'.re + Real.log t' - (Y.re + Real.log t)| = |(Y'.re - Y.re) + (Real.log t' - Real.log t)| := by
        ring_nf
    _ ≤ |Y'.re - Y.re| + |Real.log t' - Real.log t| := abs_add_le _ _
    _ ≤ κ ^ 2 / 16 + 107 / 45 * κ ^ 2 := add_le_add (hY.trans hκ3') hlog
    _ ≤ 5 / 2 * κ ^ 2 := by nlinarith

/-- One chord side `‖e^X − e^Y‖` and its perturbation, in the form of `log_side_close`. -/
theorem side_case {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 16) {s s' : ℝ} (X Y X' Y' : ℂ)
    (hs : s = ‖Complex.exp X - Complex.exp Y‖) (hs' : s' = ‖Complex.exp X' - Complex.exp Y'‖)
    (hlo : κ - κ ^ 3 ≤ ‖X - Y‖) (hhi : ‖X - Y‖ ≤ κ + κ ^ 3)
    (hΔ : ‖(X' - Y') - (X - Y)‖ ≤ κ ^ 3) (hY : |(Y' - Y).re| ≤ κ ^ 3) :
    0 < s ∧ 0 < s' ∧ |Real.log s' - Real.log s| ≤ 5 / 2 * κ ^ 2 := by
  subst hs hs'
  exact log_side_close hκ0 hκ hlo hhi hΔ hY

/-- The chord sides of the two faces at the origin for `(A, B)` and for a pair within `κ³` of it:
all positive, with logarithms within `(5/2) κ²`. -/
theorem chordSide_close {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 16) {A B A' B' : ℂ}
    (hn : (κ - κ ^ 3 ≤ ‖A‖ ∧ ‖A‖ ≤ κ + κ ^ 3) ∧ (κ - κ ^ 3 ≤ ‖B‖ ∧ ‖B‖ ≤ κ + κ ^ 3) ∧
      (κ - κ ^ 3 ≤ ‖B - A‖ ∧ ‖B - A‖ ≤ κ + κ ^ 3))
    (h' : ‖A' - A‖ + ‖B' - B‖ ≤ κ ^ 3) {F : LatFace} (hF : F = upFace 0 0 ∨ F = downFace 0 0)
    (i : Fin 3) :
    0 < chordSide (devX A B) F i ∧ 0 < chordSide (devX A' B') F i ∧
      |Real.log (chordSide (devX A' B') F i) - Real.log (chordSide (devX A B) F i)| ≤
        5 / 2 * κ ^ 2 := by
  obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩, ⟨hBA1, hBA2⟩⟩ := hn
  have nA := norm_nonneg (A' - A)
  have nB := norm_nonneg (B' - B)
  have rA := Complex.abs_re_le_norm (A' - A)
  have rB := Complex.abs_re_le_norm (B' - B)
  have hAB : ‖A - B‖ = ‖B - A‖ := norm_sub_rev A B
  have hAAB : ‖A - (A + B)‖ = ‖B‖ := by rw [show A - (A + B) = -B by ring, norm_neg]
  rcases hF with rfl | rfl <;> fin_cases i
  · refine side_case hκ0 hκ A B A' B' (by simp [chordSide, corner, upFace, devX])
      (by simp [chordSide, corner, upFace, devX]) (by linarith) (by linarith) ?_ (rB.trans (by linarith))
    rw [show A' - B' - (A - B) = (A' - A) - (B' - B) by ring]
    exact (norm_sub_le _ _).trans h'
  · refine side_case hκ0 hκ B 0 B' 0 (by simp [chordSide, corner, upFace, devX])
      (by simp [chordSide, corner, upFace, devX]) (by rw [sub_zero]; exact hB1)
      (by rw [sub_zero]; exact hB2) (by rw [sub_zero, sub_zero]; linarith) ?_
    rw [sub_self, Complex.zero_re, abs_zero]; positivity
  · refine side_case hκ0 hκ 0 A 0 A' (by simp [chordSide, corner, upFace, devX])
      (by simp [chordSide, corner, upFace, devX]) (by rw [zero_sub, norm_neg]; exact hA1)
      (by rw [zero_sub, norm_neg]; exact hA2) ?_ (rA.trans (by linarith))
    rw [show (0 : ℂ) - A' - (0 - A) = -(A' - A) by ring, norm_neg]; linarith
  · refine side_case hκ0 hκ (A + B) B (A' + B') B' (by simp [chordSide, corner, downFace, devX])
      (by simp [chordSide, corner, downFace, devX]) (by rw [add_sub_cancel_right]; exact hA1)
      (by rw [add_sub_cancel_right]; exact hA2) ?_ (rB.trans (by linarith))
    rw [add_sub_cancel_right, add_sub_cancel_right]; linarith
  · refine side_case hκ0 hκ B A B' A' (by simp [chordSide, corner, downFace, devX])
      (by simp [chordSide, corner, downFace, devX]) hBA1 hBA2 ?_ (rA.trans (by linarith))
    rw [show B' - A' - (B - A) = (B' - B) - (A' - A) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  · refine side_case hκ0 hκ A (A + B) A' (A' + B') (by simp [chordSide, corner, downFace, devX])
      (by simp [chordSide, corner, downFace, devX]) (by rw [hAAB]; exact hB1)
      (by rw [hAAB]; exact hB2) ?_ ?_
    · rw [show A' - (A' + B') - (A - (A + B)) = -(B' - B) by ring, norm_neg]; linarith
    · rw [show A' + B' - (A + B) = (A' - A) + (B' - B) by ring]
      exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans h')

theorem logRow_sub_logRow (s s' : Fin 3 → ℝ) (i : Fin 3) :
    logRow s' i - logRow s i =
      ((Real.log (s' 0) - Real.log (s 0)) + (Real.log (s' 1) - Real.log (s 1)) +
        (Real.log (s' 2) - Real.log (s 2))) / 2 - (Real.log (s' i) - Real.log (s i)) := by
  fin_cases i <;> simp [logRow] <;> ring

/-- The difference of two log-side rows oscillates by at most twice the largest change of a
log side. -/
theorem abs_logRow_osc {s s' : Fin 3 → ℝ} {D : ℝ}
    (hD : ∀ i, |Real.log (s' i) - Real.log (s i)| ≤ D) (j k : Fin 3) :
    |(logRow s' j - logRow s j) - (logRow s' k - logRow s k)| ≤ 2 * D := by
  rw [logRow_sub_logRow, logRow_sub_logRow]
  calc _ = |(Real.log (s' k) - Real.log (s k)) - (Real.log (s' j) - Real.log (s j))| := by
        congr 1; ring
    _ ≤ |Real.log (s' k) - Real.log (s k)| + |Real.log (s' j) - Real.log (s j)| := abs_sub _ _
    _ ≤ D + D := add_le_add (hD k) (hD j)
    _ = 2 * D := by ring

/-- (12) on the one-face net with the log-side row as base: a triangle whose angles have sines at
least `τ`, and a second triangle whose log sides differ by at most `D` with `2D ≤ τ²/16`, have
angles within `(4/τ) 2D`, and the second has sines at least `3τ/4`. -/
theorem triAngle_bounds_of_sides {s s' : Fin 3 → ℝ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i)
    {τ D : ℝ} (hτ : 0 < τ) (hf : ∀ j, τ ≤ Real.sin (triAngle (s j) (s (j + 1)) (s (j + 2))))
    (hD : ∀ i, |Real.log (s' i) - Real.log (s i)| ≤ D) (hDτ : 2 * D ≤ τ ^ 2 / 16) (j : Fin 3) :
    |triAngle (s' j) (s' (j + 1)) (s' (j + 2)) - triAngle (s j) (s (j + 1)) (s (j + 2))| ≤
        4 / τ * (2 * D) ∧
      3 * τ / 4 ≤ Real.sin (triAngle (s' j) (s' (j + 1)) (s' (j + 2))) := by
  have hf' : ∀ j, τ ≤ Real.sin (triNet.angle (logRow s) (0, 1, 2) j) := fun j => by
    rw [← triAngle_eq_triNet s hs]; exact hf j
  let φ : Fin triNet.V → ℝ := fun i => logRow s' i - logRow s i
  have hB' : ∀ j k, |φ (triNet.faceVertex (0, 1, 2) j) - φ (triNet.faceVertex (0, 1, 2) k)| ≤
      2 * D := fun j k => abs_logRow_osc hD _ _
  obtain ⟨h1, h2⟩ := face_margin_persist (N := triNet) (s := 1) hτ hf' hB' hDτ
    ⟨zero_le_one, le_rfl⟩
  have e : logRow s + (1 : ℝ) • φ = logRow s' := by funext i; simp [φ]
  rw [e] at h1 h2
  rw [triAngle_eq_triNet s hs, triAngle_eq_triNet s' hs']
  exact ⟨(h2 j).trans_eq (by ring), h1 j⟩

/-- Item 9 on the two faces at the origin, with the positivity of the chord sides. -/
theorem chord_bounds_origin {mc nc : ℤ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hℓ : 32 * π ≤ ellOf mc nc)
    {A B : ℂ} (hc : ‖A - expE mc nc ε‖ + ‖B - ω * expE mc nc ε‖ ≤ kappaOf mc nc ^ 3)
    (hM : ModulusEq A B) {A' B' : ℂ} (h' : ‖A' - A‖ + ‖B' - B‖ ≤ kappaOf mc nc ^ 3)
    {F : LatFace} (hF : F = upFace 0 0 ∨ F = downFace 0 0) :
    (∀ i, 0 < chordSide (devX A' B') F i) ∧ ∀ j,
      |chordAngle (devX A' B') F j - rowAngle (rowX A B) F j| ≤
          160 / (3 * √3) * kappaOf mc nc ^ 2 ∧
        9 * √3 / 32 ≤ Real.sin (chordAngle (devX A' B') F j) := by
  have hπ := Real.pi_pos
  have hℓ0 : 0 < ellOf mc nc := by linarith
  have hκ0 : 0 < kappaOf mc nc := by rw [kappaOf]; positivity
  have hκ : kappaOf mc nc ≤ 1 / 16 := by rw [kappaOf, div_le_iff₀ hℓ0]; linarith
  have hAE := norm_expE (mc := mc) (nc := nc) hε
  have hn := norms_of_close hAE hc
  have hS := sinhSq_half_pos_of_close hκ0 (by linarith) hAE hc
  have hF' : IsLatFace F := by
    rcases hF with rfl | rfl
    exacts [isLatFace_upFace_zero, isLatFace_downFace_zero]
  have hside := fun i => chordSide_close hκ0 hκ hn h' hF i
  have hf : ∀ j, 3 * √3 / 8 ≤ Real.sin (triAngle (chordSide (devX A B) F j)
      (chordSide (devX A B) F (j + 1)) (chordSide (devX A B) F (j + 2))) := by
    intro j
    rw [← chordAngle_eq_side, chordAngle_devX_eq_rowAngle hM hS hF' j]
    exact (lemmaP_rowAngle hε hℓ hc hF' j).2
  have hτ : (0 : ℝ) < 3 * √3 / 8 := by positivity
  have hDτ : 2 * (5 / 2 * kappaOf mc nc ^ 2) ≤ (3 * √3 / 8) ^ 2 / 16 := by
    have e : (3 * √3 / 8) ^ 2 / 16 = 27 / 1024 := by rw [div_pow, mul_pow, sqrt3_sq]; norm_num
    rw [e]; nlinarith
  refine ⟨fun i => (hside i).2.1, fun j => ?_⟩
  obtain ⟨h1, h2⟩ := triAngle_bounds_of_sides (fun i => (hside i).1) (fun i => (hside i).2.1) hτ hf
    (fun i => (hside i).2.2) hDτ j
  have e1 := chordAngle_eq_side (devX A' B') F j
  have e2 : rowAngle (rowX A B) F j = triAngle (chordSide (devX A B) F j)
      (chordSide (devX A B) F (j + 1)) (chordSide (devX A B) F (j + 2)) := by
    rw [← chordAngle_devX_eq_rowAngle hM hS hF' j, chordAngle_eq_side]
  rw [e1, e2]
  refine ⟨h1.trans_eq ?_, (le_of_eq (by ring)).trans h2⟩
  field_simp
  ring

/-- Item 9: for `ℓ ≥ 32π`, `(A, B)` within `κ³` of `(A_E, ω A_E)` with the modulus condition, and
every `(A', B')` within `κ³` of `(A, B)`, every chord angle of `exp (m A' + n B')` is within
`(160/(3√3)) κ²` of the product-length angle of `(A, B)`, with sine at least `9√3/32`. -/
theorem lemmaP_chordAngle {mc nc : ℤ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hℓ : 32 * π ≤ ellOf mc nc)
    {A B : ℂ} (hc : ‖A - expE mc nc ε‖ + ‖B - ω * expE mc nc ε‖ ≤ kappaOf mc nc ^ 3)
    (hM : ModulusEq A B) {A' B' : ℂ} (h' : ‖A' - A‖ + ‖B' - B‖ ≤ kappaOf mc nc ^ 3)
    {F : LatFace} (hF : IsLatFace F) (j : Fin 3) :
    |chordAngle (devX A' B') F j - rowAngle (rowX A B) F j| ≤
        160 / (3 * √3) * kappaOf mc nc ^ 2 ∧
      9 * √3 / 32 ≤ Real.sin (chordAngle (devX A' B') F j) := by
  obtain ⟨p, r, rfl | rfl⟩ := hF
  · rw [upFace_eq_trans, chordAngle_devX_transFace, rowAngle_rowX_transFace]
    exact (chord_bounds_origin hε hℓ hc hM h' (Or.inl rfl)).2 j
  · rw [downFace_eq_trans, chordAngle_devX_transFace, rowAngle_rowX_transFace]
    exact (chord_bounds_origin hε hℓ hc hM h' (Or.inr rfl)).2 j

/-- Item 10's corollary: under item 9's hypotheses every chord star of `exp (m A' + n B')` sums to
exactly `2π`. -/
theorem lemmaP_chordExcess {mc nc : ℤ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hℓ : 32 * π ≤ ellOf mc nc)
    {A B : ℂ} (hc : ‖A - expE mc nc ε‖ + ‖B - ω * expE mc nc ε‖ ≤ kappaOf mc nc ^ 3)
    (hM : ModulusEq A B) {A' B' : ℂ} (h' : ‖A' - A‖ + ‖B' - B‖ ≤ kappaOf mc nc ^ 3)
    (v : ℤ × ℤ) : chordExcess (devX A' B') v = 0 := by
  have key : ∀ F : LatFace, (F = upFace 0 0 ∨ F = downFace 0 0) →
      TriStrict (chordSide (devX A' B') F 0) (chordSide (devX A' B') F 1)
        (chordSide (devX A' B') F 2) := by
    intro F hF
    obtain ⟨hpos, hang⟩ := chord_bounds_origin hε hℓ hc hM h' hF
    have hsin := (hang 0).2
    rw [chordAngle_eq_side] at hsin
    exact triStrict_of_sin_pos (hpos 0) (hpos 1) (hpos 2)
      (lt_of_lt_of_le (by positivity) hsin)
  refine chordExcess_eq_zero A' B' ((key _ (Or.inl rfl)).of_eq ?_ ?_ ?_)
    ((key _ (Or.inr rfl)).of_eq ?_ ?_ ?_) v <;>
    simp [chordSide, corner, upFace, downFace, devX]

end

end FixedSep
