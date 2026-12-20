import IdealPrime.Closure
import IdealPrime.Localize

/-!
# The full-chord closure on a flip cell

`notes/g1-specs/2026-11-05-idealprime-closure.md`. A cell `(x, k, y, l)` whose old diagonal `xy` is a global
minimum `q ∈ (5/8, 1)`, with the gained diagonal `kl` at `-⟨k, l⟩ = 4`, the other spokes at `x` and `y` kept
(`-⟨x, ·⟩ = 1`, `-⟨y, ·⟩ = 1`), unit chunks `k a n a' l` at `x` and `k e n' e' l` at `y`, and the two faces `(x, l, k)`,
`(y, k, l)` supporting, is impossible (nw2560): `gained_end` at `k` and `l`, `old_end` at `x` and `y`.

Charts: `x`'s cusp chart `z` from `exists_frame_q`, normalized by `pair_normal` to `z_k = d (1 − it)`,
`z_l = d (−1 − it)`, `‖d‖ = 1`, and `A_p = z_p d̄ + it`; `y`'s chart `w` from the swapped frame, where `chart_swap`
gives `w_k = d̄ (1 + it)`, `w_l = d̄ (−1 + it)`, and `E_p = it + conj (d w_p)`. Then `A_k = E_k = 1`,
`A_l = E_l = −1`, `A_y = E_x = it`, and both support conditions read `0 ≤ Im`.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn ComplexConjugate
open scoped Real

/-! ## The plane -/

theorem unit_sq {d : ℂ} (hd : ‖d‖ = 1) : d.re * d.re + d.im * d.im = 1 := by
  have h := congrArg (· ^ 2) hd
  simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
  exact h

/-- Two points at distance `2`, both at `q |z|² = 1`, with `0` on their left: `z_k = d (1 − it)`,
`z_l = d (−1 − it)`. -/
theorem pair_normal {q t : ℝ} (ht : 0 < t) (htq : q * (1 + t ^ 2) = 1) {zk zl : ℂ} (hkl : ‖zk - zl‖ ^ 2 = 4)
    (hk : q * ‖zk‖ ^ 2 = 1) (hl : q * ‖zl‖ ^ 2 = 1) (ho : 0 ≤ orient zl zk 0) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ zk = d * (1 - t * Complex.I) ∧ zl = d * (-1 - t * Complex.I) := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at htq
  rw [Complex.sq_norm, Complex.normSq_apply] at hkl hk hl
  simp only [Complex.sub_re, Complex.sub_im] at hkl
  simp only [orient, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at ho
  have hK : zk.re * zk.re + zk.im * zk.im = 1 + t ^ 2 :=
    mul_left_cancel₀ hq0 (by rw [hk, htq])
  have hL : zl.re * zl.re + zl.im * zl.im = 1 + t ^ 2 :=
    mul_left_cancel₀ hq0 (by rw [hl, htq])
  set a := zk.re; set b := zk.im; set e := zl.re; set f := zl.im
  have hD : ((a - e) / 2) ^ 2 + ((b - f) / 2) ^ 2 = 1 := by linear_combination hkl / 4
  have hG : ((a + e) / 2) * ((a - e) / 2) + ((b + f) / 2) * ((b - f) / 2) = 0 := by
    linear_combination hK / 4 - hL / 4
  have hgi2 : (((b + f) / 2) * ((a - e) / 2) - ((a + e) / 2) * ((b - f) / 2)) ^ 2 = t ^ 2 := by
    linear_combination (-(((a + e) / 2) * ((a - e) / 2) + ((b + f) / 2) * ((b - f) / 2))) * hG +
      (((a + e) / 2) ^ 2 + ((b + f) / 2) ^ 2) * hD + hK / 2 + hL / 2 - hkl / 4
  have hgi : ((b + f) / 2) * ((a - e) / 2) - ((a + e) / 2) * ((b - f) / 2) = -t := by
    have hle : ((b + f) / 2) * ((a - e) / 2) - ((a + e) / 2) * ((b - f) / 2) ≤ 0 := by nlinarith
    nlinarith
  have hcr : a + e = t * (b - f) := by
    linear_combination (-2 * ((a + e) / 2)) * hD + (2 * ((a - e) / 2)) * hG - (2 * ((b - f) / 2)) * hgi
  have hci : b + f = -t * (a - e) := by
    linear_combination (-2 * ((b + f) / 2)) * hD + (2 * ((b - f) / 2)) * hG + (2 * ((a - e) / 2)) * hgi
  refine ⟨⟨(a - e) / 2, (b - f) / 2⟩, ?_, ?_, ?_⟩
  · have h1 : ‖(⟨(a - e) / 2, (b - f) / 2⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; linear_combination hD
    have h0 := norm_nonneg (⟨(a - e) / 2, (b - f) / 2⟩ : ℂ)
    nlinarith
  · apply Complex.ext <;> simp <;> linarith
  · apply Complex.ext <;> simp <;> linarith

theorem orient_x (t : ℝ) {d : ℂ} (hd : ‖d‖ = 1) (z : ℂ) :
    orient (d * (-1 - t * Complex.I)) (d * (1 - t * Complex.I)) z = 2 * (z * conj d + t * Complex.I).im := by
  have h := unit_sq hd
  simp only [orient, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im]
  linear_combination 2 * t * h

theorem orient_y (t : ℝ) {d : ℂ} (hd : ‖d‖ = 1) (w : ℂ) :
    orient (conj d * (1 + t * Complex.I)) (conj d * (-1 + t * Complex.I)) w =
      2 * (conj (d * w) + t * Complex.I).im := by
  have h := unit_sq hd
  simp only [orient, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_im,
    Complex.add_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, map_mul]
  linear_combination 2 * t * h

theorem mul_inv_conj {z : ℂ} (hz : z ≠ 0) : z * inv (conj z) = 1 := by
  have hn : (‖z‖ ^ 2 : ℝ) ≠ 0 := by positivity
  unfold inv
  rw [Complex.norm_conj, mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact div_self (by exact_mod_cast hn)

/-- `chart_swap` at `d s`, `‖s‖² = 1 + t²`. -/
theorem inv_conj_unit {q t : ℝ} (htq : q * (1 + t ^ 2) = 1) {d s : ℂ} (hd : ‖d‖ = 1)
    (hs : ‖s‖ ^ 2 = 1 + t ^ 2) : inv (conj (d * s)) / (q : ℂ) = conj d * conj s := by
  unfold inv
  rw [Complex.norm_conj, norm_mul, hd, one_mul, hs, map_mul, div_div]
  have : ((1 + t ^ 2 : ℝ) : ℂ) * (q : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_comm, htq, Complex.ofReal_one]
  rw [this, div_one]

/-- The cross distance: `‖z‖ ‖w_z − w‖ = ‖z w − H‖` for `w_z = inv (conj z) / q`, `q H = 1`. -/
theorem cross_norm {q H : ℝ} (hqH : q * H = 1) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ‖z‖ * ‖inv (conj z) / (q : ℂ) - w‖ = ‖z * w - H‖ := by
  rw [← norm_mul, mul_sub, ← mul_div_assoc, mul_inv_conj hz, norm_sub_rev]
  congr 2
  have hq : (q : ℂ) ≠ 0 := by
    intro h; rw [Complex.ofReal_eq_zero] at h; rw [h, zero_mul] at hqH; exact zero_ne_one hqH
  rw [div_eq_iff hq, ← Complex.ofReal_mul, mul_comm, hqH, Complex.ofReal_one]

theorem arg_neg_conj {z : ℂ} (hz : 0 ≤ z.im) (hz0 : z ≠ 0) : Complex.arg (-conj z) = π - Complex.arg z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hu0 : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.2 hz
  have hu1 := Complex.arg_le_pi z
  have e : -conj z = ‖z‖ * (Complex.cos ↑(π - Complex.arg z) + Complex.sin ↑(π - Complex.arg z) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub]
    apply Complex.ext
    · simp [Complex.cos_ofReal_re, Complex.norm_mul_cos_arg z]
    · simp [Complex.sin_ofReal_re, Complex.norm_mul_sin_arg z]
  rw [e, Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [Real.pi_pos], by linarith⟩]

theorem arccos_le_arctan {t ρ : ℝ} (ht : 0 < t) (hρ0 : 0 ≤ ρ) (hρ : 1 ≤ (1 + t ^ 2) * ρ ^ 2) :
    Real.arccos ρ ≤ Real.arctan t := by
  have hs : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hss : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hα0 : 0 ≤ Real.arctan t := by rw [← Real.arctan_zero]; exact Real.arctan_mono ht.le
  have hα1 : Real.arctan t ≤ π := by linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos]
  rw [← Real.arccos_cos hα0 hα1, Real.cos_arctan]
  apply Real.arccos_le_arccos
  rw [div_le_iff₀ hs]
  have h2 : 1 ≤ (ρ * √(1 + t ^ 2)) ^ 2 := by rw [mul_pow, hss]; linarith
  have h0 : 0 ≤ ρ * √(1 + t ^ 2) := mul_nonneg hρ0 hs.le
  nlinarith

/-- The sum at the end of nw2560: the two gained ends against the two old ends. -/
theorem closure_sum {α u₁ u₂ v₁ v₂ ρ₁ ρ₂ ρ₃ ρ₄ : ℝ} (hα : 0 < α)
    (g₁ : u₁ + u₂ ≤ π - 2 * α) (g₂ : (π - v₁) + (π - v₂) ≤ π - 2 * α)
    (o₁ : π ≤ u₁ + (π - v₁) + Real.arccos ρ₁ + Real.arccos ρ₂ ∧
      (ρ₁ < 1 ∨ ρ₂ < 1 → π < u₁ + (π - v₁) + Real.arccos ρ₁ + Real.arccos ρ₂))
    (o₂ : π ≤ u₂ + (π - v₂) + Real.arccos ρ₃ + Real.arccos ρ₄ ∧
      (ρ₃ < 1 ∨ ρ₄ < 1 → π < u₂ + (π - v₂) + Real.arccos ρ₃ + Real.arccos ρ₄))
    (h₁ : Real.arccos ρ₁ ≤ α) (h₂ : Real.arccos ρ₂ ≤ α) (h₃ : Real.arccos ρ₃ ≤ α) (h₄ : Real.arccos ρ₄ ≤ α)
    (k₁ : ρ₁ ≤ 1) (k₂ : ρ₂ ≤ 1) (k₃ : ρ₃ ≤ 1) (k₄ : ρ₄ ≤ 1) : False := by
  rcases k₁.lt_or_eq with l₁ | l₁
  · linarith [o₁.2 (Or.inl l₁)]
  rcases k₂.lt_or_eq with l₂ | l₂
  · linarith [o₁.2 (Or.inr l₂)]
  rcases k₃.lt_or_eq with l₃ | l₃
  · linarith [o₂.2 (Or.inl l₃)]
  rcases k₄.lt_or_eq with l₄ | l₄
  · linarith [o₂.2 (Or.inr l₄)]
  rw [l₁, l₂, Real.arccos_one] at o₁
  rw [l₃, l₄, Real.arccos_one] at o₂
  linarith [o₁.1, o₂.1]

/-! ## The two normalized charts -/

section Coords

variable {d : ℂ} (hd : ‖d‖ = 1) (t : ℝ)
include hd

theorem mul_conj_unit : d * conj d = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]; simp

theorem norm_A (z z' : ℂ) : ‖(z * conj d + t * Complex.I) - (z' * conj d + t * Complex.I)‖ = ‖z - z'‖ := by
  rw [add_sub_add_right_eq_sub, ← sub_mul, norm_mul, Complex.norm_conj, hd, mul_one]

theorem norm_E (w w' : ℂ) :
    ‖(conj (d * w) + t * Complex.I) - (conj (d * w') + t * Complex.I)‖ = ‖w - w'‖ := by
  rw [add_sub_add_right_eq_sub, ← map_sub, Complex.norm_conj, ← mul_sub, norm_mul, hd, one_mul]

theorem A_far (z : ℂ) : ‖z * conj d + t * Complex.I - t * Complex.I‖ = ‖z‖ := by
  rw [add_sub_cancel_right, norm_mul, Complex.norm_conj, hd, mul_one]

theorem E_far (w : ℂ) : ‖conj (d * w) + t * Complex.I - t * Complex.I‖ = ‖w‖ := by
  rw [add_sub_cancel_right, Complex.norm_conj, norm_mul, hd, one_mul]

theorem A_sub_one {z zk : ℂ} (hzk : zk = d * (1 - t * Complex.I)) :
    ‖z * conj d + t * Complex.I - 1‖ = ‖z - zk‖ := by
  have e : zk * conj d + t * Complex.I = 1 := by
    rw [hzk]; linear_combination (1 - t * Complex.I) * mul_conj_unit hd
  rw [← norm_A hd t z zk, e]

theorem A_add_one {z zl : ℂ} (hzl : zl = d * (-1 - t * Complex.I)) :
    ‖z * conj d + t * Complex.I + 1‖ = ‖z - zl‖ := by
  have e : zl * conj d + t * Complex.I = -1 := by
    rw [hzl]; linear_combination (-1 - t * Complex.I) * mul_conj_unit hd
  rw [← norm_A hd t z zl, e, sub_neg_eq_add]

theorem E_sub_one {w wk : ℂ} (hwk : wk = conj d * (1 + t * Complex.I)) :
    ‖conj (d * w) + t * Complex.I - 1‖ = ‖w - wk‖ := by
  have e : conj (d * wk) + t * Complex.I = 1 := by
    rw [hwk, ← mul_assoc, mul_conj_unit hd, one_mul]; apply Complex.ext <;> simp
  rw [← norm_E hd t w wk, e]

theorem E_add_one {w wl : ℂ} (hwl : wl = conj d * (-1 + t * Complex.I)) :
    ‖conj (d * w) + t * Complex.I + 1‖ = ‖w - wl‖ := by
  have e : conj (d * wl) + t * Complex.I = -1 := by
    rw [hwl, ← mul_assoc, mul_conj_unit hd, one_mul]; apply Complex.ext <;> simp
  rw [← norm_E hd t w wl, e, sub_neg_eq_add]

theorem cross_alg (z w : ℂ) :
    (z * conj d + t * Complex.I - t * Complex.I) * (conj (conj (d * w) + t * Complex.I) + t * Complex.I) =
      z * w := by
  have h := mul_conj_unit hd
  rw [map_add, Complex.conj_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination (z * w) * h

end Coords

theorem norm_one_sub_tI (t : ℝ) : ‖1 - t * Complex.I‖ ^ 2 = 1 + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

theorem norm_neg_one_sub_tI (t : ℝ) : ‖-1 - t * Complex.I‖ ^ 2 = 1 + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

/-- `gained_end` at `l`, through the reflection `z ↦ −z̄` fixing `it` and swapping `±1`. -/
theorem gained_end_refl {t : ℝ} (ht : 0 < t) (ht2 : t ^ 2 < 3 / 5) {A E : ℂ} (hA : 0 ≤ A.im) (hE : 0 ≤ E.im)
    (hA1 : ‖A + 1‖ ≤ 1) (hE1 : ‖E + 1‖ ≤ 1)
    (hA0 : 1 ≤ (1 + t ^ 2) * ‖A + 1‖ ^ 2) (hE0 : 1 ≤ (1 + t ^ 2) * ‖E + 1‖ ^ 2)
    (hAy : 1 ≤ ‖A - t * Complex.I‖) (hEx : 1 ≤ ‖E - t * Complex.I‖)
    (hF : 1 ≤ ‖(A - t * Complex.I) * (conj E + t * Complex.I) - (1 + t ^ 2)‖) :
    (π - Complex.arg (A + 1)) + (π - Complex.arg (E + 1)) ≤ π - 2 * Real.arctan t := by
  have r1 : ∀ Z : ℂ, -conj Z - 1 = -conj (Z + 1) := fun Z => by simp [map_add]; ring
  have r2 : ∀ Z : ℂ, ‖-conj Z - t * Complex.I‖ = ‖Z - t * Complex.I‖ := fun Z => by
    rw [show -conj Z - t * Complex.I = -conj (Z - t * Complex.I) by
      simp [map_sub, Complex.conj_ofReal]; ring, norm_neg, Complex.norm_conj]
  have r3 : ‖(-conj A - t * Complex.I) * (conj (-conj E) + t * Complex.I) - (1 + t ^ 2)‖ =
      ‖(A - t * Complex.I) * (conj E + t * Complex.I) - (1 + t ^ 2)‖ := by
    rw [← Complex.norm_conj ((A - t * Complex.I) * (conj E + t * Complex.I) - (1 + t ^ 2))]
    congr 1
    apply Complex.ext <;> simp <;> ring
  have nA : A + 1 ≠ 0 := fun h => by rw [h, norm_zero] at hA0; norm_num at hA0
  have nE : E + 1 ≠ 0 := fun h => by rw [h, norm_zero] at hE0; norm_num at hE0
  have g := gained_end ht ht2 (A := -conj A) (E := -conj E) (by simpa using hA) (by simpa using hE)
    (by rw [r1, norm_neg, Complex.norm_conj]; exact hA1) (by rw [r1, norm_neg, Complex.norm_conj]; exact hE1)
    (by rw [r1, norm_neg, Complex.norm_conj]; exact hA0) (by rw [r1, norm_neg, Complex.norm_conj]; exact hE0)
    (by rw [r2]; exact hAy) (by rw [r2]; exact hEx) (by rw [r3]; exact hF)
  rw [r1, r1, arg_neg_conj (by simpa using hA) nA, arg_neg_conj (by simpa using hE) nE] at g
  exact g

/-! ## Frames -/

theorem frame_zero {ℓ Y f₁ f₂ : Fin 4 → ℝ} {q : ℝ} (hF : CuspFrame ℓ (q⁻¹ • Y) f₁ f₂) (hq : q ≠ 0) :
    chart ℓ f₁ f₂ Y = 0 := by
  have : Y = q • (q⁻¹ • Y) := by rw [smul_smul, mul_inv_cancel₀ hq, one_smul]
  rw [this, chart_smul _ _ _ _ hq, hF.chart_m]

theorem frame_dist {ℓ m f₁ f₂ P S : Fin 4 → ℝ} (hF : CuspFrame ℓ m f₁ f₂) (hP0 : mink P P = 0)
    (hS0 : mink S S = 0) (hP : ht ℓ P = 1) (hS : ht ℓ S = 1) :
    -mink P S = ‖chart ℓ f₁ f₂ P - chart ℓ f₁ f₂ S‖ ^ 2 := by
  rw [hF.neg_mink_chart hP0 hS0 (by rw [hP]; norm_num) (by rw [hS]; norm_num), hP, hS, one_mul, one_mul]

theorem frame_far {ℓ Y f₁ f₂ P : Fin 4 → ℝ} {q : ℝ} (hF : CuspFrame ℓ (q⁻¹ • Y) f₁ f₂) (hq : q ≠ 0)
    (hY0 : mink Y Y = 0) (hY : ht ℓ Y = q) (hP0 : mink P P = 0) (hP : ht ℓ P = 1) :
    -mink P Y = q * ‖chart ℓ f₁ f₂ P‖ ^ 2 := by
  rw [hF.neg_mink_chart hP0 hY0 (by rw [hP]; norm_num) (by rw [hY]; exact hq), hP, hY, frame_zero hF hq,
    sub_zero, one_mul]

/-- A chord between two marks at least the global minimum apart and at most a unit chain long. -/
theorem chord_facts {q t M : ℝ} {v : ℂ} (htq : q * (1 + t ^ 2) = 1) (hq0 : 0 < q) (h : ‖v‖ ^ 2 = M)
    (h1 : M ≤ 1) (h0 : q ≤ M) : ‖v‖ ≤ 1 ∧ 1 ≤ (1 + t ^ 2) * ‖v‖ ^ 2 ∧ 0 < ‖v‖ := by
  have hn := norm_nonneg v
  refine ⟨by nlinarith, by rw [h]; nlinarith, ?_⟩
  rcases hn.lt_or_eq with h' | h'
  · exact h'
  · rw [← h', zero_pow two_ne_zero] at h; linarith

theorem far_facts {q M : ℝ} {v : ℂ} (hq0 : 0 < q) (h : q * ‖v‖ ^ 2 = M) (h0 : q ≤ M) : 1 ≤ ‖v‖ := by
  have hn := norm_nonneg v
  have : 1 ≤ ‖v‖ ^ 2 := by
    by_contra h'; push Not at h'; nlinarith
  nlinarith

theorem norm_le_one_of_sq {v : ℂ} {M : ℝ} (h : ‖v‖ ^ 2 = M) (h1 : M ≤ 1) : ‖v‖ ≤ 1 := by
  nlinarith [norm_nonneg v]

/-- The plane closure: the two gained ends, the two old ends and the sum. -/
theorem plane_closure {t : ℝ} (htp : 0 < t) (ht35 : t ^ 2 < 3 / 5) {A A' E E' : ℂ}
    (hA : 0 ≤ A.im) (hA' : 0 ≤ A'.im) (hE : 0 ≤ E.im) (hE' : 0 ≤ E'.im)
    (cA : ‖A - 1‖ ≤ 1 ∧ 1 ≤ (1 + t ^ 2) * ‖A - 1‖ ^ 2 ∧ 0 < ‖A - 1‖)
    (cA' : ‖A' + 1‖ ≤ 1 ∧ 1 ≤ (1 + t ^ 2) * ‖A' + 1‖ ^ 2 ∧ 0 < ‖A' + 1‖)
    (cE : ‖E - 1‖ ≤ 1 ∧ 1 ≤ (1 + t ^ 2) * ‖E - 1‖ ^ 2 ∧ 0 < ‖E - 1‖)
    (cE' : ‖E' + 1‖ ≤ 1 ∧ 1 ≤ (1 + t ^ 2) * ‖E' + 1‖ ^ 2 ∧ 0 < ‖E' + 1‖)
    (fA : 1 ≤ ‖A - t * Complex.I‖) (fA' : 1 ≤ ‖A' - t * Complex.I‖)
    (fE : 1 ≤ ‖E - t * Complex.I‖) (fE' : 1 ≤ ‖E' - t * Complex.I‖)
    (xAE : 1 ≤ ‖(A - t * Complex.I) * (conj E + t * Complex.I) - (1 + t ^ 2)‖)
    (xAE' : 1 ≤ ‖(A' - t * Complex.I) * (conj E' + t * Complex.I) - (1 + t ^ 2)‖)
    (pA : ‖A - A'‖ ≤ 2) (pE : ‖E - E'‖ ≤ 2) : False := by
  have hα : 0 < Real.arctan t := by rw [← Real.arctan_zero]; exact Real.arctan_strictMono htp
  have g₁ := gained_end htp ht35 hA hE cA.1 cE.1 cA.2.1 cE.2.1 fA fE xAE
  have g₂ := gained_end_refl htp ht35 hA' hE' cA'.1 cE'.1 cA'.2.1 cE'.2.1 fA' fE' xAE'
  have im1 : ∀ {Z : ℂ}, 0 ≤ Z.im → 0 ≤ (Z - 1).im := fun h => by
    rw [Complex.sub_im, Complex.one_im, sub_zero]; exact h
  have d2 : ∀ {Z Z' : ℂ}, ‖Z - Z'‖ ≤ 2 → ‖2 + (Z - 1) - (Z' + 1)‖ ≤ 2 := fun {Z Z'} h => by
    rw [show (2 : ℂ) + (Z - 1) - (Z' + 1) = Z - Z' by ring]; exact h
  have o₁ := old_end (im1 hA) cA.2.2 cA'.2.2 cA.1 cA'.1 (d2 pA)
  have o₂ := old_end (im1 hE) cE.2.2 cE'.2.2 cE.1 cE'.1 (d2 pE)
  exact closure_sum hα g₁ g₂ o₁ o₂ (arccos_le_arctan htp (norm_nonneg _) cA.2.1)
    (arccos_le_arctan htp (norm_nonneg _) cA'.2.1) (arccos_le_arctan htp (norm_nonneg _) cE.2.1)
    (arccos_le_arctan htp (norm_nonneg _) cE'.2.1) cA.1 cA'.1 cE.1 cE'.1

theorem one_le_of_mul_sq {q X : ℝ} (hq0 : 0 < q) (hX : 0 ≤ X) (h : q ≤ q * X ^ 2) : 1 ≤ X := by
  have h1 : 1 ≤ X ^ 2 := le_of_mul_le_mul_left (by linarith) hq0
  nlinarith

/-- The cross comparison across the cell, in the two normalized charts. -/
theorem frame_cross {ℓ Y f₁ f₂ P S : Fin 4 → ℝ} {q t : ℝ} {d : ℂ} (hF : CuspFrame ℓ (q⁻¹ • Y) f₁ f₂)
    (hq0 : 0 < q) (htq : q * (1 + t ^ 2) = 1) (hd : ‖d‖ = 1) (hY0 : mink Y Y = 0) (hY : ht ℓ Y = q)
    (hP0 : mink P P = 0) (hS0 : mink S S = 0) (hP : ht ℓ P = 1) (hS : ht Y S = 1)
    (hz1 : 1 ≤ ‖chart ℓ f₁ f₂ P‖) (hmin : q ≤ -mink P S) :
    1 ≤ ‖(chart ℓ f₁ f₂ P * conj d + t * Complex.I - t * Complex.I) *
      (conj (conj (d * chart Y f₁ (-f₂) S) + t * Complex.I) + t * Complex.I) - (1 + t ^ 2)‖ := by
  have hqy : q • (q⁻¹ • Y) = Y := by rw [smul_smul, mul_inv_cancel₀ hq0.ne', one_smul]
  have hF2 := hF.swap hq0
  rw [hqy] at hF2
  have hz0 : chart ℓ f₁ f₂ P ≠ 0 := norm_pos_iff.1 (by linarith)
  have hyp : ht Y P = q * ‖chart ℓ f₁ f₂ P‖ ^ 2 := frame_far hF hq0.ne' hY0 hY hP0 hP
  have hsw := hF.chart_swap hq0 hP0 (by rw [hP]; norm_num) hz0
  rw [hqy] at hsw
  have e1 := hF2.neg_mink_chart hP0 hS0 (by rw [hyp]; positivity) (by rw [hS]; norm_num)
  rw [hyp, hS, hsw, mul_one] at e1
  have e2 := cross_norm (H := 1 + t ^ 2) htq hz0 (chart Y f₁ (-f₂) S)
  push_cast at e2
  rw [cross_alg hd t, ← e2]
  rw [e1, mul_assoc, ← mul_pow] at hmin
  exact one_le_of_mul_sq hq0 (by positivity) hmin

theorem im_A {t : ℝ} {d z : ℂ} (hd : ‖d‖ = 1) (h : 0 ≤ orient (d * (-1 - t * Complex.I)) (d * (1 - t * Complex.I)) z) :
    0 ≤ (z * conj d + t * Complex.I).im := by
  rw [orient_x t hd] at h; linarith

theorem im_E {t : ℝ} {d w : ℂ} (hd : ‖d‖ = 1)
    (h : 0 ≤ orient (conj d * (1 + t * Complex.I)) (conj d * (-1 + t * Complex.I)) w) :
    0 ≤ (conj (d * w) + t * Complex.I).im := by
  rw [orient_y t hd] at h; linarith

theorem two_steps {u v m : ℂ} (h1 : ‖u - m‖ ^ 2 ≤ 1) (h2 : ‖m - v‖ ^ 2 ≤ 1) : ‖u - v‖ ≤ 2 := by
  have := norm_sub_le_norm_sub_add_norm_sub u m v
  linarith [norm_le_one_of_sq rfl h1, norm_le_one_of_sq rfl h2]

/-! ## The cell -/

/-- **The full-chord closure** (nw2560): the flip cell `(x, k, y, l)` with old diagonal at the global minimum
`q ∈ (5/8, 1)` and the other spokes at `x` and `y` kept cannot exist. -/
theorem cell_closure {N : Net} (R : RivinWitness N) {q : ℝ} {x y k l a n a' e n' e' : Fin N.V}
    (hqd : -mink (R.vec x) (R.vec y) = q) (hq : 5 / 8 < q) (hq1 : q < 1)
    (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hxk : -mink (R.vec x) (R.vec k) = 1) (hxl : -mink (R.vec x) (R.vec l) = 1)
    (hyk : -mink (R.vec y) (R.vec k) = 1) (hyl : -mink (R.vec y) (R.vec l) = 1)
    (hxa : -mink (R.vec x) (R.vec a) = 1) (hxn : -mink (R.vec x) (R.vec n) = 1)
    (hxa' : -mink (R.vec x) (R.vec a') = 1) (hye : -mink (R.vec y) (R.vec e) = 1)
    (hyn' : -mink (R.vec y) (R.vec n') = 1) (hye' : -mink (R.vec y) (R.vec e') = 1)
    (hkl : -mink (R.vec k) (R.vec l) = 4)
    (hka : -mink (R.vec k) (R.vec a) ≤ 1) (han : -mink (R.vec a) (R.vec n) ≤ 1)
    (hna' : -mink (R.vec n) (R.vec a') ≤ 1) (ha'l : -mink (R.vec a') (R.vec l) ≤ 1)
    (hke : -mink (R.vec k) (R.vec e) ≤ 1) (hen' : -mink (R.vec e) (R.vec n') ≤ 1)
    (hn'e' : -mink (R.vec n') (R.vec e') ≤ 1) (he'l : -mink (R.vec e') (R.vec l) ≤ 1)
    (hka0 : k ≠ a) (hla0 : l ≠ a') (hke0 : k ≠ e) (hle0 : l ≠ e') (hae : a ≠ e) (hae' : a' ≠ e')
    (hsx : ∀ p, 0 ≤ det4 (R.vec x) (R.vec l) (R.vec k) (R.vec p))
    (hsy : ∀ p, 0 ≤ det4 (R.vec y) (R.vec k) (R.vec l) (R.vec p)) : False := by
  have hq0 : 0 < q := by linarith
  have hqq : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
  have hqi0 : 0 < q⁻¹ := inv_pos.2 hq0
  have hqi : 1 < q⁻¹ := by nlinarith
  have hqi8 : q⁻¹ < 8 / 5 := by nlinarith
  obtain ⟨t, ht2⟩ : ∃ t, t = √(q⁻¹ - 1) := ⟨_, rfl⟩
  have htp : 0 < t := by rw [ht2]; exact Real.sqrt_pos.2 (by linarith)
  have hts : t ^ 2 = q⁻¹ - 1 := by rw [ht2]; exact Real.sq_sqrt (by linarith)
  have htq : q * (1 + t ^ 2) = 1 := by rw [hts]; linear_combination hqq
  have ht35 : t ^ 2 < 3 / 5 := by rw [hts]; linarith
  clear ht2 hqi0 hqi hqi8
  have hyx : y ≠ x := by rintro rfl; rw [R.null, neg_zero] at hqd; exact hq0.ne hqd
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hyx
  rw [hqd] at hF
  have hx : ∀ p, ht (R.vec x) (R.vec p) = -mink (R.vec x) (R.vec p) := fun p => by simp only [ht]; rw [mink_comm]
  have hy : ∀ p, ht (R.vec y) (R.vec p) = -mink (R.vec y) (R.vec p) := fun p => by simp only [ht]; rw [mink_comm]
  have hqy : q • (q⁻¹ • R.vec y) = R.vec y := by rw [smul_smul, hqq, one_smul]
  have hF2 := hF.swap hq0
  rw [hqy] at hF2
  have hxy : ht (R.vec x) (R.vec y) = q := (hx y).trans hqd
  have hyx' : ht (R.vec y) (R.vec x) = q := by rw [hy, mink_comm]; exact hqd
  have Hk := (hx k).trans hxk
  have Hl := (hx l).trans hxl
  have Ha := (hx a).trans hxa
  have Hn := (hx n).trans hxn
  have Ha' := (hx a').trans hxa'
  have Gk := (hy k).trans hyk
  have Gl := (hy l).trans hyl
  have Ge := (hy e).trans hye
  have Gn' := (hy n').trans hyn'
  have Ge' := (hy e').trans hye'
  have nxy : ∀ p, -mink (R.vec x) (R.vec p) = 1 → p ≠ y := fun p h hp => by
    rw [hp, hqd] at h; exact hq1.ne h
  have nyx : ∀ p, -mink (R.vec y) (R.vec p) = 1 → p ≠ x := fun p h hp => by
    rw [hp, mink_comm, hqd] at h; exact hq1.ne h
  -- the normal form of `x`'s chart
  have farx : ∀ p, ht (R.vec x) (R.vec p) = 1 →
      -mink (R.vec p) (R.vec y) = q * ‖chart (R.vec x) e₁ e₂ (R.vec p)‖ ^ 2 := fun p h =>
    frame_far hF hq0.ne' (R.null y) hxy (R.null p) h
  have fary : ∀ p, ht (R.vec y) (R.vec p) = 1 →
      -mink (R.vec p) (R.vec x) = q * ‖chart (R.vec y) e₁ (-e₂) (R.vec p)‖ ^ 2 := fun p h =>
    frame_far hF2 hq0.ne' (R.null x) hyx' (R.null p) h
  have hk1 : q * ‖chart (R.vec x) e₁ e₂ (R.vec k)‖ ^ 2 = 1 := (farx k Hk).symm.trans (by rw [mink_comm]; exact hyk)
  have hl1 : q * ‖chart (R.vec x) e₁ e₂ (R.vec l)‖ ^ 2 = 1 := (farx l Hl).symm.trans (by rw [mink_comm]; exact hyl)
  have ho : 0 ≤ orient (chart (R.vec x) e₁ e₂ (R.vec l)) (chart (R.vec x) e₁ e₂ (R.vec k)) 0 := by
    have := (hF.det4_nonneg_iff (by rw [Hl]; norm_num) (by rw [Hk]; norm_num) (by rw [hxy]; exact hq0)).1 (hsx y)
    rwa [frame_zero hF hq0.ne'] at this
  obtain ⟨d, hd, hzk, hzl⟩ :=
    pair_normal htp htq ((frame_dist hF (R.null k) (R.null l) Hk Hl).symm.trans hkl) hk1 hl1 ho
  have swap : ∀ p, ht (R.vec x) (R.vec p) = 1 → q * ‖chart (R.vec x) e₁ e₂ (R.vec p)‖ ^ 2 = 1 →
      chart (R.vec y) e₁ (-e₂) (R.vec p) = inv (conj (chart (R.vec x) e₁ e₂ (R.vec p))) / (q : ℂ) :=
    fun p h h1 => by
      have h0 : chart (R.vec x) e₁ e₂ (R.vec p) ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; norm_num at h1
      have := hF.chart_swap hq0 (R.null p) (by rw [h]; norm_num) h0
      rwa [hqy] at this
  have hwk : chart (R.vec y) e₁ (-e₂) (R.vec k) = conj d * (1 + t * Complex.I) := by
    rw [swap k Hk hk1, hzk, inv_conj_unit htq hd (norm_one_sub_tI t)]
    congr 1; apply Complex.ext <;> simp
  have hwl : chart (R.vec y) e₁ (-e₂) (R.vec l) = conj d * (-1 + t * Complex.I) := by
    rw [swap l Hl hl1, hzl, inv_conj_unit htq hd (norm_neg_one_sub_tI t)]
    congr 1; apply Complex.ext <;> simp
  -- the support signs, the far comparisons, the cross comparisons
  have imA : ∀ p, ht (R.vec x) (R.vec p) = 1 →
      0 ≤ (chart (R.vec x) e₁ e₂ (R.vec p) * conj d + t * Complex.I).im := fun p h => by
    have := (hF.det4_nonneg_iff (by rw [Hl]; norm_num) (by rw [Hk]; norm_num) (by rw [h]; norm_num)).1 (hsx p)
    rw [hzk, hzl] at this; exact im_A hd this
  have imE : ∀ p, ht (R.vec y) (R.vec p) = 1 →
      0 ≤ (conj (d * chart (R.vec y) e₁ (-e₂) (R.vec p)) + t * Complex.I).im := fun p h => by
    have := (hF2.det4_nonneg_iff (by rw [Gk]; norm_num) (by rw [Gl]; norm_num) (by rw [h]; norm_num)).1 (hsy p)
    rw [hwk, hwl] at this; exact im_E hd this
  have farA : ∀ p, -mink (R.vec x) (R.vec p) = 1 →
      1 ≤ ‖chart (R.vec x) e₁ e₂ (R.vec p) * conj d + t * Complex.I - t * Complex.I‖ := fun p h => by
    rw [A_far hd t]; exact far_facts hq0 (farx p ((hx p).trans h)).symm (hmin p y (nxy p h))
  have farE : ∀ p, -mink (R.vec y) (R.vec p) = 1 →
      1 ≤ ‖conj (d * chart (R.vec y) e₁ (-e₂) (R.vec p)) + t * Complex.I - t * Complex.I‖ := fun p h => by
    rw [E_far hd t]; exact far_facts hq0 (fary p ((hy p).trans h)).symm (hmin p x (nyx p h))
  have cross : ∀ p r, -mink (R.vec x) (R.vec p) = 1 → ht (R.vec y) (R.vec r) = 1 → p ≠ r →
      1 ≤ ‖(chart (R.vec x) e₁ e₂ (R.vec p) * conj d + t * Complex.I - t * Complex.I) *
        (conj (conj (d * chart (R.vec y) e₁ (-e₂) (R.vec r)) + t * Complex.I) + t * Complex.I) - (1 + t ^ 2)‖ :=
    fun p r hp hr hpr => by
      have hz1 := farA p hp
      rw [A_far hd t] at hz1
      exact frame_cross hF hq0 htq hd (R.null y) hxy (R.null p) (R.null r) ((hx p).trans hp) hr hz1 (hmin p r hpr)
  -- the chords
  have chA1 := chord_facts htq hq0 (v := chart (R.vec x) e₁ e₂ (R.vec a) * conj d + t * Complex.I - 1)
    (by rw [A_sub_one hd t hzk, ← frame_dist hF (R.null a) (R.null k) Ha Hk]) (by rw [mink_comm]; exact hka)
    (hmin a k (Ne.symm hka0))
  have chA2 := chord_facts htq hq0 (v := chart (R.vec x) e₁ e₂ (R.vec a') * conj d + t * Complex.I + 1)
    (by rw [A_add_one hd t hzl, ← frame_dist hF (R.null a') (R.null l) Ha' Hl]) ha'l (hmin a' l (Ne.symm hla0))
  have chE1 := chord_facts htq hq0 (v := conj (d * chart (R.vec y) e₁ (-e₂) (R.vec e)) + t * Complex.I - 1)
    (by rw [E_sub_one hd t hwk, ← frame_dist hF2 (R.null e) (R.null k) Ge Gk]) (by rw [mink_comm]; exact hke)
    (hmin e k (Ne.symm hke0))
  have chE2 := chord_facts htq hq0 (v := conj (d * chart (R.vec y) e₁ (-e₂) (R.vec e')) + t * Complex.I + 1)
    (by rw [E_add_one hd t hwl, ← frame_dist hF2 (R.null e') (R.null l) Ge' Gl]) he'l (hmin e' l (Ne.symm hle0))
  -- the unit chains `a n a'` and `e n' e'`
  have pA : ‖(chart (R.vec x) e₁ e₂ (R.vec a) * conj d + t * Complex.I) -
      (chart (R.vec x) e₁ e₂ (R.vec a') * conj d + t * Complex.I)‖ ≤ 2 := by
    rw [norm_A hd t]
    exact two_steps (m := chart (R.vec x) e₁ e₂ (R.vec n))
      (by rw [← frame_dist hF (R.null a) (R.null n) Ha Hn]; exact han)
      (by rw [← frame_dist hF (R.null n) (R.null a') Hn Ha']; exact hna')
  have pE : ‖(conj (d * chart (R.vec y) e₁ (-e₂) (R.vec e)) + t * Complex.I) -
      (conj (d * chart (R.vec y) e₁ (-e₂) (R.vec e')) + t * Complex.I)‖ ≤ 2 := by
    rw [norm_E hd t]
    exact two_steps (m := chart (R.vec y) e₁ (-e₂) (R.vec n'))
      (by rw [← frame_dist hF2 (R.null e) (R.null n') Ge Gn']; exact hen')
      (by rw [← frame_dist hF2 (R.null n') (R.null e') Gn' Ge']; exact hn'e')
  exact plane_closure htp ht35 (imA a Ha) (imA a' Ha') (imE e Ge) (imE e' Ge') chA1 chA2 chE1 chE2
    (farA a hxa) (farA a' hxa') (farE e hye) (farE e' hye') (cross a e hxa Ge hae) (cross a' e' hxa' Ge' hae') pA pE

end IdealPrime
