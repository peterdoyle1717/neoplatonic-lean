import IdealPrime.Transfer

/-!
# Turning angles of the cusp polygon

Package R wiring (G1 `notes/g1-specs/2026-11-06-turning.md`). For the corner polygon `c` of `cusp_from`
(`SampleData c κ n M`): the side `pside c j = c (j+1) − c j`, the turn `turnAt c j ∈ [0, π)` at corner `j + 1`, the
physical (interior) angle `physAt c j = π − turnAt c j` there, and the direction `dirFrom c a k` of side `a + k`
measured from side `a`. The turns of one period sum to `2π` (`turn_sum`), and every side is the first one rotated by
its direction (`side_dir`), so the polygon read from corner `a` is in the cap form of the plane lemmas (`frame_re`,
`frame_im`).
-/

namespace IdealPrime

open Complex Finset FixedSep.ConvexTurn
open scoped Real

noncomputable section

/-- The side of the corner polygon from corner `j` to corner `j + 1`. -/
def pside (c : ℕ → ℂ) (j : ℕ) : ℂ := c (j + 1) - c j

/-- The turn at corner `j + 1`, from side `j` to side `j + 1`. -/
def turnAt (c : ℕ → ℂ) (j : ℕ) : ℝ := arg (pside c (j + 1) / pside c j)

/-- The interior (physical) angle at corner `j + 1`. -/
def physAt (c : ℕ → ℂ) (j : ℕ) : ℝ := π - turnAt c j

/-- The direction of side `a + k`, measured from side `a`. -/
def dirFrom (c : ℕ → ℂ) (a k : ℕ) : ℝ := ∑ i ∈ range k, turnAt c (a + i)

theorem dirFrom_succ (c : ℕ → ℂ) (a k : ℕ) : dirFrom c a (k + 1) = dirFrom c a k + turnAt c (a + k) := by
  simp only [dirFrom, sum_range_succ]

namespace SampleData

variable {c : ℕ → ℂ} {κ : ℕ → ℤ} {n M : ℕ} (hd : SampleData c κ n M)
include hd

/-- The corner polygon winds once around `0`. -/
theorem cornerAround : ConvexAround c n := by
  have hl : ConvexLoop c n := ⟨hd.pos, hd.cper, hd.inside, hd.cv⟩
  obtain ⟨k₀, hk₀, hmax⟩ := exists_max_image (range n) (fun j => ‖c j‖) (nonempty_range_iff.2 hd.pos.ne')
  refine hl.toConvexAround (k₀ := k₀) (fun k => ?_) (fun i hi1 hi2 heq => ?_)
  · rw [hd.c_mod k]; exact hmax _ (mem_range.2 (Nat.mod_lt _ hd.pos))
  · rw [mem_range] at hk₀
    have hm := hd.inj (i % n) k₀ (Nat.mod_lt _ hd.pos) hk₀ (by rw [← hd.c_mod]; exact heq)
    have h := Nat.div_add_mod i n
    rcases Nat.eq_zero_or_pos (i / n) with h0 | h0
    · rw [h0, mul_zero, zero_add] at h; omega
    · have : n ≤ n * (i / n) := Nat.le_mul_of_pos_right n h0
      omega

theorem pside_ne (j : ℕ) : pside c j ≠ 0 := by
  intro h
  have := hd.inside j
  have e : c (j + 1) = c j := sub_eq_zero.1 h
  simp only [orient, e, sub_self, Complex.zero_re, Complex.zero_im, zero_mul] at this
  exact lt_irrefl _ this

theorem c_ne (j : ℕ) : c j ≠ 0 := hd.cornerAround.ne_zero j

/-- **Turns are in `[0, π)`.** -/
theorem turnAt_mem (j : ℕ) : 0 ≤ turnAt c j ∧ turnAt c j < π := by
  have hd0 := hd.pside_ne j
  have hd1 := hd.pside_ne (j + 1)
  set r := pside c (j + 1) / pside c j with hr
  have hrd : pside c (j + 1) = r * pside c j := by rw [hr]; field_simp
  have hcv := hd.cv j (j + 2)
  have him : 0 ≤ r.im := by
    have e : orient (c j) (c (j + 1)) (c (j + 2)) = Complex.normSq (pside c j) * r.im := by
      have e2 : c (j + 2) = c (j + 1) + r * pside c j := by rw [← hrd]; simp only [pside]; ring
      rw [e2]
      simp only [orient, pside, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [e] at hcv
    exact nonneg_of_mul_nonneg_right (by linarith) (Complex.normSq_pos.2 hd0)
  refine ⟨arg_nonneg_iff.2 him, lt_of_le_of_ne (arg_le_pi _) fun hpi => ?_⟩
  obtain ⟨hre, him0⟩ := arg_eq_pi_iff.1 hpi
  rw [← hr] at hre him0
  have h1 := hd.inside j
  have h2 := hd.inside (j + 1)
  have e2 : c (j + 2) = c (j + 1) + r * pside c j := by rw [← hrd]; simp only [pside]; ring
  rw [e2] at h2
  have e3 : orient (c (j + 1)) (c (j + 1) + r * pside c j) 0 = r.re * orient (c j) (c (j + 1)) 0 := by
    simp only [orient, pside, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, him0, Complex.zero_re, Complex.zero_im]
    ring
  rw [e3] at h2
  have := mul_neg_of_neg_of_pos hre h1
  linarith

theorem physAt_mem (j : ℕ) : 0 < physAt c j ∧ physAt c j ≤ π := by
  have := hd.turnAt_mem j
  simp only [physAt]; constructor <;> linarith

theorem dirFrom_mono (a : ℕ) : Monotone (dirFrom c a) :=
  monotone_nat_of_le_succ fun k => by rw [dirFrom_succ]; linarith [(hd.turnAt_mem (a + k)).1]

theorem dirFrom_nonneg (a k : ℕ) : 0 ≤ dirFrom c a k := by
  have := hd.dirFrom_mono a (Nat.zero_le k); simpa [dirFrom] using this

/-- The angle `δ j` between `c j` and the side leaving it is in `(0, π)`. -/
theorem delta_mem (j : ℕ) : 0 < arg (pside c j / c j) ∧ arg (pside c j / c j) < π := by
  apply arg_mem_of_im_pos
  have h := hd.inside j
  rw [orient_zero] at h
  have hn := Complex.normSq_pos.2 (hd.c_ne j)
  have e : (pside c j / c j).im = cross (c j) (c (j + 1)) / Complex.normSq (c j) := by
    rw [Complex.div_im]; simp only [cross, pside, Complex.sub_re, Complex.sub_im]; field_simp; ring
  rw [e]; exact div_pos h hn

/-- The exact turn identity: `turnAt c j = δ (j+1) + arg (c (j+1) / c j) − δ j`. -/
theorem turnAt_eq (j : ℕ) :
    turnAt c j = arg (pside c (j + 1) / c (j + 1)) + arg (c (j + 1) / c j) - arg (pside c j / c j) := by
  have hp0 := hd.pside_ne j
  have hp1 := hd.pside_ne (j + 1)
  have hc0 := hd.c_ne j
  have hc1 := hd.c_ne (j + 1)
  have e : pside c (j + 1) / pside c j = (pside c (j + 1) / c (j + 1)) * (c (j + 1) / c j) * (pside c j / c j)⁻¹ := by
    field_simp
  have hA : (turnAt c j : Real.Angle) =
      ((arg (pside c (j + 1) / c (j + 1)) + arg (c (j + 1) / c j) - arg (pside c j / c j) : ℝ) : Real.Angle) := by
    simp only [turnAt]
    rw [e, arg_mul_coe_angle (mul_ne_zero (div_ne_zero hp1 hc1) (div_ne_zero hc1 hc0))
      (inv_ne_zero (div_ne_zero hp0 hc0)), arg_mul_coe_angle (div_ne_zero hp1 hc1) (div_ne_zero hc1 hc0),
      arg_inv_coe_angle]
    simp only [Real.Angle.coe_sub, Real.Angle.coe_add]; abel
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hA
  have t := hd.turnAt_mem j
  have d1 := hd.delta_mem (j + 1)
  have d0 := hd.delta_mem j
  have a1 := hd.cornerAround.step_mem j
  have hpi := Real.pi_pos
  have hk1 : (k : ℝ) < 1 := by nlinarith
  have hk2 : (-1 : ℝ) < k := by nlinarith
  have hk0 : k = 0 := by
    have : k < 1 := by exact_mod_cast hk1
    have : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0, Int.cast_zero, mul_zero] at hk
  linarith

/-- **The turns of one period sum to `2π`.** -/
theorem turn_sum (a : ℕ) : ∑ i ∈ range n, turnAt c (a + i) = 2 * π := by
  have hδ : ∀ j, arg (pside c (j + n) / c (j + n)) = arg (pside c j / c j) := fun j => by
    simp only [pside, show j + n + 1 = (j + 1) + n by omega, hd.cper]
  rw [sum_congr rfl fun i _ => hd.turnAt_eq (a + i)]
  have e : ∀ i, arg (pside c (a + i + 1) / c (a + i + 1)) + arg (c (a + i + 1) / c (a + i)) -
      arg (pside c (a + i) / c (a + i)) =
      (arg (pside c (a + (i + 1)) / c (a + (i + 1))) - arg (pside c (a + i) / c (a + i))) +
        arg (c (a + i + 1) / c (a + i)) := fun i => by rw [show a + i + 1 = a + (i + 1) by omega]; ring
  rw [sum_congr rfl fun i _ => e i, sum_add_distrib,
    sum_range_sub (fun i => arg (pside c (a + i) / c (a + i))), add_zero, hδ, sub_self, zero_add]
  -- the winding, started at `a`
  have hw := hd.cornerAround.wind
  have hper : ∀ k, arg (c (k + n + 1) / c (k + n)) = arg (c (k + 1) / c k) := fun k => by
    rw [show k + n + 1 = (k + 1) + n by omega, hd.cper, hd.cper]
  have hs := sum_range_add_period (f := fun k => arg (c (k + 1) / c k)) hper a
  have hs2 : ∑ j ∈ range (a + n), arg (c (j + 1) / c j) =
      ∑ j ∈ range a, arg (c (j + 1) / c j) + ∑ i ∈ range n, arg (c (a + i + 1) / c (a + i)) := by
    rw [sum_range_add]
  rw [hs2, hw] at hs
  linarith

theorem dirFrom_period (a : ℕ) : dirFrom c a n = 2 * π := hd.turn_sum a

theorem dirFrom_le (a : ℕ) {k : ℕ} (hk : k ≤ n) : dirFrom c a k ≤ 2 * π :=
  hd.dirFrom_period a ▸ hd.dirFrom_mono a hk

/-- **Every side is the first one, scaled and turned by its direction.** -/
theorem side_dir (a k : ℕ) : pside c (a + k) =
    ((‖pside c (a + k)‖ / ‖pside c a‖ : ℝ) : ℂ) * pside c a * cis (dirFrom c a k) := by
  have hn : ∀ j, ‖pside c j‖ ≠ 0 := fun j => norm_ne_zero_iff.2 (hd.pside_ne j)
  induction k with
  | zero =>
    simp only [add_zero, dirFrom, range_zero, sum_empty, div_self (hn a)]
    rw [show cis 0 = 1 from Complex.ext (by simp [cis]) (by simp [cis])]; push_cast; ring
  | succ k ih =>
    have hk0 : (‖pside c (a + k)‖ : ℂ) ≠ 0 := by exact_mod_cast hn (a + k)
    have ha0 : (‖pside c a‖ : ℂ) ≠ 0 := by exact_mod_cast hn a
    have hr' : pside c (a + (k + 1)) = pside c (a + k) *
        (((‖pside c (a + (k + 1))‖ / ‖pside c (a + k)‖ : ℝ) : ℂ) * cis (turnAt c (a + k))) := by
      have hr := polar (pside c (a + k + 1) / pside c (a + k))
      rw [norm_div] at hr
      simp only [turnAt]
      rw [show a + (k + 1) = a + k + 1 by omega, ← hr]
      field_simp [hd.pside_ne (a + k)]
    rw [dirFrom_succ, cis_add]
    nth_rewrite 1 [hr']
    nth_rewrite 1 [ih]
    push_cast
    field_simp

/-- The polygon read from corner `a`: `c (a + j) − c a = u · ∑_{k<j} ‖side (a+k)‖ cis (dirFrom c a k)`,
`u = side a / ‖side a‖`. -/
theorem frame (a j : ℕ) : c (a + j) - c a =
    pside c a / (‖pside c a‖ : ℂ) * ∑ k ∈ range j, (‖pside c (a + k)‖ : ℂ) * cis (dirFrom c a k) := by
  have hn : (‖pside c a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hd.pside_ne a)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, mul_add, ← ih]
    have h := hd.side_dir a j
    push_cast at h
    have e : c (a + (j + 1)) - c a = (c (a + j) - c a) + pside c (a + j) := by
      simp only [pside]; rw [show a + (j + 1) = a + j + 1 by omega]; ring
    rw [e]
    linear_combination h

/-- The rotated frame: `conj u · (c (a + j) − c a)` has real part `∑ ‖side‖ cos dir` and imaginary part
`∑ ‖side‖ sin dir`. -/
theorem frame_re_im (a j : ℕ) :
    ((starRingEnd ℂ) (pside c a / (‖pside c a‖ : ℂ)) * (c (a + j) - c a)).re =
        ∑ k ∈ range j, ‖pside c (a + k)‖ * Real.cos (dirFrom c a k) ∧
      ((starRingEnd ℂ) (pside c a / (‖pside c a‖ : ℂ)) * (c (a + j) - c a)).im =
        ∑ k ∈ range j, ‖pside c (a + k)‖ * Real.sin (dirFrom c a k) := by
  have hn : ‖pside c a‖ ≠ 0 := norm_ne_zero_iff.2 (hd.pside_ne a)
  have hu : (starRingEnd ℂ) (pside c a / (‖pside c a‖ : ℂ)) * (pside c a / (‖pside c a‖ : ℂ)) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, div_self hn]
    simp
  rw [hd.frame a j, ← mul_assoc, hu, one_mul]
  constructor
  · rw [Complex.re_sum]; refine sum_congr rfl fun k _ => ?_
    simp [cis, Complex.mul_re]
  · rw [Complex.im_sum]; refine sum_congr rfl fun k _ => ?_
    simp [cis, Complex.mul_im]

end SampleData

end

end IdealPrime
