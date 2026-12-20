import FixedSep.Bieber

/-!
# Validation tests for Bieberbach, Koebe and the nonvanishing derivative

Lean controls 1–4 of §3 of the G1 spec
`notes/g1-specs/2026-10-18-fixedsep-bieber.md` (APPROVE WITH FIXES; the fixes in its §7),
for `FixedSep/Bieber.lean`: the Koebe function `z/(1 − z)²` is in the class, attains Bieberbach's bound and omits
`−1/4`, so the hypotheses are satisfiable and `1/4` is sharp; `z + 3z²` (Bieberbach), `(e^{8z} − 1)/8` (Koebe) and `z²`
(the nonvanishing derivative) show that injectivity cannot be dropped. The numerical checks are
`notes/g1-specs/checks/bieber_spec_check_v2.py`, with the control for the hypothesis `h′(0) = 0` of the second-order
Schwarz lemma (§7, fix 2).
-/

section BieberTests

set_option autoImplicit false

open Complex Metric Set Filter Topology

namespace FixedSep.BieberTests

open FixedSep.Bieber

/-! ## 1. Equality: the Koebe function `z/(1 − z)²` -/

/-- The Koebe function. -/
noncomputable def koebeFn (z : ℂ) : ℂ := z / (1 - z) ^ 2

theorem one_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : 1 - z ≠ 0 := by
  intro h
  have h1 : z = 1 := by linear_combination -h
  rw [h1, mem_ball_zero_iff, norm_one] at hz
  exact lt_irrefl _ hz

theorem koebeFn_differentiableOn : DifferentiableOn ℂ koebeFn (ball 0 1) := by
  intro z hz
  have h := (hasDerivAt_id' (x := z)).div
    (((hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id' (x := z))).pow 2)
    (pow_ne_zero 2 (one_sub_ne_zero_of_mem_ball hz))
  exact h.differentiableAt.differentiableWithinAt

theorem koebeFn_injOn : InjOn koebeFn (ball 0 1) := by
  intro a ha b hb hab
  have ha1 := one_sub_ne_zero_of_mem_ball ha
  have hb1 := one_sub_ne_zero_of_mem_ball hb
  have h : a / (1 - a) ^ 2 = b / (1 - b) ^ 2 := hab
  rw [div_eq_div_iff (pow_ne_zero 2 ha1) (pow_ne_zero 2 hb1)] at h
  have e : (a - b) * (1 - a * b) = 0 := by linear_combination h
  have hab1 : 1 - a * b ≠ 0 := by
    intro h'
    have h2 : ‖a * b‖ = 1 := by rw [show a * b = 1 by linear_combination -h', norm_one]
    rw [mem_ball_zero_iff] at ha hb
    rw [norm_mul] at h2
    nlinarith [norm_nonneg a, norm_nonneg b]
  rcases mul_eq_zero.1 e with e | e
  · exact sub_eq_zero.1 e
  · exact absurd e hab1

theorem koebeFn_zero : koebeFn 0 = 0 := by simp [koebeFn]

theorem koebeFn_hasDerivAt_zero : HasDerivAt koebeFn 1 0 := by
  have h := (hasDerivAt_id' (x := (0:ℂ))).div
    (((hasDerivAt_const (0:ℂ) (1:ℂ)).sub (hasDerivAt_id' (x := (0:ℂ)))).pow 2) (by norm_num)
  convert h using 1
  norm_num

theorem koebeFn_deriv_zero : deriv koebeFn 0 = 1 := koebeFn_hasDerivAt_zero.deriv

theorem dslope_koebeFn : dslope koebeFn 0 = fun z => ((1 - z) ^ 2)⁻¹ := by
  funext z
  by_cases hz : z = 0
  · rw [hz, dslope_same, koebeFn_deriv_zero]
    norm_num
  · rw [dslope_of_ne _ hz, slope_def_field, koebeFn_zero, sub_zero, sub_zero]
    simp only [koebeFn]
    rw [div_div, mul_comm ((1 - z) ^ 2) z, ← div_div, div_self hz, one_div]

theorem koebeFn_iteratedDeriv_two : iteratedDeriv 2 koebeFn 0 = 4 := by
  rw [iteratedDeriv_two_eq koebeFn_differentiableOn, dslope_koebeFn]
  have h : HasDerivAt (fun z : ℂ => ((1 - z) ^ 2)⁻¹) 2 0 := by
    have h' := (((hasDerivAt_const (0:ℂ) (1:ℂ)).sub (hasDerivAt_id' (x := (0:ℂ)))).pow 2).inv
      (by norm_num)
    convert h' using 1
    norm_num
  rw [h.deriv]
  norm_num

/-- Bieberbach's inequality is an equality for the Koebe function. -/
theorem koebeFn_bieberbach_eq : ‖iteratedDeriv 2 koebeFn 0 / 2‖ = 2 := by
  rw [koebeFn_iteratedDeriv_two]
  norm_num

/-- Koebe's theorem applies to the Koebe function. -/
theorem koebeFn_covers : ball (0:ℂ) (1/4) ⊆ koebeFn '' ball 0 1 :=
  koebe_quarter koebeFn_differentiableOn koebeFn_injOn koebeFn_zero koebeFn_deriv_zero

theorem koebeFn_ne_neg_quarter {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : koebeFn z ≠ -1/4 := by
  intro h
  have h1 := one_sub_ne_zero_of_mem_ball hz
  have h' : z / (1 - z) ^ 2 = -1/4 := h
  rw [div_eq_iff (pow_ne_zero 2 h1)] at h'
  have e : (z + 1) ^ 2 = 0 := by linear_combination 4 * h'
  have e1 : z + 1 = 0 := (pow_eq_zero_iff two_ne_zero).1 e
  have hz1 : z = -1 := by linear_combination e1
  rw [hz1, mem_ball_zero_iff, norm_neg, norm_one] at hz
  exact lt_irrefl _ hz

/-- The radius `1/4` cannot be enlarged. -/
theorem not_ball_subset_koebeFn {ρ : ℝ} (hρ : 1/4 < ρ) : ¬ ball (0:ℂ) ρ ⊆ koebeFn '' ball 0 1 := by
  intro h
  have hm : (-1/4 : ℂ) ∈ ball (0:ℂ) ρ := by
    rw [mem_ball_zero_iff]
    have e : ‖(-1/4 : ℂ)‖ = 1/4 := by
      rw [norm_div, norm_neg, norm_one]
      norm_num
    rw [e]
    exact hρ
  obtain ⟨z, hz, hzk⟩ := h hm
  exact koebeFn_ne_neg_quarter hz hzk

/-! ## 2. Bieberbach needs injectivity: `z + 3z²` -/

theorem quad_normalized : (fun z : ℂ => z + 3 * z * z) 0 = 0 ∧
    deriv (fun z : ℂ => z + 3 * z * z) 0 = 1 := by
  refine ⟨by simp, ?_⟩
  have h : HasDerivAt (fun z : ℂ => z + 3 * z * z) (1 + (3 * 1 * 0 + 3 * 0 * 1)) 0 :=
    (hasDerivAt_id' (x := (0:ℂ))).add
      (((hasDerivAt_id' (x := (0:ℂ))).const_mul 3).mul (hasDerivAt_id' (x := (0:ℂ))))
  rw [h.deriv]
  ring

theorem quad_iteratedDeriv_two : iteratedDeriv 2 (fun z : ℂ => z + 3 * z * z) 0 = 6 := by
  rw [iteratedDeriv_two]
  have hd : deriv (fun z : ℂ => z + 3 * z * z) = fun z => 1 + 6 * z := by
    funext z
    have h : HasDerivAt (fun z : ℂ => z + 3 * z * z) (1 + (3 * 1 * z + 3 * z * 1)) z :=
      (hasDerivAt_id' (x := z)).add
        (((hasDerivAt_id' (x := z)).const_mul 3).mul (hasDerivAt_id' (x := z)))
    rw [h.deriv]
    ring
  rw [hd]
  have h : HasDerivAt (fun z : ℂ => 1 + 6 * z) (0 + 6 * 1) 0 :=
    (hasDerivAt_const (0:ℂ) (1:ℂ)).add ((hasDerivAt_id' (x := (0:ℂ))).const_mul 6)
  rw [h.deriv]
  ring

theorem quad_bieberbach_fails : 2 < ‖iteratedDeriv 2 (fun z : ℂ => z + 3 * z * z) 0 / 2‖ := by
  rw [quad_iteratedDeriv_two]
  norm_num

theorem quad_not_injOn : ¬ InjOn (fun z : ℂ => z + 3 * z * z) (ball 0 1) := by
  intro h
  have h1 : (-1/3 : ℂ) ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_neg, norm_one]
    norm_num
  have h2 := h h1 (mem_ball_self one_pos) (by norm_num)
  norm_num at h2

/-! ## 3. Koebe needs injectivity: `(e^{8z} − 1)/8` -/

theorem expc_normalized : (fun z : ℂ => (exp (8 * z) - 1) / 8) 0 = 0 ∧
    deriv (fun z : ℂ => (exp (8 * z) - 1) / 8) 0 = 1 := by
  refine ⟨by simp, ?_⟩
  have h := ((((hasDerivAt_id' (x := (0:ℂ))).const_mul 8).cexp).sub_const 1).div_const 8
  rw [h.deriv]
  simp

theorem expc_not_injOn : ¬ InjOn (fun z : ℂ => (exp (8 * z) - 1) / 8) (ball 0 1) := by
  intro h
  have hpi : 0 < Real.pi / 4 := by positivity
  have hm : ((Real.pi / 4 : ℝ) : ℂ) * I ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpi]
    linarith [Real.pi_lt_four]
  have he : (fun z : ℂ => (exp (8 * z) - 1) / 8) (((Real.pi / 4 : ℝ) : ℂ) * I) =
      (fun z : ℂ => (exp (8 * z) - 1) / 8) 0 := by
    simp only
    rw [show (8:ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * I) = 2 * Real.pi * I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
    simp
  have h0 := h hm (mem_ball_self one_pos) he
  rcases mul_eq_zero.1 h0 with h1 | h1
  · have h2 : Real.pi / 4 = 0 := by exact_mod_cast h1
    linarith
  · exact Complex.I_ne_zero h1

theorem expc_ne (z : ℂ) : (fun z : ℂ => (exp (8 * z) - 1) / 8) z ≠ -1/8 := by
  intro h
  simp only at h
  have h1 : exp (8 * z) = 0 := by linear_combination 8 * h
  exact exp_ne_zero _ h1

/-- Without injectivity, the image need not contain `ball 0 (1/4)`. -/
theorem expc_not_covers : ¬ ball (0:ℂ) (1/4) ⊆ (fun z : ℂ => (exp (8 * z) - 1) / 8) '' ball 0 1 := by
  intro h
  have hm : (-1/8 : ℂ) ∈ ball (0:ℂ) (1/4) := by
    rw [mem_ball_zero_iff, norm_div, norm_neg, norm_one]
    norm_num
  obtain ⟨z, -, hz⟩ := h hm
  exact expc_ne z hz

/-! ## 4. A nonvanishing derivative needs injectivity: `z²` -/

theorem square_deriv_zero : deriv (fun z : ℂ => z ^ 2) 0 = 0 := by
  rw [(hasDerivAt_pow 2 (0:ℂ)).deriv]
  simp

theorem square_not_injOn : ¬ InjOn (fun z : ℂ => z ^ 2) (ball 0 1) := by
  intro h
  have h1 : (1/2 : ℂ) ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_one]
    norm_num
  have h2 : (-1/2 : ℂ) ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_neg, norm_one]
    norm_num
  have h3 := h h1 h2 (by norm_num)
  norm_num at h3

end FixedSep.BieberTests

end BieberTests
