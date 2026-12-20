import Packing.Octahedron.SelectedRootAlgebra
import Mathlib

/-!
# Root count for the cleared quartic (Section 3.2, the Descartes step)

The paper bounds the positive roots of `P(z) = Σ c_j z^j` by two through
Descartes' rule, using `c_4 > 0`, `c_0 ≥ 0`, and (3.2h) `c_3 < 0 → c_2 < 0`.
The formal version avoids Descartes' rule: three distinct positive roots
`z_1 < z_2 < z_3` force, by the divided-difference identities, the
factorization coefficient `q_0 = c_3 + c_4 e_1` with `c_0 = -e_3 q_0`,
`c_3 = q_0 - c_4 e_1`, `c_2 = c_4 e_2 - e_1 q_0` (`e_k` the elementary
symmetric functions of the three roots).  Then `c_0 ≥ 0` gives `q_0 ≤ 0`, so
`c_3 < 0` and `c_2 ≥ 0`, contradicting (3.2h).  Hence the quartic has at most
two distinct positive roots, which is all the upward-crossing argument uses.
-/

namespace Packing.Octahedron

/-- The quartic as a function of its coefficients. -/
def quarticFun (c0 c1 c2 c3 c4 z : ℝ) : ℝ :=
  c4 * z ^ 4 + c3 * z ^ 3 + c2 * z ^ 2 + c1 * z + c0

/-- Second divided difference of the quartic at three distinct points:
`c_2 + c_3 e_1 + c_4 (e_1² - e_2) = 0`. -/
theorem quartic_second_divided_difference (c0 c1 c2 c3 c4 z1 z2 z3 : ℝ)
    (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h23 : z2 ≠ z3)
    (E1 : quarticFun c0 c1 c2 c3 c4 z1 = 0) (E2 : quarticFun c0 c1 c2 c3 c4 z2 = 0)
    (E3 : quarticFun c0 c1 c2 c3 c4 z3 = 0) :
    c2 + c3 * (z1 + z2 + z3) +
      c4 * ((z1 + z2 + z3) ^ 2 - (z1 * z2 + z1 * z3 + z2 * z3)) = 0 := by
  unfold quarticFun at E1 E2 E3
  have hV : (z1 - z2) * (z1 - z3) * (z2 - z3) *
      (c2 + c3 * (z1 + z2 + z3) +
        c4 * ((z1 + z2 + z3) ^ 2 - (z1 * z2 + z1 * z3 + z2 * z3))) = 0 := by
    linear_combination (z2 - z3) * E1 - (z1 - z3) * E2 + (z1 - z2) * E3
  have hne : (z1 - z2) * (z1 - z3) * (z2 - z3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h12) (sub_ne_zero.2 h13)) (sub_ne_zero.2 h23)
  exact (mul_eq_zero.1 hV).resolve_left hne

/-- With `q_0 = c_3 + c_4 e_1`, the constant term is `c_0 = -e_3 q_0`. -/
theorem quartic_constant_term (c0 c1 c2 c3 c4 z1 z2 z3 : ℝ)
    (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h23 : z2 ≠ z3)
    (E1 : quarticFun c0 c1 c2 c3 c4 z1 = 0) (E2 : quarticFun c0 c1 c2 c3 c4 z2 = 0)
    (E3 : quarticFun c0 c1 c2 c3 c4 z3 = 0) :
    c0 = -(z1 * z2 * z3) * (c3 + c4 * (z1 + z2 + z3)) := by
  have hD2 := quartic_second_divided_difference c0 c1 c2 c3 c4 z1 z2 z3 h12 h13 h23 E1 E2 E3
  unfold quarticFun at E1 E2
  have h : (z1 - z2) * (c0 + z1 * z2 * z3 * (c3 + c4 * (z1 + z2 + z3))) = 0 := by
    linear_combination z1 * E2 - z2 * E1 + z1 * z2 * (z1 - z2) * hD2
  have := (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h12)
  linarith

/-- The Descartes step of Section 3.2 in Vieta form: a quartic with `c_4 > 0`,
`c_0 ≥ 0`, and `c_3 < 0 → c_2 < 0` has no three distinct positive roots. -/
theorem quartic_no_three_positive_roots (c0 c1 c2 c3 c4 z1 z2 z3 : ℝ)
    (hc4 : 0 < c4) (hc0 : 0 ≤ c0) (h32 : c3 < 0 → c2 < 0)
    (hz1 : 0 < z1) (h12 : z1 < z2) (h23 : z2 < z3)
    (E1 : quarticFun c0 c1 c2 c3 c4 z1 = 0) (E2 : quarticFun c0 c1 c2 c3 c4 z2 = 0)
    (E3 : quarticFun c0 c1 c2 c3 c4 z3 = 0) : False := by
  have hz2 : 0 < z2 := by linarith
  have hz3 : 0 < z3 := by linarith
  have hD2 := quartic_second_divided_difference c0 c1 c2 c3 c4 z1 z2 z3 h12.ne
    (by linarith) h23.ne E1 E2 E3
  have hc0' := quartic_constant_term c0 c1 c2 c3 c4 z1 z2 z3 h12.ne (by linarith) h23.ne E1 E2 E3
  set q0 := c3 + c4 * (z1 + z2 + z3) with hq0
  have he3 : 0 < z1 * z2 * z3 := by positivity
  have hq0le : q0 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have : c0 < 0 := by rw [hc0']; nlinarith
    linarith
  have hc3 : c3 < 0 := by
    have : 0 < c4 * (z1 + z2 + z3) := by positivity
    linarith
  have hc2 : 0 ≤ c2 := by
    have he2 : 0 < z1 * z2 + z1 * z3 + z2 * z3 := by positivity
    have he1 : 0 < z1 + z2 + z3 := by positivity
    have hc2eq : c2 = c4 * (z1 * z2 + z1 * z3 + z2 * z3) - (z1 + z2 + z3) * q0 := by
      rw [hq0]; linarith
    rw [hc2eq]
    have : 0 ≤ -(z1 + z2 + z3) * q0 := by nlinarith
    nlinarith
  exact absurd (h32 hc3) (not_lt.2 hc2)

/-! ## Upward crossings

A root with positive derivative is an upward crossing: the quartic is
positive just to its right and negative just to its left.  Two upward
crossings `z_1 < z_2` therefore enclose a third root, so the Vieta bound
leaves at most one upward crossing among the positive roots. -/

/-- The divided-difference cofactor `(P(z) - P(z₁))/(z - z₁)`. -/
def quarticSlope (c1 c2 c3 c4 z z1 : ℝ) : ℝ :=
  c4 * (z ^ 3 + z ^ 2 * z1 + z * z1 ^ 2 + z1 ^ 3) + c3 * (z ^ 2 + z * z1 + z1 ^ 2) +
    c2 * (z + z1) + c1

/-- `P'(z) = 4c₄z³ + 3c₃z² + 2c₂z + c₁`. -/
def quarticDeriv (c1 c2 c3 c4 z : ℝ) : ℝ := 4 * c4 * z ^ 3 + 3 * c3 * z ^ 2 + 2 * c2 * z + c1

theorem quarticFun_sub (c0 c1 c2 c3 c4 z z1 : ℝ) :
    quarticFun c0 c1 c2 c3 c4 z - quarticFun c0 c1 c2 c3 c4 z1 =
      (z - z1) * quarticSlope c1 c2 c3 c4 z z1 := by
  unfold quarticFun quarticSlope; ring

theorem quarticSlope_self (c1 c2 c3 c4 z : ℝ) :
    quarticSlope c1 c2 c3 c4 z z = quarticDeriv c1 c2 c3 c4 z := by
  unfold quarticSlope quarticDeriv; ring

theorem continuous_quarticSlope (c1 c2 c3 c4 z1 : ℝ) :
    Continuous fun z => quarticSlope c1 c2 c3 c4 z z1 := by
  unfold quarticSlope; fun_prop

theorem continuous_quarticFun (c0 c1 c2 c3 c4 : ℝ) :
    Continuous (quarticFun c0 c1 c2 c3 c4) := by
  unfold quarticFun; fun_prop

theorem hasDerivAt_quarticFun (c0 c1 c2 c3 c4 z : ℝ) :
    HasDerivAt (quarticFun c0 c1 c2 c3 c4) (quarticDeriv c1 c2 c3 c4 z) z := by
  have h4 := (hasDerivAt_pow 4 z).const_mul c4
  have h3 := (hasDerivAt_pow 3 z).const_mul c3
  have h2 := (hasDerivAt_pow 2 z).const_mul c2
  have h1 := (hasDerivAt_id' z).const_mul c1
  have h := (((h4.add h3).add h2).add h1).add_const c0
  refine h.congr_deriv ?_
  norm_num [quarticDeriv]
  ring

/-- Positive just right of an upward crossing, before `b`. -/
theorem quartic_pos_right_of_root (c0 c1 c2 c3 c4 z1 b : ℝ) (hz : z1 < b)
    (E1 : quarticFun c0 c1 c2 c3 c4 z1 = 0) (hd : 0 < quarticDeriv c1 c2 c3 c4 z1) :
    ∃ a, z1 < a ∧ a < b ∧ 0 < quarticFun c0 c1 c2 c3 c4 a := by
  have hcont := (continuous_quarticSlope c1 c2 c3 c4 z1).continuousAt (x := z1)
  have hpos : 0 < quarticSlope c1 c2 c3 c4 z1 z1 := by rw [quarticSlope_self]; exact hd
  have hev : ∀ᶠ z in nhds z1, 0 < quarticSlope c1 c2 c3 c4 z z1 :=
    hcont.eventually (lt_mem_nhds hpos)
  rcases Metric.eventually_nhds_iff.1 hev with ⟨ε, hε, hball⟩
  set m := min (ε / 2) ((b - z1) / 2) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hmε : m ≤ ε / 2 := min_le_left _ _
  have hmb : m ≤ (b - z1) / 2 := min_le_right _ _
  refine ⟨z1 + m, by linarith, by linarith, ?_⟩
  have hdist : dist (z1 + m) z1 < ε := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  have hs := hball hdist
  have hsub := quarticFun_sub c0 c1 c2 c3 c4 (z1 + m) z1
  rw [E1, sub_zero] at hsub
  rw [hsub]
  exact mul_pos (by linarith) hs

/-- Negative just left of an upward crossing, after `a`. -/
theorem quartic_neg_left_of_root (c0 c1 c2 c3 c4 z2 a : ℝ) (hz : a < z2)
    (E2 : quarticFun c0 c1 c2 c3 c4 z2 = 0) (hd : 0 < quarticDeriv c1 c2 c3 c4 z2) :
    ∃ b, a < b ∧ b < z2 ∧ quarticFun c0 c1 c2 c3 c4 b < 0 := by
  have hcont := (continuous_quarticSlope c1 c2 c3 c4 z2).continuousAt (x := z2)
  have hpos : 0 < quarticSlope c1 c2 c3 c4 z2 z2 := by rw [quarticSlope_self]; exact hd
  have hev : ∀ᶠ z in nhds z2, 0 < quarticSlope c1 c2 c3 c4 z z2 :=
    hcont.eventually (lt_mem_nhds hpos)
  rcases Metric.eventually_nhds_iff.1 hev with ⟨ε, hε, hball⟩
  set m := min (ε / 2) ((z2 - a) / 2) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  have hmε : m ≤ ε / 2 := min_le_left _ _
  have hma : m ≤ (z2 - a) / 2 := min_le_right _ _
  refine ⟨z2 - m, by linarith, by linarith, ?_⟩
  have hdist : dist (z2 - m) z2 < ε := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
  have hs := hball hdist
  have hsub := quarticFun_sub c0 c1 c2 c3 c4 (z2 - m) z2
  rw [E2, sub_zero] at hsub
  rw [hsub]
  exact mul_neg_of_neg_of_pos (by linarith) hs

/-- Two upward crossings enclose a third root. -/
theorem quartic_root_between (c0 c1 c2 c3 c4 z1 z2 : ℝ) (h12 : z1 < z2)
    (E1 : quarticFun c0 c1 c2 c3 c4 z1 = 0) (E2 : quarticFun c0 c1 c2 c3 c4 z2 = 0)
    (hd1 : 0 < quarticDeriv c1 c2 c3 c4 z1) (hd2 : 0 < quarticDeriv c1 c2 c3 c4 z2) :
    ∃ z3, z1 < z3 ∧ z3 < z2 ∧ quarticFun c0 c1 c2 c3 c4 z3 = 0 := by
  obtain ⟨a, ha1, ha2, hpa⟩ := quartic_pos_right_of_root c0 c1 c2 c3 c4 z1 z2 h12 E1 hd1
  obtain ⟨b, hb1, hb2, hnb⟩ := quartic_neg_left_of_root c0 c1 c2 c3 c4 z2 a ha2 E2 hd2
  have hcont : ContinuousOn (quarticFun c0 c1 c2 c3 c4) (Set.Icc a b) :=
    (continuous_quarticFun c0 c1 c2 c3 c4).continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (quarticFun c0 c1 c2 c3 c4 b) (quarticFun c0 c1 c2 c3 c4 a) :=
    ⟨hnb.le, hpa.le⟩
  obtain ⟨z3, hz3, hz3'⟩ := intermediate_value_Icc' hb1.le hcont h0
  exact ⟨z3, by linarith [hz3.1], by linarith [hz3.2], hz3'⟩

/-- Section 3.2: a positive-leading quartic satisfying (3.2h) has at most one
positive upward crossing. -/
theorem quartic_at_most_one_upward_crossing (c0 c1 c2 c3 c4 z1 z2 : ℝ)
    (hc4 : 0 < c4) (hc0 : 0 ≤ c0) (h32 : c3 < 0 → c2 < 0)
    (hz1 : 0 < z1) (h12 : z1 < z2)
    (E1 : quarticFun c0 c1 c2 c3 c4 z1 = 0) (E2 : quarticFun c0 c1 c2 c3 c4 z2 = 0)
    (hd1 : 0 < quarticDeriv c1 c2 c3 c4 z1) (hd2 : 0 < quarticDeriv c1 c2 c3 c4 z2) : False := by
  obtain ⟨z3, h13, h32', E3⟩ := quartic_root_between c0 c1 c2 c3 c4 z1 z2 h12 E1 E2 hd1 hd2
  exact quartic_no_three_positive_roots c0 c1 c2 c3 c4 z1 z3 z2 hc4 hc0 h32 hz1 h13 h32' E1 E3 E2

/-! ## The chart function `f` has at most one admitted root

`P(z) = z(A+Bz)(C+Dz) f(z)` with the coefficients of `PChart_expand`.  At a
root of `f` the quartic derivative is the positive cofactor times `f'`, so an
admitted root (`f' > 0`, Section 3.2) is an upward crossing of `P`; with
`c_4 = αBD > 0`, `c_0 = v_0 AC ≥ 0`, and (3.2h), there is at most one. -/

/-- `P` as `quarticFun` with the coefficients of `PChart_expand`. -/
theorem PChart_eq_quarticFun (α b0 u0 v0 w0 A B C D z : ℝ) :
    PChart α b0 u0 v0 w0 A B C D z =
      quarticFun (v0 * (A * C)) (b0 * (A * C) + u0 * C + v0 * (A * D + B * C) - w0 * A)
        (α * (A * C) + b0 * (A * D + B * C) + u0 * D + v0 * (B * D) - w0 * B)
        (α * (A * D + B * C) + b0 * (B * D)) (α * B * D) z := by
  rw [PChart_expand]; unfold quarticFun; ring

/-- The quartic derivative through the product rule:
`P' = (z(A+Bz)(C+Dz))' f + z(A+Bz)(C+Dz) f'`. -/
theorem PChart_deriv_identity (α b0 u0 v0 w0 A B C D z : ℝ) (hz : z ≠ 0)
    (hAB : A + B * z ≠ 0) (hCD : C + D * z ≠ 0) :
    quarticDeriv (b0 * (A * C) + u0 * C + v0 * (A * D + B * C) - w0 * A)
        (α * (A * C) + b0 * (A * D + B * C) + u0 * D + v0 * (B * D) - w0 * B)
        (α * (A * D + B * C) + b0 * (B * D)) (α * B * D) z =
      ((A + B * z) * (C + D * z) + z * B * (C + D * z) + z * (A + B * z) * D) *
          fChart α b0 u0 v0 w0 A B C D z +
        z * (A + B * z) * (C + D * z) * fChartDeriv α u0 v0 w0 A B C D z := by
  unfold quarticDeriv fChart fChartDeriv
  field_simp
  ring

/-- Section 3.2: two admitted roots `0 < z_1 < z_2` of `f` (roots with
`f' > 0`) are impossible under `α, A, B, C, D > 0`, `v_0, w_0 ≥ 0`, and the
metric consequences of (3.2h). -/
theorem fChart_at_most_one_admitted_root (α b0 u0 v0 w0 A B C D z1 z2 : ℝ)
    (hα : 0 < α) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hv0 : 0 ≤ v0) (hw0 : 0 ≤ w0)
    (hu : u0 * D < α * A ^ 2 * D / B) (hv : v0 * (B * D) < α * (A * C))
    (hz1 : 0 < z1) (h12 : z1 < z2)
    (f1 : fChart α b0 u0 v0 w0 A B C D z1 = 0) (f2 : fChart α b0 u0 v0 w0 A B C D z2 = 0)
    (d1 : 0 < fChartDeriv α u0 v0 w0 A B C D z1)
    (d2 : 0 < fChartDeriv α u0 v0 w0 A B C D z2) : False := by
  have hz2 : 0 < z2 := by linarith
  have hAB1 : A + B * z1 ≠ 0 := by positivity
  have hCD1 : C + D * z1 ≠ 0 := by positivity
  have hAB2 : A + B * z2 ≠ 0 := by positivity
  have hCD2 : C + D * z2 ≠ 0 := by positivity
  -- roots of the quartic
  have E1 : quarticFun (v0 * (A * C)) (b0 * (A * C) + u0 * C + v0 * (A * D + B * C) - w0 * A)
      (α * (A * C) + b0 * (A * D + B * C) + u0 * D + v0 * (B * D) - w0 * B)
      (α * (A * D + B * C) + b0 * (B * D)) (α * B * D) z1 = 0 := by
    rw [← PChart_eq_quarticFun, PChart_eq_mul_fChart _ _ _ _ _ _ _ _ _ _ hz1.ne' hAB1 hCD1, f1]
    ring
  have E2 : quarticFun (v0 * (A * C)) (b0 * (A * C) + u0 * C + v0 * (A * D + B * C) - w0 * A)
      (α * (A * C) + b0 * (A * D + B * C) + u0 * D + v0 * (B * D) - w0 * B)
      (α * (A * D + B * C) + b0 * (B * D)) (α * B * D) z2 = 0 := by
    rw [← PChart_eq_quarticFun, PChart_eq_mul_fChart _ _ _ _ _ _ _ _ _ _ hz2.ne' hAB2 hCD2, f2]
    ring
  -- upward crossings
  have hd1 : 0 < quarticDeriv (b0 * (A * C) + u0 * C + v0 * (A * D + B * C) - w0 * A)
      (α * (A * C) + b0 * (A * D + B * C) + u0 * D + v0 * (B * D) - w0 * B)
      (α * (A * D + B * C) + b0 * (B * D)) (α * B * D) z1 := by
    rw [PChart_deriv_identity _ _ _ _ _ _ _ _ _ _ hz1.ne' hAB1 hCD1, f1, mul_zero, zero_add]
    have : 0 < z1 * (A + B * z1) * (C + D * z1) := by positivity
    positivity
  have hd2 : 0 < quarticDeriv (b0 * (A * C) + u0 * C + v0 * (A * D + B * C) - w0 * A)
      (α * (A * C) + b0 * (A * D + B * C) + u0 * D + v0 * (B * D) - w0 * B)
      (α * (A * D + B * C) + b0 * (B * D)) (α * B * D) z2 := by
    rw [PChart_deriv_identity _ _ _ _ _ _ _ _ _ _ hz2.ne' hAB2 hCD2, f2, mul_zero, zero_add]
    have : 0 < z2 * (A + B * z2) * (C + D * z2) := by positivity
    positivity
  -- the coefficient conditions
  have hc4 : 0 < α * B * D := by positivity
  have hc0 : 0 ≤ v0 * (A * C) := by positivity
  have h32 : α * (A * D + B * C) + b0 * (B * D) < 0 →
      α * (A * C) + b0 * (A * D + B * C) + u0 * D + v0 * (B * D) - w0 * B < 0 := by
    intro hc3
    have hcomb := chart_c2_neg α b0 u0 v0 w0 A B C D hα hB hC hD hw0 hu hv
    have hr : 0 < (A * D + B * C) / (B * D) := by positivity
    have : (A * D + B * C) / (B * D) * (α * (A * D + B * C) + b0 * (B * D)) < 0 :=
      mul_neg_of_pos_of_neg hr hc3
    linarith
  exact quartic_at_most_one_upward_crossing _ _ _ _ _ z1 z2 hc4 hc0 h32 hz1 h12 E1 E2 hd1 hd2

end Packing.Octahedron
