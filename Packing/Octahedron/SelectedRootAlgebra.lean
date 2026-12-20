import Packing.Octahedron.CompletionAlgebra
import Mathlib

/-!
# Selected-root algebra

Pure algebra behind the root selection of Sections 3.2 and 6.3.

* The distinct-midpoint chart (3.2g)–(3.2i): with `z = 4y_3 - 1`,
  `A = (p_1+p_3)/g_1`, `B = g_2/g_1`, `C = A+1`, `D = B+1`,
  `α = g_2(p_3-p_1)/4`, the cleared quartic `P(z) = z(A+Bz)(C+Dz) f(z)` has
  the displayed coefficients, the combination (3.2h)
  `c_2 - (r_1/r_2) c_3 = α(r_0 - r_1²/r_2) + u_0 D + v_0 BD - w_0 B`, and
  the derivative identity
  `4 g_1 f'(z) = g_2(g_1² - a_1²) + g_1(g_2² - a_3²) + (g_1+g_2) a_2²`
  with the lower bound `g_2 (g_1 - a_1 - a_2)(g_1 + a_1 - a_2)`.
* The intrinsic tied-high separation (6.3): a quadratic with positive
  leading coefficient and a negative value at `w_0` has a simple root above
  `w_0` with positive derivative; applied to `Q` with `Q(w_0) = (S-T) C(r)`.
* `C(r) < 0` from `E_x(h²) < 0 ≤ E_x(h_c²)` through (6.6a).
-/

namespace Packing.Octahedron

noncomputable section

/-! ## The distinct-midpoint chart -/

/-- The rational function `f(z)` of (3.2g). -/
def fChart (α b0 u0 v0 w0 A B C D z : ℝ) : ℝ :=
  α * z + b0 + u0 / (A + B * z) + v0 / z - w0 / (C + D * z)

/-- The cleared quartic `P(z) = z(A+Bz)(C+Dz) f(z)` in polynomial form. -/
def PChart (α b0 u0 v0 w0 A B C D z : ℝ) : ℝ :=
  (α * z + b0) * (z * (A + B * z) * (C + D * z)) + u0 * (z * (C + D * z)) +
    v0 * ((A + B * z) * (C + D * z)) - w0 * (z * (A + B * z))

theorem PChart_eq_mul_fChart (α b0 u0 v0 w0 A B C D z : ℝ) (hz : z ≠ 0)
    (hAB : A + B * z ≠ 0) (hCD : C + D * z ≠ 0) :
    PChart α b0 u0 v0 w0 A B C D z = z * (A + B * z) * (C + D * z) * fChart α b0 u0 v0 w0 A B C D z := by
  unfold PChart fChart
  generalize hu : A + B * z = u at hAB ⊢
  generalize hv : C + D * z = v at hCD ⊢
  field_simp

/-- The coefficients `c_4, …, c_0` of `P`. -/
theorem PChart_expand (α b0 u0 v0 w0 A B C D z : ℝ) :
    PChart α b0 u0 v0 w0 A B C D z =
      α * B * D * z ^ 4 + (α * (A * D + B * C) + b0 * (B * D)) * z ^ 3 +
      (α * (A * C) + b0 * (A * D + B * C) + u0 * D + v0 * (B * D) - w0 * B) * z ^ 2 +
      (b0 * (A * C) + u0 * C + v0 * (A * D + B * C) - w0 * A) * z + v0 * (A * C) := by
  unfold PChart; ring

/-- (3.2h): the combination `c_2 - (r_1/r_2) c_3`. -/
theorem chart_c2_combination (α b0 u0 v0 w0 A B C D : ℝ) (hB : B ≠ 0) (hD : D ≠ 0) :
    (α * (A * C) + b0 * (A * D + B * C) + u0 * D + v0 * (B * D) - w0 * B) -
      (A * D + B * C) / (B * D) * (α * (A * D + B * C) + b0 * (B * D)) =
      α * (A * C - (A * D + B * C) ^ 2 / (B * D)) + u0 * D + v0 * (B * D) - w0 * B := by
  field_simp
  ring

/-- The identity `r_0 - r_1²/r_2 + A²D/B + AC = -BC²/D`. -/
theorem chart_r_identity (A B C D : ℝ) (hB : B ≠ 0) (hD : D ≠ 0) :
    A * C - (A * D + B * C) ^ 2 / (B * D) + A ^ 2 * D / B + A * C = -(B * C ^ 2 / D) := by
  field_simp
  ring

/-- (3.2h) conclusion: with `α, B, C, D > 0` and the two consequences
`u_0 D < α A² D / B`, `v_0 B D < α A C` of the metric inequalities,
`c_2 - (r_1/r_2) c_3 < 0`, so `c_3 < 0` forces `c_2 < 0`. -/
theorem chart_c2_neg (α b0 u0 v0 w0 A B C D : ℝ) (hα : 0 < α) (hB : 0 < B) (hC : 0 < C)
    (hD : 0 < D) (hw0 : 0 ≤ w0) (hu : u0 * D < α * A ^ 2 * D / B) (hv : v0 * (B * D) < α * (A * C)) :
    (α * (A * C) + b0 * (A * D + B * C) + u0 * D + v0 * (B * D) - w0 * B) -
      (A * D + B * C) / (B * D) * (α * (A * D + B * C) + b0 * (B * D)) < 0 := by
  rw [chart_c2_combination α b0 u0 v0 w0 A B C D hB.ne' hD.ne']
  have hid := chart_r_identity A B C D hB.ne' hD.ne'
  have h1 : α * (A * C - (A * D + B * C) ^ 2 / (B * D)) =
      -(α * (B * C ^ 2 / D)) - α * (A ^ 2 * D / B) - α * (A * C) := by
    have : A * C - (A * D + B * C) ^ 2 / (B * D) = -(B * C ^ 2 / D) - A ^ 2 * D / B - A * C := by
      linarith [hid]
    rw [this]; ring
  rw [h1]
  have h2 : 0 < α * (B * C ^ 2 / D) := by positivity
  have h3 : u0 * D < α * (A ^ 2 * D / B) := by
    calc u0 * D < α * A ^ 2 * D / B := hu
      _ = α * (A ^ 2 * D / B) := by ring
  nlinarith [mul_nonneg hw0 hB.le]

/-- The derivative of `f`: `f'(z) = α - u_0 B/(A+Bz)² - v_0/z² + w_0 D/(C+Dz)²`. -/
def fChartDeriv (α u0 v0 w0 A B C D z : ℝ) : ℝ :=
  α - u0 * B / (A + B * z) ^ 2 - v0 / z ^ 2 + w0 * D / (C + D * z) ^ 2

theorem hasDerivAt_fChart (α b0 u0 v0 w0 A B C D z : ℝ) (hz : z ≠ 0)
    (hAB : A + B * z ≠ 0) (hCD : C + D * z ≠ 0) :
    HasDerivAt (fun t => fChart α b0 u0 v0 w0 A B C D t)
      (fChartDeriv α u0 v0 w0 A B C D z) z := by
  have h1 : HasDerivAt (fun t => α * t + b0) α z := by
    simpa using ((hasDerivAt_id' z).const_mul α).add_const b0
  have h2 : HasDerivAt (fun t => A + B * t) B z := by
    simpa using ((hasDerivAt_id' z).const_mul B).const_add A
  have h3 : HasDerivAt (fun t => C + D * t) D z := by
    simpa using ((hasDerivAt_id' z).const_mul D).const_add C
  have h4 := (hasDerivAt_const z u0).div h2 hAB
  have h5 := (hasDerivAt_const z v0).div (hasDerivAt_id' z) hz
  have h6 := (hasDerivAt_const z w0).div h3 hCD
  have := ((h1.add h4).add h5).sub h6
  unfold fChart
  refine this.congr_deriv ?_
  unfold fChartDeriv
  field_simp
  ring

/-- The chart constants of (3.2g) in terms of `p_1 < p_2 < p_3`. -/
theorem fChartDeriv_identity (p1 p2 p3 u0 v0 w0 z : ℝ) (hg1 : p2 - p1 ≠ 0) (hz : z ≠ 0) :
    4 * (p2 - p1) * fChartDeriv ((p3 - p2) * (p3 - p1) / 4) u0 v0 w0
        ((p1 + p3) / (p2 - p1)) ((p3 - p2) / (p2 - p1))
        ((p1 + p3) / (p2 - p1) + 1) ((p3 - p2) / (p2 - p1) + 1) z =
      (p3 - p2) * ((p2 - p1) ^ 2 - 4 * u0 / ((p1 + p3) / (p2 - p1) + (p3 - p2) / (p2 - p1) * z) ^ 2) +
      (p2 - p1) * ((p3 - p2) ^ 2 - 4 * v0 / z ^ 2) +
      ((p2 - p1) + (p3 - p2)) *
        (4 * w0 / ((p1 + p3) / (p2 - p1) + 1 + ((p3 - p2) / (p2 - p1) + 1) * z) ^ 2) := by
  unfold fChartDeriv
  field_simp
  ring

/-- The lower bound (3.2i): with half-widths `a_1, a_2, a_3 ≥ 0`, gaps
`g_1, g_2 > 0`, `|a_3 - a_2| ≤ g_2` from (3.2e) and `a_1 + a_2 < g_1` from
(3.2f), the right side is positive. -/
theorem fprime_lower_bound (g1 g2 a1 a2 a3 : ℝ) (hg1 : 0 < g1) (hg2 : 0 < g2) (ha1 : 0 ≤ a1)
    (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (h32 : |a3 - a2| ≤ g2) (h12 : a1 + a2 < g1) :
    0 < g2 * (g1 ^ 2 - a1 ^ 2) + g1 * (g2 ^ 2 - a3 ^ 2) + (g1 + g2) * a2 ^ 2 := by
  have h32' : a3 ≤ g2 + a2 := by
    have := (abs_le.1 h32).2; linarith
  have hkey : g2 * (g1 ^ 2 - a1 ^ 2) + g1 * (g2 ^ 2 - a3 ^ 2) + (g1 + g2) * a2 ^ 2 ≥
      g2 * (g1 - a1 - a2) * (g1 + a1 - a2) := by
    have : g1 * (g2 ^ 2 - a3 ^ 2) ≥ g1 * (g2 ^ 2 - (g2 + a2) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hg1.le
      nlinarith
    nlinarith
  have hpos : 0 < g2 * (g1 - a1 - a2) * (g1 + a1 - a2) := by
    have : 0 < g1 - a1 - a2 := by linarith
    have : 0 < g1 + a1 - a2 := by linarith
    positivity
  linarith

/-! ## A quadratic with a negative value has a simple root above that point -/

/-- If `a > 0` and `a w_0² + b w_0 + c < 0`, then the upper root exceeds `w_0`
and the derivative there is positive. -/
theorem quadratic_root_above (a b c w0 : ℝ) (ha : 0 < a) (hneg : a * w0 ^ 2 + b * w0 + c < 0) :
    ∃ w, w0 < w ∧ a * w ^ 2 + b * w + c = 0 ∧ 0 < 2 * a * w + b := by
  have hdisc : (2 * a * w0 + b) ^ 2 < b ^ 2 - 4 * a * c := by nlinarith
  have hdisc0 : 0 ≤ b ^ 2 - 4 * a * c := by nlinarith [sq_nonneg (2 * a * w0 + b)]
  set s := Real.sqrt (b ^ 2 - 4 * a * c) with hs
  have hss : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hdisc0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hgt : 2 * a * w0 + b < s := by
    by_contra hcon
    push Not at hcon
    have : (2 * a * w0 + b) ^ 2 ≥ s ^ 2 := by
      have h0 : 0 ≤ 2 * a * w0 + b := le_trans hs0 hcon
      nlinarith
    linarith
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by nlinarith [sq_nonneg (2 * a * w0 + b)])
  refine ⟨(-b + s) / (2 * a), ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · field_simp
    nlinarith [hss]
  · field_simp
    linarith

/-- Applied to the two-tie quadratic `Q`: a negative value at the wall
`w_0 = -ST/2` gives a simple root of `Q` strictly above the wall. -/
theorem Qtie_root_above_wall (S T d0 d1 d2 : ℝ) (hneg : Qtie S T d0 d1 d2 (-(S * T) / 2) < 0) :
    ∃ w, -(S * T) / 2 < w ∧ Qtie S T d0 d1 d2 w = 0 ∧
      0 < 2 * 16 * w + (4 * (S ^ 2 + 2 * S * T - T ^ 2) + 4 * (d0 ^ 2 + d1 ^ 2 - 8) + 4 * d2 ^ 2) := by
  have h := quadratic_root_above 16
    (4 * (S ^ 2 + 2 * S * T - T ^ 2) + 4 * (d0 ^ 2 + d1 ^ 2 - 8) + 4 * d2 ^ 2)
    ((d0 ^ 2 + d1 ^ 2 - 8) * (S ^ 2 + 2 * S * T - T ^ 2) + 2 * d2 ^ 2 * S ^ 2)
    (-(S * T) / 2) (by norm_num) (by rw [← Qtie_expand]; exact hneg)
  obtain ⟨w, hw, hroot, hderiv⟩ := h
  exact ⟨w, hw, by rw [Qtie_expand]; exact hroot, hderiv⟩

/-- `Q(w_0) < 0` exactly when `(S - T) C(r) < 0`; for `S > T` this is `C(r) < 0`. -/
theorem Qtie_wall_neg_of_collisionC_neg (S T d0 d1 d2 : ℝ) (hST : T < S)
    (hC : collisionC S T d0 d1 d2 < 0) : Qtie S T d0 d1 d2 (-(S * T) / 2) < 0 := by
  rw [Qtie_at_wall]
  have : 0 < S - T := by linarith
  nlinarith

/-- (6.6a) consequence: `E_x(h²) < 0 ≤ E_x(h_c²)` forces `C(r) < 0`, where
`C(r) = (S+T)(d² + e² - 2ST - 8) + 2 S h²`. -/
theorem collisionC_neg_of_excess (S T d e h2 : ℝ) (hS : 0 < S) (hB : S + T + d ≠ 0)
    (hA : 2 * S + d ≠ 0)
    (hneg : halfExcess S T d e h2 < 0) (hc : 0 ≤ halfExcess S T d e (collisionH2 S T d e)) :
    (S + T) * (d ^ 2 + e ^ 2 - 2 * S * T - 8) + 2 * S * h2 < 0 := by
  have h := halfExcess_sub_collision S T d e h2 hS.ne' hA hB
  have hlt : halfExcess S T d e h2 - halfExcess S T d e (collisionH2 S T d e) < 0 := by linarith
  rw [h] at hlt
  have hpos : 0 < 2 * S * (S + T + d) ^ 2 := by positivity
  exact ((div_neg_iff.1 hlt).resolve_left (fun h' => by linarith [h'.2])).1

end

end Packing.Octahedron
