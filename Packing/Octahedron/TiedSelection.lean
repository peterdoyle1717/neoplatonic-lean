import Packing.Octahedron.CompletionAlgebra
import Packing.Octahedron.SelectedRootAlgebra
import Packing.Octahedron.TwoTieKernel
import Mathlib

/-!
# Tied selection algebra (lemmas C5a, C5b; paper (4.5)–(4.7))

Common pair sum `S` (pairs 0, 1), remaining sum `T` (pair 2),
`φ(a) = tiePhi S T d2 a = (S-T)²/(2a) + d2²/(2(4-a))`, `E = tieE S d0 d1`,
`a = A_2`, and on the lower tie `w = (S-T)²/a - S²/2`.

* `φ'`, `φ''` as `HasDerivAt`; `φ'' > 0` on `(0,4)` when `S ≠ T`; two roots
  `a₁ < a₂` of `φ = E` in `(0,4)` have `φ'(a₁) < 0 < φ'(a₂)` (explicit algebra,
  no mean value theorem).
* The lower-tie completion coordinate from the division-free relation, its
  monotonicity in `a`, the wall maximum for `S < T` (needs `0 < S + T`), and
  `w - w_top = (S-T)²(4-a)/(4a) > 0` for `0 < a < 4`.
* `QtieDeriv` and `HasDerivAt`; at a root of `Q` with `a = 2(S-T)²/L`,
  `Q_w = -8a(4-a)φ'(a)`; a quadratic with leading coefficient `16` has at most
  one root with positive derivative.
* Conditional consequences: with `0 < a < 4` (the analytic part of C3a1) and
  `φ'(a) < 0` (the C3a2 selector bridge) as hypotheses, the selected root is
  simple (`Q_w > 0`) and, on the lower tie, lies above `w_top`.  Those two
  hypotheses are external inputs, not proved here.
-/

namespace Packing.Octahedron

noncomputable section

/-! ## φ and its derivatives -/

/-- `φ'(a) = -(S-T)²/(2a²) + d2²/(2(4-a)²)`. -/
def tiePhiDeriv (S T d2 a : ℝ) : ℝ := -(S - T) ^ 2 / (2 * a ^ 2) + d2 ^ 2 / (2 * (4 - a) ^ 2)

/-- `φ''(a) = (S-T)²/a³ + d2²/(4-a)³`. -/
def tiePhiDeriv2 (S T d2 a : ℝ) : ℝ := (S - T) ^ 2 / a ^ 3 + d2 ^ 2 / (4 - a) ^ 3

theorem tiePhi_hasDerivAt (S T d2 a : ℝ) (ha : a ≠ 0) (ha4 : 4 - a ≠ 0) :
    HasDerivAt (fun t => tiePhi S T d2 t) (tiePhiDeriv S T d2 a) a := by
  have h1 : HasDerivAt (fun t => 2 * t) 2 a := by
    simpa using (hasDerivAt_id' a).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun t => 2 * (4 - t)) (2 * (0 - 1)) a :=
    ((hasDerivAt_const a (4 : ℝ)).sub (hasDerivAt_id' a)).const_mul 2
  have h1' : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have h2' : 2 * (4 - a) ≠ 0 := mul_ne_zero two_ne_zero ha4
  have hA := (hasDerivAt_const a ((S - T) ^ 2)).div h1 h1'
  have hB := (hasDerivAt_const a (d2 ^ 2)).div h2 h2'
  have h := hA.add hB
  unfold tiePhi
  refine h.congr_deriv ?_
  unfold tiePhiDeriv
  field_simp
  ring

theorem tiePhiDeriv_hasDerivAt (S T d2 a : ℝ) (ha : a ≠ 0) (ha4 : 4 - a ≠ 0) :
    HasDerivAt (fun t => tiePhiDeriv S T d2 t) (tiePhiDeriv2 S T d2 a) a := by
  have hp1 := (hasDerivAt_pow 2 a).const_mul (2 : ℝ)
  have hq : HasDerivAt (fun t => 4 - t) (0 - 1) a := (hasDerivAt_const a (4 : ℝ)).sub (hasDerivAt_id' a)
  have hp2 := (hq.pow 2).const_mul (2 : ℝ)
  have h1' : 2 * a ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ha)
  have h2' : 2 * (4 - a) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ha4)
  have hA := (hasDerivAt_const a (-(S - T) ^ 2)).div hp1 h1'
  have hB := (hasDerivAt_const a (d2 ^ 2)).div hp2 h2'
  have h := hA.add hB
  unfold tiePhiDeriv
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  unfold tiePhiDeriv2
  field_simp
  ring

/-- Strict convexity of `φ` on `(0,4)` for an exact tie. -/
theorem tiePhiDeriv2_pos (S T d2 a : ℝ) (h0 : 0 < a) (h4 : a < 4) (hST : S ≠ T) :
    0 < tiePhiDeriv2 S T d2 a := by
  unfold tiePhiDeriv2
  have hne : S - T ≠ 0 := sub_ne_zero.2 hST
  have hsq : 0 < (S - T) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm
  have h4' : 0 < 4 - a := by linarith
  have h1 : 0 < (S - T) ^ 2 / a ^ 3 := by positivity
  have h2 : 0 ≤ d2 ^ 2 / (4 - a) ^ 3 := by positivity
  linarith

/-- Two roots `a₁ < a₂` of `φ = E` in `(0,4)`: `φ'(a₁) < 0 < φ'(a₂)`. -/
theorem tiePhi_two_roots (S T d2 a1 a2 : ℝ) (h0 : 0 < a1) (h12 : a1 < a2) (h4 : a2 < 4)
    (hST : S ≠ T) (heq : tiePhi S T d2 a1 = tiePhi S T d2 a2) :
    tiePhiDeriv S T d2 a1 < 0 ∧ 0 < tiePhiDeriv S T d2 a2 := by
  have ha1 : a1 ≠ 0 := h0.ne'
  have h0' : 0 < a2 := by linarith
  have ha2 : a2 ≠ 0 := h0'.ne'
  have h41' : 0 < 4 - a1 := by linarith
  have h42' : 0 < 4 - a2 := by linarith
  have h41 : 4 - a1 ≠ 0 := h41'.ne'
  have h42 : 4 - a2 ≠ 0 := h42'.ne'
  have hne : S - T ≠ 0 := sub_ne_zero.2 hST
  have hsq : 0 < (S - T) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm
  -- the cross relation `(S-T)²(4-a₁)(4-a₂) = d2² a₁ a₂`
  have e1 : tiePhi S T d2 a1 * (2 * a1 * a2 * (4 - a1) * (4 - a2)) =
      (S - T) ^ 2 * a2 * (4 - a1) * (4 - a2) + d2 ^ 2 * a1 * a2 * (4 - a2) := by
    unfold tiePhi
    field_simp
  have e2 : tiePhi S T d2 a2 * (2 * a1 * a2 * (4 - a1) * (4 - a2)) =
      (S - T) ^ 2 * a1 * (4 - a1) * (4 - a2) + d2 ^ 2 * a1 * a2 * (4 - a1) := by
    unfold tiePhi
    field_simp
  have hmul : (S - T) ^ 2 * ((4 - a1) * (4 - a2)) * (a2 - a1) =
      d2 ^ 2 * (a1 * a2) * (a2 - a1) := by
    have h := congrArg (fun z => z * (2 * a1 * a2 * (4 - a1) * (4 - a2))) heq
    simp only at h
    rw [e1, e2] at h
    linear_combination h
  have key : (S - T) ^ 2 * ((4 - a1) * (4 - a2)) = d2 ^ 2 * (a1 * a2) :=
    mul_right_cancel₀ (sub_ne_zero.2 h12.ne') hmul
  -- numerators of the two derivatives
  have d1 : tiePhiDeriv S T d2 a1 =
      (-(S - T) ^ 2 * (4 - a1) ^ 2 + d2 ^ 2 * a1 ^ 2) / (2 * a1 ^ 2 * (4 - a1) ^ 2) := by
    unfold tiePhiDeriv
    field_simp
  have d2' : tiePhiDeriv S T d2 a2 =
      (-(S - T) ^ 2 * (4 - a2) ^ 2 + d2 ^ 2 * a2 ^ 2) / (2 * a2 ^ 2 * (4 - a2) ^ 2) := by
    unfold tiePhiDeriv
    field_simp
  have n1 : (-(S - T) ^ 2 * (4 - a1) ^ 2 + d2 ^ 2 * a1 ^ 2) * a2 =
      4 * (S - T) ^ 2 * (4 - a1) * (a1 - a2) := by
    linear_combination (-a1) * key
  have n2 : (-(S - T) ^ 2 * (4 - a2) ^ 2 + d2 ^ 2 * a2 ^ 2) * a1 =
      4 * (S - T) ^ 2 * (4 - a2) * (a2 - a1) := by
    linear_combination (-a2) * key
  have hn1 : -(S - T) ^ 2 * (4 - a1) ^ 2 + d2 ^ 2 * a1 ^ 2 < 0 := by
    have hprod : (-(S - T) ^ 2 * (4 - a1) ^ 2 + d2 ^ 2 * a1 ^ 2) * a2 < 0 := by
      rw [n1]
      have : 0 < 4 * (S - T) ^ 2 * (4 - a1) := by positivity
      exact mul_neg_of_pos_of_neg this (by linarith)
    by_contra hc
    push Not at hc
    exact absurd hprod (not_lt.2 (mul_nonneg hc h0'.le))
  have hn2 : 0 < -(S - T) ^ 2 * (4 - a2) ^ 2 + d2 ^ 2 * a2 ^ 2 := by
    have hprod : 0 < (-(S - T) ^ 2 * (4 - a2) ^ 2 + d2 ^ 2 * a2 ^ 2) * a1 := by
      rw [n2]
      have : 0 < 4 * (S - T) ^ 2 * (4 - a2) := by positivity
      exact mul_pos this (by linarith)
    exact pos_of_mul_pos_left hprod h0.le
  constructor
  · rw [d1]; exact div_neg_of_neg_of_pos hn1 (by positivity)
  · rw [d2']; exact div_pos hn2 (by positivity)

/-! ## The lower tie: completion coordinate and the wall maximum -/

/-- From the division-free relation, `w = (S-T)²/a - S²/2`. -/
theorem lowerTie_w_eq (S T a w : ℝ) (ha : a ≠ 0) (h : a * (2 * w + S ^ 2) = 2 * (S - T) ^ 2) :
    w = (S - T) ^ 2 / a - S ^ 2 / 2 := by
  rw [eq_sub_iff_add_eq, eq_div_iff ha]
  linear_combination h / 2

/-- `w` decreases with `a`. -/
theorem lowerTie_w_antitone (S T a1 a2 : ℝ) (h0 : 0 < a1) (h12 : a1 < a2) (hST : S ≠ T) :
    (S - T) ^ 2 / a2 - S ^ 2 / 2 < (S - T) ^ 2 / a1 - S ^ 2 / 2 := by
  have hne : S - T ≠ 0 := sub_ne_zero.2 hST
  have hsq : 0 < (S - T) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm
  have : (S - T) ^ 2 / a2 < (S - T) ^ 2 / a1 :=
    div_lt_div_of_pos_left hsq h0 h12
  linarith

/-- For `S < T` with `0 < S + T`, the top wall is the untied-pair wall
`(T² - S² - 2ST)/4`. -/
theorem lowerTie_wTop (S T : ℝ) (hST : S < T) (hpos : 0 < S + T) :
    max (wWall0 S S T) (max (wWall1 S S T) (wWall2 S S T)) = (T ^ 2 - S ^ 2 - 2 * S * T) / 4 := by
  have h0 : wWall0 S S T = -(S * T) / 2 := by unfold wWall0 eTwo; ring
  have h1 : wWall1 S S T = -(S * T) / 2 := by unfold wWall1 eTwo; ring
  have h2 : wWall2 S S T = (T ^ 2 - S ^ 2 - 2 * S * T) / 4 := by unfold wWall2 eTwo; ring
  have hlt : -(S * T) / 2 ≤ (T ^ 2 - S ^ 2 - 2 * S * T) / 4 := by
    nlinarith [mul_pos (sub_pos.2 hST) hpos]
  rw [h0, h1, h2, max_eq_right hlt, max_eq_right hlt]

/-- `w - w_top = (S-T)²(4-a)/(4a)`. -/
theorem lowerTie_w_sub_wTop (S T a : ℝ) (ha : a ≠ 0) :
    (S - T) ^ 2 / a - S ^ 2 / 2 - (T ^ 2 - S ^ 2 - 2 * S * T) / 4 =
      (S - T) ^ 2 * (4 - a) / (4 * a) := by
  field_simp
  ring

/-- `w > w_top` for `0 < a < 4` on an exact tie. -/
theorem lowerTie_w_gt_wTop (S T a : ℝ) (h0 : 0 < a) (h4 : a < 4) (hST : S ≠ T) :
    (T ^ 2 - S ^ 2 - 2 * S * T) / 4 < (S - T) ^ 2 / a - S ^ 2 / 2 := by
  have hne : S - T ≠ 0 := sub_ne_zero.2 hST
  have hsq : 0 < (S - T) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm
  have h := lowerTie_w_sub_wTop S T a h0.ne'
  have : 0 < (S - T) ^ 2 * (4 - a) / (4 * a) := by
    have : 0 < 4 - a := by linarith
    positivity
  linarith

/-! ## The nonwall quadratic and its derivative -/

/-- `Q_w = 32w + 4(S² + 2ST - T²) + 4(d0² + d1² - 8) + 4d2²`. -/
def QtieDeriv (S T d0 d1 d2 w : ℝ) : ℝ :=
  32 * w + 4 * (S ^ 2 + 2 * S * T - T ^ 2) + 4 * (d0 ^ 2 + d1 ^ 2 - 8) + 4 * d2 ^ 2

theorem Qtie_hasDerivAt (S T d0 d1 d2 w : ℝ) :
    HasDerivAt (fun t => Qtie S T d0 d1 d2 t) (QtieDeriv S T d0 d1 d2 w) w := by
  have h2 := (hasDerivAt_pow 2 w).const_mul (16 : ℝ)
  have h1 := (hasDerivAt_id' w).const_mul
    (4 * (S ^ 2 + 2 * S * T - T ^ 2) + 4 * (d0 ^ 2 + d1 ^ 2 - 8) + 4 * d2 ^ 2)
  have h := (h2.add h1).add_const
    ((d0 ^ 2 + d1 ^ 2 - 8) * (S ^ 2 + 2 * S * T - T ^ 2) + 2 * d2 ^ 2 * S ^ 2)
  have hf : (fun t => Qtie S T d0 d1 d2 t) = fun t =>
      16 * t ^ 2 + (4 * (S ^ 2 + 2 * S * T - T ^ 2) + 4 * (d0 ^ 2 + d1 ^ 2 - 8) + 4 * d2 ^ 2) * t +
        ((d0 ^ 2 + d1 ^ 2 - 8) * (S ^ 2 + 2 * S * T - T ^ 2) + 2 * d2 ^ 2 * S ^ 2) := by
    funext t; exact Qtie_expand S T d0 d1 d2 t
  rw [hf]
  refine h.congr_deriv ?_
  unfold QtieDeriv
  norm_num
  ring

/-- The lower-tie coordinate `w(a) = (S-T)²/a - S²/2` as a function of `a`. -/
def tieW (S T a : ℝ) : ℝ := (S - T) ^ 2 / a - S ^ 2 / 2

/-- With `a = 2(S-T)²/L`, `L = 2w + S²`: `w = tieW S T a` (also when `L = 0`, where
Lean's `x/0 = 0` makes both sides `-S²/2`). -/
theorem tieW_of_a (S T w : ℝ) (hST : S ≠ T) :
    tieW S T (2 * (S - T) ^ 2 / (2 * w + S ^ 2)) = w := by
  have hne : S - T ≠ 0 := sub_ne_zero.2 hST
  unfold tieW
  field_simp
  ring

/-- `2L - (S-T)² = (S-T)²(4-a)/a` at `w = tieW S T a`. -/
theorem tieRlow_eq (S T a : ℝ) (ha : a ≠ 0) :
    2 * (2 * tieW S T a + S ^ 2) - (S - T) ^ 2 = (S - T) ^ 2 * (4 - a) / a := by
  unfold tieW; field_simp; ring

/-- `Q_w(w(a)) - (-8a(4-a)φ'(a)) = 4Q(w(a)) / (2L - (S-T)²)`. -/
theorem QtieDeriv_sub_identity (S T d0 d1 d2 a : ℝ) (hST : S ≠ T) (ha : a ≠ 0)
    (ha4 : 4 - a ≠ 0) :
    QtieDeriv S T d0 d1 d2 (tieW S T a) - -8 * a * (4 - a) * tiePhiDeriv S T d2 a =
      4 * Qtie S T d0 d1 d2 (tieW S T a) / (2 * (2 * tieW S T a + S ^ 2) - (S - T) ^ 2) := by
  have hne : S - T ≠ 0 := sub_ne_zero.2 hST
  have hR : 2 * (2 * tieW S T a + S ^ 2) - (S - T) ^ 2 ≠ 0 := by
    rw [tieRlow_eq S T a ha]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hne) ha4) ha
  rw [eq_div_iff hR]
  unfold QtieDeriv tiePhiDeriv Qtie tieW
  field_simp
  ring

/-- At a root of `Q`: `Q_w = -8a(4-a)φ'(a)`. -/
theorem Qtie_deriv_at_root (S T d0 d1 d2 a : ℝ) (hST : S ≠ T) (ha : a ≠ 0) (ha4 : 4 - a ≠ 0)
    (hroot : Qtie S T d0 d1 d2 (tieW S T a) = 0) :
    QtieDeriv S T d0 d1 d2 (tieW S T a) = -8 * a * (4 - a) * tiePhiDeriv S T d2 a := by
  have h := QtieDeriv_sub_identity S T d0 d1 d2 a hST ha ha4
  rw [hroot, mul_zero, zero_div, sub_eq_zero] at h
  exact h

/-- A quadratic with leading coefficient `16` has at most one root with
positive derivative. -/
theorem quadratic16_unique_pos_deriv (b c w1 w2 : ℝ) (h1 : 16 * w1 ^ 2 + b * w1 + c = 0)
    (h2 : 16 * w2 ^ 2 + b * w2 + c = 0) (d1 : 0 < 32 * w1 + b) (d2 : 0 < 32 * w2 + b) :
    w1 = w2 := by
  by_contra hne
  have hfac : (w1 - w2) * (16 * (w1 + w2) + b) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.1 hfac with h | h
  · exact hne (sub_eq_zero.1 h)
  · linarith

/-- Two roots of `Q` with `Q_w > 0` coincide. -/
theorem Qtie_unique_upward_root (S T d0 d1 d2 w1 w2 : ℝ)
    (h1 : Qtie S T d0 d1 d2 w1 = 0) (h2 : Qtie S T d0 d1 d2 w2 = 0)
    (hd1 : 0 < QtieDeriv S T d0 d1 d2 w1) (hd2 : 0 < QtieDeriv S T d0 d1 d2 w2) : w1 = w2 := by
  rw [Qtie_expand] at h1 h2
  unfold QtieDeriv at hd1 hd2
  exact quadratic16_unique_pos_deriv _ _ w1 w2 h1 h2 (by linarith) (by linarith)

/-! ## Conditional selection consequences -/

/-- C5b algebra: with `0 < a < 4` and `φ'(a) < 0` (external inputs), a root of
`Q` at `w = tieW S T a` is simple with `Q_w > 0`. -/
theorem selected_root_simple (S T d0 d1 d2 a : ℝ) (hST : S ≠ T) (h0 : 0 < a) (h4 : a < 4)
    (hroot : Qtie S T d0 d1 d2 (tieW S T a) = 0) (hphi : tiePhiDeriv S T d2 a < 0) :
    0 < QtieDeriv S T d0 d1 d2 (tieW S T a) := by
  have h4' : 0 < 4 - a := by linarith
  rw [Qtie_deriv_at_root S T d0 d1 d2 a hST h0.ne' h4'.ne' hroot]
  have : 0 < 8 * a * (4 - a) := by positivity
  nlinarith

/-- C5a algebra: on the lower tie (`S < T`, `0 < S + T`), with `0 < a < 4` and
`φ'(a) < 0` as external inputs, a root of `Q` at `w = tieW S T a` is simple and
lies above `w_top`. -/
theorem lowerTie_selected (S T d0 d1 d2 a : ℝ) (hST : S < T) (hpos : 0 < S + T)
    (h0 : 0 < a) (h4 : a < 4)
    (hroot : Qtie S T d0 d1 d2 (tieW S T a) = 0) (hphi : tiePhiDeriv S T d2 a < 0) :
    0 < QtieDeriv S T d0 d1 d2 (tieW S T a) ∧
      max (wWall0 S S T) (max (wWall1 S S T) (wWall2 S S T)) < tieW S T a := by
  have hne : S ≠ T := hST.ne
  refine ⟨selected_root_simple S T d0 d1 d2 a hne h0 h4 hroot hphi, ?_⟩
  rw [lowerTie_wTop S T hST hpos]
  exact lowerTie_w_gt_wTop S T a h0 h4 hne

end

end Packing.Octahedron
