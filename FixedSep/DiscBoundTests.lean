import FixedSep.DiscBound
import FixedSep.GermCylTests
import FixedSep.Tests

/-!
# The Möbius multiplier and the disc bounds through lattice charts (C4c part 3c): controls

The Koebe function meets every hypothesis of `mobius_collar` at `p = 1`, `ρ = 1`, `r = u = 1/40` and
at `p = 2`, `ρ = √2`, `r = √2/40`, `u = 1/1600`, and attains its pole bound `‖βu‖ = 2(r/ρ)^p` at both
(positive and sharpness controls); its Möbius germ has its pole at `u = 1/2`, where `r/ρ = 1/2`
(the collar needs `r` well inside `ρ/2`). The chord discrepancy of `z ↦ 1/z` vanishes, through
`chordQ_inv_sub` and by direct computation at `1, 2` (positive controls). With the pole of `z ↦ 1/z`
at the centre `0`, or the pole of `z ↦ 1/(z − 1/16)` at the far end `b = 1/16`, the chord discrepancy
is `log 16 > 288 (‖b‖/1)²` (negative controls: `abs_chordQ_latChart_le` needs the centre and `b` off
the pole). At `s = 328050` the inequality `160 R + 162 ≤ 2K` of `disc_thresholds` is an equality, and
at `s = 320000` it fails (negative control: the threshold cannot be lowered to `320000`). On the
seven-vertex torus every vertex has degree 6 and the Euler test fails, while the octahedron has a
cone point (negative and positive controls of `exists_cone_vertex`); the link labels have period 6
at a vertex of the torus and not at a vertex of the octahedron, of degree 4 (positive and negative
controls of `lv_mod_six`).
-/

set_option autoImplicit false

namespace FixedSep.DiscBoundTests

noncomputable section

open FixedSep Net Complex Metric Set Filter Topology FixedSep.DiscBound FixedSep.BieberTests
  FixedSep.Tests
open scoped Real

/-! ## The Möbius collar on the Koebe function -/

theorem ball_rpow_one : ball (0 : ℂ) ((1 : ℝ) ^ (1 : ℝ) / 1) = ball 0 1 := by
  rw [Real.rpow_one, div_one]

/-- `mobius_collar` applies to the Koebe function with `p = 1`, `ρ = 1`, `r = u = 1/40`. -/
theorem koebe_collar_one :
    ‖Germ.germCoeff koebeFn 0 * ((1 : ℂ) / 40)‖ ≤ 2 * ((1 / 40 : ℝ) / 1) ^ (1 : ℝ) := by
  have hd : DifferentiableOn ℂ koebeFn (ball (0 : ℂ) ((1 : ℝ) ^ (1 : ℝ) / 1)) := by
    rw [ball_rpow_one]; exact koebeFn_differentiableOn
  have hi : InjOn koebeFn (ball (0 : ℂ) ((1 : ℝ) ^ (1 : ℝ) / 1)) := by
    rw [ball_rpow_one]; exact koebeFn_injOn
  exact (mobius_collar (u := (1 : ℂ) / 40) (r := 1 / 40) le_rfl one_pos hd hi (by norm_num)
    (by norm_num) (by rw [Real.rpow_one, div_one]; simp)).1

/-- The bound of `koebe_collar_one` is attained. -/
theorem koebe_collar_one_eq :
    ‖Germ.germCoeff koebeFn 0 * ((1 : ℂ) / 40)‖ = 2 * ((1 / 40 : ℝ) / 1) ^ (1 : ℝ) := by
  rw [GermCylTests.koebeFn_germCoeff, Real.rpow_one, div_one, norm_mul]
  simp

theorem ball_rpow_two : ball (0 : ℂ) (√2 ^ (2 : ℝ) / 2) = ball 0 1 := by
  rw [Real.rpow_two, Real.sq_sqrt (by norm_num), div_self (by norm_num)]

/-- `mobius_collar` applies to the Koebe function with `p = 2`, `ρ = √2` (so that the chart is the
unit disc), `r = √2/40`, `u = 1/1600 = r²/2`. -/
theorem koebe_collar_two :
    ‖Germ.germCoeff koebeFn 0 * ((1 : ℂ) / 1600)‖ ≤ 2 * ((√2 / 40) / √2) ^ (2 : ℝ) := by
  have hd : DifferentiableOn ℂ koebeFn (ball (0 : ℂ) (√2 ^ (2 : ℝ) / 2)) := by
    rw [ball_rpow_two]; exact koebeFn_differentiableOn
  have hi : InjOn koebeFn (ball (0 : ℂ) (√2 ^ (2 : ℝ) / 2)) := by
    rw [ball_rpow_two]; exact koebeFn_injOn
  have hu : ‖(1 : ℂ) / 1600‖ ≤ (√2 / 40) ^ (2 : ℝ) / 2 := by
    rw [Real.rpow_two, div_pow, Real.sq_sqrt (by norm_num)]
    simp
    norm_num
  exact (mobius_collar (u := (1 : ℂ) / 1600) (r := √2 / 40) (by norm_num) (by positivity) hd hi
    (by positivity) (le_of_eq (by ring)) hu).1

/-- The bound of `koebe_collar_two` is attained. -/
theorem koebe_collar_two_eq :
    ‖Germ.germCoeff koebeFn 0 * ((1 : ℂ) / 1600)‖ = 2 * ((√2 / 40) / √2) ^ (2 : ℝ) := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  rw [GermCylTests.koebeFn_germCoeff, Real.rpow_two, div_right_comm, div_self h2, norm_mul]
  norm_num

/-- The Möbius germ `u ↦ Z′(0)/(1 − βu)²` of the Koebe function has its pole at `u = 1/2`. -/
theorem koebe_germ_pole : 1 - Germ.germCoeff koebeFn 0 * ((1 : ℂ) / 2) = 0 := by
  rw [GermCylTests.koebeFn_germCoeff]
  norm_num

/-! ## The chord discrepancy and the Möbius map `z ↦ 1/z` -/

theorem chordQ_id (a b : ℂ) : chordQ id a b = 0 := by
  simp [chordQ, deriv_id]

/-- The chord discrepancy of `z ↦ 1/z` vanishes off `0` and the diagonal, by `chordQ_inv_sub`. -/
theorem chordQ_inv {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    chordQ (fun z : ℂ => z⁻¹) a b = 0 := by
  have hW : ∀ x : ℂ, (fun z : ℂ => z⁻¹) =ᶠ[𝓝 x] fun w => (id w - 0)⁻¹ :=
    fun x => Eventually.of_forall fun w => by simp
  have hd : ∀ x : ℂ, x ≠ 0 → deriv (fun z : ℂ => z⁻¹) x ≠ 0 := fun x hx => by
    rw [deriv_inv]
    exact neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hx))
  rw [chordQ_inv_sub (hW a) (hW b) differentiableAt_id differentiableAt_id ha hb hab (hd a ha)
    (hd b hb), chordQ_id]

/-- The same at `1, 2` by direct computation: `log(1/2) − log 1 − (log 1 + log(1/4))/2 = 0`. -/
theorem chordQ_inv_one_two : chordQ (fun z : ℂ => z⁻¹) 1 2 = 0 := by
  have e1 : ‖(2 : ℂ)⁻¹ - 1⁻¹‖ = 2⁻¹ := by
    rw [show (2 : ℂ)⁻¹ - 1⁻¹ = -2⁻¹ by norm_num, norm_neg, norm_inv]
    simp
  have e2 : ‖(2 : ℂ) - 1‖ = 1 := by norm_num
  have e3 : ‖deriv (fun z : ℂ => z⁻¹) 1‖ = 1 := by
    rw [deriv_inv]
    simp
  have e4 : ‖deriv (fun z : ℂ => z⁻¹) 2‖ = (2 ^ 2)⁻¹ := by
    rw [deriv_inv, norm_neg, norm_inv, norm_pow]
    simp
  simp only [chordQ]
  rw [e1, e2, e3, e4, Real.log_inv, Real.log_one, Real.log_inv, Real.log_pow]
  push_cast
  ring

theorem log_sixteen : Real.log 16 = 4 * Real.log 2 := by
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  push_cast
  ring

theorem bound_lt_log_sixteen : 288 * (‖(1 : ℂ) / 16‖ / 1) ^ 2 < |Real.log 16| := by
  rw [abs_of_pos (Real.log_pos (by norm_num)), log_sixteen]
  have h2 := Real.log_two_gt_d9
  simp
  norm_num
  linarith

/-- Negative control for the centre off the pole: `z ↦ 1/z` at `0, 1/16` (Lean's `0⁻¹ = 0` and
`deriv (·⁻¹) 0 = 0`). -/
theorem chordQ_pole_centre : chordQ (fun z : ℂ => z⁻¹) 0 (1 / 16) = Real.log 16 := by
  have e1 : ‖((1 : ℂ) / 16)⁻¹ - (0 : ℂ)⁻¹‖ = 16 := by
    simp
  have e2 : ‖(1 : ℂ) / 16 - 0‖ = 1 / 16 := by
    simp
  have e3 : ‖deriv (fun z : ℂ => z⁻¹) 0‖ = 0 := by
    rw [deriv_inv]
    simp
  have e4 : ‖deriv (fun z : ℂ => z⁻¹) (1 / 16)‖ = 16 ^ 2 := by
    rw [deriv_inv]
    simp
  simp only [chordQ]
  rw [e1, e2, e3, e4, Real.log_zero, Real.log_pow, one_div, Real.log_inv]
  push_cast
  ring

theorem chordQ_pole_centre_gt :
    288 * (‖(1 : ℂ) / 16‖ / 1) ^ 2 < |chordQ (fun z : ℂ => z⁻¹) 0 (1 / 16)| := by
  rw [chordQ_pole_centre]
  exact bound_lt_log_sixteen

/-- Negative control for `b` off the pole: `z ↦ 1/(z − 1/16)` at `0, 1/16`. -/
theorem chordQ_pole_end : chordQ (fun z : ℂ => (z - 1 / 16)⁻¹) 0 (1 / 16) = Real.log 16 := by
  have e1 : ‖((1 : ℂ) / 16 - 1 / 16)⁻¹ - ((0 : ℂ) - 1 / 16)⁻¹‖ = 16 := by
    simp
  have e2 : ‖(1 : ℂ) / 16 - 0‖ = 1 / 16 := by
    simp
  have hs : ∀ x : ℂ, deriv (fun z : ℂ => (z - 1 / 16)⁻¹) x = deriv (fun w : ℂ => w⁻¹) (x - 1 / 16) :=
    fun x => deriv_comp_sub_const (f := fun w : ℂ => w⁻¹) (a := 1 / 16) (x := x)
  have e3 : ‖deriv (fun z : ℂ => (z - 1 / 16)⁻¹) 0‖ = 16 ^ 2 := by
    rw [hs, deriv_inv]
    simp
  have e4 : ‖deriv (fun z : ℂ => (z - 1 / 16)⁻¹) (1 / 16)‖ = 0 := by
    rw [hs, deriv_inv]
    simp
  simp only [chordQ]
  rw [e1, e2, e3, e4, Real.log_zero, Real.log_pow, one_div, Real.log_inv]
  push_cast
  ring

theorem chordQ_pole_end_gt :
    288 * (‖(1 : ℂ) / 16‖ / 1) ^ 2 < |chordQ (fun z : ℂ => (z - 1 / 16)⁻¹) 0 (1 / 16)| := by
  rw [chordQ_pole_end]
  exact bound_lt_log_sixteen

/-! ## The thresholds -/

theorem sqrt_threshold : √((328050 : ℝ) / 50) = 81 := by
  rw [show (328050 : ℝ) / 50 = 81 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- At `s = 328050` the inequality `160 R + 162 ≤ 2K` of `disc_thresholds` is an equality. -/
theorem threshold_tight : 160 * √((328050 : ℝ) / 50) + 162 = 2 * ((328050 : ℝ) / 50) := by
  rw [sqrt_threshold]
  norm_num

/-- At `s = 320000` (`R = 80`) it fails. -/
theorem threshold_fails : 2 * ((320000 : ℝ) / 50) < 160 * √((320000 : ℝ) / 50) + 162 := by
  rw [show (320000 : ℝ) / 50 = 80 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-! ## Cone points and link periods -/

theorem octa_has_cone : ∃ o : Fin octa.V, octa.deg o ≠ 6 :=
  exists_cone_vertex octa_isPrimeSixNet

theorem torus7_no_cone : (∀ o : Fin torus7.V, torus7.deg o = 6) ∧ torus7.eulerB = false := by
  decide

theorem torus7_lv_period : ∀ n < 24, torus7.lv 0 n = torus7.lv 0 (n % 6) := by
  decide

theorem octa_lv_not_six : octa.lv 0 6 ≠ octa.lv 0 (6 % 6) := by
  decide

end

end FixedSep.DiscBoundTests
