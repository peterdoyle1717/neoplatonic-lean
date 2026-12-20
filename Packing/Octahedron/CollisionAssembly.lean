import Packing.Octahedron.CompletionAlgebra
import Packing.Octahedron.WallAlgebra
import Packing.Octahedron.TiedSelection
import Packing.Octahedron.KernelPatterns
import Mathlib

/-!
# Algebraic inputs to the collision exclusion (lemma D2, subcases D2a–D2d)

Every theorem here is a statement about `halfExcess`, `Lh`, `wallQ`, and the
`y` sums; the defect threshold `κ ≤ 0 ↔ E ≥ 0`, C3a1's relabeling, B5a's
equal half-widths, and the strict-VGP bounds enter only as hypotheses.  Nothing
here claims a defect sign or a geometric exclusion.

* D2a: on the collision locus with `2 < T ≤ S`, `0 ≤ e ≤ d < S - 2`, the
  half-angle excess at the wider pair's larger endpoint is `≥ 0`
  (`halfExcess_collision`, `collisionN_nonneg`).
* D2c: at `S = T` it is `0` (the factor `S - T`).
* D2b: on the lower tie (`S < T`, `0 < S + T`), the lower-tie coordinate
  `tieW S T a` with `0 < a < 4` satisfies `L_h = 2w + ST > 0`
  (`lowerTie_w_gt_wTop`, `wWall2_sub_wall_two_tie`).
* D2d: from the first two (8.6e) equations the `y` sums are
  `y_0 + y_1 = -T/(2(S-T))`, `y_2 = S/(2(S-T))`; from the two equal-width
  splits and the `y` sum, `q = (S-T)p/(2S) = wallQ S T p`, and with
  `y_0 > 1/4`, `y_1 < 0`, `q > 0`, `S > T > 2` also `p = 2qS/(S-T) > 0`;
  then `halfExcess_wall`/`wallN_pos` give a positive excess.
-/

namespace Packing.Octahedron

noncomputable section

/-! ## D2a, D2c -/

/-- D2a: nonnegative half-angle excess on the collision locus. -/
theorem collision_excess_nonneg (S T d e : ℝ) (hT : 2 < T) (hST : T ≤ S) (he : 0 ≤ e)
    (hed : e ≤ d) (hd : d < S - 2) :
    0 ≤ halfExcess S T d e (collisionH2 S T d e) := by
  have hS : 0 < S := by linarith
  have hd0 : 0 ≤ d := le_trans he hed
  have hA : 0 < 2 * S + d := by linarith
  have hB : 0 < S + T + d := by linarith
  rw [halfExcess_collision S T d e hS.ne' hA.ne' hB.ne']
  apply div_nonneg
  · exact mul_nonneg (by linarith) (collisionN_nonneg hT hST he hed hd)
  · positivity

/-- D2c: at the equal-sum boundary the excess vanishes. -/
theorem collision_excess_eq_zero_of_eq (S d e : ℝ) (hS : 2 < S) (he : 0 ≤ e) (hed : e ≤ d) :
    halfExcess S S d e (collisionH2 S S d e) = 0 := by
  have hS0 : (0 : ℝ) < S := by linarith
  have hd0 : 0 ≤ d := le_trans he hed
  have hA : 0 < 2 * S + d := by linarith
  have hB : 0 < S + S + d := by linarith
  rw [halfExcess_collision S S d e hS0.ne' hA.ne' hB.ne']
  simp

/-! ## D2b -/

/-- D2b: the lower-tie coordinate with `0 < a < 4` lies strictly above the
wall `w_0 = -ST/2`, i.e. `L_h > 0`. -/
theorem lowerTie_Lh_pos (S T a : ℝ) (hST : S < T) (hpos : 0 < S + T) (h0 : 0 < a) (h4 : a < 4) :
    0 < Lh S T (tieW S T a) := by
  have hgt := lowerTie_w_gt_wTop S T a h0 h4 hST.ne
  have hgap : 0 < (T ^ 2 - S ^ 2) / 2 := by
    have : 0 < (T - S) * (T + S) := mul_pos (sub_pos.2 hST) (by linarith)
    nlinarith
  unfold Lh tieW at *
  linarith

/-! ## D2d -/

/-- The `y` sums from the first two equations of (8.6e). -/
theorem wall_y_sums (S T y0 y1 y2 : ℝ) (hST : S ≠ T) (e1 : 2 * (y0 + y1 + y2) = 1)
    (e2 : S * (y0 + y1) + T * y2 = 0) :
    y0 + y1 = -T / (2 * (S - T)) ∧ y2 = S / (2 * (S - T)) := by
  have hD : S - T ≠ 0 := sub_ne_zero.2 hST
  have h2D : 2 * (S - T) ≠ 0 := mul_ne_zero two_ne_zero hD
  constructor
  · rw [eq_div_iff h2D]; linear_combination 2 * e2 + (-T) * e1
  · rw [eq_div_iff h2D]; linear_combination (-2) * e2 + S * e1

/-- `y_2 = wallY2 S T`. -/
theorem wall_y2_eq (S T y0 y1 y2 : ℝ) (hST : S ≠ T) (e1 : 2 * (y0 + y1 + y2) = 1)
    (e2 : S * (y0 + y1) + T * y2 = 0) : y2 = wallY2 S T :=
  (wall_y_sums S T y0 y1 y2 hST e1 e2).2

/-- From the two equal-width splits and the `y` sum, `q = (S-T)p/(2S)`. -/
theorem wallQ_of_splits (S T y0 y1 q d0 d1 p : ℝ) (hS : S ≠ 0) (hST : S ≠ T)
    (h0 : 4 * y0 - 1 ≠ 0) (h1 : 1 - 4 * y1 ≠ 0)
    (s0 : d0 / (4 * y0 - 1) = q) (s1 : d1 / (1 - 4 * y1) = q)
    (hsum : y0 + y1 = -T / (2 * (S - T))) (hp : d1 = d0 + p) :
    q = wallQ S T p := by
  have hD : S - T ≠ 0 := sub_ne_zero.2 hST
  rw [div_eq_iff h0] at s0
  rw [div_eq_iff h1] at s1
  rw [eq_div_iff (mul_ne_zero two_ne_zero hD)] at hsum
  unfold wallQ
  rw [eq_div_iff (mul_ne_zero two_ne_zero hS)]
  linear_combination (S - T) * hp + (S - T) * s0 - (S - T) * s1 + 2 * q * hsum

/-- The D2d handoff: with C3a1's relabeling `y_0 > 1/4`, `y_1 < 0`, B5a's equal
widths `d_0/(4y_0-1) = d_1/(1-4y_1) = q > 0`, `S > T > 2`, the `y` sum, and
`d_1 = d_0 + p`: `p = 2qS/(S-T) > 0` and `q = wallQ S T p`. -/
theorem wall_p_pos_of_splits (S T y0 y1 q d0 d1 p : ℝ) (hT : 2 < T) (hST : T < S)
    (hy0 : 1 / 4 < y0) (hy1 : y1 < 0) (hq : 0 < q)
    (s0 : d0 / (4 * y0 - 1) = q) (s1 : d1 / (1 - 4 * y1) = q)
    (hsum : y0 + y1 = -T / (2 * (S - T))) (hp : d1 = d0 + p) :
    0 < p ∧ q = wallQ S T p := by
  have hD : 0 < S - T := sub_pos.2 hST
  have hS : 0 < S := by linarith
  have h0 : 4 * y0 - 1 ≠ 0 := (by linarith : (0 : ℝ) < 4 * y0 - 1).ne'
  have h1 : 1 - 4 * y1 ≠ 0 := (by linarith : (0 : ℝ) < 1 - 4 * y1).ne'
  have hw := wallQ_of_splits S T y0 y1 q d0 d1 p hS.ne' hST.ne' h0 h1 s0 s1 hsum hp
  refine ⟨?_, hw⟩
  have hpq : p = 2 * S * q / (S - T) := by
    rw [hw]; unfold wallQ; field_simp
  rw [hpq]; positivity

/-- D2d: positive half-angle excess at the wider pair's larger endpoint on the
all-nonzero on-chart wall. -/
theorem wall_excess_pos (S T d p : ℝ) (hT : 2 < T) (hST : T < S) (hd : 0 ≤ d) (hp : 0 < p) :
    0 < halfExcess S T (d + p) d (wallH2 S T d p) := by
  have hS : 0 < S := by linarith
  have hD : 0 < S - T := sub_pos.2 hST
  have hA : 0 < 2 * S + (d + p) := by linarith
  have hB : 0 < S + T + (d + p) := by linarith
  have hN := wallN_pos hT hST hd hp
  have hdp : 0 < d + p := by linarith
  rw [halfExcess_wall S T d p hS.ne' hA.ne' hB.ne']
  apply div_pos
  · positivity
  · positivity

end

end Packing.Octahedron
