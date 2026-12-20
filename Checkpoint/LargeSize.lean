import FixedSep.Statement
import Euclidean.Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! Finite comparisons in the large-size argument, in signature (+,+,+,−), time3.
The visibility coefficients are explicit hypotheses, not a filling assertion. -/
namespace Checkpoint.LargeSize
noncomputable section

def coshPair (i j : Fin 4 → ℝ) : ℝ := -FixedSep.mink i j

def chart (i j : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (coshPair i j - 1)⁻¹ • (j - coshPair i j • i)

def H (i j v : Fin 4 → ℝ) : ℝ := coshPair i j + 1 - FixedSep.mink j v

theorem mink_comm (i j : Fin 4 → ℝ) : FixedSep.mink i j = FixedSep.mink j i := by
  unfold FixedSep.mink
  ring

theorem mink_add_right (i j k : Fin 4 → ℝ) :
    FixedSep.mink i (j+k) = FixedSep.mink i j + FixedSep.mink i k := by
  simp only [FixedSep.mink, Pi.add_apply]
  ring

theorem mink_smul_right (a : ℝ) (i j : Fin 4 → ℝ) :
    FixedSep.mink i (a • j) = a * FixedSep.mink i j := by
  simp only [FixedSep.mink, Pi.smul_apply, smul_eq_mul]
  ring

theorem mink_sub_right (i j k : Fin 4 → ℝ) :
    FixedSep.mink i (j-k) = FixedSep.mink i j - FixedSep.mink i k := by
  simp only [FixedSep.mink, Pi.sub_apply]
  ring

theorem chart_pair (i j x : Fin 4 → ℝ) :
    FixedSep.mink x (chart i j) =
      (FixedSep.mink x j - coshPair i j * FixedSep.mink x i) / (coshPair i j - 1) := by
  simp only [chart, mink_smul_right, mink_sub_right]
  ring

theorem chart_tangent (i j : Fin 4 → ℝ) (hi : FixedSep.mink i i = -1) :
    FixedSep.mink i (chart i j) = 0 := by
  rw [chart_pair, hi]
  unfold coshPair
  ring

theorem chart_norm (i j : Fin 4 → ℝ) (hi : FixedSep.mink i i = -1)
    (hj : FixedSep.mink j j = -1) (hne : coshPair i j ≠ 1) :
    FixedSep.mink (chart i j) (chart i j) = (coshPair i j + 1) / (coshPair i j - 1) := by
  rw [chart_pair, mink_comm (chart i j) j, chart_pair,
    mink_comm (chart i j) i, chart_pair, hi, hj, mink_comm j i]
  have hp : FixedSep.mink i j = -coshPair i j := by simp [coshPair]
  rw [hp]
  field_simp [sub_ne_zero.mpr hne]
  ring

/-- The cosine-rule identity A, valid without choosing a centered frame. -/
theorem cosine_rule_identity (i j k : Fin 4 → ℝ) (hk : coshPair i k ≠ 1) :
    H i j (chart i k) = 1 + (coshPair j k - coshPair i j) / (coshPair i k - 1) := by
  rw [H, chart_pair, mink_comm j i]
  have hij : FixedSep.mink i j = -coshPair i j := by simp [coshPair]
  have hjk : FixedSep.mink j k = -coshPair j k := by simp [coshPair]
  rw [hij, hjk]
  field_simp [sub_ne_zero.mpr hk]
  ring

theorem H_self (i j : Fin 4 → ℝ) (hj : FixedSep.mink j j = -1)
    (hne : coshPair i j ≠ 1) : H i j (chart i j) = 0 := by
  rw [cosine_rule_identity i j j hne]
  have h : coshPair j j = 1 := by simp [coshPair, hj]
  rw [h]
  field_simp [sub_ne_zero.mpr hne]
  ring

theorem H_affine (i j x y z : Fin 4 → ℝ) (a b g : ℝ) :
    H i j (a • x + b • y + g • z) =
      (coshPair i j + 1) * (1-(a+b+g)) + a * H i j x + b * H i j y + g * H i j z := by
  simp only [H, mink_add_right, mink_smul_right]
  ring

/-- Interpolation B retains the same j and the same chart in every term. -/
theorem interpolation (i j k l m : Fin 4 → ℝ) (a b g : ℝ)
    (hj : FixedSep.mink j j = -1) (hne : coshPair i j ≠ 1)
    (hv : chart i k = a • chart i j + b • chart i l + g • chart i m) :
    H i j (chart i k) = (coshPair i j + 1) * (1-(a+b+g)) +
      b * H i j (chart i l) + g * H i j (chart i m) := by
  rw [hv, H_affine, H_self i j hj hne]
  ring

/-- The desk's near-equality bound; the coefficients need not be bounded. -/
theorem interpolation_lower_bound (c a b g x y ε : ℝ)
    (hc : 1 ≤ c) (ha : a ≤ 0) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hs : a+b+g ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hx : 1-ε ≤ x) (hy : 1-ε ≤ y) :
    1-ε ≤ (c+1)*(1-(a+b+g)) + b*x + g*y := by
  have hbx := mul_nonneg hb (sub_nonneg.mpr hx)
  have hgy := mul_nonneg hg (sub_nonneg.mpr hy)
  have hs' := mul_nonneg (show 0 ≤ c+ε by linarith) (show 0 ≤ 1-(a+b+g) by linarith)
  have ha' := mul_nonneg (neg_nonneg.mpr ha) (show 0 ≤ 1-ε by linarith)
  nlinarith

theorem near_equality_comparison (i j k l m : Fin 4 → ℝ) (a b g ε : ℝ)
    (hj : FixedSep.mink j j = -1) (hij : 1 < coshPair i j)
    (hv : chart i k = a • chart i j + b • chart i l + g • chart i m)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hg : 0 ≤ g) (hs : a+b+g ≤ 1)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hl : 1-ε ≤ H i j (chart i l)) (hm : 1-ε ≤ H i j (chart i m)) :
    1-ε ≤ H i j (chart i k) := by
  rw [interpolation i j k l m a b g hj (ne_of_gt hij) hv]
  exact interpolation_lower_bound _ _ _ _ _ _ _ (le_of_lt hij) ha hb hg hs hε hε1 hl hm

theorem shortest_cosh_comparison (i j k l m : Fin 4 → ℝ) (a b g : ℝ)
    (hj : FixedSep.mink j j = -1) (hij : 1 < coshPair i j)
    (hik : 1 < coshPair i k) (hil : 1 < coshPair i l) (him : 1 < coshPair i m)
    (hv : chart i k = a • chart i j + b • chart i l + g • chart i m)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hg : 0 ≤ g) (hs : a+b+g ≤ 1)
    (hl : coshPair i j ≤ coshPair j l) (hm : coshPair i j ≤ coshPair j m) :
    coshPair i j ≤ coshPair j k := by
  have hlH : 1 ≤ H i j (chart i l) := by
    rw [cosine_rule_identity i j l (ne_of_gt hil)]
    have := div_nonneg (sub_nonneg.mpr hl) (le_of_lt (sub_pos.mpr hil))
    linarith
  have hmH : 1 ≤ H i j (chart i m) := by
    rw [cosine_rule_identity i j m (ne_of_gt him)]
    have := div_nonneg (sub_nonneg.mpr hm) (le_of_lt (sub_pos.mpr him))
    linarith
  have h := near_equality_comparison i j k l m a b g 0 hj hij hv ha hb hg hs
    (by norm_num) (by norm_num) (by simpa using hlH) (by simpa using hmH)
  rw [cosine_rule_identity i j k (ne_of_gt hik)] at h
  by_contra hlt
  have hneg := div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_not_ge hlt)) (sub_pos.mpr hik)
  linarith

/-- C in actual distances: nonnegative distances are essential for cosh. -/
theorem distance_comparison (i j k : Fin 4 → ℝ) (dij djk : ℝ)
    (hij : coshPair i j = Real.cosh dij) (hjk : coshPair j k = Real.cosh djk)
    (hdij : 0 ≤ dij) (hdjk : 0 ≤ djk) (h : coshPair i j ≤ coshPair j k) : dij ≤ djk := by
  rw [hij, hjk] at h
  simpa only [abs_of_nonneg hdij, abs_of_nonneg hdjk] using Real.cosh_le_cosh.mp h

/-- The coefficient form of the shortest-edge comparison in distances. -/
theorem shortest_edge_comparison (i j k l m : Fin 4 → ℝ) (a b g dij djk : ℝ)
    (hj : FixedSep.mink j j = -1) (hij : 1 < coshPair i j)
    (hik : 1 < coshPair i k) (hil : 1 < coshPair i l) (him : 1 < coshPair i m)
    (hv : chart i k = a • chart i j + b • chart i l + g • chart i m)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hg : 0 ≤ g) (hs : a+b+g ≤ 1)
    (hl : coshPair i j ≤ coshPair j l) (hm : coshPair i j ≤ coshPair j m)
    (hdij : 0 ≤ dij) (hdjk : 0 ≤ djk)
    (hdi : coshPair i j = Real.cosh dij) (hdk : coshPair j k = Real.cosh djk) :
    dij ≤ djk := by
  exact distance_comparison i j k dij djk hdi hdk hdij hdjk
    (shortest_cosh_comparison i j k l m a b g hj hij hik hil him hv ha hb hg hs hl hm)

theorem tanh_half (d : ℝ) : Real.tanh (d/2) = Real.sinh d / (Real.cosh d+1) := by
  have hs : Real.sinh d = 2 * Real.sinh (d/2) * Real.cosh (d/2) := by
    convert Real.sinh_two_mul (d/2) using 1 <;> congr 1 <;> ring
  have hc : Real.cosh d = Real.cosh (d/2)^2 + Real.sinh (d/2)^2 := by
    convert Real.cosh_two_mul (d/2) using 1 <;> congr 1 <;> ring
  have hid := Real.cosh_sq_sub_sinh_sq (d/2)
  have heq : Real.cosh (d/2)^2 + Real.sinh (d/2)^2 + 1 = 2 * Real.cosh (d/2)^2 := by
    linarith
  rw [hs, hc, heq, Real.tanh_eq_sinh_div_cosh]
  field_simp [ne_of_gt (Real.cosh_pos (d/2))]

theorem sinh_div_cosh_sub_one (d : ℝ) (hd : 0 < d) :
    Real.sinh d / (Real.cosh d-1) = 1 / Real.tanh (d/2) := by
  rw [tanh_half]
  have hs : Real.sinh d ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hd)
  have hc : Real.cosh d-1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.one_lt_cosh.mpr (ne_of_gt hd)))
  field_simp [hs, hc]
  nlinarith [Real.cosh_sq_sub_sinh_sq d]

theorem chart_centered (p : Fin 3 → ℝ) (c : ℝ) :
    chart ![0,0,0,1] ![p 0,p 1,p 2,c] = ![p 0/(c-1),p 1/(c-1),p 2/(c-1),0] := by
  ext n
  fin_cases n <;> simp [chart, coshPair, FixedSep.mink, div_eq_mul_inv] <;> ring

theorem chart_centered_halfAngle (u : Fin 3 → ℝ) (d : ℝ) (hd : 0 < d) :
    chart ![0,0,0,1] ![Real.sinh d*u 0,Real.sinh d*u 1,Real.sinh d*u 2,Real.cosh d] =
      ![u 0/Real.tanh (d/2),u 1/Real.tanh (d/2),u 2/Real.tanh (d/2),0] := by
  rw [chart_centered (fun n => Real.sinh d*u n)]
  have h := sinh_div_cosh_sub_one d hd
  ext n
  fin_cases n <;> dsimp
  all_goals first | rfl | simpa only [mul_div_right_comm, one_div_mul_eq_div] using congrArg (fun z => z * u _) h

theorem H_centered (u : Fin 3 → ℝ) (d : ℝ) (v : Fin 4 → ℝ) (hv : v 3 = 0) :
    H ![0,0,0,1] ![Real.sinh d*u 0,Real.sinh d*u 1,Real.sinh d*u 2,Real.cosh d] v =
      (Real.cosh d+1)*(1-Real.tanh (d/2)*Euclidean.dot u ![v 0,v 1,v 2]) := by
  rw [tanh_half]
  simp [H, coshPair, FixedSep.mink, Euclidean.dot, Fin.sum_univ_succ, hv]
  field_simp [ne_of_gt (show 0 < Real.cosh d+1 by positivity)]
  ring

theorem centered_unit (u : Fin 3 → ℝ) (d : ℝ) (hu : Euclidean.dot u u = 1) :
    FixedSep.mink ![Real.sinh d*u 0,Real.sinh d*u 1,Real.sinh d*u 2,Real.cosh d]
      ![Real.sinh d*u 0,Real.sinh d*u 1,Real.sinh d*u 2,Real.cosh d] = -1 := by
  have heq : FixedSep.mink ![Real.sinh d*u 0,Real.sinh d*u 1,Real.sinh d*u 2,Real.cosh d]
      ![Real.sinh d*u 0,Real.sinh d*u 1,Real.sinh d*u 2,Real.cosh d] =
      Real.sinh d^2 * Euclidean.dot u u - Real.cosh d^2 := by
    simp [FixedSep.mink, Euclidean.dot, Fin.sum_univ_succ]
    ring
  rw [heq, hu, mul_one]
  nlinarith [Real.cosh_sq_sub_sinh_sq d]

theorem centered_future_unit (u : Fin 3 → ℝ) (d : ℝ) (hu : Euclidean.dot u u = 1) :
    FutureUnitTimelike
      ![Real.sinh d*u 0,Real.sinh d*u 1,Real.sinh d*u 2,Real.cosh d] := by
  exact ⟨centered_unit u d hu, Real.cosh_pos d⟩

end
end Checkpoint.LargeSize
