import Checkpoint.LargeSizeTrig

namespace Checkpoint.LargeSize

/-- The comparison-triangle angle is at most pi/3 for two radii at least one. -/
theorem comparison_angle_le (r s theta : ℝ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (ht : 0 ≤ theta) (htpi : theta ≤ Real.pi)
    (hcos : 2*r*s*Real.cos theta = r^2+s^2-1) : theta ≤ Real.pi/3 := by
  have hrs : 1 ≤ r*s := by nlinarith
  have hc : 1/2 ≤ Real.cos theta := by
    have hdiff := sq_nonneg (r-s)
    have hpos := mul_pos (show 0 < r by linarith) (show 0 < s by linarith)
    by_contra hn
    have hmul := mul_pos hpos (show 0 < 1-2*Real.cos theta by linarith)
    nlinarith
  by_contra hn
  have hangle : Real.pi/3 < theta := lt_of_not_ge hn
  have hstrict := Real.cos_lt_cos_of_nonneg_of_le_pi
    (show 0 ≤ Real.pi/3 by positivity) htpi hangle
  rw [Real.cos_pi_div_three] at hstrict
  linarith

theorem comparison_angle_eq (r s : ℝ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hcos : 2*r*s*Real.cos (Real.pi/3) = r^2+s^2-1) : r=1 ∧ s=1 := by
  rw [Real.cos_pi_div_three] at hcos
  have hrs : 1 ≤ r*s := by nlinarith
  have hdiff := sq_nonneg (r-s)
  have heq : r=s := by nlinarith
  constructor <;> nlinarith

/-- The counting step uses an explicit angle sum, without a polygon convention. -/
theorem angle_count_ge_six {n : ℕ} (theta : Fin n → ℝ)
    (hbound : ∀ i, theta i ≤ Real.pi/3)
    (hsum : ∑ i, theta i = 2*Real.pi) : 6 ≤ n := by
  have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hbound i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hle
  have hn : (6:ℝ) ≤ n := by nlinarith [Real.pi_pos]
  exact_mod_cast hn

theorem angle_count_eq_six {n : ℕ} (theta : Fin n → ℝ)
    (hbound : ∀ i, theta i ≤ Real.pi/3)
    (hsum : ∑ i, theta i = 2*Real.pi) (hn : n ≤ 6) :
    n=6 ∧ ∀ i, theta i = Real.pi/3 := by
  have hn6 : n=6 := Nat.le_antisymm hn (angle_count_ge_six theta hbound hsum)
  refine ⟨hn6,?_⟩
  have hzero : ∑ i, (Real.pi/3-theta i) = 0 := by
    rw [Finset.sum_sub_distrib,hsum]
    simp [hn6]
    <;> ring
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ Real.pi/3-theta i := by
    intro i _
    exact sub_nonneg.mpr (hbound i)
  have heq := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
  intro i
  have hi := heq i (Finset.mem_univ i)
  linarith

end Checkpoint.LargeSize
