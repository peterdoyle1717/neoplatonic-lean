import FixedSep.Statement
import Lob.CP

/-! Reverse Cauchy and its equality case on the future unit hyperboloid. -/
namespace FixedSep

/-- Reverse Cauchy on the existing future unit hyperboloid. -/
theorem neg_mink_ge_one_of_future_unit (x y : Fin 4 → ℝ)
    (hx : FutureUnitTimelike x) (hy : FutureUnitTimelike y) : 1 ≤ -mink x y := by
  rcases hx with ⟨hx,hxt⟩
  rcases hy with ⟨hy,hyt⟩
  change FixedSep.mink x x = -1 at hx
  change FixedSep.mink y y = -1 at hy
  simp only [FixedSep.mink] at hx hy
  have hxt1 : 1 ≤ x 3 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
  have hyt1 : 1 ≤ y 3 := by nlinarith [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2)]
  have hprod : 1 ≤ x 3*y 3 := by nlinarith
  have hcs : (x 0*y 0+x 1*y 1+x 2*y 2)^2 ≤
      (x 0^2+x 1^2+x 2^2)*(y 0^2+y 1^2+y 2^2) := by
    nlinarith only [sq_nonneg (x 0*y 1-x 1*y 0),
      sq_nonneg (x 0*y 2-x 2*y 0),sq_nonneg (x 1*y 2-x 2*y 1)]
  have hx' : x 0^2+x 1^2+x 2^2 = x 3^2-1 := by nlinarith only [hx]
  have hy' : y 0^2+y 1^2+y 2^2 = y 3^2-1 := by nlinarith only [hy]
  rw [hx',hy'] at hcs
  unfold FixedSep.mink
  by_contra hn
  have hdot : x 3*y 3-1 < x 0*y 0+x 1*y 1+x 2*y 2 := by linarith
  have hsq := mul_pos (sub_pos.mpr hdot)
    (show 0 < (x 0*y 0+x 1*y 1+x 2*y 2)+(x 3*y 3-1) by linarith)
  nlinarith only [hcs,hsq,sq_nonneg (x 3-y 3)]

theorem eq_of_neg_mink_eq_one {x y : Fin 4 → ℝ}
    (hx : FutureUnitTimelike x) (hy : FutureUnitTimelike y) (h : -mink x y = 1) :
    x = y := by
  have hx' : x 0^2+x 1^2+x 2^2 = x 3^2-1 := by
    have hxx : FixedSep.mink x x = -1 := hx.1
    simp only [FixedSep.mink] at hxx
    nlinarith only [hxx]
  have hy' : y 0^2+y 1^2+y 2^2 = y 3^2-1 := by
    have hyy : FixedSep.mink y y = -1 := hy.1
    simp only [FixedSep.mink] at hyy
    nlinarith only [hyy]
  have hdot : x 0*y 0+x 1*y 1+x 2*y 2 = x 3*y 3-1 := by
    simp only [FixedSep.mink] at h
    linarith
  have hcs : (x 0*y 0+x 1*y 1+x 2*y 2)^2 ≤
      (x 0^2+x 1^2+x 2^2)*(y 0^2+y 1^2+y 2^2) := by
    nlinarith only [sq_nonneg (x 0*y 1-x 1*y 0),
      sq_nonneg (x 0*y 2-x 2*y 0), sq_nonneg (x 1*y 2-x 2*y 1)]
  rw [hx', hy', hdot] at hcs
  have htime : x 3 = y 3 := by nlinarith only [hcs, sq_nonneg (x 3-y 3)]
  rw [htime] at hx' hdot
  have hspace : (x 0-y 0)^2+(x 1-y 1)^2+(x 2-y 2)^2 = 0 := by
    nlinarith only [hx', hy', hdot]
  funext i
  fin_cases i
  · change x 0 = y 0
    nlinarith only [hspace, sq_nonneg (x 0-y 0), sq_nonneg (x 1-y 1), sq_nonneg (x 2-y 2)]
  · change x 1 = y 1
    nlinarith only [hspace, sq_nonneg (x 0-y 0), sq_nonneg (x 1-y 1), sq_nonneg (x 2-y 2)]
  · change x 2 = y 2
    nlinarith only [hspace, sq_nonneg (x 0-y 0), sq_nonneg (x 1-y 1), sq_nonneg (x 2-y 2)]
  · exact htime

end FixedSep
