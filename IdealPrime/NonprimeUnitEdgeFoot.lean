import IdealPrime.NonprimeActualContact

/-! Normalized points on the open edge and their exact Klein coefficients. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius

theorem ideal_unit_open_edge_foot {N : Net} (R : IdealRealization N) {a b : Fin N.V}
    (hab : N.graph.Adj a b) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    let A := R.vec a
    let B := R.vec b
    let q := (Real.sqrt (2*s*t))⁻¹ • (s • A + t • B)
    let α := (s*A 3)/(s*A 3+t*B 3)
    let β := (t*B 3)/(s*A 3+t*B 3)
    q ∈ idealUnitCore R ∧ 0 < α ∧ 0 < β ∧ α+β = 1 ∧
      klein q = α • klein A + β • klein B := by
  intro A B q α β
  let r := Real.sqrt (2*s*t)
  have hprod : 0 < 2*s*t := by positivity
  have hr : 0 < r := Real.sqrt_pos.mpr hprod
  have hr2 : r^2 = 2*s*t := Real.sq_sqrt hprod.le
  have hAt : 0 < A 3 := R.future a
  have hBt : 0 < B 3 := R.future b
  have htime : 0 < s*A 3+t*B 3 := by positivity
  have hqt : 0 < q 3 := by
    change 0 < r⁻¹*(s*A 3+t*B 3)
    exact mul_pos (inv_pos.mpr hr) htime
  have haa : FixedSep.mink A A = 0 := R.null a
  have hbb : FixedSep.mink B B = 0 := R.null b
  have hab' : FixedSep.mink A B = -1 := R.equilateral a b hab
  have hXX : FixedSep.mink (s • A+t • B) (s • A+t • B) = -(2*s*t) := by
    simp only [FixedSep.mink,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at haa hbb hab' ⊢
    linear_combination s^2*haa+t^2*hbb+2*s*t*hab'
  have hqq : FixedSep.mink q q = -1 := by
    change FixedSep.mink (r⁻¹ • (s • A+t • B)) (r⁻¹ • (s • A+t • B)) = -1
    rw [mink_smul_right,mink_comm (r⁻¹ • _) _,mink_smul_right,hXX]
    field_simp [hr.ne']
    linarith only [hr2]
  have hq : q ∈ idealUnitCore R := by
    refine ⟨⟨hqq,hqt⟩,(klein_mem_hull_iff_nonneg_sum R.vec R.future q hqt).mpr ?_⟩
    classical
    let coefficient (i : Fin N.V) := (if i = a then r⁻¹*s else 0) +
      (if i = b then r⁻¹*t else 0)
    refine ⟨coefficient,fun i => ?_,?_⟩
    · dsimp [coefficient]
      positivity
    · change q = ∑ i, coefficient i • R.vec i
      simp [coefficient,add_smul,Finset.sum_add_distrib,ite_smul,q,A,B,r,smul_add,smul_smul]
  have hal : 0 < α := div_pos (mul_pos hs hAt) htime
  have hbe : 0 < β := div_pos (mul_pos ht hBt) htime
  have hab_sum : α+β = 1 := by
    change (s*A 3)/(s*A 3+t*B 3)+(t*B 3)/(s*A 3+t*B 3) = 1
    rw [← add_div,div_self htime.ne']
  refine ⟨hq,hal,hbe,hab_sum,?_⟩
  funext i
  change (r⁻¹*(s*A (Fin.castSucc i)+t*B (Fin.castSucc i)))/(r⁻¹*(s*A 3+t*B 3)) =
    (s*A 3)/(s*A 3+t*B 3)*(A (Fin.castSucc i)/A 3) +
      (t*B 3)/(s*A 3+t*B 3)*(B (Fin.castSucc i)/B 3)
  field_simp [hr.ne',htime.ne',hAt.ne',hBt.ne']

end IdealPrime.Nonprime
