import IdealPrime.NonprimeUnitEdgeFoot

/-! The unit normalization of a positive combination on a listed triangle. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius

theorem ideal_unit_open_face_foot {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let A := R.vec f.1
    let B := R.vec f.2.1
    let C := R.vec f.2.2
    let P := a • A + b • B + c • C
    let q := (Real.sqrt (2*(a*b+b*c+c*a)))⁻¹ • P
    let α := a*A 3/P 3
    let β := b*B 3/P 3
    let γ := c*C 3/P 3
    q ∈ idealUnitCore R ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧ α+β+γ = 1 ∧
      klein q = α • klein A + β • klein B + γ • klein C := by
  intro A B C P q α β γ
  let k := Real.sqrt (2*(a*b+b*c+c*a))
  have hsum : 0 < 2*(a*b+b*c+c*a) := by positivity
  have hk : 0 < k := Real.sqrt_pos.mpr hsum
  have hk2 : k^2 = 2*(a*b+b*c+c*a) := Real.sq_sqrt hsum.le
  have hAt : 0 < A 3 := R.future _
  have hBt : 0 < B 3 := R.future _
  have hCt : 0 < C 3 := R.future _
  have hPt : 0 < P 3 := by
    change 0 < a*A 3+b*B 3+c*C 3
    positivity
  have hqt : 0 < q 3 := mul_pos (inv_pos.mpr hk) hPt
  obtain ⟨hab,hbc,hca⟩ := face_adj hN hf
  have hAA : FixedSep.mink A A = 0 := R.null _
  have hBB : FixedSep.mink B B = 0 := R.null _
  have hCC : FixedSep.mink C C = 0 := R.null _
  have hAB : FixedSep.mink A B = -1 := R.equilateral _ _ hab
  have hBC : FixedSep.mink B C = -1 := R.equilateral _ _ hbc
  have hAC : FixedSep.mink A C = -1 := R.equilateral _ _ hca.symm
  have hPP : FixedSep.mink P P = -(2*(a*b+b*c+c*a)) := by
    simp only [P,FixedSep.mink,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      at hAA hBB hCC hAB hBC hAC ⊢
    linear_combination a^2*hAA+b^2*hBB+c^2*hCC+2*a*b*hAB+2*b*c*hBC+2*a*c*hAC
  have hqq : FixedSep.mink q q = -1 := by
    change FixedSep.mink (k⁻¹ • P) (k⁻¹ • P) = -1
    rw [mink_smul_right,mink_comm (k⁻¹ • _) _,mink_smul_right,hPP]
    field_simp [hk.ne']
    linarith only [hk2]
  have hq : q ∈ idealUnitCore R := by
    refine ⟨⟨hqq,hqt⟩,(klein_mem_hull_iff_nonneg_sum R.vec R.future q hqt).mpr ?_⟩
    classical
    let coefficient (i : Fin N.V) := (if i = f.1 then k⁻¹*a else 0) +
      (if i = f.2.1 then k⁻¹*b else 0) + (if i = f.2.2 then k⁻¹*c else 0)
    refine ⟨coefficient,fun i => ?_,?_⟩
    · dsimp [coefficient]
      positivity
    · simp [coefficient,add_smul,Finset.sum_add_distrib,ite_smul,
        q,P,A,B,C,k,smul_add,smul_smul]
  have hal : 0 < α := div_pos (mul_pos ha hAt) hPt
  have hbe : 0 < β := div_pos (mul_pos hb hBt) hPt
  have hga : 0 < γ := div_pos (mul_pos hc hCt) hPt
  have habc : α+β+γ = 1 := by
    change a*A 3/P 3+b*B 3/P 3+c*C 3/P 3 = 1
    rw [← add_div,← add_div]
    exact div_self hPt.ne'
  refine ⟨hq,hal,hbe,hga,habc,?_⟩
  funext i
  change (k⁻¹*P (Fin.castSucc i))/(k⁻¹*P 3) =
    (a*A 3/P 3)*(A (Fin.castSucc i)/A 3) +
      (b*B 3/P 3)*(B (Fin.castSucc i)/B 3) + (c*C 3/P 3)*(C (Fin.castSucc i)/C 3)
  field_simp [hk.ne',hPt.ne',hAt.ne',hBt.ne',hCt.ne']
  simp only [P,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

end IdealPrime.Nonprime
