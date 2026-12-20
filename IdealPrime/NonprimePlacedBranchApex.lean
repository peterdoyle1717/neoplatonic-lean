import IdealPrime.NonprimeActualOctahedronFrame
import IdealPrime.NonprimeTetrahedralTransition
import IdealPrime.NonprimeSecondApex

/-! Actual outward tetrahedral lift and its end-plane evaluations. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius

set_option maxHeartbeats 1200000 in
theorem ideal_tetrahedral_neighbor_apex {N M : Net} (hN : N.ClosedOriented)
    (hM : M.IsPrimeSixNet) (hV : M.V = 4)
    (L : IdealRealization N) (R : IdealRealization M)
    (hL : StrictlyConvex L) (hR : StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} {g : Fin M.V × Fin M.V × Fin M.V}
    (hf : f ∈ N.faces) (hg : g ∈ M.faces)
    (hA : R.vec g.1 = L.vec f.1) (hB : R.vec g.2.2 = L.vec f.2.1)
    (hC : R.vec g.2.1 = L.vec f.2.2) {d : Fin M.V} (hd : OffFace g d) :
    R.vec d = outwardApex (L.vec f.1) (L.vec f.2.1) (L.vec f.2.2) (idealFaceOutwardNormal L f) := by
  let A := L.vec f.1
  let B := L.vec f.2.1
  let C := L.vec f.2.2
  let D := R.vec d
  let P := A+B+C
  let n := idealFaceOutwardNormal L f
  let W := D-(1/2 : ℝ) • P
  let t := FixedSep.mink W n
  have hAA : FixedSep.mink A A = 0 := L.null _
  have hBB : FixedSep.mink B B = 0 := L.null _
  have hCC : FixedSep.mink C C = 0 := L.null _
  have hDD : FixedSep.mink D D = 0 := R.null _
  obtain ⟨hab,hbc,hca⟩ := face_adj hN hf
  have hAB : FixedSep.mink A B = -1 := L.equilateral _ _ hab
  have hAC : FixedSep.mink A C = -1 := L.equilateral _ _ hca.symm
  have hBC : FixedSep.mink B C = -1 := L.equilateral _ _ hbc
  obtain ⟨hs,han,hbn,hcn,_⟩ := ideal_face_outward_normal hN L hL hf
  have hAD : FixedSep.mink A D = -1 := by
    simpa only [hA,A,D] using R.equilateral g.1 d (prime_four_vertices_adjacent hM hV hd.1.symm)
  have hBD : FixedSep.mink B D = -1 := by
    simpa only [hB,B,D] using R.equilateral g.2.2 d (prime_four_vertices_adjacent hM hV hd.2.2.symm)
  have hCD : FixedSep.mink C D = -1 := by
    simpa only [hC,C,D] using R.equilateral g.2.1 d (prime_four_vertices_adjacent hM hV hd.2.1.symm)
  have hWa : FixedSep.mink W A = 0 := by
    simp only [W,P,FixedSep.mink,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hAD hAA hAB hAC ⊢
    linear_combination hAD-(hAA+hAB+hAC)/2
  have hWb : FixedSep.mink W B = 0 := by
    simp only [W,P,FixedSep.mink,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hBD hAB hBB hBC ⊢
    linear_combination hBD-(hAB+hBB+hBC)/2
  have hWc : FixedSep.mink W C = 0 := by
    simp only [W,P,FixedSep.mink,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hCD hAC hBC hCC ⊢
    linear_combination hCD-(hAC+hBC+hCC)/2
  have hW : W = t • n := lorentz_face_perp_line A B C n W hAA hBB hCC hAB hAC hBC
    han hbn hcn hs hWa hWb hWc
  have hsW : FixedSep.mink W W = 3/2 := by
    simp only [W,P,FixedSep.mink,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      at hDD hAD hBD hCD hAA hBB hCC hAB hAC hBC ⊢
    linear_combination hDD-hAD-hBD-hCD+(hAA+hBB+hCC+2*(hAB+hAC+hBC))/4
  have ht2 : t^2 = 3/2 := by
    rw [hW,mink_smul_right,mink_comm (t • n) n,mink_smul_right,hs] at hsW
    nlinarith only [hsW]
  have hRdet : 0 < det4 A C B D := by
    simpa only [faceDet,hA,hB,hC,A,B,C,D] using hR g hg d hd
  have hdet : det4 A B C D = -det4 A C B D := by
    simp only [FixedSep.Tests.det4_eq]
    ring
  have hDn : 0 < FixedSep.mink D n := by
    rw [mink_comm D n]
    change 0 < FixedSep.mink ((-(Real.sqrt 2)⁻¹) • faceNormal A B C) D
    rw [mink_comm,mink_smul_right,mink_comm D (faceNormal A B C)]
    rw [show FixedSep.mink (faceNormal A B C) D = det4 A B C D from mink_faceNormal _ _ _ _]
    rw [hdet,neg_mul_neg]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) hRdet
  have ht : 0 < t := by
    simp only [t,W,P,FixedSep.mink,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      at hDn han hbn hcn ⊢
    linarith only [hDn,han,hbn,hcn]
  have hk : 0 < Real.sqrt (3/2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hk2 : (Real.sqrt (3/2 : ℝ))^2 = 3/2 := Real.sq_sqrt (by norm_num)
  have ht' : t = Real.sqrt (3/2) := by nlinarith only [ht2,hk2,ht,hk]
  rw [ht'] at hW
  exact (eq_add_of_sub_eq hW).trans (add_comm _ _)

theorem ideal_branch_apex_end_evaluations {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    let A := R.vec f.1
    let B := R.vec f.2.1
    let C := R.vec f.2.2
    let P := A+B+C
    let n := idealFaceOutwardNormal R f
    let F := (Real.sqrt 2) • n
    let D := outwardApex A B C n
    let E := reflectedApex A B D C
    FixedSep.mink P D = -3 ∧ FixedSep.mink P E = -5 ∧
      FixedSep.mink F D = Real.sqrt 3 ∧ FixedSep.mink F E = Real.sqrt 3 := by
  intro A B C P n F D E
  obtain ⟨hn,han,hbn,hcn,_⟩ := ideal_face_outward_normal hN R hR hf
  obtain ⟨_,_,hAD,hBD,hCD,_⟩ := ideal_face_outward_apex hN R hR hf
  obtain ⟨_,_,_,_,_,hnE⟩ := ideal_face_second_apex hN R hR hf
  obtain ⟨hab,hbc,hca⟩ := face_adj hN hf
  have hAA : FixedSep.mink A A = 0 := R.null _
  have hBB : FixedSep.mink B B = 0 := R.null _
  have hCC : FixedSep.mink C C = 0 := R.null _
  have hAB : FixedSep.mink A B = -1 := R.equilateral _ _ hab
  have hAC : FixedSep.mink A C = -1 := R.equilateral _ _ hca.symm
  have hBC : FixedSep.mink B C = -1 := R.equilateral _ _ hbc
  have hPD : FixedSep.mink P D = -3 := by
    simp only [P,FixedSep.mink,Pi.add_apply] at hAD hBD hCD ⊢
    linear_combination hAD+hBD+hCD
  have hPE : FixedSep.mink P E = -5 := by
    simp only [E,reflectedApex,P,FixedSep.mink,Pi.add_apply,Pi.sub_apply]
      at hPD hAA hBB hCC hAB hAC hBC ⊢
    linear_combination hPD+hAA+hBB-hCC+2*hAB
  have hnD : FixedSep.mink n D = Real.sqrt (3/2) := by
    simp only [D,outwardApex,FixedSep.mink,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hn han hbn hcn ⊢
    linear_combination (han+hbn+hcn)/2+(Real.sqrt (3/2))*hn
  have hroot : Real.sqrt 2 * Real.sqrt (3/2) = Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨hPD,hPE,?_,?_⟩
  · rw [show F = (Real.sqrt 2) • n from rfl, mink_comm, mink_smul_right,mink_comm D n,hnD,hroot]
  · rw [show F = (Real.sqrt 2) • n from rfl, mink_comm, mink_smul_right,mink_comm E n,hnE,hroot]

end IdealPrime.Nonprime
