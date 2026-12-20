import IdealPrime.NonprimeActualApex

/-! The second outward ideal tetrahedron and its two supporting planes. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius

theorem ideal_face_second_apex {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    let A := R.vec f.1
    let B := R.vec f.2.1
    let C := R.vec f.2.2
    let n := idealFaceOutwardNormal R f
    let D := outwardApex A B C n
    let E := reflectedApex A B D C
    FixedSep.mink E E = 0 ∧ 0 < E 3 ∧ FixedSep.mink A E = -1 ∧ FixedSep.mink B E = -1 ∧
      FixedSep.mink D E = -1 ∧ FixedSep.mink n E = Real.sqrt (3 / 2) := by
  intro A B C n D E
  obtain ⟨hd,_,had,hbd,hcd,_⟩ := ideal_face_outward_apex hN R hR hf
  obtain ⟨hn,han,hbn,hcn,_⟩ := ideal_face_outward_normal hN R hR hf
  obtain ⟨hab,hbc,hca⟩ := face_adj hN hf
  have hdc : FixedSep.mink D C = -1 := (mink_comm _ _).trans hcd
  obtain ⟨he,hae,hbe,hde⟩ := reflectedApex_gram A B D C (R.null _) (R.null _) hd (R.null _)
    (R.equilateral _ _ hab) had hbd (R.equilateral _ _ hca.symm) (R.equilateral _ _ hbc) hdc
  have hneg : FixedSep.mink A E < 0 := by
    rw [show FixedSep.mink A E = -1 from hae]
    norm_num
  exact ⟨he,future_of_negative_pairing (R.null _) he (R.future _) hneg,hae,hbe,hde,
    (mink_comm n E).trans (secondApex_normal A B C n han hbn hcn hn)⟩

theorem ideal_second_seam_separator {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    let A := R.vec f.1
    let B := R.vec f.2.1
    let C := R.vec f.2.2
    let D := outwardApex A B C (idealFaceOutwardNormal R f)
    let E := reflectedApex A B D C
    let M := E - C
    FixedSep.mink M A = 0 ∧ FixedSep.mink M B = 0 ∧ FixedSep.mink M D = 0 ∧
      FixedSep.mink M C = -3 ∧ FixedSep.mink M E = 3 := by
  intro A B C D E M
  obtain ⟨he,_,hae,hbe,hde,_⟩ := ideal_face_second_apex hN R hR hf
  obtain ⟨_,_,_,_,hcd,_⟩ := ideal_face_outward_apex hN R hR hf
  obtain ⟨_,hbc,hca⟩ := face_adj hN hf
  have hac : FixedSep.mink A C = -1 := R.equilateral _ _ hca.symm
  have hbc' : FixedSep.mink B C = -1 := R.equilateral _ _ hbc
  have hdc : FixedSep.mink D C = -1 := (mink_comm _ _).trans hcd
  have hcc : FixedSep.mink C C = 0 := R.null _
  have hec : FixedSep.mink E C = -3 := by
    change FixedSep.mink (reflectedApex A B D C) C = -3
    simp only [reflectedApex,FixedSep.mink,Pi.add_apply,Pi.sub_apply] at hac hbc' hdc hcc ⊢
    linear_combination hac + hbc' + hdc - hcc
  have hl (x : Fin 4 → ℝ) : FixedSep.mink M x = FixedSep.mink E x - FixedSep.mink C x := by
    change FixedSep.mink (E-C) x = _
    simp only [FixedSep.mink,Pi.sub_apply]
    ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hl,mink_comm E A,mink_comm C A]
    linarith
  · rw [hl,mink_comm E B,mink_comm C B]
    linarith
  · rw [hl,mink_comm E D]
    linarith
  · rw [hl,hec,hcc]
    norm_num
  · rw [hl,mink_comm C E]
    linarith

end IdealPrime.Nonprime
