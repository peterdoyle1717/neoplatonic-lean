import IdealPrime.NonprimeActualContact
import IdealPrime.NonprimeFiniteLorentz

/-! Proper Lorentz alignment of actual faces in opposite seam orders. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FixedSep.Tests Matrix

private theorem face_outward_det {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    det4 (R.vec f.1) (R.vec f.2.1) (R.vec f.2.2) (idealFaceOutwardNormal R f) =
      -Real.sqrt 2 := by
  obtain ⟨hm,_,_,_⟩ := ideal_face_normal_data hN R hR hf
  rw [← FiniteRadius.mink_faceNormal]
  let m := FiniteRadius.faceNormal (R.vec f.1) (R.vec f.2.1) (R.vec f.2.2)
  change FixedSep.mink m (-(Real.sqrt 2)⁻¹ • m) = _
  rw [mink_smul_right,show FixedSep.mink m m = 2 from hm]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  field_simp [show Real.sqrt 2 ≠ 0 by positivity]
  nlinarith

private theorem seam_frame_gram (a b c n : Fin 4 → ℝ)
    (ha : FixedSep.mink a a = 0) (hb : FixedSep.mink b b = 0) (hc : FixedSep.mink c c = 0)
    (hab : FixedSep.mink a b = -1) (hac : FixedSep.mink a c = -1) (hbc : FixedSep.mink b c = -1)
    (han : FixedSep.mink a n = 0) (hbn : FixedSep.mink b n = 0) (hcn : FixedSep.mink c n = 0)
    (hn : FixedSep.mink n n = 1) (i j : Fin 4) :
    FixedSep.mink (![a,b,c,n] i) (![a,b,c,n] j) =
      if i = 3 ∧ j = 3 then 1 else if i = 3 ∨ j = 3 ∨ i = j then 0 else -1 := by
  have hba := (mink_comm b a).trans hab
  have hca := (mink_comm c a).trans hac
  have hcb := (mink_comm c b).trans hbc
  have hna := (mink_comm n a).trans han
  have hnb := (mink_comm n b).trans hbn
  have hnc := (mink_comm n c).trans hcn
  fin_cases i <;> fin_cases j <;>
    simp [ha,hb,hc,hab,hac,hbc,hba,hca,hcb,han,hbn,hcn,hna,hnb,hnc,hn]

private theorem seam_frame_centroid (a b c n : Fin 4 → ℝ) :
    (Matrix.of ![a,b,c,n])ᵀ *ᵥ ![(Real.sqrt 6)⁻¹,(Real.sqrt 6)⁻¹,(Real.sqrt 6)⁻¹,0] =
      (Real.sqrt 6)⁻¹ • (a+b+c) := by
  ext i
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  ring

theorem exists_ideal_seam_alignment {N M : Net} (hN : N.ClosedOriented) (hM : M.ClosedOriented)
    (L : IdealRealization N) (R : IdealRealization M)
    (hL : FixedSep.StrictlyConvex L) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} {g : Fin M.V × Fin M.V × Fin M.V}
    (hf : f ∈ N.faces) (hg : g ∈ M.faces) :
    let nL := idealFaceOutwardNormal L f
    let nR := idealFaceOutwardNormal R g
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, IsProperLorentz A ∧
      A *ᵥ R.vec g.1 = L.vec f.1 ∧ A *ᵥ R.vec g.2.2 = L.vec f.2.1 ∧
      A *ᵥ R.vec g.2.1 = L.vec f.2.2 ∧ A *ᵥ nR = -nL ∧
      ∀ v, OffFace g v → 0 < FixedSep.mink nL (A *ᵥ R.vec v) := by
  intro nL nR
  let A := L.vec f.1
  let B := L.vec f.2.1
  let C := L.vec f.2.2
  let a := R.vec g.1
  let b := R.vec g.2.1
  let c := R.vec g.2.2
  let S := Matrix.of ![a,c,b,nR]
  let T := Matrix.of ![A,B,C,-nL]
  let α : Fin 4 → ℝ := ![(Real.sqrt 6)⁻¹,(Real.sqrt 6)⁻¹,(Real.sqrt 6)⁻¹,0]
  obtain ⟨hln,hAn,hBn,hCn,_⟩ := ideal_face_outward_normal hN L hL hf
  obtain ⟨hrn,han,hbn,hcn,hrside⟩ := ideal_face_outward_normal hM R hR hg
  obtain ⟨hAB,hBC,hCA⟩ := face_adj hN hf
  obtain ⟨hab,hbc,hca⟩ := face_adj hM hg
  change FixedSep.mink nL nL = 1 at hln
  have hneg (u : Fin 4 → ℝ) : FixedSep.mink u (-nL) = -FixedSep.mink u nL := by
    simp only [FixedSep.mink,Pi.neg_apply]
    ring
  have hnn : FixedSep.mink (-nL) (-nL) = 1 := by
    rw [hneg,mink_comm (-nL) nL,hneg,hln,neg_neg]
  have hdetS : S.det = Real.sqrt 2 := by
    change det4 a c b nR = _
    have hs : det4 a c b nR = -det4 a b c nR := by simp only [det4_eq]; ring
    rw [hs,show det4 a b c nR = -Real.sqrt 2 from face_outward_det hM R hR hg,neg_neg]
  have hdetT : T.det = Real.sqrt 2 := by
    change det4 A B C (-nL) = _
    have ht : det4 A B C (-nL) = -det4 A B C nL := by
      simp only [det4_eq,Pi.neg_apply]
      ring
    rw [ht,show det4 A B C nL = -Real.sqrt 2 from face_outward_det hN L hL hf,neg_neg]
  have hgram (i j : Fin 4) : FixedSep.mink (S i) (S j) = FixedSep.mink (T i) (T j) := by
    change FixedSep.mink (![a,c,b,nR] i) (![a,c,b,nR] j) =
      FixedSep.mink (![A,B,C,-nL] i) (![A,B,C,-nL] j)
    have hnegzero (u : Fin 4 → ℝ) (hu : FixedSep.mink u nL = 0) :
        FixedSep.mink u (-nL) = 0 := by rw [hneg,hu,neg_zero]
    rw [seam_frame_gram a c b nR (R.null _) (R.null _) (R.null _)
      (R.equilateral _ _ hca.symm) (R.equilateral _ _ hab) (R.equilateral _ _ hbc.symm)
      han hcn hbn hrn, seam_frame_gram A B C (-nL) (L.null _) (L.null _) (L.null _)
      (L.equilateral _ _ hAB) (L.equilateral _ _ hCA.symm) (L.equilateral _ _ hBC)
      (hnegzero A hAn) (hnegzero B hBn) (hnegzero C hCn) hnn]
  have hSfuture : FutureUnitTimelike (Sᵀ *ᵥ α) := by
    change FutureUnitTimelike ((Matrix.of ![a,c,b,nR])ᵀ *ᵥ _)
    rw [seam_frame_centroid,add_right_comm a c b]
    exact (ideal_face_centroid_mem_core hM R hg).1
  have hTfuture : FutureUnitTimelike (Tᵀ *ᵥ α) := by
    change FutureUnitTimelike ((Matrix.of ![A,B,C,-nL])ᵀ *ᵥ _)
    rw [seam_frame_centroid]
    exact (ideal_face_centroid_mem_core hN L hf).1
  obtain ⟨P,hP,hrows⟩ := exists_proper_lorentz_align_rows S T
    (by rw [hdetS]; positivity) (hdetT.trans hdetS.symm) hgram α hSfuture hTfuture
  have hnormal : P *ᵥ nR = -nL := hrows 3
  refine ⟨P,hP,hrows 0,hrows 1,hrows 2,hnormal,fun v hv => ?_⟩
  have hv' : FixedSep.mink nR (R.vec v) < 0 := hrside v hv
  have hside := hP.1 nR (R.vec v)
  rw [hnormal,mink_comm (-nL) _,hneg,mink_comm _ nL] at hside
  linarith

end IdealPrime.Nonprime
