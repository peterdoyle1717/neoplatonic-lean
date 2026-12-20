import IdealPrime.NonprimeApex
import FixedSep.Nondeg
import FiniteRadius.Statement

/-! The outward regular ideal tetrahedron at an actual listed face. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FixedSep.Tests FiniteRadius

theorem ideal_face_normal_data {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    let A := R.vec f.1
    let B := R.vec f.2.1
    let C := R.vec f.2.2
    let m := faceNormal A B C
    FixedSep.mink m m = 2 ∧ FixedSep.mink m A = 0 ∧ FixedSep.mink m B = 0 ∧ FixedSep.mink m C = 0 := by
  intro A B C m
  have hma : FixedSep.mink m A = 0 := by
    rw [show FixedSep.mink m A = det4 A B C A from mink_faceNormal A B C A]
    exact Matrix.det_zero_of_row_eq (i := (3 : Fin 4)) (j := 0) (by decide) rfl
  have hmb : FixedSep.mink m B = 0 := by
    rw [show FixedSep.mink m B = det4 A B C B from mink_faceNormal A B C B]
    exact Matrix.det_zero_of_row_eq (i := (3 : Fin 4)) (j := 1) (by decide) rfl
  have hmc : FixedSep.mink m C = 0 := by
    rw [show FixedSep.mink m C = det4 A B C C from mink_faceNormal A B C C]
    exact Matrix.det_zero_of_row_eq (i := (3 : Fin 4)) (j := 2) (by decide) rfl
  refine ⟨?_,hma,hmb,hmc⟩
  obtain ⟨v,hv⟩ := exists_offFace_of_closedOriented hN f
  let W := R.vec v
  let D := det4 A B C W
  have hd : 0 < D := hR f hf v hv
  have hAA : FixedSep.mink A A = 0 := R.null _
  have hBB : FixedSep.mink B B = 0 := R.null _
  have hCC : FixedSep.mink C C = 0 := R.null _
  obtain ⟨hab,hbc,hca⟩ := face_adj hN hf
  have hAB : FixedSep.mink A B = -1 := R.equilateral _ _ hab
  have hAC : FixedSep.mink A C = -1 := R.equilateral _ _ hca.symm
  have hBC : FixedSep.mink B C = -1 := R.equilateral _ _ hbc
  have hBA : FixedSep.mink B A = -1 := (mink_comm B A).trans hAB
  have hCA : FixedSep.mink C A = -1 := (mink_comm C A).trans hAC
  have hCB : FixedSep.mink C B = -1 := (mink_comm C B).trans hBC
  have hmW : FixedSep.mink m W = D := mink_faceNormal A B C W
  have hmm : det4 A B C m = FixedSep.mink m m := (mink_faceNormal A B C m).symm
  have hGram := gram_det A B C m A B C W
  rw [hmm,hAA,hAB,hAC,hBA,hBB,hBC,hCA,hCB,hCC,hma,hmb,hmc,hmW] at hGram
  change FixedSep.mink m m * D = _ at hGram
  apply mul_right_cancel₀ hd.ne'
  rw [hGram]
  simp [det4_eq]
  ring

noncomputable def idealFaceOutwardNormal {N : Net} (R : IdealRealization N)
    (f : Fin N.V × Fin N.V × Fin N.V) : Fin 4 → ℝ :=
  (-(Real.sqrt 2)⁻¹) • faceNormal (R.vec f.1) (R.vec f.2.1) (R.vec f.2.2)

theorem ideal_face_outward_normal {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    let n := idealFaceOutwardNormal R f
    FixedSep.mink n n = 1 ∧ FixedSep.mink (R.vec f.1) n = 0 ∧ FixedSep.mink (R.vec f.2.1) n = 0 ∧
      FixedSep.mink (R.vec f.2.2) n = 0 ∧ ∀ v, OffFace f v → FixedSep.mink n (R.vec v) < 0 := by
  intro n
  obtain ⟨hm,hma,hmb,hmc⟩ := ideal_face_normal_data hN R hR hf
  let m := faceNormal (R.vec f.1) (R.vec f.2.1) (R.vec f.2.2)
  let k : ℝ := (Real.sqrt 2)⁻¹
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hk : 0 < k := inv_pos.mpr hs
  have hl (z : Fin 4 → ℝ) : FixedSep.mink n z = -k * FixedSep.mink m z := by
    rw [mink_comm n z]
    change FixedSep.mink z ((-k) • m) = _
    rw [mink_smul_right,mink_comm z m]
  have hr (z : Fin 4 → ℝ) : FixedSep.mink z n = -k * FixedSep.mink z m := by
    rw [mink_comm z n,hl,mink_comm m z]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hl,hr]
    rw [show FixedSep.mink m m = 2 from hm]
    dsimp [k]
    field_simp [hs.ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · rw [hr,mink_comm _ m,show FixedSep.mink m (R.vec f.1) = 0 from hma,mul_zero]
  · rw [hr,mink_comm _ m,show FixedSep.mink m (R.vec f.2.1) = 0 from hmb,mul_zero]
  · rw [hr,mink_comm _ m,show FixedSep.mink m (R.vec f.2.2) = 0 from hmc,mul_zero]
  · intro v hv
    rw [hl,show FixedSep.mink m (R.vec v) = faceDet R f v from mink_faceNormal _ _ _ _]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) (hR f hf v hv)

theorem ideal_face_outward_apex {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    let A := R.vec f.1
    let B := R.vec f.2.1
    let C := R.vec f.2.2
    let n := idealFaceOutwardNormal R f
    let d := outwardApex A B C n
    FixedSep.mink d d = 0 ∧ 0 < d 3 ∧ FixedSep.mink A d = -1 ∧ FixedSep.mink B d = -1 ∧ FixedSep.mink C d = -1 ∧
      0 < FixedSep.mink n d := by
  intro A B C n d
  obtain ⟨hn,han,hbn,hcn,_⟩ := ideal_face_outward_normal hN R hR hf
  obtain ⟨hab,hbc,hca⟩ := face_adj hN hf
  obtain ⟨hd,had,hbd,hcd,hdn⟩ := outwardApex_gram A B C n
    (R.null _) (R.null _) (R.null _) (R.equilateral _ _ hab) (R.equilateral _ _ hca.symm)
    (R.equilateral _ _ hbc) han hbn hcn hn
  have hneg : FixedSep.mink A d < 0 := by
    rw [show FixedSep.mink A d = -1 from had]
    norm_num
  refine ⟨hd,future_of_negative_pairing (R.null f.1) hd (R.future f.1) hneg,had,hbd,hcd,?_⟩
  rw [mink_comm n d,show FixedSep.mink d n = Real.sqrt (3 / 2) from hdn]
  positivity

end IdealPrime.Nonprime
