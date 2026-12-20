import IdealPrime.NonprimeActualOctahedronGram
import IdealPrime.NonprimeOctahedronSeamStep
import IdealPrime.NonprimeCyclicEdgeContact

/-! The exact opposite-face step in the actual oriented ideal octahedron. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius

theorem ideal_outward_normal_reverse {N M : Net} (L : IdealRealization N) (R : IdealRealization M)
    (a b c : Fin N.V) (i j k : Fin M.V)
    (ha : R.vec i = L.vec a) (hb : R.vec k = L.vec b) (hc : R.vec j = L.vec c) :
    idealFaceOutwardNormal R (i,j,k) = -idealFaceOutwardNormal L (a,b,c) := by
  have hdet (z : Fin 4 → ℝ) :
      det4 (L.vec a) (L.vec c) (L.vec b) z = -det4 (L.vec a) (L.vec b) (L.vec c) z := by
    simp only [FixedSep.Tests.det4_eq]
    ring
  funext l
  simp only [idealFaceOutwardNormal,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,ha,hb,hc,faceNormal,hdet]
  ring

set_option maxHeartbeats 1600000 in
theorem ideal_actual_octahedron_frame {N : Net} (hP : N.IsPrimeSixNet)
    (R : IdealRealization N) (hR : StrictlyConvex R) {a b c : Fin N.V}
    (hf : (a,b,c) ∈ N.faces) (ha : N.deg a = 4) (hb : N.deg b = 4) (hc : N.deg c = 4) :
    ∃ x y z : Fin N.V, [a,b,c,x,y,z].Nodup ∧ (∀ v, v ∈ [a,b,c,x,y,z]) ∧
      (z,y) ∈ N.linkArcs x ∧
      let P := R.vec a+R.vec b+R.vec c
      let E := (-Real.sqrt 2) • idealFaceOutwardNormal R (a,b,c)
      R.vec x+R.vec z+R.vec y = (2 : ℝ) • P+(3 : ℝ) • E ∧
        (Real.sqrt 2) • idealFaceOutwardNormal R (x,z,y) = P+(2 : ℝ) • E := by
  obtain ⟨x,y,z,hn,hall,harc,gram,other,sums⟩ := ideal_actual_octahedron_gram hP R hR hf ha hb hc
  let A := R.vec a
  let B := R.vec b
  let C := R.vec c
  let X := R.vec x
  let Y := R.vec y
  let Z := R.vec z
  let P := A+B+C
  let n := idealFaceOutwardNormal R (a,b,c)
  let E := (-Real.sqrt 2) • n
  let K := A+Y
  let n' := idealFaceOutwardNormal R (x,z,y)
  let W := P+(2 : ℝ) • E
  refine ⟨x,y,z,hn,hall,harc,?_⟩
  change X+Z+Y = (2 : ℝ) • P+(3 : ℝ) • E ∧ (Real.sqrt 2) • n' = W
  obtain ⟨hs,han,hbn,hcn,hoff⟩ := ideal_face_outward_normal hP.1 R hR hf
  obtain ⟨hs',hxn,hzn,hyn,hoff'⟩ := ideal_arc_face_outward_normal hP.1 R hR harc
  have hAY : FixedSep.mink A Y = -2 := gram 0
  have hAB : FixedSep.mink A B = -1 := (other 0 1 (by decide)).1
  have hAC : FixedSep.mink A C = -1 := (other 0 2 (by decide)).1
  have hBC : FixedSep.mink B C = -1 := (other 1 2 (by decide)).1
  have hYB : FixedSep.mink Y B = -1 := (other 0 1 (by decide)).2.2.1
  have hYC : FixedSep.mink Y C = -1 := (other 0 2 (by decide)).2.2.1
  have hXZ : FixedSep.mink X Z = -1 := (other 2 1 (by decide)).2.2.2
  have hXY : FixedSep.mink X Y = -1 := (other 2 0 (by decide)).2.2.2
  have hZY : FixedSep.mink Z Y = -1 := (other 1 0 (by decide)).2.2.2
  have hAA : FixedSep.mink A A = 0 := R.null a
  have hBB : FixedSep.mink B B = 0 := R.null b
  have hCC : FixedSep.mink C C = 0 := R.null c
  have hYY : FixedSep.mink Y Y = 0 := R.null y
  have hKa : FixedSep.mink K A = -2 := by
    simp only [K,FixedSep.mink,Pi.add_apply] at hAA hAY ⊢
    linear_combination hAA+hAY
  have hKb : FixedSep.mink K B = -2 := by
    simp only [K,FixedSep.mink,Pi.add_apply] at hAB hYB ⊢
    linear_combination hAB+hYB
  have hKc : FixedSep.mink K C = -2 := by
    simp only [K,FixedSep.mink,Pi.add_apply] at hAC hYC ⊢
    linear_combination hAC+hYC
  have hKK : FixedSep.mink K K = -4 := by
    simp only [K,FixedSep.mink,Pi.add_apply] at hAA hAY hYY ⊢
    linear_combination hAA+2*hAY+hYY
  have hn'labels := hn
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn'labels
  have hYoff : OffFace (a,b,c) y := by
    simp only [OffFace]
    grind
  have hAoff : OffFace (x,z,y) a := by
    simp only [OffFace]
    grind
  have hYn : FixedSep.mink Y n < 0 := (mink_comm Y n).trans_lt (hoff y hYoff)
  have hKn : FixedSep.mink K n < 0 := by
    simp only [K,FixedSep.mink,Pi.add_apply] at han hYn ⊢
    linarith only [han,hYn]
  have hK : K = P+E :=
    ideal_octahedron_opposite_partner_step A B C n K hAA hBB hCC hAB hAC hBC
      han hbn hcn hs hKa hKb hKc hKK hKn
  have hZsum : B+Z = K := sums 1 0
  have hXsum : C+X = K := sums 2 0
  have hY : Y = P-A+E := by rw [eq_sub_of_add_eq' (show A+Y = K from rfl), hK]; abel
  have hZ : Z = P-B+E := by rw [eq_sub_of_add_eq' hZsum, hK]; abel
  have hX : X = P-C+E := by rw [eq_sub_of_add_eq' hXsum, hK]; abel
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hr2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hae : FixedSep.mink A E = 0 := by rw [show E = (-Real.sqrt 2) • n from rfl,mink_smul_right,han,mul_zero]
  have hbe : FixedSep.mink B E = 0 := by rw [show E = (-Real.sqrt 2) • n from rfl,mink_smul_right,hbn,mul_zero]
  have hce : FixedSep.mink C E = 0 := by rw [show E = (-Real.sqrt 2) • n from rfl,mink_smul_right,hcn,mul_zero]
  have hee : FixedSep.mink E E = 2 := by
    rw [show E = (-Real.sqrt 2) • n from rfl, mink_smul_right, mink_comm ((-Real.sqrt 2) • n) n,
      mink_smul_right,hs]
    nlinarith only [hr2]
  have hstep := ideal_octahedron_opposite_frame_step A B C E hAA hBB hCC hAB hAC hBC hae hbe hce hee
  change (P-A+E)+(P-B+E)+(P-C+E) = (2 : ℝ) • P+(3 : ℝ) • E ∧
    FixedSep.mink W W = 2 ∧
    FixedSep.mink W (P-A+E) = 0 ∧ FixedSep.mink W (P-B+E) = 0 ∧
    FixedSep.mink W (P-C+E) = 0 ∧ FixedSep.mink W A = -2 ∧ _ at hstep
  rw [← hY,← hZ,← hX] at hstep
  obtain ⟨hsum,hWW,hWY,hWZ,hWX,hWA,_,_⟩ := hstep
  refine ⟨(show X+Z+Y = Y+Z+X by abel).trans hsum,?_⟩
  let t := FixedSep.mink W n'
  have hW : W = t • n' := lorentz_face_perp_line X Z Y n' W (R.null x) (R.null z) (R.null y)
    hXZ hXY hZY hxn hzn hyn hs' hWX hWZ hWY
  have ht2 : t^2 = 2 := by
    rw [hW,mink_smul_right,mink_comm (t • n') n',mink_smul_right,hs'] at hWW
    nlinarith only [hWW]
  have hna : FixedSep.mink n' A < 0 := hoff' a hAoff
  have hm : t * FixedSep.mink n' A = -2 := by
    rw [mink_comm n' A,← mink_smul_right,← hW,mink_comm]
    exact hWA
  have ht : 0 < t := by
    by_contra! h
    linarith only [hm,mul_nonneg_of_nonpos_of_nonpos h hna.le]
  have ht' : t = Real.sqrt 2 := by nlinarith only [ht2,hr2,ht,hr]
  rw [hW,ht']

end IdealPrime.Nonprime
