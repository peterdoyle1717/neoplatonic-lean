import FixedSep.Nondeg

/-! Exact unnormalized Lorentz frame step through a regular octahedron. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg Matrix

set_option maxHeartbeats 1000000 in
theorem lorentz_face_perp_line (a b c n w : Fin 4 → ℝ)
    (ha : FixedSep.mink a a = 0) (hb : FixedSep.mink b b = 0) (hc : FixedSep.mink c c = 0)
    (hab : FixedSep.mink a b = -1) (hac : FixedSep.mink a c = -1) (hbc : FixedSep.mink b c = -1)
    (han : FixedSep.mink a n = 0) (hbn : FixedSep.mink b n = 0) (hcn : FixedSep.mink c n = 0)
    (hn : FixedSep.mink n n = 1)
    (hwa : FixedSep.mink w a = 0) (hwb : FixedSep.mink w b = 0) (hwc : FixedSep.mink w c = 0) :
    w = FixedSep.mink w n • n := by
  let F : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![a,b,c,n]
  have hF0 : F 0 = a := rfl
  have hF1 : F 1 = b := rfl
  have hF2 : F 2 = c := rfl
  have hF3 : F 3 = n := rfl
  have hba := (mink_comm b a).trans hab
  have hca := (mink_comm c a).trans hac
  have hcb := (mink_comm c b).trans hbc
  have hna := (mink_comm n a).trans han
  have hnb := (mink_comm n b).trans hbn
  have hnc := (mink_comm n c).trans hcn
  have hdet : F.det ≠ 0 := by
    have hg := gram_det a b c n a b c n
    rw [ha,hb,hc,hab,hac,hbc,hba,hca,hcb,han,hbn,hcn,hna,hnb,hnc,hn] at hg
    change F.det*F.det = _ at hg
    norm_num [FixedSep.Tests.det4_eq] at hg
    intro h
    simp [h] at hg
    linarith only [hg]
  have hu : IsUnit Fᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hdet
  let α := (Fᵀ)⁻¹ *ᵥ w
  have hα : w = Fᵀ *ᵥ α := by rw [mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec]
  have h0 : -(α 1+α 2) = 0 := by
    rw [hα,mink_mulVec_left] at hwa
    simp only [Fin.sum_univ_four,hF0,hF1,hF2,hF3,ha,hba,hca,hna,mul_zero,zero_add,add_zero] at hwa
    linarith only [hwa]
  have h1 : -(α 0+α 2) = 0 := by
    rw [hα,mink_mulVec_left] at hwb
    simp only [Fin.sum_univ_four,hF0,hF1,hF2,hF3,hab,hb,hcb,hnb,mul_zero,zero_add,add_zero] at hwb
    linarith only [hwb]
  have h2 : -(α 0+α 1) = 0 := by
    rw [hα,mink_mulVec_left] at hwc
    simp only [Fin.sum_univ_four,hF0,hF1,hF2,hF3,hac,hbc,hc,hnc,mul_zero,zero_add,add_zero] at hwc
    linarith only [hwc]
  have z0 : α 0 = 0 := by linarith only [h0,h1,h2]
  have z1 : α 1 = 0 := by linarith only [h0,h1,h2]
  have z2 : α 2 = 0 := by linarith only [h0,h1,h2]
  have ht : FixedSep.mink w n = α 3 := by
    rw [hα,mink_mulVec_left]
    simp [Fin.sum_univ_four,hF0,hF1,hF2,hF3,han,hbn,hcn,hn]
  rw [ht]
  conv_lhs => rw [hα]
  funext i
  simp [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fin.sum_univ_four,hF0,hF1,hF2,hF3,z0,z1,z2,Pi.smul_apply,mul_comm]

theorem ideal_octahedron_opposite_partner_step (a b c n K : Fin 4 → ℝ)
    (ha : FixedSep.mink a a = 0) (hb : FixedSep.mink b b = 0) (hc : FixedSep.mink c c = 0)
    (hab : FixedSep.mink a b = -1) (hac : FixedSep.mink a c = -1) (hbc : FixedSep.mink b c = -1)
    (han : FixedSep.mink a n = 0) (hbn : FixedSep.mink b n = 0) (hcn : FixedSep.mink c n = 0)
    (hn : FixedSep.mink n n = 1)
    (hKa : FixedSep.mink K a = -2) (hKb : FixedSep.mink K b = -2) (hKc : FixedSep.mink K c = -2)
    (hKK : FixedSep.mink K K = -4) (hKn : FixedSep.mink K n < 0) :
    let P := a+b+c
    let e : Fin 4 → ℝ := (-Real.sqrt 2) • n
    K = P+e := by
  intro P e
  let W := K-P
  let t := FixedSep.mink W n
  have hWa : FixedSep.mink W a = 0 := by
    simp only [W,P,FixedSep.mink,Pi.sub_apply,Pi.add_apply] at ha hab hac hKa ⊢
    linear_combination hKa-ha-hab-hac
  have hWb : FixedSep.mink W b = 0 := by
    simp only [W,P,FixedSep.mink,Pi.sub_apply,Pi.add_apply] at hb hab hbc hKb ⊢
    linear_combination hKb-hab-hb-hbc
  have hWc : FixedSep.mink W c = 0 := by
    simp only [W,P,FixedSep.mink,Pi.sub_apply,Pi.add_apply] at hc hac hbc hKc ⊢
    linear_combination hKc-hac-hbc-hc
  have hW : W = t • n :=
    lorentz_face_perp_line a b c n W ha hb hc hab hac hbc han hbn hcn hn hWa hWb hWc
  have hWs : FixedSep.mink W W = 2 := by
    simp only [W,P,FixedSep.mink,Pi.sub_apply,Pi.add_apply] at hKK hKa hKb hKc ha hb hc hab hac hbc ⊢
    linear_combination hKK-2*(hKa+hKb+hKc)+ha+hb+hc+2*(hab+hac+hbc)
  have ht : t < 0 := by
    have he : t = FixedSep.mink K n := by
      simp only [t,W,P,FixedSep.mink,Pi.sub_apply,Pi.add_apply] at han hbn hcn ⊢
      linear_combination (-1)*han-hbn-hcn
    rwa [he]
  have ht2 : t^2 = 2 := by
    rw [hW,mink_smul_right,mink_comm (t • n) n,mink_smul_right,hn] at hWs
    nlinarith only [hWs]
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hr2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : (t+Real.sqrt 2)*(t-Real.sqrt 2) = 0 := by nlinarith only [ht2,hr2]
  have ht' : t = -Real.sqrt 2 := by
    have h := (mul_eq_zero.mp hmul).resolve_right (ne_of_lt (sub_neg.mpr (ht.trans hr)))
    linarith only [h]
  have he : W = e := by simpa only [ht',e] using hW
  change K-P = e at he
  rw [eq_add_of_sub_eq he,add_comm]

theorem ideal_octahedron_opposite_frame_step (a b c e : Fin 4 → ℝ)
    (ha : FixedSep.mink a a = 0) (hb : FixedSep.mink b b = 0) (hc : FixedSep.mink c c = 0)
    (hab : FixedSep.mink a b = -1) (hac : FixedSep.mink a c = -1) (hbc : FixedSep.mink b c = -1)
    (hae : FixedSep.mink a e = 0) (hbe : FixedSep.mink b e = 0) (hce : FixedSep.mink c e = 0)
    (he : FixedSep.mink e e = 2) :
    let P := a+b+c
    let a' := P-a+e
    let b' := P-b+e
    let c' := P-c+e
    let e' := P+(2 : ℝ) • e
    a'+b'+c' = (2 : ℝ) • P+(3 : ℝ) • e ∧
      FixedSep.mink e' e' = 2 ∧
      FixedSep.mink e' a' = 0 ∧ FixedSep.mink e' b' = 0 ∧ FixedSep.mink e' c' = 0 ∧
      FixedSep.mink e' a = -2 ∧ FixedSep.mink e' b = -2 ∧ FixedSep.mink e' c = -2 := by
  intro P a' b' c' e'
  constructor
  · funext i
    simp only [P,a',b',c',Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hPa : FixedSep.mink P a = -2 := by
    simp only [P,FixedSep.mink,Pi.add_apply] at ha hab hac ⊢
    linear_combination ha+hab+hac
  have hPb : FixedSep.mink P b = -2 := by
    simp only [P,FixedSep.mink,Pi.add_apply] at hb hab hbc ⊢
    linear_combination hb+hab+hbc
  have hPc : FixedSep.mink P c = -2 := by
    simp only [P,FixedSep.mink,Pi.add_apply] at hc hac hbc ⊢
    linear_combination hc+hac+hbc
  have hPP : FixedSep.mink P P = -6 := by
    simp only [P,FixedSep.mink,Pi.add_apply] at ha hb hc hab hac hbc ⊢
    linear_combination ha+hb+hc+2*(hab+hac+hbc)
  have hPe : FixedSep.mink P e = 0 := by
    simp only [P,FixedSep.mink,Pi.add_apply] at hae hbe hce ⊢
    linear_combination hae+hbe+hce
  simp only [a',b',c',e',FixedSep.mink,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    at hPa hPb hPc hPP hPe hae hbe hce he ⊢
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination hPP+4*hPe+4*he
  · linear_combination hPP-hPa+3*hPe-2*hae+2*he
  · linear_combination hPP-hPb+3*hPe-2*hbe+2*he
  · linear_combination hPP-hPc+3*hPe-2*hce+2*he
  · linear_combination hPa+2*hae
  · linear_combination hPb+2*hbe
  · linear_combination hPc+2*hce

end IdealPrime.Nonprime
