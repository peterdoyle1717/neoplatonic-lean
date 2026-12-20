import Checkpoint.LargeSize

namespace Checkpoint.LargeSize

/-- D: squared displacement of three unit steps with the indicated turns. -/
theorem three_unit_steps (u v : ℝ) :
    (1+Real.cos u+Real.cos v)^2 + (Real.sin v-Real.sin u)^2 =
      1+8*Real.cos (u/2)*Real.cos (v/2)*Real.cos ((u+v)/2) := by
  have hc : Real.cos (u+v) = 2*Real.cos ((u+v)/2)^2-1 := by
    convert Real.cos_two_mul ((u+v)/2) using 1 <;> congr 1 <;> ring
  have hs : Real.cos ((u+v)/2)+Real.cos ((u-v)/2) =
      2*Real.cos (u/2)*Real.cos (v/2) := by
    convert Real.cos_add_cos ((u+v)/2) ((u-v)/2) using 1 <;> congr 1 <;> ring
  calc
    _ = 1+2*(1+Real.cos (u+v))+2*(Real.cos u+Real.cos v) := by
      rw [Real.cos_add]
      nlinarith [Real.sin_sq_add_cos_sq u, Real.sin_sq_add_cos_sq v]
    _ = 1+4*Real.cos ((u+v)/2)^2+
        4*Real.cos ((u+v)/2)*Real.cos ((u-v)/2) := by
      rw [hc, Real.cos_add_cos]
      ring
    _ = _ := by nlinarith [congrArg (fun z => 4*Real.cos ((u+v)/2)*z) hs]

theorem three_unit_steps_lt_one (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (huπ : u < Real.pi) (hvπ : v < Real.pi) (hs : Real.pi < u+v) :
    (1+Real.cos u+Real.cos v)^2 + (Real.sin v-Real.sin u)^2 < 1 := by
  rw [three_unit_steps]
  have hp := Real.pi_pos
  have cu := Real.cos_pos_of_mem_Ioo (show u/2 ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) by
    constructor <;> linarith)
  have cv := Real.cos_pos_of_mem_Ioo (show v/2 ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) by
    constructor <;> linarith)
  have cs := Real.cos_neg_of_pi_div_two_lt_of_lt
    (show Real.pi/2 < (u+v)/2 by linarith)
    (show (u+v)/2 < Real.pi+Real.pi/2 by linarith)
  have hn := mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num : (0:ℝ)<8) cu) cv) cs
  linarith

theorem cos_lower_of_abs_le (x y : ℝ) (hy : y ≤ Real.pi) (hxy : |x| ≤ y) :
    Real.cos y ≤ Real.cos x := by
  simpa only [Real.cos_abs] using Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hy hxy

theorem cos_shift_sum (u v t : ℝ) :
    Real.cos (u-t)+Real.cos (v-t) =
      2*Real.cos ((u+v)/2-t)*Real.cos ((u-v)/2) := by
  rw [Real.cos_add_cos]
  congr 2 <;> congr 1 <;> ring

/-- E: the weak cosine inequality for the reflex-chain domain. -/
theorem reflex_chain_cos (t u v : ℝ) (ht : 0 < t) (htπ : t ≤ Real.pi/6)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huπ : u ≤ 2*Real.pi/3)
    (hvπ : v ≤ 2*Real.pi/3) (huv : u+v ≤ Real.pi) :
    Real.sin t ≤ Real.cos (u-t)+Real.cos (v-t) := by
  have hp := Real.pi_pos
  let s := (u+v)/2
  let w := (u-v)/2
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hsπ : s ≤ Real.pi/2 := by dsimp [s]; linarith
  have hw : |w| ≤ s := by apply abs_le.mpr; dsimp [s,w]; constructor <;> linarith
  have hst : Real.sin t ≤ 1/2 := by
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ t by linarith) (show Real.pi/6 ≤ Real.pi/2 by linarith) htπ
    simpa only [Real.sin_pi_div_six] using h
  rw [cos_shift_sum]
  change Real.sin t ≤ 2*Real.cos (s-t)*Real.cos w
  by_cases hs : s ≤ Real.pi/3
  · have hA : 1/2 ≤ Real.cos (s-t) := by
      rw [← Real.cos_pi_div_three]
      apply cos_lower_of_abs_le _ _ (by linarith)
      apply abs_le.mpr; constructor <;> linarith
    have hB : 1/2 ≤ Real.cos w := by
      rw [← Real.cos_pi_div_three]
      exact cos_lower_of_abs_le _ _ (by linarith) (hw.trans hs)
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  · have hs' : Real.pi/3 ≤ s := le_of_lt (lt_of_not_ge hs)
    let B := 2*Real.pi/3-s
    have hBw : |w| ≤ B := by
      apply abs_le.mpr; dsimp [w,B,s]; constructor <;> linarith
    have hBπ : B ≤ Real.pi := by dsimp [B]; linarith
    have hB := cos_lower_of_abs_le w B hBπ hBw
    have hA0 : 0 ≤ Real.cos (s-t) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith, by linarith⟩
    have hmul := mul_le_mul_of_nonneg_left hB (mul_nonneg (by norm_num : (0:ℝ)≤2) hA0)
    have hid : 2*Real.cos (s-t)*Real.cos B =
        Real.cos (2*Real.pi/3-t)+Real.cos (2*s-2*Real.pi/3-t) := by
      have h1 : 2*Real.pi/3-t = (s-t)+B := by dsimp [B]; ring
      have h2 : 2*s-2*Real.pi/3-t = (s-t)-B := by dsimp [B]; ring
      rw [h1,h2]
      simp only [Real.cos_add,Real.cos_sub]
      ring
    have hlow : Real.cos (Real.pi/3-t) ≤ Real.cos (2*s-2*Real.pi/3-t) := by
      apply cos_lower_of_abs_le _ _ (by linarith)
      apply abs_le.mpr; constructor <;> linarith
    have hsum : Real.cos (2*Real.pi/3-t)+Real.cos (Real.pi/3-t) =
        2*Real.sin t*Real.cos (Real.pi/6) := by
      rw [Real.cos_add_cos]
      have h1 : ((2*Real.pi/3-t)+(Real.pi/3-t))/2 = Real.pi/2-t := by ring
      have h2 : ((2*Real.pi/3-t)-(Real.pi/3-t))/2 = Real.pi/6 := by ring
      rw [h1,h2,Real.cos_pi_div_two_sub]
    have h6 : 1/2 ≤ Real.cos (Real.pi/6) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt ht) (by linarith)
    rw [hid] at hmul
    nlinarith [mul_nonneg hsin (sub_nonneg.mpr h6)]

theorem reflex_chain_strict (t : ℝ) (ht : 0 < t) (htπ : t ≤ Real.pi/6) :
    2 < 2*Real.cos t+Real.sin t := by
  have hp := Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (show t < Real.pi by linarith)
  have hs' : Real.sin t ≤ 1/2 := by
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ t by linarith) (show Real.pi/6 ≤ Real.pi/2 by linarith) htπ
    simpa only [Real.sin_pi_div_six] using h
  have hc : 1/2 ≤ Real.cos t := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt ht) (by linarith) (by linarith)
  have hpos := mul_pos hs (show 0 < 4*Real.cos t-3*Real.sin t by linarith)
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem reflex_chain_projection (t u v : ℝ) (ht : 0 < t) (htπ : t ≤ Real.pi/6)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huπ : u ≤ 2*Real.pi/3)
    (hvπ : v ≤ 2*Real.pi/3) (huv : u+v ≤ Real.pi) :
    2 < 2*Real.cos t+Real.cos (u-t)+Real.cos (v-t) := by
  have := reflex_chain_cos t u v ht htπ hu hv huπ hvπ huv
  have := reflex_chain_strict t ht htπ
  linarith

end Checkpoint.LargeSize
