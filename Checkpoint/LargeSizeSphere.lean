import Checkpoint.LargeSize
import FixedSep.UnitCauchy

namespace Checkpoint.LargeSize
noncomputable section

theorem mink_add_left (x y z : Fin 4 → ℝ) :
    FixedSep.mink (x+y) z = FixedSep.mink x z + FixedSep.mink y z := by
  rw [mink_comm, mink_add_right, mink_comm z x, mink_comm z y]

theorem mink_smul_left (a : ℝ) (x y : Fin 4 → ℝ) :
    FixedSep.mink (a • x) y = a * FixedSep.mink x y := by
  rw [mink_comm, mink_smul_right, mink_comm y x]

/-- Reverse Cauchy on the existing future unit hyperboloid. -/
theorem coshPair_ge_one (x y : Fin 4 → ℝ)
    (hx : FutureUnitTimelike x) (hy : FutureUnitTimelike y) : 1 ≤ coshPair x y :=
  FixedSep.neg_mink_ge_one_of_future_unit x y hx hy

def faceCenter (a b c : Fin 4 → ℝ) (C : ℝ) : Fin 4 → ℝ :=
  (Real.sqrt (3*(1+2*C)))⁻¹ • (a+b+c)

theorem face_sum_norm (a b c : Fin 4 → ℝ) (C : ℝ)
    (ha : FixedSep.mink a a = -1) (hb : FixedSep.mink b b = -1)
    (hc : FixedSep.mink c c = -1)
    (hab : coshPair a b = C) (hac : coshPair a c = C) (hbc : coshPair b c = C) :
    FixedSep.mink (a+b+c) (a+b+c) = -(3*(1+2*C)) := by
  simp only [coshPair] at hab hac hbc
  simp only [mink_add_left,mink_add_right]
  rw [ha,hb,hc,mink_comm b a,mink_comm c a,mink_comm c b]
  linarith

theorem face_center_future (a b c : Fin 4 → ℝ) (C : ℝ)
    (ha : FutureUnitTimelike a) (hb : FutureUnitTimelike b)
    (hc : FutureUnitTimelike c) (hC : 1 < C)
    (hab : coshPair a b = C) (hac : coshPair a c = C) (hbc : coshPair b c = C) :
    FutureUnitTimelike (faceCenter a b c C) := by
  have hA : 0 < 3*(1+2*C) := by linarith
  have hroot := Real.sqrt_pos.2 hA
  have hs := Real.sq_sqrt (le_of_lt hA)
  constructor
  · change FixedSep.mink (faceCenter a b c C) (faceCenter a b c C) = -1
    simp only [faceCenter,mink_smul_left,mink_smul_right,
      face_sum_norm a b c C ha.1 hb.1 hc.1 hab hac hbc]
    field_simp
    nlinarith only [hs]
  · change (Real.sqrt (3*(1+2*C)))⁻¹ * (a 3+b 3+c 3) > 0
    exact mul_pos (inv_pos.mpr hroot) (by linarith [ha.2,hb.2,hc.2])

theorem face_center_pair (a b c : Fin 4 → ℝ) (C : ℝ)
    (ha : FixedSep.mink a a = -1) (hC : 1 < C)
    (hab : coshPair a b = C) (hac : coshPair a c = C) :
    coshPair a (faceCenter a b c C) = Real.sqrt (3*(1+2*C))/3 := by
  have hA : 0 < 3*(1+2*C) := by linarith
  have hr := Real.sqrt_pos.2 hA
  have hs := Real.sq_sqrt (le_of_lt hA)
  simp only [coshPair] at hab hac ⊢
  simp only [faceCenter,mink_smul_right,mink_add_right,ha]
  field_simp
  nlinarith only [hab,hac,hs]

theorem face_center_pairs (a b c : Fin 4 → ℝ) (C : ℝ)
    (ha : FutureUnitTimelike a) (hb : FutureUnitTimelike b)
    (hc : FutureUnitTimelike c) (hC : 1 < C)
    (hab : coshPair a b = C) (hac : coshPair a c = C) (hbc : coshPair b c = C) :
    coshPair a (faceCenter a b c C) = Real.sqrt (3*(1+2*C))/3 ∧
    coshPair b (faceCenter a b c C) = Real.sqrt (3*(1+2*C))/3 ∧
    coshPair c (faceCenter a b c C) = Real.sqrt (3*(1+2*C))/3 := by
  have hba : coshPair b a = C := by simpa [coshPair,mink_comm] using hab
  have hca : coshPair c a = C := by simpa [coshPair,mink_comm] using hac
  have hcb : coshPair c b = C := by simpa [coshPair,mink_comm] using hbc
  refine ⟨face_center_pair a b c C ha.1 hC hab hac,?_,?_⟩
  · convert face_center_pair b a c C hb.1 hC hba hbc using 1 <;>
      simp only [faceCenter,add_comm a b]
  · have hsum : a+b+c = c+a+b := by abel
    simpa only [faceCenter,hsum] using face_center_pair c a b C hc.1 hC hca hcb

theorem face_center_sum_pair (a b c x : Fin 4 → ℝ) (C : ℝ) :
    coshPair x (faceCenter a b c C) =
      (coshPair x a+coshPair x b+coshPair x c)/Real.sqrt (3*(1+2*C)) := by
  simp only [coshPair,faceCenter,mink_smul_right,mink_add_right]
  ring

/-- This center minimizes the enclosing cosh radius among all hyperbolic centers. -/
theorem face_center_smallest (a b c Y : Fin 4 → ℝ) (C R : ℝ)
    (ha : FutureUnitTimelike a) (hb : FutureUnitTimelike b)
    (hc : FutureUnitTimelike c) (hY : FutureUnitTimelike Y) (hC : 1 < C)
    (hab : coshPair a b = C) (hac : coshPair a c = C) (hbc : coshPair b c = C)
    (hYa : coshPair a Y ≤ R) (hYb : coshPair b Y ≤ R) (hYc : coshPair c Y ≤ R) :
    Real.sqrt (3*(1+2*C))/3 ≤ R := by
  have h := coshPair_ge_one Y (faceCenter a b c C) hY
    (face_center_future a b c C ha hb hc hC hab hac hbc)
  rw [face_center_sum_pair] at h
  have hr : 0 < Real.sqrt (3*(1+2*C)) := Real.sqrt_pos.2 (by linarith)
  have hsum := (le_div_iff₀ hr).mp h
  have hYa' : coshPair Y a ≤ R := by simpa only [coshPair,mink_comm Y a] using hYa
  have hYb' : coshPair Y b ≤ R := by simpa only [coshPair,mink_comm Y b] using hYb
  have hYc' : coshPair Y c ≤ R := by simpa only [coshPair,mink_comm Y c] using hYc
  linarith

/-- F for the minimum enclosing face sphere, expressed in cosh distances. -/
theorem face_sphere_test (a b c x : Fin 4 → ℝ) (C : ℝ)
    (ha : FixedSep.mink a a = -1) (hC : 1 < C)
    (hab : coshPair a b = C) (hac : coshPair a c = C) :
    coshPair a (faceCenter a b c C) < coshPair x (faceCenter a b c C) ↔
      2*(C-1) < (coshPair x a-1)+(coshPair x b-1)+(coshPair x c-1) := by
  rw [face_center_pair a b c C ha hC hab hac,face_center_sum_pair]
  have hr : 0 < Real.sqrt (3*(1+2*C)) := Real.sqrt_pos.2 (by linarith)
  have hs := Real.sq_sqrt (show 0 ≤ 3*(1+2*C) by linarith)
  rw [lt_div_iff₀ hr]
  constructor <;> intro h <;> nlinarith only [h,hs]

end
end Checkpoint.LargeSize
