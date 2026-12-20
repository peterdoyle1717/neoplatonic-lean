import FixedSep.Nondeg

/-! A proper Lorentz transformation acts on the existing ideal realizations. -/
namespace IdealPrime.Nonprime

open FixedSep Matrix

theorem proper_lorentz_future_null (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : IsProperLorentz P)
    {x : Fin 4 → ℝ} (hx : FixedSep.mink x x = 0) (ht : 0 < x 3) : 0 < (P *ᵥ x) 3 := by
  let e : Fin 4 → ℝ := Pi.single 3 1
  let q := P *ᵥ e
  let z := P *ᵥ x
  have hqe : q 3 = P 3 3 := by
    change (P *ᵥ Pi.single 3 1) 3 = _
    rw [mulVec_single_one]
    rfl
  have hqt : 0 < q 3 := hqe.symm ▸ hP.2.2
  have hq : FixedSep.mink q q = -1 := by
    rw [show FixedSep.mink q q = FixedSep.mink e e from hP.1 e e]
    simp [FixedSep.mink,e]
  have hz : FixedSep.mink z z = 0 := (hP.1 x x).trans hx
  have hqz : FixedSep.mink q z = -x 3 := by
    rw [show FixedSep.mink q z = FixedSep.mink e x from hP.1 e x]
    simp [FixedSep.mink,e]
  have hpair : FixedSep.mink q z < 0 := hqz ▸ neg_lt_zero.mpr ht
  change 0 < z 3
  by_contra! hzt
  have hsq :
      (q 3*z 0-z 3*q 0)^2 + (q 3*z 1-z 3*q 1)^2 + (q 3*z 2-z 3*q 2)^2 =
        -(z 3)^2 - 2*q 3*z 3*FixedSep.mink q z := by
    simp only [FixedSep.mink] at hq hz ⊢
    linear_combination (q 3)^2 * hz + (z 3)^2 * hq
  have hprod : 0 ≤ 2*q 3*z 3*FixedSep.mink q z := by
    rw [mul_assoc]
    exact mul_nonneg (by positivity) (mul_nonneg_of_nonpos_of_nonpos hzt hpair.le)
  have hzero : z 3 = 0 := by
    nlinarith [sq_nonneg (z 3),sq_nonneg (q 3*z 0-z 3*q 0),
      sq_nonneg (q 3*z 1-z 3*q 1),sq_nonneg (q 3*z 2-z 3*q 2)]
  simp only [FixedSep.mink,hzero,mul_zero,sub_zero] at hz
  have hz₀ : z 0 = 0 := by nlinarith [sq_nonneg (z 1),sq_nonneg (z 2)]
  have hz₁ : z 1 = 0 := by nlinarith [sq_nonneg (z 0),sq_nonneg (z 2)]
  have hz₂ : z 2 = 0 := by nlinarith [sq_nonneg (z 0),sq_nonneg (z 1)]
  simp [FixedSep.mink,hzero,hz₀,hz₁,hz₂] at hpair

def transportIdealRealization {N : Net} (P : Matrix (Fin 4) (Fin 4) ℝ)
    (hP : IsProperLorentz P) (R : IdealRealization N) : IdealRealization N where
  vec v := P *ᵥ R.vec v
  null v := (hP.1 _ _).trans (R.null v)
  future v := proper_lorentz_future_null P hP (R.null v) (R.future v)
  equilateral u v huv := (hP.1 _ _).trans (R.equilateral u v huv)

theorem proper_lorentz_det4 (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : IsProperLorentz P)
    (a b c d : Fin 4 → ℝ) :
    det4 (P *ᵥ a) (P *ᵥ b) (P *ᵥ c) (P *ᵥ d) = det4 a b c d := by
  have h : Matrix.of ![P *ᵥ a,P *ᵥ b,P *ᵥ c,P *ᵥ d] =
      (Matrix.of ![a,b,c,d]) * Pᵀ := by
    ext i j
    fin_cases i <;> simp [Matrix.mulVec,Matrix.mul_apply,dotProduct,mul_comm]
  rw [det4,h,det_mul,det_transpose,hP.2.1,mul_one]
  rfl

theorem transport_ideal_strictly_convex {N : Net} (P : Matrix (Fin 4) (Fin 4) ℝ)
    (hP : IsProperLorentz P) {R : IdealRealization N} (hR : FixedSep.StrictlyConvex R) :
    FixedSep.StrictlyConvex (transportIdealRealization P hP R) := by
  intro f hf v hv
  change 0 < det4 (P *ᵥ R.vec f.1) (P *ᵥ R.vec f.2.1) (P *ᵥ R.vec f.2.2) (P *ᵥ R.vec v)
  rw [proper_lorentz_det4 P hP]
  exact hR f hf v hv

end IdealPrime.Nonprime
