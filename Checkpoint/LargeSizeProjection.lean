import Checkpoint.LargeSizeSupport

namespace Checkpoint.LargeSize
noncomputable section

def proj (q v : Fin 4 → ℝ) : Fin 4 → ℝ := (FixedSep.mink q v)⁻¹ • v

/-- The depth-rescaled coefficients of a visible projected crossing. -/
theorem crossing_coefficients (q j k l m : Fin 4 → ℝ) (lam rho : ℝ)
    (hj : 0 < FixedSep.mink q j) (hk : 0 < FixedSep.mink q k)
    (hl : 0 < FixedSep.mink q l) (hm : 0 < FixedSep.mink q m)
    (hc : proj q k = proj q j + lam • ((1-rho) • proj q l+rho • proj q m-proj q j)) :
    k = ((1-lam)*FixedSep.mink q k/FixedSep.mink q j) • j +
      (lam*(1-rho)*FixedSep.mink q k/FixedSep.mink q l) • l +
      (lam*rho*FixedSep.mink q k/FixedSep.mink q m) • m := by
  have he := congrArg (fun v : Fin 4 → ℝ => FixedSep.mink q k • v) hc
  have hkne := ne_of_gt hk
  simp only [proj,smul_add,smul_sub,smul_smul] at he
  rw [mul_inv_cancel₀ hkne,one_smul] at he
  calc
    k = _ := he
    _ = _ := by
      ext n
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring

theorem crossing_signs (dj dk dl dm lam rho : ℝ)
    (hj : 0 < dj) (hk : 0 < dk) (hl : 0 < dl) (hm : 0 < dm)
    (hlam : 1 ≤ lam) (hrho : 0 ≤ rho) (hrho1 : rho ≤ 1) :
    (1-lam)*dk/dj ≤ 0 ∧ 0 ≤ lam*(1-rho)*dk/dl ∧ 0 ≤ lam*rho*dk/dm := by
  refine ⟨div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hk)) (le_of_lt hj),?_,?_⟩
  · exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hk)) (le_of_lt hl)
  · exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hrho) (le_of_lt hk)) (le_of_lt hm)

/-- A crossing plus lower support gives the finite shortest-edge comparison. -/
theorem shortest_edge_from_crossing (i j k l m P q : Fin 4 → ℝ) (lam rho dij djk : ℝ)
    (hjunit : FixedSep.mink j j = -1) (hi : FixedSep.mink i P = -1)
    (hij : 1 < coshPair i j) (hik : 1 < coshPair i k)
    (hil : 1 < coshPair i l) (him : 1 < coshPair i m)
    (hj : FixedSep.mink j P = -1) (hl : FixedSep.mink l P = -1)
    (hm : FixedSep.mink m P = -1) (hk : 1 ≤ -FixedSep.mink k P)
    (hdj : 0 < FixedSep.mink q (chart i j)) (hdk : 0 < FixedSep.mink q (chart i k))
    (hdl : 0 < FixedSep.mink q (chart i l)) (hdm : 0 < FixedSep.mink q (chart i m))
    (hlam : 1 ≤ lam) (hrho : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hc : proj q (chart i k) = proj q (chart i j) +
      lam • ((1-rho) • proj q (chart i l)+rho • proj q (chart i m)-proj q (chart i j)))
    (hjl : coshPair i j ≤ coshPair j l) (hjm : coshPair i j ≤ coshPair j m)
    (hdij : 0 ≤ dij) (hdjk : 0 ≤ djk)
    (hdi : coshPair i j = Real.cosh dij) (hdk' : coshPair j k = Real.cosh djk) :
    dij ≤ djk := by
  have hv := crossing_coefficients q (chart i j) (chart i k) (chart i l) (chart i m)
    lam rho hdj hdk hdl hdm hc
  obtain ⟨ha,hb,hg⟩ := crossing_signs _ _ _ _ lam rho hdj hdk hdl hdm hlam hrho hrho1
  exact shortest_edge_from_support i j k l m P _ _ _ dij djk hjunit hi hij hik hil him
    hj hl hm hk hv ha hb hg hjl hjm hdij hdjk hdi hdk'

end
end Checkpoint.LargeSize
