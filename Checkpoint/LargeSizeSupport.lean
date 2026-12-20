import Checkpoint.LargeSize

namespace Checkpoint.LargeSize

theorem lower_support_identity (i x P : Fin 4 → ℝ) (hi : FixedSep.mink i P = -1) :
    FixedSep.mink P (chart i x) =
      (coshPair i x + FixedSep.mink x P) / (coshPair i x - 1) := by
  rw [chart_pair, mink_comm P i, hi, mink_comm P x]
  ring

theorem lower_support_bound (i x P : Fin 4 → ℝ) (hi : FixedSep.mink i P = -1)
    (hx : 1 < coshPair i x) (hs : 1 ≤ -FixedSep.mink x P) :
    FixedSep.mink P (chart i x) ≤ 1 := by
  rw [lower_support_identity i x P hi]
  apply (div_le_iff₀ (sub_pos.mpr hx)).2
  linarith

theorem lower_support_eq (i x P : Fin 4 → ℝ) (hi : FixedSep.mink i P = -1)
    (hx : 1 < coshPair i x) (hs : FixedSep.mink x P = -1) :
    FixedSep.mink P (chart i x) = 1 := by
  rw [lower_support_identity i x P hi, hs]
  field_simp [ne_of_gt (sub_pos.mpr hx)]
  ring

/-- Lower support supplies the coefficient sum, with no sign assumption on P. -/
theorem lower_support_sum (i j k l m P : Fin 4 → ℝ) (a b g : ℝ)
    (hi : FixedSep.mink i P = -1)
    (hij : 1 < coshPair i j) (hik : 1 < coshPair i k)
    (hil : 1 < coshPair i l) (him : 1 < coshPair i m)
    (hj : FixedSep.mink j P = -1) (hl : FixedSep.mink l P = -1)
    (hm : FixedSep.mink m P = -1) (hk : 1 ≤ -FixedSep.mink k P)
    (hv : chart i k = a • chart i j + b • chart i l + g • chart i m) :
    a+b+g ≤ 1 := by
  have h := lower_support_bound i k P hi hik hk
  rw [hv, mink_add_right, mink_add_right, mink_smul_right, mink_smul_right,
    mink_smul_right, lower_support_eq i j P hi hij hj,
    lower_support_eq i l P hi hil hl, lower_support_eq i m P hi him hm] at h
  simpa only [mul_one] using h

/-- The finite comparison now uses the actual lower-support data for s≤1. -/
theorem shortest_edge_from_support (i j k l m P : Fin 4 → ℝ) (a b g dij djk : ℝ)
    (hjunit : FixedSep.mink j j = -1) (hi : FixedSep.mink i P = -1)
    (hij : 1 < coshPair i j) (hik : 1 < coshPair i k)
    (hil : 1 < coshPair i l) (him : 1 < coshPair i m)
    (hj : FixedSep.mink j P = -1) (hl : FixedSep.mink l P = -1)
    (hm : FixedSep.mink m P = -1) (hk : 1 ≤ -FixedSep.mink k P)
    (hv : chart i k = a • chart i j + b • chart i l + g • chart i m)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hjl : coshPair i j ≤ coshPair j l) (hjm : coshPair i j ≤ coshPair j m)
    (hdij : 0 ≤ dij) (hdjk : 0 ≤ djk)
    (hdi : coshPair i j = Real.cosh dij) (hdk : coshPair j k = Real.cosh djk) :
    dij ≤ djk := by
  exact shortest_edge_comparison i j k l m a b g dij djk hjunit hij hik hil him hv
    ha hb hg (lower_support_sum i j k l m P a b g hi hij hik hil him hj hl hm hk hv)
    hjl hjm hdij hdjk hdi hdk

end Checkpoint.LargeSize
