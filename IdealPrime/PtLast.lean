import IdealPrime.PtTurn

namespace IdealPrime

open Complex Finset FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn
open scoped Real

noncomputable section

namespace SampleData

variable {c : ℕ → ℂ} {κ : ℕ → ℤ} {n M : ℕ} (hd : SampleData c κ n M)
include hd

/-- **The terminal corner** (nw3000 §2, last head). With cap sides `5/2, 1/2` bent by `α ≤ π/2`, a corner `w` beyond
the cap end within `2` of it and within `1` of corner `0`, angle at most `π/2` at `w`, and tail angle `θ ≤ α`, the
chords `V → W` and `W → 0` meet at an angle in `[π/2, π]`, so `|V|² ≤ 5 < 13/2`. -/
theorem last_far {p w : ℕ} (hn : n = p + 1) (h2w : 2 < w) (hwn : w < n) (hs0 : ‖pside c 0‖ = 5 / 2)
    (hs1 : ‖pside c 1‖ = 1 / 2) (hα : turnAt c 0 ≤ π / 2) (hgap : ‖c w - c 2‖ ≤ 2) (hfr : ‖c w - c 0‖ ≤ 1)
    (hG : physAt c (w - 1) ≤ π / 2) (hθ : physAt c p ≤ turnAt c 0) : False := by
  set U := pside c 0 / (‖pside c 0‖ : ℂ) with hU
  have hU1 : ‖U‖ = 1 := hd.unit_side
  have hd1 : dirFrom c 0 1 = turnAt c 0 := by simp [dirFrom]
  obtain ⟨hre, him⟩ := hd.cap_form 1
  simp only [sum_range_one, zero_add, hd1] at hre him
  rw [hs1] at hre him
  -- the two chords
  obtain ⟨δ₁, h10, h11, h1⟩ := hd.chord_dir (i := 2) (k := w - 3) (by omega) (Or.inl two_pos)
  rw [show 2 + 1 + (w - 3) = w by omega] at h1
  rw [show 2 + (w - 3) = w - 1 by omega] at h11
  obtain ⟨δ₂, h20, h21, h2⟩ := hd.chord_dir (i := w) (k := n - w - 1) (by omega) (Or.inl (by omega))
  rw [show w + 1 + (n - w - 1) = n by omega] at h2
  rw [show w + (n - w - 1) = p by omega] at h21
  have hcn : c n = c 0 := by have := hd.cper 0; rwa [zero_add] at this
  rw [hcn] at h2
  -- the directions
  have hdw : dirFrom c 0 w = dirFrom c 0 (w - 1) + turnAt c (w - 1) := by
    have := dirFrom_succ c 0 (w - 1); rwa [Nat.sub_add_cancel (by omega : 1 ≤ w), zero_add] at this
  have hdn : dirFrom c 0 p + turnAt c p = 2 * π := by
    have := dirFrom_succ c 0 p; rw [zero_add, ← hn, hd.dirFrom_period 0] at this; linarith
  have hd2 : dirFrom c 0 2 = turnAt c 0 + turnAt c 1 := by simp [dirFrom, sum_range_succ]
  have ht1 := (hd.turnAt_mem 1).1
  simp only [physAt] at hG hθ
  have hφ0 : π / 2 ≤ δ₂ - δ₁ := by linarith
  have hφ1 : δ₂ - δ₁ ≤ π := by linarith
  have hcos : Real.cos (δ₂ - δ₁) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hφ0 (by linarith)
  have hα0 := (hd.turnAt_mem 0).1
  have hcα : 0 ≤ Real.cos (turnAt c 0) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα⟩
  -- the closing relation `0 − V = (W − V) + (0 − W)` in the frame of side `0`
  have hsum : (starRingEnd ℂ) U * (c 0 - c 2) =
      (starRingEnd ℂ) U * (c w - c 2) + (starRingEnd ℂ) U * (c 0 - c w) := by ring
  have e0 : (starRingEnd ℂ) U * (c 0 - c 2) = -((starRingEnd ℂ) U * (c (1 + 1) - c 0)) := by ring
  rw [h1, h2, e0] at hsum
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (starRingEnd ℂ) U * (c (1 + 1) - c 0) := ⟨_, rfl⟩
  rw [← hZ] at hsum hre him
  rw [hs0] at hre
  have hr := congrArg Complex.re hsum
  have hi := congrArg Complex.im hsum
  simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, cis, zero_mul, sub_zero, add_zero] at hr hi
  rw [hre] at hr
  rw [him] at hi
  set a := ‖c 0 - c w‖ with ha
  set b := ‖c w - c 2‖ with hb
  have ha1 : a ≤ 1 := by rw [ha, norm_sub_rev]; exact hfr
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hid : 13 / 2 + 5 / 2 * Real.cos (turnAt c 0) = b ^ 2 + a ^ 2 + 2 * a * b * Real.cos (δ₂ - δ₁) := by
    rw [Real.cos_sub]
    have s0 := Real.sin_sq_add_cos_sq (turnAt c 0)
    have s1 := Real.sin_sq_add_cos_sq δ₁
    have s2 := Real.sin_sq_add_cos_sq δ₂
    linear_combination (-(5 / 2 + 1 / 2 * Real.cos (turnAt c 0)) + (b * Real.cos δ₁ + a * Real.cos δ₂)) * hr +
      (-(1 / 2 * Real.sin (turnAt c 0)) + (b * Real.sin δ₁ + a * Real.sin δ₂)) * hi - (1 / 4) * s0 + b ^ 2 * s1 +
      a ^ 2 * s2
  have hab : 0 ≤ a * b := mul_nonneg ha0 hb0
  nlinarith [mul_nonneg hab (neg_nonneg.2 hcos)]

end SampleData

section Net

variable {N : Net} {R : RivinWitness N}

/-- **The terminal case** (nw3000 §2, last head): at a last head (cap sides `5/2, 1/2`) whose front ends in a
half-unit side, no front corner `w` beyond the cap end has physical angle at most `π/2`. -/
theorem head_last_far (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 543 / 1000 < q)
    (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (h0 : fanB F₀ Y₀ 0 = 0) {w : ℕ}
    (hf1 : fanB F₀ Y₀ 1 = -5 / 2) (hcap : fanB F₀ Y₀ 2 = -3)
    (h2w : 2 < w) (hwn : w < nper R F₀.labs.1) (hfront : fanB F₀ Y₀ w = 1 - N.deg F₀.labs.1)
    (hhalf : fanB F₀ Y₀ (nper R F₀.labs.1 - 1) - fanB F₀ Y₀ (nper R F₀.labs.1) = 1 / 2)
    (hG : physL (R.vec F₀.labs.1) (R.vec (ell F₀ w)) (R.vec (ell F₀ (w - 1))) (R.vec (ell F₀ (w + 1))) ≤ π / 2) :
    False := by
  set X := F₀.labs.1 with hXdef
  set d := N.deg X with hddef
  have hvx : ell F₀ 0 ≠ X := (ell_ne_x F₀ 0).symm
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hvx
  obtain ⟨g, hd, hside, -, -, -, harm⟩ := cusp_from hN hP hF F₀ Y₀ rfl hXY (by rw [h0])
  set c : ℕ → ℂ := fun j => cpt F₀ e₁ e₂ j - g with hc
  have hcj : ∀ j, c j = chart (R.vec X) e₁ e₂ (R.vec (ell F₀ j)) - g := fun j => rfl
  have hsd : ∀ i, ‖pside c i‖ = fanB F₀ Y₀ i - fanB F₀ Y₀ (i + 1) := fun i => by
    show ‖(cpt F₀ e₁ e₂ (i + 1) - g) - (cpt F₀ e₁ e₂ i - g)‖ = _
    rw [sub_sub_sub_cancel_right, hside i, fanB_drop F₀ hXY i]
  have hper := fanB_period F₀ hXY 0
  rw [zero_add, h0] at hper
  have hdeg : (d : ℝ) ≤ 6 := by exact_mod_cast (deg_le_maxDeg _).trans hM
  set n := nper R X with hndef
  have hn1 : 1 ≤ n := nper_pos F₀
  have hs0 : ‖pside c 0‖ = 5 / 2 := by rw [hsd, h0, hf1]; norm_num
  have hs1 : ‖pside c 1‖ = 1 / 2 := by rw [hsd, hf1, hcap]; norm_num
  have hh : 5 / 2 ≤ ‖pside c 0‖ := by rw [hs0]
  have hcap' : ∑ k ∈ range (1 + 1), ‖pside c k‖ = 3 := by
    rw [sum_range_succ, sum_range_one, hs0, hs1]; norm_num
  have hen : ell F₀ n = ell F₀ 0 := by have := ell_period F₀ 0; rwa [zero_add] at this
  have hen1 : ell F₀ (n + 1) = ell F₀ 1 := by have := ell_period F₀ 1; rwa [add_comm] at this
  have hGa : physAt c (w - 1) =
      physL (R.vec X) (R.vec (ell F₀ w)) (R.vec (ell F₀ (w - 1))) (R.vec (ell F₀ (w + 1))) :=
    physAt_eq_physL hF (R.null _) (R.null _) (R.null _) (ht_pos R (ell_ne_x F₀ (w - 1)).symm)
      (ht_pos R (ell_ne_x F₀ w).symm) (ht_pos R (ell_ne_x F₀ (w + 1)).symm) (hcj (w - 1))
      (by rw [Nat.sub_add_cancel (by omega : 1 ≤ w)]; exact hcj w) (by rw [show w - 1 + 2 = w + 1 by omega]; exact hcj _)
      (hd.pside_ne _) (hd.pside_ne _) (hd.physAt_mem _)
  have hpn : n = n - 1 + 1 := by omega
  have hp2 : ‖pside c (n - 1)‖ = 1 / 2 := by rw [hsd, Nat.sub_add_cancel hn1]; exact hhalf
  have hrest : ‖c (n - 1) - c (1 + 1)‖ ≤ 5 / 2 := by
    have hle := SampleData.arc_le (c := c) (show 1 + 1 ≤ n - 1 by omega)
    rw [sum_congr rfl fun k _ => hsd k, sum_Ico_drop _ (show 1 + 1 ≤ n - 1 by omega)] at hle
    have : fanB F₀ Y₀ (n - 1) = 1 / 2 - d := by rw [hper] at hhalf; linarith
    rw [show 1 + 1 = 2 by rfl, hcap] at hle
    linarith
  have hpt := hd.head_pt hpn hh hcap' hp2 hrest
  have hd1 : dirFrom c 0 1 = turnAt c 0 := by simp [dirFrom]
  rw [hd1] at hpt
  -- the gap and the front
  have hgap : ‖c w - c 2‖ ≤ 2 := by
    have hle := SampleData.arc_le (c := c) (show 2 ≤ w by omega)
    rw [sum_congr rfl fun k _ => hsd k, sum_Ico_drop _ (show 2 ≤ w by omega), hcap, hfront] at hle
    linarith
  have hfr : ‖c w - c 0‖ ≤ 1 := by
    have hle := SampleData.arc_le (c := c) hwn.le
    rw [sum_congr rfl fun k _ => hsd k, sum_Ico_drop _ hwn.le, hfront, hper] at hle
    have hcn : c n = c 0 := by have := hd.cper 0; rwa [zero_add] at this
    rw [hcn, norm_sub_rev] at hle
    linarith
  -- the ceiling on the single bend: the arm bound at the dropped mark `2`
  have hκ := kposD_eq F₀ hXY
  have hρ : (0 : ℝ) < rhoF F₀ := by exact_mod_cast rhoF_pos F₀ hXY
  have hmk := hd.last_mark hs0 hs1
  have hmark2 : sample c (kposD F₀ Y₀) (rhoF F₀ * 2) = c 0 + ((4 / 5 : ℝ) : ℂ) * (c 1 - c 0) := by
    have k0 : (kposD F₀ Y₀ 0 : ℝ) = 0 := by rw [hκ, h0, mul_zero]
    have k1 : (kposD F₀ Y₀ 1 : ℝ) = rhoF F₀ * (5 / 2) := by rw [hκ, hf1]; ring
    rw [hd.sample_eq 0 _ (by exact_mod_cast (show (kposD F₀ Y₀ 0 : ℝ) ≤ ((rhoF F₀ * 2 : ℕ) : ℤ) by
        rw [k0]; push_cast; positivity))
      (by exact_mod_cast (show (((rhoF F₀ * 2 : ℕ) : ℤ) : ℝ) ≤ kposD F₀ Y₀ (0 + 1) by
        rw [zero_add, k1]; push_cast; linarith))]
    have htp : tpar (kposD F₀ Y₀) 0 ((rhoF F₀ * 2 : ℕ) : ℤ) = 4 / 5 := by
      simp only [tpar]; push_cast; rw [k0, k1]; field_simp; ring
    rw [onSide, htp]
  have hu2 : ht (R.vec X) (R.vec (ell F₀ 2)) = 1 := ht_unit F₀ hXY (n := 3) (by rw [hcap]; norm_num)
  have h2x : ell F₀ 2 ≠ X := (ell_ne_x F₀ 2).symm
  have hA2 := harm 2 (ell F₀ 2) h2x
  rw [hu2, one_mul, ← hcj 2, hmark2, hmk] at hA2
  have hdeg5 : 5 ≤ d := by
    have := (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)) h2w
    have : (4 : ℝ) < d := by linarith
    exact_mod_cast this
  have hm2 : N.linkIter X (R.lab Y₀) 2 ≠ ell F₀ 2 := by
    rw [kept_lab hN F₀ hXY 2 3 (by rw [hcap]; norm_num)]
    have harc := line_arc (R := R) hN hXY 2
    rw [F₀.lab_pts.1] at harc
    have hne := linkIter_ne hN (hL X) harc (j := 1) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [← linkIter_add] at hne
    exact fun e => hne e.symm
  have hcos := (hmin _ _ hm2).trans hA2
  have hα := ceiling hq (hd.turnAt_mem 0).2.le (by rw [← hd1]; exact hcos)
  have := ceiling_lt_half_pi
  exact hd.last_far (p := n - 1) hpn h2w hwn hs0 hs1 (by linarith) hgap hfr (by rw [hGa]; exact hG) hpt

end Net

end

end IdealPrime
