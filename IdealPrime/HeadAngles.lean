import IdealPrime.EarFar

/-!
# The data at a head, with its angles as lambda-length angles

Second proof, nw3000 §4. `head_quad`'s data with the shortcut and the cap bend read as `physL` angles, so that they
can be moved to another cusp chart by `physL_swap`: the shortcut `s` is the angle at the tail `ell 0` between the
long side's far end `ell 1` and the front `ell w` (`physL_eq_arccos`), and at a single-spoke cap (`m = 1`) the bend
`τ` is `π` less the angle at `ell 1` between `ell 0` and the cap end `ell 2`.
-/

namespace IdealPrime

open Complex Finset FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn
open scoped Real

noncomputable section

section Net

variable {N : Net} {R : RivinWitness N}

set_option maxHeartbeats 400000 in
/-- **The head data with its angles** (`head_quad`'s floor, seven-tenths, transfer and front chord, with
`s = physL x (ell 0) (ell 1) (ell w)` and, at `m = 1`, `τ = π − physL x (ell 1) (ell 0) (ell 2)`). -/
theorem head_angles (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (h0 : fanB F₀ Y₀ 0 = 0) {m w : ℕ}
    (hmw : m + 1 < w) (hwn : w < nper R F₀.labs.1) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1)
    (hcap : fanB F₀ Y₀ (m + 1) = -3) (hfront : fanB F₀ Y₀ w = 1 - N.deg F₀.labs.1) :
    ∃ b s τ h : ℝ, q ≤ b ^ 2 ∧ 0 < b ∧ b ≤ 1 ∧ 0 ≤ s ∧ s ≤ π ∧ q ≤ b ^ 2 - 2 * b * Real.cos s + 1 ∧
      (2 / 3 < b → s ≤ 7 / 10 * τ) ∧ 5 / 2 ≤ h ∧ h ≤ 3 ∧ 0 ≤ τ ∧
      2 / π * Real.arcsin (b / 2) * s + (1 - (1 + 2 / π * Real.arcsin (b / 2)) * (3 - h) / 3) * τ ≤
        physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) ∧
      b ^ 2 = -mink (R.vec (ell F₀ w)) (R.vec (ell F₀ 0)) ∧
      s = physL (R.vec F₀.labs.1) (R.vec (ell F₀ 0)) (R.vec (ell F₀ 1)) (R.vec (ell F₀ w)) ∧
      (m = 1 → τ = π - physL (R.vec F₀.labs.1) (R.vec (ell F₀ 1)) (R.vec (ell F₀ 0)) (R.vec (ell F₀ 2))) := by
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
  have hsd' : ∀ i, ‖c (i + 1) - c i‖ = fanB F₀ Y₀ i - fanB F₀ Y₀ (i + 1) := hsd
  have hper := fanB_period F₀ hXY 0
  rw [zero_add, h0] at hper
  have hdeg : (d : ℝ) ≤ 6 := by exact_mod_cast (deg_le_maxDeg _).trans hM
  -- the lengths
  have hh : 5 / 2 ≤ ‖pside c 0‖ := by rw [hsd]; exact hlong
  have hcap' : ∑ k ∈ range (m + 1), ‖pside c k‖ = 3 := by
    rw [range_eq_Ico, sum_congr rfl fun k _ => hsd k, sum_Ico_drop _ (Nat.zero_le _), h0, hcap]; norm_num
  have hgap : ∑ k ∈ Ico (m + 1) w, ‖pside c k‖ ≤ 2 := by
    rw [sum_congr rfl fun k _ => hsd k, sum_Ico_drop _ hmw.le, hcap, hfront]; linarith
  have hfr : ∑ k ∈ Ico w (nper R X), ‖pside c k‖ ≤ 1 := by
    rw [sum_congr rfl fun k _ => hsd k, sum_Ico_drop _ hwn.le, hfront, hper]; linarith
  obtain ⟨⟨hx0, hxπ⟩, ⟨hb0, hb1⟩, hWre, hWim, htr, hsev⟩ := hd.head_cap hmw hwn hh hcap' hgap hfr
  set U := pside c 0 / (‖pside c 0‖ : ℂ) with hU
  set W := (starRingEnd ℂ) U * (c w - c 0) with hW
  set b := ‖c w - c 0‖ with hb
  set s := Complex.arg W with hs
  have hU1 : ‖U‖ = 1 := hd.unit_side
  -- the length of the long side
  have hh3 : ‖pside c 0‖ ≤ 3 := by
    rw [← hcap', sum_range_succ']
    have : 0 ≤ ∑ k ∈ range m, ‖pside c (k + 1)‖ := sum_nonneg fun _ _ => norm_nonneg _
    linarith
  -- the unit spokes `Y`, `W`
  have hYu : ht (R.vec X) (R.vec (ell F₀ 0)) = 1 := ht_unit F₀ hXY (n := 0) (by rw [h0]; simp)
  have hdw : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by
    have : 1 ≤ d := by
      have : (1 : ℝ) ≤ d := by
        have := (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)).antitone hmw.le
        linarith
      exact_mod_cast this
    push_cast [this]; ring
  have hWpos : fanB F₀ Y₀ w = -((d - 1 : ℕ) : ℝ) := by rw [hfront, ← hdw]; ring
  have hWu : ht (R.vec X) (R.vec (ell F₀ w)) = 1 :=
    ht_unit F₀ hXY (n := ((d - 1 : ℕ) : ℤ)) (by rw [hWpos]; push_cast; ring)
  have hWx : ell F₀ w ≠ X := (ell_ne_x F₀ w).symm
  have hYW : ell F₀ w ≠ ell F₀ 0 := fun e => by
    have := ell_inj F₀ hwn (nper_pos F₀) e; omega
  -- `q ≤ b²`
  have hb2 : b ^ 2 = -mink (R.vec (ell F₀ w)) (R.vec (ell F₀ 0)) := by
    rw [hb, hcj, hcj, sub_sub_sub_cancel_right,
      chart_dist_sq hF (R.null _) (R.null _) (ht_pos R hWx) (ht_pos R hvx), hWu, hYu]
    ring
  have hqb : q ≤ b ^ 2 := by
    rw [hb2]; exact hmin _ _ hYW
  -- the floor: the arm bound at mark `1` against `W`
  have hdeg5 : 5 ≤ d := by
    have := (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)) hmw
    have : (4 : ℝ) < d := by linarith
    exact_mod_cast this
  have hκ := kposD_eq F₀ hXY
  have hρ : (0 : ℝ) < rhoF F₀ := by exact_mod_cast rhoF_pos F₀ hXY
  have hmark : sample c (kposD F₀ Y₀) (rhoF F₀ * 1) = c 0 + U := by
    have k0 : (kposD F₀ Y₀ 0 : ℝ) = 0 := by rw [hκ, h0, mul_zero]
    have k1 : (kposD F₀ Y₀ 1 : ℝ) = rhoF F₀ * ‖pside c 0‖ := by
      rw [hκ, hsd 0, h0]; ring
    rw [hd.sample_eq 0 _ (by exact_mod_cast (show (kposD F₀ Y₀ 0 : ℝ) ≤ ((rhoF F₀ * 1 : ℕ) : ℤ) by
        rw [k0]; push_cast; positivity))
      (by exact_mod_cast (show (((rhoF F₀ * 1 : ℕ) : ℤ) : ℝ) ≤ kposD F₀ Y₀ (0 + 1) by
        rw [zero_add, k1]; push_cast; nlinarith))]
    have hn0 : (‖pside c 0‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 (hd.pside_ne 0)
    have htp : tpar (kposD F₀ Y₀) 0 ((rhoF F₀ * 1 : ℕ) : ℤ) = 1 / ‖pside c 0‖ := by
      simp only [tpar]; push_cast; rw [k0, k1]; field_simp; ring
    rw [onSide, htp, hU]
    simp only [pside, zero_add]
    push_cast; ring
  have hA := harm 1 (ell F₀ w) hWx
  rw [hWu, one_mul, ← hcj w, hmark] at hA
  have hm1 : N.linkIter X (R.lab Y₀) 1 ≠ ell F₀ w := by
    have hWl := kept_lab hN F₀ hXY w (d - 1) hWpos
    rw [hWl]
    have harc := line_arc (R := R) hN hXY 1
    rw [F₀.lab_pts.1] at harc
    have hne := linkIter_ne hN (hL X) harc (j := d - 2) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [← linkIter_add, show 1 + (d - 2) = d - 1 by omega] at hne
    exact fun e => hne e.symm
  have hfloor : q ≤ b ^ 2 - 2 * b * Real.cos s + 1 := by
    have h1 := (hmin _ _ hm1).trans hA
    have e : ‖c 0 + U - c w‖ = ‖W - 1‖ := by
      rw [← norm_conj_mul U _ hU1, ← norm_neg]
      congr 1
      have hu : (starRingEnd ℂ) U * U = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hU1]; simp
      rw [hW]; linear_combination -hu
    rw [e, Complex.sq_norm, Complex.normSq_apply] at h1
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at h1
    rw [hWre, hWim] at h1
    nlinarith [Real.sin_sq_add_cos_sq s]
  -- the angle at `u'`
  have hθ : physAt c m = physL (R.vec X) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) :=
    physAt_eq_physL hF (R.null _) (R.null _) (R.null _) (ht_pos R (ell_ne_x F₀ m).symm)
      (ht_pos R (ell_ne_x F₀ (m + 1)).symm) (ht_pos R (ell_ne_x F₀ (m + 2)).symm) (hcj m) (hcj (m + 1))
      (hcj (m + 2)) (hd.pside_ne m) (hd.pside_ne (m + 1)) (hd.physAt_mem m)
  -- the shortcut as a `physL` angle
  have hs' : s = physL (R.vec X) (R.vec (ell F₀ 0)) (R.vec (ell F₀ 1)) (R.vec (ell F₀ w)) := by
    have h1x : ell F₀ 1 ≠ X := (ell_ne_x F₀ 1).symm
    have hch : ∀ {i j : ℕ}, i < nper R X → j < nper R X → i ≠ j →
        chart (R.vec X) e₁ e₂ (R.vec (ell F₀ i)) ≠ chart (R.vec X) e₁ e₂ (R.vec (ell F₀ j)) :=
      fun hi hj hij h => hij (ell_inj F₀ hi hj (chart_inj hF (ell_ne_x F₀ _).symm (ell_ne_x F₀ _).symm h))
    have hn2 : 1 < nper R X := by omega
    rw [physL_eq_arccos hF (R.null _) (R.null _) (R.null _) (ht_pos R hvx) (ht_pos R h1x) (ht_pos R hWx)
      (hch hn2 (nper_pos F₀) (by norm_num)) (hch hwn (nper_pos F₀) (by omega))]
    have e1 : chart (R.vec X) e₁ e₂ (R.vec (ell F₀ 1)) - chart (R.vec X) e₁ e₂ (R.vec (ell F₀ 0)) = pside c 0 := by
      simp only [pside, hcj]; ring
    have e2 : chart (R.vec X) e₁ e₂ (R.vec (ell F₀ w)) - chart (R.vec X) e₁ e₂ (R.vec (ell F₀ 0)) = c w - c 0 := by
      simp only [hcj]; ring
    rw [e1, e2, ← hb]
    have hp0 : 0 < ‖pside c 0‖ := norm_pos_iff.2 (hd.pside_ne 0)
    -- `dot (pside 0) (c w − c 0) = ‖pside 0‖ · Re W`
    have hdot : dot (pside c 0) (c w - c 0) = ‖pside c 0‖ * W.re := by
      rw [hW, hU]
      have hn0 : (‖pside c 0‖ : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
      simp only [dot, mul_re, conj_re, conj_im, div_re, div_im, ofReal_re, ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.normSq_ofReal]
      field_simp
      ring
    rw [hdot, hWre]
    rw [show ‖pside c 0‖ * (b * Real.cos s) / (‖pside c 0‖ * b) = Real.cos s by field_simp]
    rw [Real.arccos_cos hx0 hxπ]
  -- the single bend
  have hτ1 : m = 1 → dirFrom c 0 m =
      π - physL (R.vec X) (R.vec (ell F₀ 1)) (R.vec (ell F₀ 0)) (R.vec (ell F₀ 2)) := by
    intro hm1
    subst hm1
    have h0' : physAt c 0 = physL (R.vec X) (R.vec (ell F₀ 1)) (R.vec (ell F₀ 0)) (R.vec (ell F₀ 2)) :=
      physAt_eq_physL hF (R.null _) (R.null _) (R.null _) (ht_pos R (ell_ne_x F₀ 0).symm)
        (ht_pos R (ell_ne_x F₀ 1).symm) (ht_pos R (ell_ne_x F₀ 2).symm) (hcj 0) (hcj 1) (hcj 2)
        (hd.pside_ne 0) (hd.pside_ne 1) (hd.physAt_mem 0)
    rw [← h0']
    simp [dirFrom, physAt]
  refine ⟨b, s, dirFrom c 0 m, ‖pside c 0‖, hqb, hb0, hb1, hx0, hxπ, hfloor, hsev, hh, hh3,
    hd.dirFrom_nonneg 0 m, by rw [← hθ]; exact htr, hb2, hs', hτ1⟩

end Net

end

end IdealPrime
