import IdealPrime.HeadFront

/-!
# The data at one head

Second proof, the row window (nw3000 inputs 2–3; nw2960–2970). In the corner polygon of a head (`head_cap`'s
configuration):

* at a `P_t` front (last side a straight half unit), the tail angle `θ = physAt c p` is at most the angle `y` at the cap
  end (`pt_nondec_poly`), provided `y < π − 1/2`: the turning sum gives `τ − θ ≤ y`, `pt_nondec` gives
  `arg Z ≤ τ − θ` for the chord `Z` from the front corner to the cap end, and the chord direction gives `y ≥ τ − arg Z`;
* at a last head (cap sides `5/2, 1/2`), the dropped mark `2` is at squared distance `(1 + cos α)/2` from the cap end,
  `α` the single bend (`last_mark`).
-/

namespace IdealPrime

open Complex Finset FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn
open scoped Real

noncomputable section

namespace SampleData

variable {c : ℕ → ℂ} {κ : ℕ → ℤ} {n M : ℕ} (hd : SampleData c κ n M)
include hd

/-- **Physical nondecrease at a `P_t` head**, in the corner polygon. -/
theorem pt_nondec_poly {m p : ℕ} (hn : n = p + 1) (hmp : m + 2 ≤ p) (hh : 5 / 2 ≤ ‖pside c 0‖)
    (hcap : ∑ k ∈ range (m + 1), ‖pside c k‖ = 3) (hhalf : ‖pside c p‖ = 1 / 2)
    (hrest : ‖c p - c (m + 1)‖ ≤ 5 / 2) (hy : physAt c m < π - 1 / 2) : physAt c p ≤ physAt c m := by
  set U := pside c 0 / (‖pside c 0‖ : ℂ) with hU
  have hU1 : ‖U‖ = 1 := hd.unit_side
  set V := (starRingEnd ℂ) U * (c (m + 1) - c 0) with hV
  set θ := physAt c p with hθ
  set τ := dirFrom c 0 m with hτ
  set y := physAt c m with hydef
  have hmono := hd.dirFrom_mono 0
  have hθτ : θ ≤ τ := hd.head_pt hn hh hcap hhalf hrest
  -- the turning sum: `τ − θ ≤ y`
  have hper := hd.dirFrom_period 0
  rw [hn, dirFrom_succ] at hper
  simp only [zero_add] at hper
  have hdp : dirFrom c 0 p = π + θ := by simp only [hθ, physAt] at hper ⊢; linarith
  have hdm : dirFrom c 0 (m + 1) = τ + π - y := by
    rw [dirFrom_succ]; simp only [zero_add, hydef, physAt, hτ]; ring
  have hmp' : dirFrom c 0 (m + 1) ≤ dirFrom c 0 p := hmono (by omega)
  have hτy : τ - θ ≤ y := by linarith
  -- the cap in the plane form
  obtain ⟨hre, him⟩ := hd.cap_form m
  have hsum : ∑ k ∈ range m, ‖pside c (k + 1)‖ = 3 - ‖pside c 0‖ := by
    rw [sum_range_succ'] at hcap; linarith
  have hℓ : ∀ k ∈ range m, 0 ≤ ‖pside c (k + 1)‖ := fun k _ => norm_nonneg _
  have ht : ∀ k ∈ range m, 0 ≤ dirFrom c 0 (k + 1) ∧ dirFrom c 0 (k + 1) ≤ dirFrom c 0 m := fun k hk =>
    ⟨hd.dirFrom_nonneg 0 _, hmono (by simp at hk; omega)⟩
  have hZp := hd.front_polar hn
  rw [hhalf] at hZp
  set Z := (starRingEnd ℂ) U * (c (m + 1) - c p) with hZ
  have hVZ : Z = V - (1 / 2 : ℝ) * cis θ := by
    rw [hZ, ← hZp, hV]; ring
  have hZre : Z.re = V.re - 1 / 2 * Real.cos θ := by
    rw [hVZ]; simp [cis]
  have hZim : Z.im = V.im - 1 / 2 * Real.sin θ := by
    rw [hVZ]; simp [cis]
  have hZn : Z.re ^ 2 + Z.im ^ 2 ≤ 25 / 4 := by
    have e : Z.re ^ 2 + Z.im ^ 2 = ‖c p - c (m + 1)‖ ^ 2 := by
      rw [← norm_neg, neg_sub, ← norm_conj_mul U _ hU1, ← hZ, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [e]
    calc ‖c p - c (m + 1)‖ ^ 2 ≤ (5 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hrest 2
      _ = 25 / 4 := by norm_num
  have hθm := hd.physAt_mem p
  have hargZ := pt_nondec (n := m) (ℓ := fun k => ‖pside c (k + 1)‖) (t := fun k => dirFrom c 0 (k + 1)) (V := V)
    (h := ‖pside c 0‖) (τ := τ) (θ := θ) (Z := Z) hh hℓ hsum ht hre him hθm.1.le hθm.2 hθτ (by linarith)
    hZre hZim hZn
  -- the chord from the cap end to the front corner
  obtain ⟨δ, hδ1, hδ2, hδ⟩ := hd.chord_dir (i := m + 1) (k := p - (m + 2)) (by omega) (Or.inl (by omega))
  rw [show m + 1 + 1 + (p - (m + 2)) = p by omega] at hδ
  rw [show m + 1 + (p - (m + 2)) = p - 1 by omega] at hδ2
  have hp1 : dirFrom c 0 (p - 1) ≤ dirFrom c 0 p := hmono (by omega)
  have hne : c p ≠ c (m + 1) := fun e => by
    have := hd.inj p (m + 1) (by omega) (by omega) e; omega
  have hA : 0 < ‖c p - c (m + 1)‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hZpol : Z = (‖c p - c (m + 1)‖ : ℂ) * cis (δ - π) := by
    have : cis (δ - π) = -cis δ := Complex.ext (by simp [cis, Real.cos_sub_pi]) (by simp [cis, Real.sin_sub_pi])
    rw [this, hZ, show c (m + 1) - c p = -(c p - c (m + 1)) by ring, mul_neg, hδ]; ring
  have hy0 := hd.physAt_mem m
  have hτ0 : 0 ≤ τ := hd.dirFrom_nonneg 0 m
  have harg : arg Z = δ - π := by
    rw [hZpol]; exact arg_polar hA (by linarith) (by linarith)
  linarith

/-- **The dropped mark of a last head.** With cap sides `5/2, 1/2`, the point `4/5` of the way along the long side is
at squared distance `(1 + cos α)/2` from the cap end, `α` the bend between the two sides. -/
theorem last_mark (h0 : ‖pside c 0‖ = 5 / 2) (h1 : ‖pside c 1‖ = 1 / 2) :
    ‖c 0 + ((4 / 5 : ℝ) : ℂ) * (c 1 - c 0) - c 2‖ ^ 2 = (1 + Real.cos (dirFrom c 0 1)) / 2 := by
  set U := pside c 0 / (‖pside c 0‖ : ℂ) with hU
  have hU1 : ‖U‖ = 1 := hd.unit_side
  have hside : ∀ j, (starRingEnd ℂ) U * pside c j = (‖pside c j‖ : ℂ) * cis (dirFrom c 0 j) := fun j => by
    have := hd.fr_chord (Nat.le_succ j)
    rw [Nat.Ico_succ_singleton, sum_singleton] at this
    simpa only [pside] using this
  have e : c 0 + ((4 / 5 : ℝ) : ℂ) * (c 1 - c 0) - c 2 = -(((1 / 5 : ℝ) : ℂ) * pside c 0 + pside c 1) := by
    simp only [pside]; push_cast; ring
  rw [e, norm_neg, ← norm_conj_mul U _ hU1, mul_add, ← mul_assoc, mul_comm _ (((1 / 5 : ℝ) : ℂ)), mul_assoc,
    hside, hside, h0, h1, dirFrom_zero]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [cis, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, Real.cos_zero, Real.sin_zero]
  nlinarith [Real.sin_sq_add_cos_sq (dirFrom c 0 1)]

end SampleData


section Net

variable {N : Net} {R : RivinWitness N}

/-- **The data at one head.** `head_fan`'s floor, seven-tenths and transfer, with the tail angle
`θ = physL x Y (ell (n−1)) (ell 1)` and the angle `θ' = physL x u' (ell m) (ell (m+2))` at the cap end:
at a single-face front `b = 1` and `s = θ`; at a half-unit front `θ ≤ τ`, and `θ ≤ θ'` when `θ' < π − 1/2`; at a
last head (`m = 1`, cap sides `5/2, 1/2`) the arm bound at the dropped mark `2` gives `q ≤ (1 + cos τ)/2`. -/
theorem head_data (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (h0 : fanB F₀ Y₀ 0 = 0) {m w : ℕ}
    (hmw : m + 1 < w) (hwn : w < nper R F₀.labs.1) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1)
    (hcap : fanB F₀ Y₀ (m + 1) = -3) (hfront : fanB F₀ Y₀ w = 1 - N.deg F₀.labs.1) :
    ∃ b s τ h : ℝ, q ≤ b ^ 2 ∧ 0 < b ∧ b ≤ 1 ∧ 0 ≤ s ∧ s ≤ π ∧ q ≤ b ^ 2 - 2 * b * Real.cos s + 1 ∧
      (2 / 3 < b → s ≤ 7 / 10 * τ) ∧ 5 / 2 ≤ h ∧ h ≤ 3 ∧ 0 ≤ τ ∧
      2 / π * Real.arcsin (b / 2) * s + (1 - (1 + 2 / π * Real.arcsin (b / 2)) * (3 - h) / 3) * τ ≤
        physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) ∧
      (w + 1 = nper R F₀.labs.1 → b = 1 ∧
        s = physL (R.vec F₀.labs.1) (R.vec (ell F₀ 0)) (R.vec (ell F₀ (nper R F₀.labs.1 - 1))) (R.vec (ell F₀ 1))) ∧
      (fanB F₀ Y₀ (nper R F₀.labs.1 - 1) - fanB F₀ Y₀ (nper R F₀.labs.1) = 1 / 2 →
        physL (R.vec F₀.labs.1) (R.vec (ell F₀ 0)) (R.vec (ell F₀ (nper R F₀.labs.1 - 1))) (R.vec (ell F₀ 1)) ≤ τ ∧
        (physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) < π - 1 / 2 →
          physL (R.vec F₀.labs.1) (R.vec (ell F₀ 0)) (R.vec (ell F₀ (nper R F₀.labs.1 - 1))) (R.vec (ell F₀ 1)) ≤
            physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))))) ∧
      (m = 1 → fanB F₀ Y₀ 1 = -5 / 2 → q ≤ (1 + Real.cos τ) / 2 ∧ τ ≤ π) := by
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
  have hqb : q ≤ b ^ 2 := by
    have hb2 : b ^ 2 = -mink (R.vec (ell F₀ w)) (R.vec (ell F₀ 0)) := by
      rw [hb, hcj, hcj, sub_sub_sub_cancel_right,
        chart_dist_sq hF (R.null _) (R.null _) (ht_pos R hWx) (ht_pos R hvx), hWu, hYu]
      ring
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
  -- the tail angle
  set n := nper R X with hndef
  have hn1 : 1 ≤ n := nper_pos F₀
  have hen : ell F₀ n = ell F₀ 0 := by have := ell_period F₀ 0; rwa [zero_add] at this
  have hen1 : ell F₀ (n + 1) = ell F₀ 1 := by have := ell_period F₀ 1; rwa [add_comm] at this
  have hθt : physAt c (n - 1) =
      physL (R.vec X) (R.vec (ell F₀ 0)) (R.vec (ell F₀ (n - 1))) (R.vec (ell F₀ 1)) :=
    physAt_eq_physL hF (R.null _) (R.null _) (R.null _) (ht_pos R (ell_ne_x F₀ (n - 1)).symm)
      (ht_pos R (ell_ne_x F₀ 0).symm) (ht_pos R (ell_ne_x F₀ 1).symm) (hcj (n - 1))
      (by rw [Nat.sub_add_cancel hn1, hcj, hen]) (by rw [show n - 1 + 2 = n + 1 by omega, hcj, hen1])
      (hd.pside_ne _) (hd.pside_ne _) (hd.physAt_mem _)
  have hpn : n = n - 1 + 1 := by omega
  -- a single-face front
  have hsingle : w + 1 = n → b = 1 ∧
      s = physL (R.vec X) (R.vec (ell F₀ 0)) (R.vec (ell F₀ (n - 1))) (R.vec (ell F₀ 1)) := by
    intro hw1
    have hw : w = n - 1 := by omega
    have hpw : ‖pside c w‖ = 1 := by rw [hsd, hw1, hper, hfront]; ring
    have hcn : c (w + 1) = c 0 := by rw [hw1]; simpa using hd.cper 0
    have hbw : b = 1 := by rw [hb, ← hcn, norm_sub_rev]; exact hpw
    refine ⟨hbw, ?_⟩
    have hpol := hd.front_polar (p := w) (by omega)
    rw [hpw, Complex.ofReal_one, one_mul] at hpol
    have hm := hd.physAt_mem w
    rw [hs, hW, hpol, ← one_mul (cis _), ← Complex.ofReal_one, arg_polar one_pos (by linarith) hm.2, ← hθt, hw]
  -- a half-unit front
  have hhalf : fanB F₀ Y₀ (n - 1) - fanB F₀ Y₀ n = 1 / 2 →
      physL (R.vec X) (R.vec (ell F₀ 0)) (R.vec (ell F₀ (n - 1))) (R.vec (ell F₀ 1)) ≤ dirFrom c 0 m ∧
      (physL (R.vec X) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) < π - 1 / 2 →
        physL (R.vec X) (R.vec (ell F₀ 0)) (R.vec (ell F₀ (n - 1))) (R.vec (ell F₀ 1)) ≤
          physL (R.vec X) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2)))) := by
    intro h12
    have hp2 : ‖pside c (n - 1)‖ = 1 / 2 := by rw [hsd, Nat.sub_add_cancel hn1]; exact h12
    have hrest : ‖c (n - 1) - c (m + 1)‖ ≤ 5 / 2 := by
      have hle := SampleData.arc_le (c := c) (show m + 1 ≤ n - 1 by omega)
      rw [sum_congr rfl fun k _ => hsd k, sum_Ico_drop _ (show m + 1 ≤ n - 1 by omega), hcap] at hle
      have : fanB F₀ Y₀ (n - 1) = 1 / 2 - d := by rw [hper] at h12; linarith
      linarith
    rw [← hθt, ← hθ]
    exact ⟨hd.head_pt hpn hh hcap' hp2 hrest,
      hd.pt_nondec_poly hpn (by omega) hh hcap' hp2 hrest⟩
  -- the last head
  have hlast : m = 1 → fanB F₀ Y₀ 1 = -5 / 2 → q ≤ (1 + Real.cos (dirFrom c 0 m)) / 2 ∧ dirFrom c 0 m ≤ π := by
    intro hm1 hf1
    subst hm1
    have hs0 : ‖pside c 0‖ = 5 / 2 := by rw [hsd, h0, hf1]; norm_num
    have hs1 : ‖pside c 1‖ = 1 / 2 := by rw [hsd, hf1, hcap]; norm_num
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
    have hm2 : N.linkIter X (R.lab Y₀) 2 ≠ ell F₀ 2 := by
      rw [kept_lab hN F₀ hXY 2 3 (by rw [hcap]; norm_num)]
      have harc := line_arc (R := R) hN hXY 2
      rw [F₀.lab_pts.1] at harc
      have hne := linkIter_ne hN (hL X) harc (j := 1) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [← linkIter_add] at hne
      exact fun e => hne e.symm
    refine ⟨(hmin _ _ hm2).trans hA2, ?_⟩
    have : dirFrom c 0 1 = turnAt c 0 := by simp [dirFrom]
    rw [this]; exact (hd.turnAt_mem 0).2.le

  refine ⟨b, s, dirFrom c 0 m, ‖pside c 0‖, hqb, hb0, hb1, hx0, hxπ, hfloor, hsev, hh, hh3,
    hd.dirFrom_nonneg 0 m, by rw [← hθ]; exact htr, hsingle, hhalf, hlast⟩

end Net

end

end IdealPrime
