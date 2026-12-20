import IdealPrime.PhysL
import IdealPrime.FanRuns

/-!
# A head in the fan

Second proof, package R wiring (G1 `notes/g1-specs/2026-11-06-turning.md`, `2026-11-06-physl.md`). The fan at `x` is
normalized at the head's tail `Y = ell 0` (`fanB 0 = 0`, so `Y` is a unit spoke): long first corner `≥ 5/2`, the cap
ends at the unit spoke `u' = ell (m+1)` (`fanB (m+1) = −3`), and the front unit spoke `W = ell w` is one unit before
`Y` (`fanB w = 1 − deg x`). In the cusp polygon of `cusp_from` this is `head_cap`'s configuration (gap `deg x − 4 ≤ 2`,
front `1`), and the arm bound at the first dropped mark against `W` is the floor `q ≤ |b e^{is} − 1|²` (`head_fan`).
The transfer ends at the physical angle at `u'` in lambda lengths, which is the next head's tail angle.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset
open scoped Real

noncomputable section

theorem sum_Ico_drop (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Ico a b, (f k - f (k + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [sum_Ico_succ_top hab, ih]; ring

section Net

variable {N : Net} {R : RivinWitness N}

/-- A spoke at an integer fan position is a unit spoke: `ht x v = 1`. -/
theorem ht_unit (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {j : ℕ} {n : ℤ}
    (h : fanB F₀ Y₀ j = -n) : ht (R.vec F₀.labs.1) (R.vec (ell F₀ j)) = 1 := by
  have hu := unit_of_int F₀ hXY h
  have := near_sq F₀ j
  rw [hu] at this
  simp only [ht]; rw [mink_comm]; linarith [this, show ((1 : ℤ) : ℝ) ^ 2 = 1 by norm_num]

/-- **A head in the fan.** -/
theorem head_fan (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (h0 : fanB F₀ Y₀ 0 = 0) {m w : ℕ}
    (hmw : m + 1 < w) (hwn : w < nper R F₀.labs.1) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1)
    (hcap : fanB F₀ Y₀ (m + 1) = -3) (hfront : fanB F₀ Y₀ w = 1 - N.deg F₀.labs.1) :
    ∃ b s τ h : ℝ, q ≤ b ^ 2 ∧ 0 < b ∧ b ≤ 1 ∧ 0 ≤ s ∧ s ≤ π ∧ q ≤ b ^ 2 - 2 * b * Real.cos s + 1 ∧
      (2 / 3 < b → s ≤ 7 / 10 * τ) ∧ 5 / 2 ≤ h ∧ h ≤ 3 ∧
      2 / π * Real.arcsin (b / 2) * s + (1 - (1 + 2 / π * Real.arcsin (b / 2)) * (3 - h) / 3) * τ ≤
        physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) := by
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
  refine ⟨b, s, dirFrom c 0 m, ‖pside c 0‖, hqb, hb0, hb1, hx0, hxπ, hfloor, hsev, hh, hh3, ?_⟩
  rw [← hθ]; exact htr

/-- The transfer with seven-tenths substituted: `c s + d τ ≥ g(b) s`, `g(b) = (25 + 16 c_b)/21`. -/
theorem gain_of_transfer {b s τ h θ : ℝ} (hs0 : 0 ≤ s) (hb0 : 0 ≤ b) (hsev : s ≤ 7 / 10 * τ) (hh : 5 / 2 ≤ h)
    (hh3 : h ≤ 3)
    (htr : 2 / π * Real.arcsin (b / 2) * s + (1 - (1 + 2 / π * Real.arcsin (b / 2)) * (3 - h) / 3) * τ ≤ θ) :
    (25 + 16 * (2 / π * Real.arcsin (b / 2))) / 21 * s ≤ θ := by
  set k := 2 / π * Real.arcsin (b / 2) with hk
  have hk0 : 0 ≤ k := by
    have := Real.arcsin_nonneg.2 (by linarith : (0 : ℝ) ≤ b / 2); positivity
  have hk1 : k ≤ 1 := by
    rw [hk, div_mul_eq_mul_div, div_le_one Real.pi_pos]
    linarith [Real.arcsin_le_pi_div_two (b / 2)]
  have hτ : 10 / 7 * s ≤ τ := by linarith
  have hd : 1 - (1 + k) / 6 ≤ 1 - (1 + k) * (3 - h) / 3 := by nlinarith
  have hd0 : 0 ≤ 1 - (1 + k) / 6 := by linarith
  have h1 : (1 - (1 + k) / 6) * (10 / 7 * s) ≤ (1 - (1 + k) * (3 - h) / 3) * τ :=
    mul_le_mul hd hτ (by positivity) (by linarith)
  nlinarith

/-- **The next head's tail angle exceeds `53/50`** (nw3000 input 4, Lemma Λ). -/
theorem head_next (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v)) (hq : 543 / 1000 < q)
    (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (h0 : fanB F₀ Y₀ 0 = 0) {m w : ℕ}
    (hmw : m + 1 < w) (hwn : w < nper R F₀.labs.1) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1)
    (hcap : fanB F₀ Y₀ (m + 1) = -3) (hfront : fanB F₀ Y₀ w = 1 - N.deg F₀.labs.1) :
    ∃ b s : ℝ, q ≤ b ^ 2 ∧ 0 < b ∧ b ≤ 1 ∧ 0 ≤ s ∧ s ≤ π ∧ q ≤ b ^ 2 - 2 * b * Real.cos s + 1 ∧
      (25 + 16 * (2 / π * Real.arcsin (b / 2))) / 21 * s ≤
        physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) ∧
      53 / 50 < physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) := by
  obtain ⟨b, s, τ, h, hqb, hb0, hb1, hs0, hsπ, hfl, hsev, hh, hh3, htr⟩ :=
    head_fan hN hP hL hM hmin F₀ hXY h0 hmw hwn hlong hcap hfront
  have hb23 : 2 / 3 < b := by nlinarith
  have hg := gain_of_transfer hs0 hb0.le (hsev hb23) hh hh3 htr
  exact ⟨b, s, hqb, hb0, hb1, hs0, hsπ, hfl, hg, next_floor hq hqb hb0 hb1 hs0 hsπ hfl hg⟩

end Net

end

end IdealPrime
