import IdealPrime.MirrorFront
import IdealPrime.PtLast

/-!
# `P_t` suppliers are quads (second proof, nw3000 §2)

At a head `p` whose front ends in a half-unit side, the front is `1, 2, 1`. Otherwise the front descends
`1, K, …, 5, 2, 1` from its far unit end `W`: the first face `(p, W, A)` has `λ(A, p) ≥ (5/2) λ(W, A)`, so `W` is a
mirror head with tail `p`, and the gap face `(p, C, W)` has corner at most `2` at `p`. Then the angle `G` at `W` is
below `119/80` (`mirror_tail_gap`). If `p` is not last, the angle `y` at the cap end is below `119/80` (`row_window`)
and `y + G ≥ π` (`head_turn`), a contradiction; at a last head, `head_last_far`.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests Finset
open scoped Real

noncomputable section

variable {N : Net} {R : RivinWitness N}

/-- A unit face `(1, c, K)` with `K` above `2`, `c ≤ K/2`: `5c ≤ 2K`. -/
theorem five_two_le {c K : ℤ} (hc : 1 ≤ c) (hK : 3 ≤ K) (h2 : 2 * c ≤ K) (h : 1 + c ^ 2 + K ^ 2 = 3 * c * K) :
    5 * c ≤ 2 * K := by
  have hc2 : 2 ≤ c := by
    by_contra hc1
    have : c = 1 := by omega
    subst this
    have : (K - 1) * (K - 2) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with e | e <;> omega
  by_contra hlt
  push Not at hlt
  have h1 : 0 ≤ (K - 2 * c) * (5 * c - 2 * K) := mul_nonneg (by omega) (by omega)
  nlinarith

/-- **`P_t` suppliers are quads** (nw3000 §2). -/
theorem pt_quad (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 543 / 1000 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (h0 : fanB F₀ Y₀ 0 = 0) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) {m : ℕ}
    (hcap : fanB F₀ Y₀ (m + 1) = -3) (hmid : ∀ i, 0 < i → i < m + 1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i)
    (hhalf : fanB F₀ Y₀ (nper R F₀.labs.1 - 1) - fanB F₀ Y₀ (nper R F₀.labs.1) = 1 / 2) :
    fanB F₀ Y₀ (nper R F₀.labs.1 - 2) = 1 - N.deg F₀.labs.1 := by
  have hq' : 1 / 2 < q := by linarith
  have hpi := Real.pi_gt_three
  obtain ⟨w, hmw, hwn, hfw, hwmid⟩ := head_front hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong hcap hmid
  have hper := fanB_period F₀ hXY 0
  rw [zero_add, h0, zero_sub] at hper
  have hnp : 0 < nper R F₀.labs.1 := nper_pos F₀
  set n := nper R F₀.labs.1 with hndef
  have hanti := (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)).antitone
  have hdeg : (N.deg F₀.labs.1 : ℝ) ≤ 6 := by exact_mod_cast (deg_le_maxDeg _).trans hM
  -- the front has at least two faces
  have hw1 : w ≠ n - 1 := by
    intro e; rw [e] at hfw; rw [hfw, hper] at hhalf; linarith
  rcases (show w = n - 2 ∨ w + 3 ≤ n by omega) with e | hw3
  · rw [← e]; exact hfw
  exfalso
  obtain ⟨hk, hc, hdl, -, -, hmv, -⟩ := fan_ladder hN hP hL hM hE hmin hq' hq1 F₀ hXY
  simp only at hk hc hdl hmv
  have hd1N : 1 ≤ N.deg F₀.labs.1 := by
    have : (1 : ℝ) ≤ N.deg F₀.labs.1 := by have := hanti hmw.le; linarith
    exact_mod_cast this
  have hkw : tlam R (fseq F₀ w).t (fseq F₀ w).i = 1 := unit_at F₀ hXY (n := N.deg F₀.labs.1 - 1) (by
    rw [hfw]; push_cast [hd1N]; ring)
  have hkn : tlam R (fseq F₀ n).t (fseq F₀ n).i = 1 := unit_at F₀ hXY (n := N.deg F₀.labs.1) hper
  -- the half-unit side has labels `2` and `1`
  have hKl2 : tlam R (fseq F₀ (n - 1)).t (fseq F₀ (n - 1)).i = 2 := by
    have hd1 := hdl (n - 1)
    have hm1 := hmv (n - 1)
    have hk1 := hk (n - 1)
    have hc1 := hc (n - 1)
    rw [Nat.sub_add_cancel hnp, hkn] at hd1 hm1
    obtain ⟨Kl, hKl⟩ : ∃ K, tlam R (fseq F₀ (n - 1)).t (fseq F₀ (n - 1)).i = K := ⟨_, rfl⟩
    obtain ⟨cl, hcl⟩ : ∃ c, tlam R (fseq F₀ (n - 1)).t ((fseq F₀ (n - 1)).i + 1) = c := ⟨_, rfl⟩
    rw [hKl, hcl] at hd1 hm1
    rw [hKl] at hk1 ⊢
    rw [hcl] at hc1
    have hKr : (0 : ℝ) < Kl := by exact_mod_cast (show 0 < Kl by omega)
    have e2 : (2 * cl : ℝ) = Kl := by
      have : (cl : ℝ) / Kl = 1 / 2 := by
        have := hd1; push_cast at this; rw [mul_one] at this; rw [← this]; linarith
      field_simp at this; linarith
    have e2' : 2 * cl = Kl := by exact_mod_cast e2
    subst e2'
    have hc2 : cl ^ 2 = 1 := by nlinarith
    have : cl = 1 := by nlinarith
    omega
  -- the run from `w + 1` to `n - 1` descends
  have hrun := fan_run hN hP hL hM hE hmin hq' hq1 F₀ hXY (a := w + 1) (b := n - 1) (by omega)
    fun i h1 h2 => hwmid i (by omega) (by omega)
  have hdesc : tlam R (fseq F₀ (w + 1 + 1)).t (fseq F₀ (w + 1 + 1)).i <
      tlam R (fseq F₀ (w + 1)).t (fseq F₀ (w + 1)).i := by
    rcases hrun with hinc | hdec
    · exfalso
      have hlast := hinc (n - 2) (by omega) (by omega)
      rw [show n - 2 + 1 = n - 1 by omega, hKl2] at hlast
      have h2 := hwmid (n - 2) (by omega) (by omega)
      omega
    · exact hdec (w + 1) le_rfl (by omega)
  have hK3 : 3 ≤ tlam R (fseq F₀ (w + 1)).t (fseq F₀ (w + 1)).i := by
    have := hwmid (w + 1 + 1) (by omega) (by omega); omega
  -- the first front face: `2 c ≤ K`, then `5 c ≤ 2 K`
  have hm0 := hmv w
  have hd0 := hdl w
  have hcw1 := hc w
  rw [hkw] at hm0 hd0
  obtain ⟨K, hKd⟩ : ∃ K, tlam R (fseq F₀ (w + 1)).t (fseq F₀ (w + 1)).i = K := ⟨_, rfl⟩
  obtain ⟨cw, hcwd⟩ : ∃ c, tlam R (fseq F₀ w).t ((fseq F₀ w).i + 1) = c := ⟨_, rfl⟩
  rw [hKd, hcwd] at hm0 hd0
  rw [hKd] at hK3
  rw [hcwd] at hcw1
  have hfr1 : fanB F₀ Y₀ w - fanB F₀ Y₀ (w + 1) ≤ 1 := by
    have := hanti (show w + 1 ≤ n by omega); linarith
  have hKr : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have h2c : 2 * cw ≤ K := by
    rcases Ladder.unit_corner (k := K) hcw1 (by omega) (by linear_combination hm0) with h | ⟨h5, -⟩
    · exact h
    · exfalso
      have : (cw : ℝ) / K ≤ 1 := by
        have := hd0; push_cast at this; rw [one_mul] at this; rw [← this]; linarith
      rw [div_le_one hKr] at this
      have : cw ≤ K := by exact_mod_cast this
      omega
  have h52 := five_two_le hcw1 hK3 h2c (by linear_combination hm0)
  -- the mirror head at `W = ell w`
  set F : TFace R := (fseq F₀ w).rot with hFdef
  have hFl : F.labs = (ell F₀ w, ell F₀ (w + 1), F₀.labs.1) := by
    show rot3^[(fseq F₀ w).i + 1] (fseq F₀ w).t = _
    rw [rot3_iter_succ]
    have := fseq_labs F₀ w
    simp only [TFace.labs] at this
    rw [this]; rfl
  have hCe : F.turn.labs.2.2 = ell F₀ (w - 1) := by
    have h3 := F.turn.arc_mem
    rw [(TFace.turn_labs F).1, (TFace.turn_labs F).2, hFl] at h3
    have h4 := ((fseq F₀ (w - 1)).rot.rot).arc_mem
    have hl : ((fseq F₀ (w - 1)).rot.rot).labs = (ell F₀ w, F₀.labs.1, ell F₀ (w - 1)) := by
      show rot3^[(fseq F₀ (w - 1)).i + 1 + 1] (fseq F₀ (w - 1)).t = _
      rw [rot3_iter_succ, rot3_iter_succ]
      have := fseq_labs F₀ (w - 1)
      simp only [TFace.labs] at this
      rw [this, Nat.sub_add_cancel (by omega : 1 ≤ w)]; rfl
    rw [hl] at h4
    exact (linkNext_eq_of_mem R.closed h3).symm.trans (linkNext_eq_of_mem R.closed h4)
  have hu : -mink (R.vec F.labs.1) (R.vec F.labs.2.2) = 1 := by
    rw [hFl]
    have := near_sq F₀ w
    rw [hkw] at this
    simp only at this ⊢
    rw [mink_comm, ← this]; norm_num
  have hlongW : 25 / 4 * -mink (R.vec F.labs.1) (R.vec F.labs.2.1) ≤
      -mink (R.vec F.labs.2.1) (R.vec F.labs.2.2) := by
    rw [hFl]
    simp only
    rw [← far_sq F₀ w, mink_comm, ← near_sq F₀ (w + 1), hKd, hcwd]
    have : (5 * cw : ℝ) ≤ 2 * K := by exact_mod_cast h52
    have hc0 : (0 : ℝ) ≤ cw := by exact_mod_cast (show (0 : ℤ) ≤ cw by omega)
    nlinarith
  have hgap : -mink (R.vec F.labs.1) (R.vec F.turn.labs.2.2) ≤
      4 * -mink (R.vec F.labs.2.2) (R.vec F.turn.labs.2.2) := by
    rw [hFl, hCe]
    simp only
    have hds := drop_sq F₀ hXY (w - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ w)] at hds
    have hpw : -mink (R.vec F₀.labs.1) (R.vec (ell F₀ w)) = 1 := by
      have := near_sq F₀ w
      rw [hkw] at this
      rw [← this]; norm_num
    rw [hpw, mul_one] at hds
    have hpC : 0 < -mink (R.vec F₀.labs.1) (R.vec (ell F₀ (w - 1))) := by
      rw [← near_sq F₀ (w - 1)]
      exact pow_pos (by exact_mod_cast tlam_pos R (fseq F₀ (w - 1)).mem _) 2
    have hdrop : fanB F₀ Y₀ (w - 1) - fanB F₀ Y₀ w ≤ 2 := by
      have := hanti (show m + 1 ≤ w - 1 by omega); linarith
    have hdpos : 0 < fanB F₀ Y₀ (w - 1) - fanB F₀ Y₀ w := by
      have := fanB_lt F₀ hXY (w - 1); rw [Nat.sub_add_cancel (by omega : 1 ≤ w)] at this; linarith
    have hsq : (fanB F₀ Y₀ (w - 1) - fanB F₀ Y₀ w) ^ 2 ≤ 4 := by nlinarith
    rw [hds, div_le_iff₀ hpC] at hsq
    rw [mink_comm (R.vec (ell F₀ w))]
    linarith
  have hG := mirror_tail_gap hN hP hL hM hE hmin hq hq1 F hu hlongW hgap
  rw [hFl, hCe] at hG
  simp only at hG
  rw [physL_swap, physL_comm] at hG
  rcases (head_K hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong hcap hmid).2 with ⟨-, rfl, hf1⟩ | hK
  · -- the terminal case
    exact head_last_far hN hP hL hM hmin hq F₀ hXY h0 hf1 hcap hmw hwn hfw hhalf
      (by linarith [ceiling_lt_half_pi])
  · -- the cap end and the turning
    have hy := (row_window hN hP hL hM hE hmin hq hq1 F₀ hXY h0 hlong hcap hmid hK).2.1
    have ht := head_turn hN hP hM F₀ hXY h0 hlong hcap hmw hwn hhalf
    linarith

end

end IdealPrime
