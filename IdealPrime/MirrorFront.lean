import IdealPrime.MirrorTail

/-!
# The front of a mirror head (second proof, nw3000 §2)

`mirror_tail_lt` with its front hypothesis read from the fan at the tail `p`: if the face `(W, p, C)` has
`λ(W, C) ≤ 2 λ(p, C)` (its corner at `p` is at most `2`), then its corner at `W` is `1/2` or `1`. In the reflected
fan at `W` this face is the last face of the front, whose length is one (`head_front`), so the corner `λ(p,C)/λ(W,C)`
at `W` is at most `1`; with `λ(W, p) = 1` the Markov relation `K² + c² + 1 = 3Kc`, `c ≤ K ≤ 2c` forces `c = 1`,
`K ∈ {1, 2}`.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests Finset
open scoped Real

noncomputable section

variable {N : Net} {R : RivinWitness N}

theorem markov_window {K c : ℤ} (hc : 1 ≤ c) (hcK : c ≤ K) (hK : K ≤ 2 * c)
    (h : K ^ 2 + c ^ 2 + 1 = 3 * K * c) : c = 1 ∧ (K = 1 ∨ K = 2) := by
  have h1 : c ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 hcK) (sub_nonneg.2 hK)]
  have hc1 : c = 1 := by nlinarith
  subst hc1
  refine ⟨rfl, ?_⟩
  have : (K - 1) * (K - 2) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with e | e
  · left; linarith
  · right; linarith

/-- **The incoming angle at a mirror head**, front read from the tail's fan (nw3000 §2, `G ≤ H`). -/
theorem mirror_tail_gap (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 543 / 1000 < q) (hq1 : q < 1) (F : TFace R)
    (hu : -mink (R.vec F.labs.1) (R.vec F.labs.2.2) = 1)
    (hlong : 25 / 4 * -mink (R.vec F.labs.1) (R.vec F.labs.2.1) ≤ -mink (R.vec F.labs.2.1) (R.vec F.labs.2.2))
    (hgap : -mink (R.vec F.labs.1) (R.vec F.turn.labs.2.2) ≤ 4 * -mink (R.vec F.labs.2.2) (R.vec F.turn.labs.2.2)) :
    physL (R.vec F.labs.1) (R.vec F.labs.2.2) (R.vec F.turn.labs.2.2) (R.vec F.labs.2.1) < 119 / 80 := by
  set R' := R.refl hN with hR'
  set F' := F.refl hN with hF'
  have hlabs : F'.labs = rev3 F.labs := F.refl_labs hN
  have hvec : ∀ v, R'.vec v = reflV (R.vec v) := fun v => rfl
  have hmk : ∀ a b, mink (R'.vec a) (R'.vec b) = mink (R.vec a) (R.vec b) := fun a b => mink_reflV _ _
  -- the hypotheses for the reversed net
  have hN' : N.rev.ClosedOriented := closedOriented_rev hN
  have hP' : PolyhedronFaces R'.T R'.vec := polyhedronFaces_refl hP
  have hL' : ∀ v, N.rev.linkCycleB v = true := fun v => linkCycleB_rev hN (hL v)
  have hM' : N.rev.maxDeg ≤ 6 := by rw [maxDeg_rev hN]; exact hM
  have hE' : N.rev.eulerB = true := by rw [eulerB_rev]; exact hE
  have hmin' : ∀ u v, u ≠ v → q ≤ -mink (R'.vec u) (R'.vec v) := fun u v h => by rw [hmk]; exact hmin u v h
  -- the named spokes
  have hx : F'.labs.1 = F.labs.1 := by rw [hlabs]; rfl
  have he0 : ell F' 0 = F.labs.2.2 := by
    show F'.labs.2.1 = _
    rw [hlabs]; rfl
  have he1 : ell F' 1 = F.labs.2.1 := by
    show (fseq F' 1).labs.2.1 = _
    rw [fseq_succ, (TFace.turn_labs _).2]
    show F'.labs.2.2 = _
    rw [hlabs]; rfl
  set n := nper R' F'.labs.1 with hn
  have hnp : 0 < n := nper_pos F'
  have hen : ell F' n = F.labs.2.2 := by
    have := ell_period F' 0
    rw [zero_add] at this; rw [this, he0]
  have hC : ell F' (n - 1) = F.turn.labs.2.2 := by
    have h1 := ell_arc F' (n - 1)
    rw [Nat.sub_add_cancel hnp, hen, hx] at h1
    have h2 := (mem_linkArcs_rev (N := tnet R) R.closed).1 h1
    have h3 := F.turn.arc_mem
    rw [(TFace.turn_labs F).1, (TFace.turn_labs F).2] at h3
    rw [← linkNext_eq_of_mem R.closed h2, ← linkNext_eq_of_mem R.closed h3]
  -- the normalization at the tail
  have hpos : ∀ j, 0 < -mink (R'.vec F'.labs.1) (R'.vec (ell F' j)) := fun j => by
    rw [← near_sq F' j]
    exact pow_pos (by exact_mod_cast tlam_pos R' (fseq F' j).mem _) 2
  have ht1 : tlam R' F'.t F'.i = 1 := by
    have h := near_sq F' 0
    have h0 : (fseq F' 0) = F' := rfl
    rw [h0, hmk, hx, he0, hu] at h
    have hp := tlam_pos R' F'.mem F'.i
    have : ((tlam R' F'.t F'.i : ℤ) : ℝ) = 1 := by
      have hp' : (0 : ℝ) < (tlam R' F'.t F'.i : ℤ) := by exact_mod_cast hp
      nlinarith [sq_nonneg (((tlam R' F'.t F'.i : ℤ) : ℝ) - 1)]
    exact_mod_cast this
  have hXY : det2 F'.pts.1 F'.pts.2.1 = 1 := by rw [F'.det_A, ht1]
  have h0 : fanB F' F'.pts.2.1 0 = 0 := by
    simp only [fanB, fanCoord, fseq, Function.iterate_zero, id]
    rw [show det2 F'.pts.2.1 F'.pts.2.1 = 0 by simp only [det2]; ring]; simp
  have hdrop : ∀ j, 0 < fanB F' F'.pts.2.1 j - fanB F' F'.pts.2.1 (j + 1) := fun j => by
    linarith [fanB_lt F' hXY j]
  have hlong' : 5 / 2 ≤ fanB F' F'.pts.2.1 0 - fanB F' F'.pts.2.1 1 := by
    have h := drop_sq F' hXY 0
    rw [zero_add, hmk, hmk, hmk, hx, he0, he1, hu, one_mul] at h
    have hA := hpos 1
    rw [hmk, hx, he1] at hA
    have hd := hdrop 0
    rw [zero_add] at hd
    have : 25 / 4 ≤ (fanB F' F'.pts.2.1 0 - fanB F' F'.pts.2.1 1) ^ 2 := by
      rw [h, le_div_iff₀ hA, mink_comm (R.vec F.labs.2.2)]; linarith
    nlinarith
  obtain ⟨m, hcap, hmid⟩ := cap_end hN' hP' hL' hM' hE' hmin' (by linarith) hq1 F' hXY h0 hlong'
  -- the last side of the front
  have hfr' : fanB F' F'.pts.2.1 (n - 1) - fanB F' F'.pts.2.1 n = 1 / 2 ∨
      fanB F' F'.pts.2.1 (n - 1) = 1 - N.rev.deg F'.labs.1 := by
    have hper := fanB_period F' hXY 0
    rw [zero_add, h0, zero_sub, ← hn] at hper
    obtain ⟨w', hmw', hwn', hfw', -⟩ := head_front hN' hP' hL' hM' hE' hmin' (by linarith) hq1 F' hXY h0 hlong' hcap hmid
    have hd1 : fanB F' F'.pts.2.1 (n - 1) - fanB F' F'.pts.2.1 n ≤ 1 := by
      have := (strictAnti_nat_of_succ_lt (fanB_lt F' hXY)).antitone (show w' ≤ n - 1 by omega)
      linarith
    obtain ⟨hk, hc, hdl, -, -, hmv, -⟩ := fan_ladder hN' hP' hL' hM' hE' hmin' (by linarith) hq1 F' hXY
    simp only at hk hc hdl hmv
    have hkn : tlam R' (fseq F' n).t (fseq F' n).i = 1 := by
      have h := near_sq F' n
      rw [hmk, hx, hen, hu] at h
      have := tlam_pos R' (fseq F' n).mem (fseq F' n).i
      exact int_eq_of_sq this one_pos (by rw [h]; norm_num)
    have hK2 := near_sq F' (n - 1)
    rw [hmk, hx, hC] at hK2
    have hc2 := far_sq F' (n - 1)
    rw [Nat.sub_add_cancel hnp, hmk, hC, hen, mink_comm] at hc2
    set K := tlam R' (fseq F' (n - 1)).t (fseq F' (n - 1)).i with hKdef
    set c₁ := tlam R' (fseq F' (n - 1)).t ((fseq F' (n - 1)).i + 1) with hcdef
    have hm1 := hmv (n - 1)
    rw [Nat.sub_add_cancel hnp, hkn] at hm1
    have hdl1 := hdl (n - 1)
    rw [Nat.sub_add_cancel hnp, hkn, Int.cast_one, mul_one] at hdl1
    have hK1 := hk (n - 1)
    have hc1 := hc (n - 1)
    have hKr : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hcK : c₁ ≤ K := by
      have : (c₁ : ℝ) / K ≤ 1 := by rw [← hdl1]; linarith
      rw [div_le_one hKr] at this
      exact_mod_cast this
    have hK2c : K ≤ 2 * c₁ := by
      have hsq : ((K : ℤ) : ℝ) ^ 2 ≤ (2 * (c₁ : ℝ)) ^ 2 := by rw [hK2, mul_pow, hc2]; linarith
      have hc0 : (0 : ℝ) ≤ 2 * c₁ := by
        have : (1 : ℝ) ≤ c₁ := by exact_mod_cast hc1
        linarith
      have : (K : ℝ) ≤ 2 * c₁ := (sq_le_sq₀ hKr.le hc0).1 hsq
      exact_mod_cast this
    obtain ⟨ec, hK12⟩ := markov_window hc1 hcK hK2c (by linear_combination hm1)
    rw [ec] at hdl1
    have hK' : ((tlam R' (fseq F' (n - 1)).t (fseq F' (n - 1)).i : ℤ) : ℝ) = K := rfl
    rw [hK'] at hdl1
    rcases hK12 with e | e
    · right
      rw [e] at hdl1
      norm_num at hdl1
      linarith
    · left
      rw [e] at hdl1
      norm_num at hdl1
      linarith
  have := head_tail_lt hN' hP' hL' hM' hE' hmin' hq hq1 F' hXY h0 hlong' hcap hmid hfr'
  rw [← hn, hC, he0, he1, hx, hvec, hvec, hvec, hvec, physL_reflV] at this
  exact this

end

end IdealPrime
