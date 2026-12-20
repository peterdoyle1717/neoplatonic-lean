import IdealPrime.Reflect
import IdealPrime.HeadTail

/-!
# The incoming angle at a mirror head (second proof, nw3000 §2)

A mirror head of `R` at `W` with tail `p`: a face `(W, A, p)` of `T` with `λ(W, p) = 1` and long corner
`λ(A, p) ≥ (5/2) λ(W, A)` at `W`. It is a first-long head of `R.refl` with labels `(W, p, A)`; the spoke before
its tail in the reflected fan is the far vertex `C` of the next face `(W, p, C)` of `R`. When that face's corner
at `W` is `1/2` or `1`, `head_tail_lt` bounds the angle at `p` in the cusp at `W` below `119/80`.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests Finset
open scoped Real

noncomputable section

variable {N : Net} {R : RivinWitness N}

/-- **The incoming angle at a mirror head** (nw3000 §2, `G ≤ H`). -/
theorem mirror_tail_lt (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 543 / 1000 < q) (hq1 : q < 1) (F : TFace R)
    (hu : -mink (R.vec F.labs.1) (R.vec F.labs.2.2) = 1)
    (hlong : 25 / 4 * -mink (R.vec F.labs.1) (R.vec F.labs.2.1) ≤ -mink (R.vec F.labs.2.1) (R.vec F.labs.2.2))
    (hfr : 4 * -mink (R.vec F.labs.2.2) (R.vec F.turn.labs.2.2) = -mink (R.vec F.labs.1) (R.vec F.turn.labs.2.2) ∨
      mink (R.vec F.labs.2.2) (R.vec F.turn.labs.2.2) = mink (R.vec F.labs.1) (R.vec F.turn.labs.2.2)) :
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
    have h := drop_sq F' hXY (n - 1)
    rw [Nat.sub_add_cancel hnp, hmk, hmk, hmk, hx, hC, hen, hu, mul_one] at h
    have hd := hdrop (n - 1)
    rw [Nat.sub_add_cancel hnp] at hd
    have hCp := hpos (n - 1)
    rw [hmk, hx, hC] at hCp
    have hper := fanB_period F' hXY 0
    rw [zero_add, h0, zero_sub, ← hn] at hper
    have hne := hCp.ne'
    set d := fanB F' F'.pts.2.1 (n - 1) - fanB F' F'.pts.2.1 n with hddef
    have hd2 : d ^ 2 * -mink (R.vec F.labs.1) (R.vec F.turn.labs.2.2) =
        -mink (R.vec F.labs.2.2) (R.vec F.turn.labs.2.2) := by
      rw [h, div_mul_cancel₀ _ hne, mink_comm]
    rcases hfr with h12 | h11
    · left
      have e : (d ^ 2 - 1 / 4) * -mink (R.vec F.labs.2.2) (R.vec F.turn.labs.2.2) = 0 := by
        linear_combination (1 / 4) * hd2 + (1 / 4) * d ^ 2 * h12
      have hX : -mink (R.vec F.labs.2.2) (R.vec F.turn.labs.2.2) ≠ 0 := by
        intro h0'; rw [h0', mul_zero] at h12; exact hne h12.symm
      have e2 : d ^ 2 = 1 / 4 := by
        have := (mul_eq_zero.1 e).resolve_right hX; linarith
      nlinarith
    · right
      have e2 : d ^ 2 = 1 := by
        have h11' : -mink (R.vec F.labs.2.2) (R.vec F.turn.labs.2.2) =
            -mink (R.vec F.labs.1) (R.vec F.turn.labs.2.2) := by rw [h11]
        rw [h11'] at hd2
        have := mul_right_cancel₀ hne (hd2.trans (one_mul _).symm)
        exact this
      have : d = 1 := by nlinarith
      linarith
  have := head_tail_lt hN' hP' hL' hM' hE' hmin' hq hq1 F' hXY h0 hlong' hcap hmid hfr'
  rw [← hn, hC, he0, he1, hx, hvec, hvec, hvec, hvec, physL_reflV] at this
  exact this

end

end IdealPrime
