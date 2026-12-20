import IdealPrime.SmallFaces

/-! # whole125 at low `q`: the endpoint budget

Second proof, package W. -/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset
open scoped Real

namespace ConvexAround

variable {b : ℕ → ℂ} {M : ℕ} (hb : ConvexAround b M) {idx : ℕ → ℕ}
include hb

/-- Six unit marks around `0`, all but mark `0` at radius `≥ 1` and marks `±1` at radius² `> 4/3`: impossible.
The double chunk through mark `0` has chord `≤ 2`, so it sweeps less than `2π/3`; the other four sweep `≤ π/3`. -/
theorem budget_six (hm : MarksD b M idx 6) (hfar : ∀ j, j % 6 ≠ 0 → 1 ≤ ‖b (idx j)‖) {R : ℝ} (hR : 4 / 3 < R)
    (h1 : R ≤ ‖b (idx 1)‖ ^ 2) (h5 : R ≤ ‖b (idx 5)‖ ^ 2) : False := by
  have hpi := Real.pi_pos
  have hmono := hm.mono
  have h7 : b (idx 7) = b (idx 1) := by rw [show (7 : ℕ) = 1 + 6 from rfl, hm.periodic, hb.periodic]
  have hr5 : 1 ≤ ‖b (idx 5)‖ := hfar 5 (by norm_num)
  have hr7 : 1 ≤ ‖b (idx 7)‖ := hfar 7 (by norm_num)
  have l57 : idx 5 ≤ idx 6 := (hmono (by norm_num : 5 < 6)).le
  have l67 : idx 6 ≤ idx 7 := (hmono (by norm_num : 6 < 7)).le
  -- the double chunk
  have hlt : ang b (idx 7) - ang b (idx 5) < π := by
    refine hb.sweep_two l57 l67 (hm.unit 5).le (hm.unit 6).le hr5 hr7 ?_
    have : ang b (idx 7) < ang b (idx 11) := hb.ang_strictMono (hmono (by norm_num))
    have e := hb.marks_turn hm 5
    simp only [show (5 + 6 : ℕ) = 11 from rfl] at e
    linarith
  have hθ0 : 0 ≤ ang b (idx 7) - ang b (idx 5) := sub_nonneg.2 (hb.ang_mono (l57.trans l67))
  have hch : ‖b (idx 7) - b (idx 5)‖ ≤ 2 := by
    refine (norm_sub_le_arcLen b (l57.trans l67)).trans (le_of_eq ?_)
    rw [arcLen_eq_cum b (l57.trans l67)]
    have a1 := hm.unit 5; have a2 := hm.unit 6
    rw [arcLen_eq_cum b l57] at a1; rw [arcLen_eq_cum b l67] at a2
    linarith
  have hch2 : ‖b (idx 7) - b (idx 5)‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (b (idx 7) - b (idx 5))]
  rw [hb.norm_sub_sq_ang] at hch2
  rw [h7] at hch2
  set r := ‖b (idx 1)‖
  set s := ‖b (idx 5)‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hs0 : 0 ≤ s := norm_nonneg _
  have hrs : R ≤ r * s := by
    have : R ^ 2 ≤ (r * s) ^ 2 := by rw [mul_pow]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hr0 hs0) this |>.trans' le_rfl
  have hcos : -(1 / 2) < Real.cos (ang b (idx 7) - ang b (idx 5)) := by
    by_contra hc; push Not at hc
    nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg hr0 hs0)]
  have hA : ang b (idx 7) - ang b (idx 5) < 2 * π / 3 := by
    by_contra hc; push Not at hc
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hlt.le hc
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at this
    linarith
  -- the other four chunks
  have hs : ∀ j ∈ range 4, ang b (idx (j + 7 + 1)) - ang b (idx (j + 7)) ≤ π / 3 := fun j hj => by
    have hj4 := Finset.mem_range.1 hj
    exact (hb.sweep_third (hmono.monotone (Nat.le_succ _)) (hm.unit _).le
      (hfar _ (by omega)) (hfar _ (by omega))).1
  have htot : ∑ j ∈ range 4, (ang b (idx (j + 7 + 1)) - ang b (idx (j + 7))) = ang b (idx 11) - ang b (idx 7) := by
    simp [Finset.sum_range_succ]; ring
  have hsum : ∑ j ∈ range 4, (ang b (idx (j + 7 + 1)) - ang b (idx (j + 7))) ≤ 4 * (π / 3) := by
    calc _ ≤ ∑ _j ∈ range 4, π / 3 := Finset.sum_le_sum hs
      _ = 4 * (π / 3) := by simp
  have e := hb.marks_turn hm 5
  simp only [show (5 + 6 : ℕ) = 11 from rfl] at e
  linarith

end ConvexAround

variable {N : Net} {R : RivinWitness N}

/-- **The endpoint budget.** At a closest net edge `x y` (`q < 1`, `deg x = 6`), unit edges from `y` to the two
common neighbours `n₁, n₅` force `q ≥ 3/4`. -/
theorem three_quarters_le (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    {x y : Fin N.V} (hyx : y ≠ x) (hxy : (x, y) ∈ N.dedges) (hdx : N.deg x = 6)
    (hq1 : -mink (R.vec x) (R.vec y) < 1)
    (hmin : ∀ u v, u ≠ v → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec v))
    (h1 : -mink (R.vec y) (R.vec (N.linkIter x y 1)) = 1) (h5 : -mink (R.vec y) (R.vec (N.linkIter x y 5)) = 1) :
    3 / 4 ≤ -mink (R.vec x) (R.vec y) := by
  have hq0 : 0 < -mink (R.vec x) (R.vec y) := neg_mink_pos R hyx.symm
  set q := -mink (R.vec x) (R.vec y) with hqdef
  by_contra hc; push Not at hc
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hyx
  obtain ⟨b, M, idx, hb, hm, harm⟩ := cusp_polygon_gen hN hP hyx hxy (hL x) hq1 hF
  rw [hdx] at hm
  obtain ⟨z, hz⟩ := exists_linkArcs_of_dedge hN hxy
  have hfar : ∀ j, j % 6 ≠ 0 → 1 ≤ ‖b (idx j)‖ := fun j hj => by
    have h1 := (hmin _ _ (linkIter_ne hN (hL x) hz (by rw [hdx]; exact hj))).trans (harm j)
    have h2 : 1 ≤ ‖b (idx j)‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (b (idx j))]
  have hbig : ∀ j, -mink (R.vec y) (R.vec (N.linkIter x y j)) = 1 → 4 / 3 < ‖b (idx j)‖ ^ 2 := fun j hj => by
    have := harm j
    rw [mink_comm, hj] at this
    nlinarith
  exact hb.budget_six hm hfar (R := min (‖b (idx 1)‖ ^ 2) (‖b (idx 5)‖ ^ 2))
    (lt_min (hbig 1 h1) (hbig 5 h5)) (min_le_left _ _) (min_le_right _ _)

/-- The link of `y` read from `x`: `r₁ = n₅`, `r₅ = n₁`. -/
theorem iter_swap (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true) {x y : Fin N.V}
    (hxy : (x, y) ∈ N.dedges) (hdx : N.deg x = 6) (hdy : N.deg y = 6) :
    N.linkIter y x 1 = N.linkIter x y 5 ∧ N.linkIter y x 5 = N.linkIter x y 1 := by
  obtain ⟨z, hz⟩ := exists_linkArcs_of_dedge hN hxy
  obtain ⟨w, hw⟩ := exists_linkArcs_of_dedge hN (dedge_symm hN hxy)
  have an : ∀ j, (N.linkIter x y j, N.linkIter x y (j + 1)) ∈ N.linkArcs x := iter_arc hN hz
  have ar : ∀ j, (N.linkIter y x j, N.linkIter y x (j + 1)) ∈ N.linkArcs y := iter_arc hN hw
  have hn6 : N.linkIter x y 6 = y := iter_six hN (hL x) hz hdx
  have hr6 : N.linkIter y x 6 = x := iter_six hN (hL y) hw hdy
  refine ⟨?_, ?_⟩
  · have h5 := an 5
    rw [hn6] at h5
    exact linkNext_eq_of_mem hN ((mem_linkArcs_rotate hN).2 h5)
  · have h0 := an 0
    have h1 : (N.linkIter x y 1, x) ∈ N.linkArcs y := (mem_linkArcs_rotate hN).1 h0
    have h2 := ar 5
    rw [hr6] at h2
    exact linkArcs_end_unique hN h2 h1

/-- **whole125 at low `q`**: `small_false` with `543/1000 < q` in place of `5/8 < q`. The own face at `y` gives unit
edges `y n₁`, `y n₅`, so `q ≥ 3/4` (`three_quarters_le`), and then `small_false`. -/
theorem small_false_low (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hpr : N.IsPrime) (hsmall : ∀ t ∈ R.T, SmallT R t)
    {x y : Fin N.V} (hyx : y ≠ x) (hxy : (x, y) ∈ N.dedges) (hdx : N.deg x = 6) (hdy : N.deg y = 6)
    (hq : 543 / 1000 < -mink (R.vec x) (R.vec y)) (hq1 : -mink (R.vec x) (R.vec y) < 1)
    (hmin : ∀ u v, u ≠ v → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec v)) : False := by
  have hyx' : -mink (R.vec y) (R.vec x) = -mink (R.vec x) (R.vec y) := by rw [mink_comm]
  obtain ⟨hyl, hyk, -, -, -⟩ := own_face hN hP hL hsmall hyx.symm (dedge_symm hN hxy) hdy
    (by rw [hyx']; exact hq) (by rw [hyx']; exact hq1) (by rw [hyx']; exact hmin)
  obtain ⟨e1, e5⟩ := iter_swap hN hL hxy hdx hdy
  rw [e1] at hyl
  rw [e5] at hyk
  have h34 := three_quarters_le hN hP hL hyx hxy hdx hq1 hmin hyk hyl
  exact small_false hN hP hL hpr hsmall hyx hxy hdx hdy (by linarith) hq1 hmin

end IdealPrime
