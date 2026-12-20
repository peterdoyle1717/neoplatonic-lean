import IdealPrime.Spokes
import IdealPrime.Flat

/-! # Package D-localization, assembly: no closest pair with every face small

Spec `notes/g1-specs/2026-11-05-idealprime-localization.md` §6.1, §6.3. -/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset ComplexConjugate
open scoped Real

noncomputable section

variable {N : Net}

theorem iter_arc (hN : N.ClosedOriented) {v a c : Fin N.V} (h : (a, c) ∈ N.linkArcs v) (j : ℕ) :
    (N.linkIter v a j, N.linkIter v a (j + 1)) ∈ N.linkArcs v := by
  have hi := iterate_mem_starts hN (List.mem_map.2 ⟨(a, c), h, rfl⟩) j
  rw [← linkIter_eq_iterate] at hi
  obtain ⟨⟨s, t⟩, hst, hs⟩ := List.mem_map.1 hi
  simp only at hs
  rw [hs] at hst
  show (N.linkIter v a j, N.linkNext v (N.linkIter v a j)) ∈ N.linkArcs v
  rw [linkNext_eq_of_mem hN hst]; exact hst

theorem iter_six (hN : N.ClosedOriented) {v a c : Fin N.V} (hL : N.linkCycleB v = true)
    (h : (a, c) ∈ N.linkArcs v) (hd : N.deg v = 6) : N.linkIter v a 6 = a := by
  have := (linkIter_exact_period hN hL h).1
  rwa [length_linkArcs hN, hd] at this

theorem iter_ne (hN : N.ClosedOriented) {v a c : Fin N.V} (hL : N.linkCycleB v = true)
    (h : (a, c) ∈ N.linkArcs v) (hd : N.deg v = 6) {i j : ℕ} (hij : i < j) (hji : (j - i) % 6 ≠ 0) :
    N.linkIter v a j ≠ N.linkIter v a i := by
  rw [show j = i + (j - i) by omega, linkIter_add]
  exact linkIter_ne hN hL (iter_arc hN h i) (by rw [hd]; exact hji)

variable {R : RivinWitness N}

set_option maxHeartbeats 1000000 in
/-- **The own face at a closest pair** (§3–§6.1 at one end): F0, so the spokes `n₁`, `n₅` have height `1`,
`−⟨n₅, n₁⟩ = 4`, the face `(x, n₅, n₁)` supports, and the other spokes are kept once `n₁`, `n₅` are at height `1`
from `y`. -/
theorem own_face (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hsmall : ∀ t ∈ R.T, SmallT R t) {x y : Fin N.V} (hyx : y ≠ x) (hxy : (x, y) ∈ N.dedges) (hdx : N.deg x = 6)
    (hq : 543 / 1000 < -mink (R.vec x) (R.vec y)) (hq1 : -mink (R.vec x) (R.vec y) < 1)
    (hmin : ∀ u v, u ≠ v → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec v)) :
    -mink (R.vec x) (R.vec (N.linkIter x y 1)) = 1 ∧ -mink (R.vec x) (R.vec (N.linkIter x y 5)) = 1 ∧
      -mink (R.vec (N.linkIter x y 5)) (R.vec (N.linkIter x y 1)) = 4 ∧
      (∀ p, 0 ≤ det4 (R.vec x) (R.vec (N.linkIter x y 5)) (R.vec (N.linkIter x y 1)) (R.vec p)) ∧
      (-mink (R.vec y) (R.vec (N.linkIter x y 1)) = 1 → -mink (R.vec y) (R.vec (N.linkIter x y 5)) = 1 →
        ∀ j, 2 ≤ j → j ≤ 4 → -mink (R.vec x) (R.vec (N.linkIter x y j)) = 1) := by
  obtain ⟨e₁, e₂, hF⟩ := exists_frame_q R hyx
  obtain ⟨F₀, Y₀, hx, hXY, hlY, hb1, hb0, hd, hstep, hm, harm⟩ := closest_polygon hN hP hyx hxy (hL x) hq1 hF
  subst hx
  have hlX : R.lab F₀.pts.1 = F₀.labs.1 := F₀.lab_pts.1
  obtain ⟨hBne, -, -⟩ := fan_face hXY F₀ (PEq.refl _)
  have hHB : ht (R.vec F₀.labs.1) (R.vec F₀.labs.2.1) = (det2 F₀.pts.1 F₀.pts.2.1 : ℝ) ^ 2 :=
    (F₀.heights (PEq.refl _)).1
  have hHC : ht (R.vec F₀.labs.1) (R.vec F₀.labs.2.2) = (det2 F₀.pts.1 F₀.pts.2.2 : ℝ) ^ 2 :=
    (F₀.heights (PEq.refl _)).2
  have hpos : 0 < fanB F₀ Y₀ 0 := by
    rcases hb0.lt_or_eq with h | h
    · exact h
    exfalso
    have h0 : fanCoord F₀.pts.1 Y₀ F₀.pts.2.1 = 0 := h.symm
    simp only [fanCoord] at h0
    have hB' : (det2 F₀.pts.1 F₀.pts.2.1 : ℝ) ≠ 0 := by exact_mod_cast hBne
    have hY : det2 Y₀ F₀.pts.2.1 = 0 := by
      rw [div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · exact_mod_cast h0
      · exact absurd h0 hB'
    have hpe := Primitive.peq_of_det2_eq_zero (primitive_of_det2 hXY) F₀.primitive.2.1 hY
    have hlab : F₀.labs.2.1 = y := by rw [← F₀.lab_pts.2.1, ← hpe.lab R.farey.neg, hlY]
    have hdet : (det2 F₀.pts.1 F₀.pts.2.1 : ℝ) ^ 2 = 1 := by
      rcases hpe with e | e
      · rw [← e, hXY]; norm_num
      · have e' : F₀.pts.2.1 = -Y₀ := by rw [e, neg_neg]
        rw [e', det2_neg_right, hXY]; norm_num
    rw [hdet, hlab] at hHB
    simp only [ht] at hHB
    rw [mink_comm] at hHB; linarith
  rcases own_cases hsmall F₀ hXY hpos hb1 with h0 | h1 | h2 | h1' | h2'
  swap
  · exact (f1_false hN hP hL hsmall F₀ hyx hdx hq hq1 hmin hF hXY hlY hd hstep hm harm (Or.inl h1)).elim
  swap
  · exact (f2_false hN hP hsmall F₀ hXY hlY hq1 hmin (Or.inl h2)).elim
  swap
  · exact (f1_false hN hP hL hsmall F₀ hyx hdx hq hq1 hmin hF hXY hlY hd hstep hm harm (Or.inr h1')).elim
  swap
  · exact (f2_false hN hP hsmall F₀ hXY hlY hq1 hmin (Or.inr h2')).elim
  obtain ⟨hB, hC⟩ := h0
  set x := F₀.labs.1 with hxdef
  have hl1 : R.lab ((-1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1) = N.linkIter x y 1 := by
    have e : (-1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1 = -(Y₀ + ((1 : ℕ) : ℤ) • F₀.pts.1) := by
      simp only [Nat.cast_one, neg_smul, one_smul]; abel
    rw [e, R.farey.neg, lab_line hN hXY 1, hlX, hlY]
  have hl5 : R.lab ((1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1) = N.linkIter x y 5 := by
    set W := (1 : ℤ) • Y₀ - (1 : ℤ) • F₀.pts.1 with hW
    have hXW : det2 F₀.pts.1 W = 1 := by rw [hW, det2_X_comb, hXY]; norm_num
    have h1 : R.lab (W + ((1 : ℕ) : ℤ) • F₀.pts.1) = y := by
      rw [← hlY]; congr 1; rw [hW]; simp only [Nat.cast_one, one_smul]; abel
    rw [lab_line hN hXW 1, hlX] at h1
    have hp := line_period (R := R) hN hXW (by rw [hlX]; exact hL x) (by rw [hlX]; exact hdx) 0
    rw [hlX] at hp
    rw [← h1, ← linkIter_add, show 1 + 5 = 0 + 6 from rfl, hp]; rfl
  have hk : F₀.labs.2.2 = N.linkIter x y 1 := by rw [← F₀.lab_pts.2.2, hC, hl1]
  have hl : F₀.labs.2.1 = N.linkIter x y 5 := by rw [← F₀.lab_pts.2.1, hB, hl5]
  rw [hB, det2_X_comb, hXY] at hHB
  rw [hC, det2_X_comb, hXY] at hHC
  simp only [ht] at hHB hHC
  have hfd := F₀.faceData.lbc
  simp only [TFace.vecs] at hfd
  rw [hB, hC, det2_comb, hXY] at hfd
  refine ⟨?_, ?_, ?_, fun p => ?_, fun hyk hyl j hj2 hj4 => ?_⟩
  · rw [mink_comm, ← hk, hHC]; norm_num
  · rw [mink_comm, ← hl, hHB]; norm_num
  · rw [← hk, ← hl, hfd]; norm_num
  · have := F₀.support hP p
    simp only [TFace.vecs] at this
    rw [← hk, ← hl]; exact this
  · exact spokes_kept hN hL hsmall F₀ hyx hdx hq1 hmin hF hXY hlY hd hstep harm hB hC hyk hyl hj2 hj4

set_option maxHeartbeats 1000000 in
/-- **Package D-localization**: no closest net edge `x y` between degree-6 vertices with `5/8 < q < 1` when every
face of `T` is 111, 112 or 125. -/
theorem small_false (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hpr : N.IsPrime) (hsmall : ∀ t ∈ R.T, SmallT R t)
    {x y : Fin N.V} (hyx : y ≠ x) (hxy : (x, y) ∈ N.dedges) (hdx : N.deg x = 6) (hdy : N.deg y = 6)
    (hq : 5 / 8 < -mink (R.vec x) (R.vec y)) (hq1 : -mink (R.vec x) (R.vec y) < 1)
    (hmin : ∀ u v, u ≠ v → -mink (R.vec x) (R.vec y) ≤ -mink (R.vec u) (R.vec v)) : False := by
  have hyx' : -mink (R.vec y) (R.vec x) = -mink (R.vec x) (R.vec y) := by rw [mink_comm]
  obtain ⟨hxk, hxl, hlk, hsx, hspx⟩ := own_face hN hP hL hsmall hyx hxy hdx (by linarith) hq1 hmin
  obtain ⟨hyl', hyk', hlk', hsy, hspy⟩ := own_face hN hP hL hsmall hyx.symm (dedge_symm hN hxy) hdy
    (by rw [hyx']; linarith) (by rw [hyx']; exact hq1) (by rw [hyx']; exact hmin)
  set nn : ℕ → Fin N.V := fun j => N.linkIter x y j with hndef
  set rr : ℕ → Fin N.V := fun j => N.linkIter y x j with hrdef
  obtain ⟨z, hz⟩ := exists_linkArcs_of_dedge hN hxy
  obtain ⟨w, hw⟩ := exists_linkArcs_of_dedge hN (dedge_symm hN hxy)
  have an : ∀ j, (nn j, nn (j + 1)) ∈ N.linkArcs x := iter_arc hN hz
  have ar : ∀ j, (rr j, rr (j + 1)) ∈ N.linkArcs y := iter_arc hN hw
  have hn6 : nn 6 = y := iter_six hN (hL x) hz hdx
  have hr6 : rr 6 = x := iter_six hN (hL y) hw hdy
  have hn0 : nn 0 = y := rfl
  have hr0 : rr 0 = x := rfl
  -- the two common neighbours: `k = n₁ = r₅`, `l = n₅ = r₁`
  have hr1 : rr 1 = nn 5 := by
    have h5 := an 5
    rw [hn6] at h5
    have : (x, nn 5) ∈ N.linkArcs y := (mem_linkArcs_rotate hN).2 h5
    exact linkNext_eq_of_mem hN this
  have hr5 : rr 5 = nn 1 := by
    have h0 := an 0
    rw [hn0] at h0
    have h1 : (nn 1, x) ∈ N.linkArcs y := (mem_linkArcs_rotate hN).1 h0
    have h2 := ar 5
    rw [hr6] at h2
    exact linkArcs_end_unique hN h2 h1
  have hr1' : N.linkIter y x 1 = N.linkIter x y 5 := hr1
  have hr5' : N.linkIter y x 5 = N.linkIter x y 1 := hr5
  simp only [hr1', hr5'] at hyk' hyl' hsy hspy
  have hspx' := hspx hyk' hyl'
  have hspy' := hspy hxl hxk
  have hdist : ∀ i j, i < j → (j - i) % 6 ≠ 0 → nn j ≠ nn i := fun i j h1 h2 => iter_ne hN (hL x) hz hdx h1 h2
  have rdist : ∀ i j, i < j → (j - i) % 6 ≠ 0 → rr j ≠ rr i := fun i j h1 h2 => iter_ne hN (hL y) hw hdy h1 h2
  have hupper : ∀ u v, (u, v) ∈ N.dedges → -mink (R.vec u) (R.vec v) ≤ 1 := fun u v huv =>
    edge_upper (hingeCmp_of_poly hP) hN (hL u) huv (deg_ne_zero_of_dedge hN huv)
  have en : ∀ j, -mink (R.vec (nn j)) (R.vec (nn (j + 1))) ≤ 1 := fun j =>
    hupper _ _ (dedges_of_mem_linkArcs (an j)).2.1
  have er : ∀ j, -mink (R.vec (rr (j + 1))) (R.vec (rr j)) ≤ 1 := fun j => by
    rw [mink_comm]; exact hupper _ _ (dedges_of_mem_linkArcs (ar j)).2.1
  -- `a ≠ e`, `a' ≠ e'` (primality: `x, y` and a common neighbour span a face)
  have hcb : (nn 5, y) ∈ N.linkArcs x := by have := an 5; rwa [hn6] at this
  have hba : (y, nn 1) ∈ N.linkArcs x := an 0
  have hae : ∀ i, (y, rr i) ∈ N.dedges → ∀ j, nn j = rr i → (x, nn j) ∈ N.dedges → nn j = nn 1 ∨ nn j = nn 5 :=
    fun i hyr j hj hxn => common_nbr hN hpr hcb hba hxn (by rw [hj]; exact hyr)
  have hyr : ∀ i, (y, rr i) ∈ N.dedges := fun i => (dedges_of_mem_linkArcs (ar i)).1
  have hxn : ∀ j, (x, nn j) ∈ N.dedges := fun j => (dedges_of_mem_linkArcs (an j)).1
  refine cell_closure R (k := nn 1) (l := nn 5) (a := nn 2) (n := nn 3) (a' := nn 4) (e := rr 4) (n' := rr 3)
    (e' := rr 2) rfl hq hq1 hmin hxk hxl hyk' hyl' (hspx' 2 le_rfl (by norm_num)) (hspx' 3 (by norm_num) (by norm_num))
    (hspx' 4 (by norm_num) le_rfl) (hspy' 4 (by norm_num) le_rfl) (hspy' 3 (by norm_num) (by norm_num))
    (hspy' 2 le_rfl (by norm_num)) (by rw [mink_comm]; exact hlk) (en 1) (en 2) (en 3) (en 4)
    (by rw [← hr5]; exact er 4) (er 3) (er 2) (by rw [← hr1]; exact er 1)
    (hdist 1 2 (by norm_num) (by norm_num)).symm (hdist 4 5 (by norm_num) (by norm_num))
    (by rw [← hr5]; exact rdist 4 5 (by norm_num) (by norm_num)) (by rw [← hr1]; exact (rdist 1 2 (by norm_num) (by norm_num)).symm)
    (fun h => ?_) (fun h => ?_) hsx hsy
  · rcases hae 4 (hyr 4) 2 h (hxn 2) with h' | h'
    · exact hdist 1 2 (by norm_num) (by norm_num) h'
    · exact hdist 2 5 (by norm_num) (by norm_num) h'.symm
  · rcases hae 2 (hyr 2) 4 h (hxn 4) with h' | h'
    · exact hdist 1 4 (by norm_num) (by norm_num) h'
    · exact hdist 4 5 (by norm_num) (by norm_num) h'.symm

end

end IdealPrime
