import IdealPrime.HeadFan
import IdealPrime.NoDouble
import IdealPrime.UnitCorner

/-!
# The front of a head, and the next head of its row

Second proof, the row picture (notes/idealprime/second-proof-plan.md). A *head* is a fan at `x` normalized at a
unit spoke (`fanB 0 = 0`) with long first corner `≥ 5/2`. Its sector has length three (`cap_end`), `x` has degree at
least five (`head_deg`), and the sector ending at the tail has length one (`head_front`): a sector of length two there
would put a corner `2` beside the long corner at the unit edge to the tail (`no_long_two`), and a second sector of
length three is excluded by `no_two_three`. If the last nonunit label `K` of the head is at least five, the fan at the
cap end `u'`, started at `x`, is again a head (`row_next`): its first spoke is the head's last spoke, with label the
far label `c` of the last face, and `K/c ≥ 5/2`. Its front is the face `x u' z` across the unit edge, `z` the spoke
after `u'` at `x`: either `111` or a `112` with apex `x` (`row_front`).
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset

noncomputable section

section Net

variable {N : Net} {R : RivinWitness N}

theorem fseq_fseq (F₀ : TFace R) (a j : ℕ) : fseq (fseq F₀ a) j = fseq F₀ (j + a) := by
  simp only [fseq, ← Function.iterate_add_apply]

theorem ell_fseq (F₀ : TFace R) (a j : ℕ) : ell (fseq F₀ a) j = ell F₀ (j + a) := by
  simp only [ell, fseq_fseq]

/-- The squared corner in vertex terms. -/
theorem drop_sq (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (j : ℕ) :
    (fanB F₀ Y₀ j - fanB F₀ Y₀ (j + 1)) ^ 2 = -mink (R.vec (ell F₀ j)) (R.vec (ell F₀ (j + 1))) /
      (-mink (R.vec F₀.labs.1) (R.vec (ell F₀ j)) * -mink (R.vec F₀.labs.1) (R.vec (ell F₀ (j + 1)))) := by
  rw [fan_drop F₀ hXY j, fan_far_eq, div_pow, mul_pow, far_sq, near_sq, near_sq]

/-- A unit spoke at fan position `0`. -/
theorem unit_zero (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) (h0 : fanB F₀ Y₀ 0 = 0) :
    tlam R (fseq F₀ 0).t (fseq F₀ 0).i = 1 := unit_of_int F₀ hXY (m := 0) (by rw [h0]; simp)

/-- A spoke at an integer position is unit. -/
theorem unit_at (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {j : ℕ} {n : ℕ}
    (h : fanB F₀ Y₀ j = -n) : tlam R (fseq F₀ j).t (fseq F₀ j).i = 1 :=
  unit_of_int F₀ hXY (m := n) (by rw [h]; simp)

/-- A unit spoke sits at an integer position. -/
theorem int_of_unit (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {j : ℕ}
    (h : tlam R (fseq F₀ j).t (fseq F₀ j).i = 1) : ∃ n : ℤ, fanB F₀ Y₀ j = n := by
  obtain ⟨n, hn⟩ := fan_num F₀ hXY j
  rw [h, Int.cast_one, mul_one] at hn
  exact ⟨-n, by push_cast; linarith⟩

/-- **A head has degree at least five**: its long side is at most half the perimeter. -/
theorem head_deg (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (F₀ : TFace R) {Y₀ : Z2}
    (hXY : det2 F₀.pts.1 Y₀ = 1) (h0 : fanB F₀ Y₀ 0 = 0) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) :
    5 ≤ N.deg F₀.labs.1 := by
  have := corner_le_deg hN hP F₀ hXY h0.ge 0
  have : (5 : ℝ) ≤ N.deg F₀.labs.1 := by linarith
  exact_mod_cast this

/-- **The cap end**: a long first corner opens a sector of length three. -/
theorem cap_end (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 1 / 2 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (h0 : fanB F₀ Y₀ 0 = 0) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) :
    ∃ m : ℕ, fanB F₀ Y₀ (m + 1) = -3 ∧ ∀ i, 0 < i → i < m + 1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i := by
  classical
  have hper := fanB_period F₀ hXY 0
  rw [zero_add, h0, zero_sub] at hper
  have hex : ∃ j, 0 < j ∧ tlam R (fseq F₀ j).t (fseq F₀ j).i = 1 :=
    ⟨nper R F₀.labs.1, nper_pos F₀, unit_at F₀ hXY hper⟩
  obtain ⟨j', hj'⟩ : ∃ j', Nat.find hex = j' := ⟨_, rfl⟩
  obtain ⟨hj'0, hj'1⟩ := Nat.find_spec hex
  rw [hj'] at hj'0 hj'1
  have hmid : ∀ i, 0 < i → i < j' → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i := fun i hi hij => by
    have h1 := tlam_pos R (fseq F₀ i).mem (fseq F₀ i).i
    have := Nat.find_min hex (show i < Nat.find hex by omega)
    simp only [not_and] at this
    have := this hi
    omega
  have hs := sector_len_three hN hP hL hM hE hmin hq hq1 F₀ hXY h0.ge (by rw [h0]; norm_num) hj'0
    (unit_zero F₀ hXY h0) hj'1 hmid
  have hanti := (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)).antitone (show 1 ≤ j' from hj'0)
  obtain ⟨m, hm⟩ : ∃ m, j' = m + 1 := ⟨j' - 1, by omega⟩
  rw [hm] at hs hanti hmid
  refine ⟨m, ?_, hmid⟩
  rcases hs with hs | hs | hs <;> linarith

/-- **The front of a head**: the sector ending at the tail has length one. -/
theorem head_front (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 1 / 2 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (h0 : fanB F₀ Y₀ 0 = 0) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) {m : ℕ}
    (hcap : fanB F₀ Y₀ (m + 1) = -3) (hmid : ∀ i, 0 < i → i < m + 1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i) :
    ∃ w, m + 1 < w ∧ w < nper R F₀.labs.1 ∧ fanB F₀ Y₀ w = 1 - N.deg F₀.labs.1 ∧
      ∀ i, w < i → i < nper R F₀.labs.1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i := by
  classical
  set n := nper R F₀.labs.1 with hn
  set d := N.deg F₀.labs.1 with hd
  have hper := fanB_period F₀ hXY 0
  rw [zero_add, h0, zero_sub] at hper
  have hd5 := head_deg hN hP F₀ hXY h0 hlong
  have hd6 : d ≤ 6 := (deg_le_maxDeg _).trans hM
  have hd5' : (5 : ℝ) ≤ d := by exact_mod_cast hd5
  have hd6' : (d : ℝ) ≤ 6 := by exact_mod_cast hd6
  have hsa := strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)
  have hmn : m + 1 < n := by
    by_contra hc
    push Not at hc
    have := hsa.antitone hc
    rw [hcap, hper] at this
    linarith
  have hu1 : tlam R (fseq F₀ (m + 1)).t (fseq F₀ (m + 1)).i = 1 := unit_at F₀ hXY (n := 3) (by rw [hcap]; norm_num)
  -- the last unit spoke before `n`
  have hex : ∃ j, j < n ∧ tlam R (fseq F₀ j).t (fseq F₀ j).i = 1 := ⟨m + 1, hmn, hu1⟩
  set P : ℕ → Prop := fun j => j < n ∧ tlam R (fseq F₀ j).t (fseq F₀ j).i = 1 with hP'
  have hbd : ∀ j, P j → j ≤ n := fun j h => h.1.le
  set w := Nat.findGreatest P n with hw
  have hPw : P w := Nat.findGreatest_spec (P := P) (m := m + 1) hmn.le ⟨hmn, hu1⟩
  have hmw : m + 1 ≤ w := Nat.le_findGreatest hmn.le ⟨hmn, hu1⟩
  have hafter : ∀ i, w < i → i < n → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i := fun i hwi hin => by
    have h1 := tlam_pos R (fseq F₀ i).mem (fseq F₀ i).i
    have := Nat.findGreatest_is_greatest hwi hin.le
    simp only [hP', not_and] at this
    have := this hin
    omega
  have hun : tlam R (fseq F₀ n).t (fseq F₀ n).i = 1 := unit_at F₀ hXY hper
  have hs := sector_len_three hN hP hL hM hE hmin hq hq1 F₀ hXY h0.ge (by rw [h0]; norm_num) hPw.1 hPw.2 hun hafter
  rw [hper] at hs
  obtain ⟨hk, hc, hdl, hnn, hu, hmk, hone⟩ := fan_ladder hN hP hL hM hE hmin hq hq1 F₀ hXY
  simp only at hk hc hdl hnn hu hmk hone
  rcases hs with hs | hs | hs
  · refine ⟨w, ?_, hPw.1, by linarith, hafter⟩
    rcases Nat.lt_or_ge (m + 1) w with h | h
    · exact h
    · have : w = m + 1 := by omega
      rw [this, hcap] at hs
      linarith
  · -- length two: a single face with corner `2` beside the long corner
    exfalso
    obtain ⟨hwn, -⟩ := Ladder.sector_two hk hc hdl hnn hu hmk hone hPw.1 hPw.2 hun hafter (by linarith)
    have hper1 := fanB_period F₀ hXY 1
    rw [show 1 + n = n + 1 by omega] at hper1
    refine no_long_two hN hP hL hM hmin hq F₀ hXY h0.ge (by rw [h0]; norm_num) (j := w) ?_ (Or.inr ⟨?_, ?_⟩)
    · rw [← hwn]; exact hun
    · rw [← hwn, hper]; linarith
    · rw [show w + 2 = n + 1 by omega, show fanB F₀ Y₀ (w + 1) = fanB F₀ Y₀ n by rw [hwn], hper, hper1]
      linarith
  · -- length three: a second sector of length three
    exfalso
    rcases Nat.lt_or_ge (m + 1) w with h | h
    · have := hsa h
      rw [hcap] at this
      linarith
    · have hwm : w = m + 1 := by omega
      have hd6e : d = 6 := by
        rw [hwm, hcap] at hs
        have : (d : ℝ) = 6 := by linarith
        exact_mod_cast this
      refine no_two_three hN hP hL hM hE hmin hq hq1 F₀ hXY h0.ge (by rw [h0]; norm_num) hd6e
        (show 0 < m + 1 by omega) hmn (unit_zero F₀ hXY h0) hu1 hun hmid (fun i hi hin => hafter i (by omega) hin)
        (by rw [h0, hcap]; norm_num) (by rw [hcap, hper, ← hd, hd6e]; norm_num)

/-- A positive integer whose square is `1` is `1`. -/
theorem int_one_of_sq {a : ℤ} (ha : 0 < a) (h : ((a : ℤ) : ℝ) ^ 2 = 1) : a = 1 :=
  int_eq_of_sq ha one_pos (by rw [h]; norm_num)

/-- **The next head of the row.** If the last nonunit label `K` of a head at `x` is at least five, the fan at the cap
end `u' = ell (m+1)`, started at `x`, is a head: normalized at `x`, first spoke the head's last spoke `ell m` with
label the far label `c` of the last face, and last spoke `ell (m+2)`. -/
theorem row_next (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 1 / 2 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (h0 : fanB F₀ Y₀ 0 = 0) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) {m : ℕ}
    (hcap : fanB F₀ Y₀ (m + 1) = -3) (hK : 5 ≤ tlam R (fseq F₀ m).t (fseq F₀ m).i) :
    ∃ (F₁ : TFace R) (Y₁ : Z2), F₁.labs.1 = ell F₀ (m + 1) ∧ det2 F₁.pts.1 Y₁ = 1 ∧ fanB F₁ Y₁ 0 = 0 ∧
      ell F₁ 0 = F₀.labs.1 ∧ ell F₁ 1 = ell F₀ m ∧ ell F₁ (nper R F₁.labs.1 - 1) = ell F₀ (m + 2) ∧
      5 / 2 ≤ fanB F₁ Y₁ 0 - fanB F₁ Y₁ 1 ∧
      tlam R (fseq F₁ 1).t (fseq F₁ 1).i = tlam R (fseq F₀ m).t ((fseq F₀ m).i + 1) := by
  set P := F₀.labs.1 with hPdef
  obtain ⟨hHx, hH0, hH1, hH2⟩ := fan_at_spoke F₀ m
  set H := (fseq F₀ (m + 1)).rot with hH
  set F₁ := fseq H 1 with hF₁
  have hx1 : F₁.labs.1 = ell F₀ (m + 1) := by rw [hF₁, fseq_x, hHx]
  have he : ∀ j, ell F₁ j = ell H (j + 1) := fun j => ell_fseq H 1 j
  have hn1 : nper R F₁.labs.1 = nper R H.labs.1 := by rw [hF₁, fseq_x]
  have hnp := nper_pos F₁
  -- the labels of the last face of the head
  obtain ⟨hk, hc, hdl, hnn, hu, hmk, hone⟩ := fan_ladder hN hP hL hM hE hmin hq hq1 F₀ hXY
  simp only at hk hc hdl hnn hu hmk hone
  set K := tlam R (fseq F₀ m).t (fseq F₀ m).i with hKdef
  set c := tlam R (fseq F₀ m).t ((fseq F₀ m).i + 1) with hcdef
  have hu1 : tlam R (fseq F₀ (m + 1)).t (fseq F₀ (m + 1)).i = 1 := unit_at F₀ hXY (n := 3) (by rw [hcap]; norm_num)
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with e | e
    · subst e; have := unit_zero F₀ hXY h0; rw [← hKdef] at this; omega
    · exact e
  have hlast : fanB F₀ Y₀ m - fanB F₀ Y₀ (m + 1) = c / K := by
    have := hdl m
    rw [hu1, Int.cast_one, mul_one] at this
    linarith
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have h2c : 2 * c ≤ K := by
    have hm1' := (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)).antitone hm1
    have : c / (K : ℝ) ≤ 1 / 2 := by rw [← hlast]; linarith
    rw [div_le_iff₀ hK0] at this
    have : ((2 * c : ℤ) : ℝ) ≤ K := by push_cast; linarith
    exact_mod_cast this
  have hmk' : K ^ 2 + c ^ 2 + 1 ^ 2 = 3 * K * c * 1 := by have := hmk m; rw [hu1] at this; exact this
  have hc2 : 2 ≤ c := by
    by_contra hlt
    have hc1 : c = 1 := by have := hc m; omega
    rw [hc1] at hmk'
    nlinarith
  have h5c : 5 * c ≤ 2 * K := by
    rcases Ladder.unit_corner (c := K) (k := c) (by omega) hc2 (by linear_combination hmk') with h | h
    · omega
    · exact h.1
  -- the near spoke of `F₁` is a unit
  have hPu : -mink (R.vec (ell F₀ (m + 1))) (R.vec P) = 1 := by
    rw [mink_comm, ← near_sq, hu1]; norm_num
  have hA : tlam R F₁.t F₁.i = 1 := by
    have := near_sq F₁ 0
    rw [he, zero_add, hH1, hx1, hPu] at this
    exact int_one_of_sq (tlam_pos R F₁.mem _) this
  obtain ⟨Y₁, hXY₁, ha, hb⟩ := exists_aligned F₁
  have h01 := (unit_near F₁ hXY₁ ha hb hA).1
  -- the first corner of `F₁` is `K / c ≥ 5/2`
  have hd := drop_sq F₁ hXY₁ 0
  rw [he, he, zero_add, hH1, show (0 + 1 + 1 : ℕ) = 2 from rfl, hH2, hx1, hPu, ← near_sq, mink_comm, ← far_sq,
    ← hKdef, ← hcdef] at hd
  have hlt := fanB_lt F₁ hXY₁ 0
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hfirst : 5 / 2 ≤ fanB F₁ Y₁ 0 - fanB F₁ Y₁ 1 := by
    obtain ⟨t, ht⟩ : ∃ t, t = fanB F₁ Y₁ 0 - fanB F₁ Y₁ 1 := ⟨_, rfl⟩
    rw [← ht] at hd ⊢
    have ht0 : 0 < t := by rw [ht]; linarith
    have h5 : (5 : ℝ) * c ≤ 2 * K := by exact_mod_cast h5c
    have : t * c = K := by
      have e : (t * c) ^ 2 = (K : ℝ) ^ 2 := by rw [mul_pow, hd]; field_simp
      nlinarith [sq_nonneg (t * c - K), sq_nonneg (t * c + K), mul_pos ht0 hc0]
    nlinarith
  refine ⟨F₁, Y₁, hx1, hXY₁, h01, by rw [he, zero_add, hH1], by rw [he, hH2], ?_, hfirst, ?_⟩
  · rw [he, Nat.sub_add_cancel hnp, hn1]
    have := ell_period H 0
    rw [zero_add] at this
    rw [this, hH0]
  · have := near_sq F₁ 1
    rw [he, hH2, hx1, mink_comm, ← far_sq, ← hcdef] at this
    exact int_eq_of_sq (tlam_pos R (fseq F₁ 1).mem _) (by omega) this

/-- **The front of the next head** is the face `x u' z` across the unit edge `x u'`: `z = ell (m+2)` is a unit
spoke at `x` and the far label `λ(u', z)` is `1` (a `111` face) or `2` (a `112` with apex `x`, the `P_t` front). -/
theorem row_front (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 1 / 2 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (h0 : fanB F₀ Y₀ 0 = 0) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) {m : ℕ}
    (hcap : fanB F₀ Y₀ (m + 1) = -3) (hmid : ∀ i, 0 < i → i < m + 1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i)
    (hK : 5 ≤ tlam R (fseq F₀ m).t (fseq F₀ m).i) :
    tlam R (fseq F₀ (m + 2)).t (fseq F₀ (m + 2)).i = 1 ∧
      (tlam R (fseq F₀ (m + 1)).t ((fseq F₀ (m + 1)).i + 1) = 1 ∨
        tlam R (fseq F₀ (m + 1)).t ((fseq F₀ (m + 1)).i + 1) = 2) := by
  obtain ⟨w, hmw, hwn, hfw, -⟩ := head_front hN hP hL hM hE hmin hq hq1 F₀ hXY h0 hlong hcap hmid
  obtain ⟨hk, hc, hdl, hnn, hu, hmk, hone⟩ := fan_ladder hN hP hL hM hE hmin hq hq1 F₀ hXY
  simp only at hk hc hdl hnn hu hmk hone
  set k' := tlam R (fseq F₀ (m + 2)).t (fseq F₀ (m + 2)).i with hk'
  set c' := tlam R (fseq F₀ (m + 1)).t ((fseq F₀ (m + 1)).i + 1) with hc'
  have hu1 : tlam R (fseq F₀ (m + 1)).t (fseq F₀ (m + 1)).i = 1 := unit_at F₀ hXY (n := 3) (by rw [hcap]; norm_num)
  have hmk' : 1 ^ 2 + c' ^ 2 + k' ^ 2 = 3 * 1 * c' * k' := by have := hmk (m + 1); rw [hu1] at this; exact this
  have hdrop : fanB F₀ Y₀ (m + 1) - fanB F₀ Y₀ (m + 2) = c' / k' := by
    have := hdl (m + 1)
    rw [hu1, Int.cast_one, one_mul] at this
    linarith
  have hk1 : 1 ≤ k' := hk (m + 2)
  have hc1 : 1 ≤ c' := hc (m + 1)
  have hd6 : (N.deg F₀.labs.1 : ℝ) ≤ 6 := by exact_mod_cast (deg_le_maxDeg _).trans hM
  have hle2 : c' / (k' : ℝ) ≤ 2 := by
    have := (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)).antitone (show m + 2 ≤ w by omega)
    rw [← hdrop, hcap]; linarith
  have hk0 : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hck : (c' : ℝ) ≤ 2 * k' := by rwa [div_le_iff₀ hk0] at hle2
  have hkey : k' = 1 := by
    by_contra hne
    have hk2 : 2 ≤ k' := by omega
    rcases Ladder.unit_corner hc1 hk2 (by linear_combination hmk') with h | h
    · -- the corner `k'/c' ≥ 2` at `u'` beside its long first corner
      obtain ⟨F₁, Y₁, hx1, hXY₁, h01, he0, -, hen, hfirst, -⟩ :=
        row_next hN hP hL hM hE hmin hq hq1 F₀ hXY h0 hlong hcap hK
      set n₁ := nper R F₁.labs.1 with hn₁
      have hnp := nper_pos F₁
      have hper := fanB_period F₁ hXY₁ 0
      have hper1 := fanB_period F₁ hXY₁ 1
      rw [zero_add, h01, zero_sub, ← hn₁] at hper
      rw [← hn₁, show 1 + n₁ = n₁ + 1 by omega] at hper1
      have hd := drop_sq F₁ hXY₁ (n₁ - 1)
      have hP1 : ell F₁ n₁ = F₀.labs.1 := by
        have := ell_period F₁ 0
        rw [zero_add, he0] at this; exact this
      rw [Nat.sub_add_cancel hnp] at hd
      obtain ⟨t, ht⟩ : ∃ t, t = fanB F₁ Y₁ (n₁ - 1) - fanB F₁ Y₁ n₁ := ⟨_, rfl⟩
      rw [← ht, hen, hP1, hx1, mink_comm (R.vec (ell F₀ (m + 2))), ← near_sq, ← hk',
        ← far_sq, ← hc', mink_comm (R.vec (ell F₀ (m + 1))), ← near_sq, hu1] at hd
      have hc0 : (0 : ℝ) < c' := by exact_mod_cast (show 0 < c' by omega)
      have h2 : 2 ≤ t := by
        have ht0 : 0 < t := by
          have := fanB_lt F₁ hXY₁ (n₁ - 1)
          rw [Nat.sub_add_cancel hnp] at this; linarith
        have hkc : (2 : ℝ) * c' ≤ k' := by exact_mod_cast h
        have e : (t * c') ^ 2 = (k' : ℝ) ^ 2 := by rw [mul_pow, hd]; field_simp; ring
        have : t * c' = k' := by nlinarith [sq_nonneg (t * c' - k'), sq_nonneg (t * c' + k'), mul_pos ht0 hc0]
        nlinarith
      refine no_long_two hN hP hL hM hmin hq F₁ hXY₁ h01.ge (by rw [h01]; norm_num) (j := n₁ - 1) ?_
        (Or.inr ⟨?_, ?_⟩)
      · rw [Nat.sub_add_cancel hnp]; exact unit_at F₁ hXY₁ hper
      · rw [Nat.sub_add_cancel hnp, ← ht]; exact h2
      · rw [show n₁ - 1 + 2 = n₁ + 1 by omega, Nat.sub_add_cancel hnp, hper, hper1]; linarith
    · have : (5 : ℝ) * k' ≤ 2 * c' := by exact_mod_cast h.1
      linarith
  refine ⟨hkey, ?_⟩
  rw [hkey] at hmk'
  exact Ladder.unit_unit hc1 (by linear_combination hmk')

end Net

end

end IdealPrime
