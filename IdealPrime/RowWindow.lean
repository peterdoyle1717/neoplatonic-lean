import IdealPrime.HeadData

/-!
# The row window

Second proof, nw3000 inputs 2–3 (nw2960 Theorem R, nw2970 §1). Along a row of heads, the tail angle of every head
after the first lies in `(53/50, 119/80)` and its front is the `112` with apex the preceding head (`P_t`):
`row_window`, by induction along the row, which ends because the causal state strictly decreases (`causal_step`).
A `111` front would give `b = 1`, `s = θ`, and either the gain `13/9` into the next head (`θ' ≥ 13/9 θ > 119/80`) or,
at the last head, `θ ≤ 7α/10 < 53/50` under the ceiling `α < 119/80`. At a `P_t` front, `θ ≤ θ'` (or `θ ≤ α` at the
last head).
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset
open scoped Real

noncomputable section

section Net

variable {N : Net} {R : RivinWitness N}

/-- **The last label of a head** is `2` (then the cap has sides `5/2, 1/2`) or at least `5`. -/
theorem head_K (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 1 / 2 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (h0 : fanB F₀ Y₀ 0 = 0) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) {m : ℕ}
    (hcap : fanB F₀ Y₀ (m + 1) = -3) (hmid : ∀ i, 0 < i → i < m + 1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i) :
    1 ≤ m ∧ ((tlam R (fseq F₀ m).t (fseq F₀ m).i = 2 ∧ m = 1 ∧ fanB F₀ Y₀ 1 = -5 / 2) ∨
      5 ≤ tlam R (fseq F₀ m).t (fseq F₀ m).i) := by
  obtain ⟨hk, hc, hdl, hnn, hu, hmk, hone⟩ := fan_ladder hN hP hL hM hE hmin hq hq1 F₀ hXY
  simp only at hk hc hdl hnn hu hmk hone
  have hu1 : tlam R (fseq F₀ (m + 1)).t (fseq F₀ (m + 1)).i = 1 := unit_at F₀ hXY (n := 3) (by rw [hcap]; norm_num)
  have hu0 := unit_zero F₀ hXY h0
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with e | e
    · subst e
      exfalso
      have hd0 := hdl 0
      rw [hu0, hu1, Int.cast_one, one_mul, div_one, h0, zero_add, hcap] at hd0
      have hc3 : tlam R (fseq F₀ 0).t ((fseq F₀ 0).i + 1) = 3 := by
        have : ((tlam R (fseq F₀ 0).t ((fseq F₀ 0).i + 1) : ℤ) : ℝ) = 3 := by linarith
        exact_mod_cast this
      have := hmk 0
      rw [hu0, hu1, hc3] at this
      norm_num at this
    · exact e
  refine ⟨hm1, ?_⟩
  set K := tlam R (fseq F₀ m).t (fseq F₀ m).i with hKdef
  set c := tlam R (fseq F₀ m).t ((fseq F₀ m).i + 1) with hcdef
  have hK2 : 2 ≤ K := hmid m (by omega) (by omega)
  have hc1 : 1 ≤ c := hc m
  have hmk' : K ^ 2 + c ^ 2 + 1 ^ 2 = 3 * K * c * 1 := by have := hmk m; rw [hu1] at this; exact this
  have hlast : fanB F₀ Y₀ m - fanB F₀ Y₀ (m + 1) = c / K := by
    have := hdl m
    rw [hu1, Int.cast_one, mul_one] at this
    linarith
  have hanti := (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)).antitone hm1
  rcases (show K = 2 ∨ K = 3 ∨ K = 4 ∨ 5 ≤ K by omega) with e | e | e | e
  · left
    refine ⟨e, ?_⟩
    rw [e] at hmk' hlast
    have hc15 : c = 1 ∨ c = 5 := by
      have : (c - 1) * (c - 5) = 0 := by linear_combination hmk'
      rcases mul_eq_zero.1 this with h | h
      · left; linarith
      · right; linarith
    have hc' : c = 1 := by
      rcases hc15 with h | h
      · exact h
      · rw [h] at hlast; norm_num at hlast; linarith
    rw [hc'] at hlast
    norm_num at hlast
    have hfm : fanB F₀ Y₀ m = -5 / 2 := by linarith
    have hm : m = 1 := by
      by_contra hne
      have := (strictAnti_nat_of_succ_lt (fanB_lt F₀ hXY)) (show 1 < m by omega)
      linarith
    subst hm
    exact ⟨rfl, hfm⟩
  · exfalso
    rw [e] at hmk'
    have hc9 : c ≤ 9 := by nlinarith
    interval_cases c <;> omega
  · exfalso
    rw [e] at hmk'
    have hc12 : c ≤ 12 := by nlinarith
    interval_cases c <;> omega
  · right; exact e

/-- The causal state of a vertex pair, `ℓ_u − ℓ_v / λ(u, v)²` read in its time component. -/
theorem state_card_lt {st : Fin N.V × Fin N.V → ℝ} {p₀ p₁ : Fin N.V × Fin N.V} (h : st p₁ < st p₀) :
    (univ.filter fun r => st r < st p₁).card < (univ.filter fun r => st r < st p₀).card := by
  classical
  refine card_lt_card ((ssubset_iff_of_subset fun r hr => ?_).2 ⟨p₁, ?_, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and] at hr ⊢; linarith
  · simp only [mem_filter, mem_univ, true_and]; exact h
  · simp

/-- **The row window** (nw3000 inputs 2–3). At a head whose last label is at least five, the next head's tail angle
`θ'` (the physical angle at the cap end) lies in `(53/50, 119/80)`, and the next head's front is `P_t`: the far
label of the face across the unit edge is `2`. -/
theorem row_window (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 543 / 1000 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1)
    (h0 : fanB F₀ Y₀ 0 = 0) (hlong : 5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1) {m : ℕ}
    (hcap : fanB F₀ Y₀ (m + 1) = -3) (hmid : ∀ i, 0 < i → i < m + 1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i)
    (hK : 5 ≤ tlam R (fseq F₀ m).t (fseq F₀ m).i) :
    53 / 50 < physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) ∧
      physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) < 119 / 80 ∧
      tlam R (fseq F₀ (m + 1)).t ((fseq F₀ (m + 1)).i + 1) = 2 := by
  classical
  have hq' : 1 / 2 < q := by linarith
  set st : Fin N.V × Fin N.V → ℝ := fun p => R.vec p.1 3 - R.vec p.2 3 / -mink (R.vec p.1) (R.vec p.2) with hst
  suffices H : ∀ k : ℕ, ∀ (F₀ : TFace R) (Y₀ : Z2), det2 F₀.pts.1 Y₀ = 1 → fanB F₀ Y₀ 0 = 0 →
      5 / 2 ≤ fanB F₀ Y₀ 0 - fanB F₀ Y₀ 1 → ∀ m : ℕ, fanB F₀ Y₀ (m + 1) = -3 →
      (∀ i, 0 < i → i < m + 1 → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i) →
      5 ≤ tlam R (fseq F₀ m).t (fseq F₀ m).i →
      (univ.filter fun r => st r < st (F₀.labs.1, ell F₀ 1)).card = k →
      53 / 50 < physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) ∧
        physL (R.vec F₀.labs.1) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) < 119 / 80 ∧
        tlam R (fseq F₀ (m + 1)).t ((fseq F₀ (m + 1)).i + 1) = 2 by
    exact H _ F₀ Y₀ hXY h0 hlong m hcap hmid hK rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro F₀ Y₀ hXY h0 hlong m hcap hmid hK hk
  set X := F₀.labs.1 with hXdef
  -- this head
  obtain ⟨w, hmw, hwn, hfw, -⟩ := head_front hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong hcap hmid
  obtain ⟨-, -, -, -, -, -, -, -, -, hgt⟩ := head_next hN hP hL hM hmin hq F₀ hXY h0 hmw hwn hlong hcap hfw
  obtain ⟨hm1, -⟩ := head_K hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong hcap hmid
  obtain ⟨hk', hc'⟩ := row_front hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong hcap hmid hK
  -- the next head
  obtain ⟨F₁, Y₁, hx1, hXY₁, h01, he0, he1, hen, hfirst, -⟩ :=
    row_next hN hP hL hM hE hmin hq' hq1 F₀ hXY h0 hlong hcap hK
  obtain ⟨m₁, hcap₁, hmid₁⟩ := cap_end hN hP hL hM hE hmin hq' hq1 F₁ hXY₁ h01 hfirst
  obtain ⟨w₁, hmw₁, hwn₁, hfw₁, -⟩ := head_front hN hP hL hM hE hmin hq' hq1 F₁ hXY₁ h01 hfirst hcap₁ hmid₁
  set n₁ := nper R F₁.labs.1 with hn₁
  have hnp := nper_pos F₁
  have hθeq : physL (R.vec F₁.labs.1) (R.vec (ell F₁ 0)) (R.vec (ell F₁ (n₁ - 1))) (R.vec (ell F₁ 1)) =
      physL (R.vec X) (R.vec (ell F₀ (m + 1))) (R.vec (ell F₀ m)) (R.vec (ell F₀ (m + 2))) := by
    rw [hx1, he0, hen, he1, physL_swap]
  -- the last corner of the next head is `1 / c'`
  set c' := tlam R (fseq F₀ (m + 1)).t ((fseq F₀ (m + 1)).i + 1) with hc'def
  have hper₁ := fanB_period F₁ hXY₁ 0
  rw [zero_add, h01, zero_sub, ← hn₁] at hper₁
  have hu1 : tlam R (fseq F₀ (m + 1)).t (fseq F₀ (m + 1)).i = 1 := unit_at F₀ hXY (n := 3) (by rw [hcap]; norm_num)
  have hP1 : ell F₁ n₁ = X := by
    have := ell_period F₁ 0
    rw [zero_add, he0] at this; exact this
  have hdrop : (fanB F₁ Y₁ (n₁ - 1) - fanB F₁ Y₁ n₁) * c' = 1 := by
    have hd := drop_sq F₁ hXY₁ (n₁ - 1)
    rw [Nat.sub_add_cancel hnp] at hd
    obtain ⟨t, ht⟩ : ∃ t, t = fanB F₁ Y₁ (n₁ - 1) - fanB F₁ Y₁ n₁ := ⟨_, rfl⟩
    rw [← ht, hen, hP1, hx1, mink_comm (R.vec (ell F₀ (m + 2))), ← near_sq, hk',
      ← far_sq, ← hc'def, mink_comm (R.vec (ell F₀ (m + 1))), ← near_sq, hu1] at hd
    rw [← ht]
    have ht0 : 0 < t := by
      have := fanB_lt F₁ hXY₁ (n₁ - 1)
      rw [Nat.sub_add_cancel hnp] at this; linarith
    have hc0 : (0 : ℝ) < c' := by exact_mod_cast tlam_pos R (fseq F₀ (m + 1)).mem _
    have e : (t * c') ^ 2 = 1 := by rw [mul_pow, hd]; field_simp
    nlinarith [sq_nonneg (t * c' - 1), mul_pos ht0 hc0]
  -- the causal state decreases
  have hcs := causal_step hN hP F₀ hXY h0.ge (a := 0) (c := m) (by omega) hu1 hlong (by rw [h0, hcap]; norm_num)
  simp only [zero_add] at hcs
  have hcard : (univ.filter fun r => st r < st (F₁.labs.1, ell F₁ 1)).card < k := by
    rw [← hk]
    apply state_card_lt
    simp only [hst, hx1, he1]
    exact hcs
  have hd5 := head_deg hN hP F₁ hXY₁ h01 hfirst
  have hd6 : (N.deg F₁.labs.1 : ℝ) ≤ 6 := by exact_mod_cast (deg_le_maxDeg _).trans hM
  have hd5' : (5 : ℝ) ≤ N.deg F₁.labs.1 := by exact_mod_cast hd5
  have hpi := Real.pi_gt_three
  rcases head_K hN hP hL hM hE hmin hq' hq1 F₁ hXY₁ h01 hfirst hcap₁ hmid₁ with ⟨-, hK₁⟩
  rcases hc' with hc1 | hc2
  · -- a `111` front: impossible
    exfalso
    rw [hc1, Int.cast_one, mul_one] at hdrop
    have hf1 : fanB F₁ Y₁ (n₁ - 1) = 1 - N.deg F₁.labs.1 := by linarith
    have hm1n : m₁ + 1 < n₁ - 1 := by
      by_contra hc
      push Not at hc
      have := (strictAnti_nat_of_succ_lt (fanB_lt F₁ hXY₁)).antitone hc
      rw [hcap₁, hf1] at this; linarith
    obtain ⟨b₁, s₁, τ₁, h₁, -, hb0₁, -, hs0₁, -, -, hsev₁, hh₁, hh3₁, -, htr₁, hsing₁, -, hlast₁⟩ :=
      head_data hN hP hL hM hmin F₁ hXY₁ h01 hm1n (by omega) hfirst hcap₁ hf1
    obtain ⟨hb₁, hs₁⟩ := hsing₁ (by omega)
    have hsev := hsev₁ (by rw [hb₁]; norm_num)
    have hg := gain_of_transfer hs0₁ hb0₁.le hsev hh₁ hh3₁ htr₁
    rw [hb₁, gain_one] at hg
    rw [hs₁, hθeq] at hg hsev
    rcases hK₁ with ⟨-, rfl, hf1'⟩ | hK₁
    · obtain ⟨hcos, hτπ⟩ := hlast₁ rfl hf1'
      have := ceiling hq hτπ hcos
      linarith
    · have := (IH _ hcard F₁ Y₁ hXY₁ h01 hfirst m₁ hcap₁ hmid₁ hK₁ rfl).2.1
      linarith
  · -- the `P_t` front
    refine ⟨hgt, ?_, hc2⟩
    rw [hc2] at hdrop
    obtain ⟨-, -, τ₁, -, -, -, -, -, -, -, -, -, -, -, -, -, hhalf₁, hlast₁⟩ :=
      head_data hN hP hL hM hmin F₁ hXY₁ h01 hmw₁ hwn₁ hfirst hcap₁ hfw₁
    obtain ⟨hθτ, hθθ⟩ := hhalf₁ (by push_cast at hdrop; linarith)
    rw [hθeq] at hθτ hθθ
    rcases hK₁ with ⟨-, rfl, hf1'⟩ | hK₁
    · obtain ⟨hcos, hτπ⟩ := hlast₁ rfl hf1'
      have := ceiling hq hτπ hcos
      linarith
    · have := (IH _ hcard F₁ Y₁ hXY₁ h01 hfirst m₁ hcap₁ hmid₁ hK₁ rfl).2.1
      have := hθθ (by linarith)
      linarith

end Net

end

end IdealPrime
