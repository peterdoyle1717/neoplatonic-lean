import IdealPrime.NoFive

/-!
# Monotone runs in a unit sector

Second proof, the row picture (notes/idealprime/second-proof-plan.md). In the classification setting of
`Sectors.lean` (labels `k`, far labels `c`, positions `p` with `p i · k i ∈ ℤ`), consecutive nonunit neighbours are the
two roots of `X² − 3bX + b² + 1` about a label `b`, so a run can only turn where integrality allows it:

* `run_turn`: three consecutive nonunit labels `a, b, a'` with `b ≥ 3` have `a + a' = 3b` (a turn `a = a'` would put
  `2/b` in `ℤ`);
* `run_start`, `run_end`: from a unit neighbour, the second nonunit label equals the first far label when the first
  label is `≥ 3` (else `(b² + 2)/b ∈ ℤ`), and symmetrically at the far end.

So a run is monotone except for a valley at label `2` (`run_dir`), a first-long sector climbs (`long_climbs`), and a
short first side above a label `≥ 3` descends (`short_descends`). An ear from label `2` climbs `2, 5, 13`
(`two_five`, `five_thirteen`).
-/

namespace IdealPrime

namespace Ladder

section Runs

variable {k c : ℕ → ℤ} {p : ℕ → ℝ} (hk : ∀ i, 1 ≤ k i) (hc : ∀ i, 1 ≤ c i)
  (hd : ∀ i, p (i + 1) - p i = c i / ((k i : ℝ) * k (i + 1)))
  (hn : ∀ i, ∃ n : ℤ, p i * k i = n)
  (hm : ∀ i, k i ^ 2 + c i ^ 2 + k (i + 1) ^ 2 = 3 * k i * c i * k (i + 1))
  (hone : ∀ i, k i = 1 ∨ c i = 1 ∨ k (i + 1) = 1)

/-- `x · b = 2` has no integer solution with `b ≥ 3`. -/
theorem no_two_div {x b : ℤ} (hb : 3 ≤ b) (h : x * b = 2) : False := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · nlinarith
  · subst hx; simp at h
  · nlinarith

include hone in
theorem far_one {i : ℕ} (h0 : 2 ≤ k i) (h1 : 2 ≤ k (i + 1)) : c i = 1 := by
  rcases hone i with h | h | h <;> omega

include hd hm hn hone in
/-- **No turn above two**: three consecutive nonunit labels `a, b, a'` with `b ≥ 3` have `a + a' = 3b`. -/
theorem run_turn {i : ℕ} (h0 : 2 ≤ k i) (h1 : 3 ≤ k (i + 1)) (h2 : 2 ≤ k (i + 2)) :
    k i + k (i + 2) = 3 * k (i + 1) := by
  have c0 := far_one hone h0 (by omega)
  have c1 := far_one hone (i := i + 1) (by omega) h2
  have m0 := hm i
  have m1 := hm (i + 1)
  rw [c0] at m0
  rw [c1] at m1
  by_contra hne
  have hfac : (k i - k (i + 2)) * (k i + k (i + 2) - 3 * k (i + 1)) = 0 := by linear_combination m0 - m1
  have ha : k i = k (i + 2) := by
    rcases mul_eq_zero.1 hfac with h | h
    · omega
    · exact absurd (by linarith) hne
  obtain ⟨n1, hn1⟩ := hn i
  obtain ⟨n2, hn2⟩ := hn (i + 2)
  have d0 := hd i
  have d1 := hd (i + 1)
  rw [c0] at d0
  rw [c1, ← ha] at d1
  rw [← ha] at hn2
  have hA : (0 : ℝ) < k i := by exact_mod_cast (show 0 < k i by omega)
  have hB : (0 : ℝ) < k (i + 1) := by exact_mod_cast (show 0 < k (i + 1) by omega)
  have key : ((n2 - n1 : ℤ) : ℝ) * k (i + 1) = 2 := by
    push_cast
    rw [← hn1, ← hn2]
    have e : p (i + 2) - p i = 2 / ((k i : ℝ) * k (i + 1)) := by
      have : p (i + 2) - p i = (p (i + 1 + 1) - p (i + 1)) + (p (i + 1) - p i) := by ring
      rw [this, d0, d1]; push_cast; field_simp; ring
    have : (p (i + 2) * k i - p i * k i) * k (i + 1) = (p (i + 2) - p i) * (k i * k (i + 1)) := by ring
    rw [this, e]; field_simp
  exact no_two_div h1 (by exact_mod_cast key)

include hd hm hn hone in
/-- **The start of a run**: from a unit neighbour `j`, if the first label is `≥ 3` the second equals the first far
label. -/
theorem run_start {j : ℕ} (h0 : k j = 1) (h1 : 3 ≤ k (j + 1)) (h2 : 2 ≤ k (j + 2)) : k (j + 2) = c j := by
  have c1 := far_one hone (i := j + 1) (by omega) h2
  have m0 := hm j
  have m1 := hm (j + 1)
  rw [h0] at m0
  rw [c1] at m1
  by_contra hne
  have hfac : (c j - k (j + 2)) * (c j + k (j + 2) - 3 * k (j + 1)) = 0 := by linear_combination m0 - m1
  have hk' : k (j + 2) = 3 * k (j + 1) - c j := by
    rcases mul_eq_zero.1 hfac with h | h
    · exact absurd (by linarith) hne
    · linarith
  obtain ⟨n0, hn0⟩ := hn j
  obtain ⟨n2, hn2⟩ := hn (j + 2)
  rw [h0, Int.cast_one, mul_one] at hn0
  have d0 := hd j
  have d1 := hd (j + 1)
  rw [h0] at d0
  rw [c1] at d1
  have hB : (0 : ℝ) < k (j + 1) := by exact_mod_cast (show 0 < k (j + 1) by omega)
  have hK : (0 : ℝ) < k (j + 2) := by exact_mod_cast (show 0 < k (j + 2) by omega)
  -- `(n₂ − n₀ k' − B) B = 2`
  have key : ((n2 - n0 * k (j + 2) - k (j + 1) : ℤ) : ℝ) * k (j + 1) = 2 := by
    have hk'r : (k (j + 2) : ℝ) = 3 * k (j + 1) - c j := by exact_mod_cast hk'
    have m0r : (1 : ℝ) + (c j : ℝ) ^ 2 + (k (j + 1) : ℝ) ^ 2 = 3 * c j * k (j + 1) := by
      have : ((1 + c j ^ 2 + k (j + 1) ^ 2 : ℤ) : ℝ) = ((3 * 1 * c j * k (j + 1) : ℤ) : ℝ) := by
        rw [show (1 : ℤ) + c j ^ 2 + k (j + 1) ^ 2 = 1 ^ 2 + c j ^ 2 + k (j + 1) ^ 2 by ring, m0]
      push_cast at this; linarith
    have e : p (j + 2) = p j + c j / k (j + 1) + 1 / (k (j + 1) * k (j + 2)) := by
      have : p (j + 2) = p j + (p (j + 1) - p j) + (p (j + 1 + 1) - p (j + 1)) := by ring
      rw [this, d0, d1]; push_cast; ring
    push_cast
    rw [← hn2, ← hn0, e]
    field_simp
    rw [hk'r] at *
    nlinarith [m0r]
  exact no_two_div h1 (by exact_mod_cast key)

include hd hm hn hone in
/-- **The end of a run**: into a unit neighbour `i + 2`, if the last label is `≥ 3` the one before equals the last
far label. -/
theorem run_end {i : ℕ} (h0 : 2 ≤ k i) (h1 : 3 ≤ k (i + 1)) (h2 : k (i + 2) = 1) : k i = c (i + 1) := by
  have c0 := far_one hone h0 (by omega)
  have m0 := hm i
  have m1 := hm (i + 1)
  rw [c0] at m0
  rw [h2] at m1
  by_contra hne
  have hfac : (c (i + 1) - k i) * (c (i + 1) + k i - 3 * k (i + 1)) = 0 := by linear_combination m1 - m0
  have hk' : k i = 3 * k (i + 1) - c (i + 1) := by
    rcases mul_eq_zero.1 hfac with h | h
    · exact absurd (by linarith) hne
    · linarith
  obtain ⟨n0, hn0⟩ := hn i
  obtain ⟨n2, hn2⟩ := hn (i + 2)
  rw [h2, Int.cast_one, mul_one] at hn2
  have d0 := hd i
  have d1 := hd (i + 1)
  rw [c0] at d0
  rw [h2] at d1
  have hB : (0 : ℝ) < k (i + 1) := by exact_mod_cast (show 0 < k (i + 1) by omega)
  have hA : (0 : ℝ) < k i := by exact_mod_cast (show 0 < k i by omega)
  -- `(n₂ k − n₀ − b) b = 2` with `k = k i`
  have key : ((n2 * k i - n0 - k (i + 1) : ℤ) : ℝ) * k (i + 1) = 2 := by
    have hk'r : (k i : ℝ) = 3 * k (i + 1) - c (i + 1) := by exact_mod_cast hk'
    have m1r : (k (i + 1) : ℝ) ^ 2 + (c (i + 1) : ℝ) ^ 2 + 1 = 3 * k (i + 1) * c (i + 1) := by
      have : ((k (i + 1) ^ 2 + c (i + 1) ^ 2 + 1 : ℤ) : ℝ) = ((3 * k (i + 1) * c (i + 1) * 1 : ℤ) : ℝ) := by
        rw [show k (i + 1) ^ 2 + c (i + 1) ^ 2 + (1 : ℤ) = k (i + 1) ^ 2 + c (i + 1) ^ 2 + 1 ^ 2 by ring, m1]
      push_cast at this; linarith
    have e : p (i + 2) = p i + 1 / (k i * k (i + 1)) + c (i + 1) / k (i + 1) := by
      have : p (i + 2) = p i + (p (i + 1) - p i) + (p (i + 1 + 1) - p (i + 1)) := by ring
      rw [this, d0, d1]; push_cast; ring
    push_cast
    rw [← hn2, ← hn0, e]
    field_simp
    rw [hk'r] at *
    nlinarith [m1r]
  exact no_two_div h1 (by exact_mod_cast key)

include hd hm hn hone in
/-- A climb continues: `a < b` nonunit, then the next nonunit label exceeds `b`. -/
theorem climb_step {i : ℕ} (h0 : 2 ≤ k i) (hlt : k i < k (i + 1)) (h2 : 2 ≤ k (i + 2)) :
    k (i + 1) < k (i + 2) := by
  have := run_turn hd hn hm hone h0 (by omega) h2
  have c0 := far_one hone h0 (by omega)
  have m0 := hm i
  rw [c0] at m0
  -- `a < b` Markov gives `2a ≤ b`, so `a' = 3b − a ≥ 2b`
  have := two_mul_le (show 1 ≤ k i by omega) hlt (by linear_combination m0)
  omega

include hd hm hn hone in
/-- A descent continues above two: `a > b ≥ 3` nonunit, then the next nonunit label is below `b`. -/
theorem descent_step {i : ℕ} (h0 : 2 ≤ k i) (hlt : k (i + 1) < k i) (h1 : 3 ≤ k (i + 1)) (h2 : 2 ≤ k (i + 2)) :
    k (i + 2) < k (i + 1) := by
  have := run_turn hd hn hm hone h0 h1 h2
  have c0 := far_one hone h0 (by omega)
  have m0 := hm i
  rw [c0] at m0
  have := two_mul_le (show 1 ≤ k (i + 1) by omega) hlt (by linear_combination m0)
  -- `a = 2b` would give `b² = 1`
  have hne : k i ≠ 2 * k (i + 1) := fun e => by rw [e] at m0; nlinarith
  omega

include hd hm hn hone in
/-- **A climb climbs to the end of the run.** -/
theorem climb_run {a b : ℕ} (hmid : ∀ i, a ≤ i → i ≤ b → 2 ≤ k i) (hlt : k a < k (a + 1)) :
    ∀ i, a ≤ i → i + 1 ≤ b → k i < k (i + 1) := by
  intro i hai
  induction i, hai using Nat.le_induction with
  | base => intro _; exact hlt
  | succ i hai ih =>
    intro hib
    exact climb_step hd hn hm hone (hmid i hai (by omega)) (ih (by omega)) (hmid (i + 2) (by omega) hib)

include hd hm hn hone in
/-- Labels along a climb stay below its top. -/
theorem climb_le_top {a b : ℕ} (hmid : ∀ i, a ≤ i → i ≤ b → 2 ≤ k i) (hlt : k a < k (a + 1)) :
    ∀ i, a ≤ i → i ≤ b → k i ≤ k b := by
  have hc := climb_run hd hn hm hone hmid hlt
  intro i hai hib
  induction b, hib using Nat.le_induction with
  | base => exact le_rfl
  | succ b hib ih =>
    have := hc b (by omega) (by omega)
    have := ih (fun i h1 h2 => hmid i h1 (by omega)) (fun i h1 h2 => hc i h1 (by omega))
    omega

include hd hm hn hone in
/-- **Runs are monotone but for a valley at two.** -/
theorem run_dir {a b : ℕ} (hab : a < b) (hmid : ∀ i, a ≤ i → i ≤ b → 2 ≤ k i)
    (hv : ∀ i, a ≤ i → i + 2 ≤ b → k (i + 1) = 2 → False) :
    (∀ i, a ≤ i → i + 1 ≤ b → k i < k (i + 1)) ∨ (∀ i, a ≤ i → i + 1 ≤ b → k (i + 1) < k i) := by
  have hne : k a ≠ k (a + 1) := fun e => by
    have c0 := far_one hone (hmid a le_rfl (by omega)) (hmid (a + 1) (by omega) (by omega))
    have m0 := hm a
    rw [c0, ← e] at m0
    nlinarith [hmid a le_rfl (by omega)]
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (climb_run hd hn hm hone hmid h)
  · right
    intro i hai
    induction i, hai using Nat.le_induction with
    | base => intro _; exact h
    | succ i hai ih =>
      intro hib
      have h1 := ih (by omega)
      have h3 : 3 ≤ k (i + 1) := by
        by_contra h3
        exact hv i hai (by omega) (by have := hmid (i + 1) (by omega) (by omega); omega)
      exact descent_step hd hn hm hone (hmid i hai (by omega)) h1 h3 (hmid (i + 2) (by omega) hib)

include hd hm hn hone in
/-- **A first-long sector climbs**: from a unit neighbour with first corner `≥ 5/2`, the second nonunit label exceeds
the first. -/
theorem long_climbs {j : ℕ} (h0 : k j = 1) (h1 : 2 ≤ k (j + 1)) (h2 : 2 ≤ k (j + 2))
    (hlong : 5 / 2 ≤ p (j + 1) - p j) : k (j + 1) < k (j + 2) := by
  rcases eq_or_lt_of_le h1 with e | h3
  · -- from label two the next nonunit label is five
    have c1 := far_one hone (i := j + 1) (by omega) h2
    have m1 := hm (j + 1)
    rw [c1, ← e] at m1
    have : (k (j + 2) - 1) * (k (j + 2) - 5) = 0 := by linear_combination m1
    rcases mul_eq_zero.1 this with h | h <;> omega
  · rw [run_start hd hn hm hone h0 (by omega) h2]
    have hB : (0 : ℝ) < k (j + 1) := by exact_mod_cast (show 0 < k (j + 1) by omega)
    rw [hd j, h0, Int.cast_one, one_mul, le_div_iff₀ hB] at hlong
    have : (5 * k (j + 1) : ℝ) ≤ 2 * c j := by linarith
    have : 5 * k (j + 1) ≤ 2 * c j := by exact_mod_cast this
    omega

include hc hd hm hn hone in
/-- **A short first side above two descends.** -/
theorem short_descends {j : ℕ} (h0 : k j = 1) (h1 : 3 ≤ k (j + 1)) (h2 : 2 ≤ k (j + 2))
    (hshort : p (j + 1) - p j ≤ 1 / 2) : k (j + 2) < k (j + 1) := by
  rw [run_start hd hn hm hone h0 h1 h2]
  have hB : (0 : ℝ) < k (j + 1) := by exact_mod_cast (show 0 < k (j + 1) by omega)
  rw [hd j, h0, Int.cast_one, one_mul, div_le_iff₀ hB] at hshort
  have : (2 * c j : ℝ) ≤ k (j + 1) := by linarith
  have : 2 * c j ≤ k (j + 1) := by exact_mod_cast this
  have := hc j
  omega

include hm hone in
/-- From label two the next nonunit label is five. -/
theorem two_five {i : ℕ} (h1 : k i = 2) (h2 : 2 ≤ k (i + 1)) : k (i + 1) = 5 := by
  have c1 := far_one hone (i := i) (by omega) h2
  have m1 := hm i
  rw [c1, h1] at m1
  have : (k (i + 1) - 1) * (k (i + 1) - 5) = 0 := by linear_combination m1
  rcases mul_eq_zero.1 this with h | h <;> omega

include hd hm hn hone in
/-- After `2, 5` comes `13`. -/
theorem five_thirteen {i : ℕ} (h1 : k i = 2) (h2 : k (i + 1) = 5) (h3 : 2 ≤ k (i + 2)) : k (i + 2) = 13 := by
  have := run_turn hd hn hm hone (by omega) (by omega) h3
  omega

end Runs

end Ladder

end IdealPrime
