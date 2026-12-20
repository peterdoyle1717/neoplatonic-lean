import FixedSep.Statement

/-! The order of cells in a long tetrahedral path with degree budget six. -/
namespace IdealPrime.Nonprime

variable {V : Type*} [DecidableEq V]

/-- A vertex whose path membership count is at most four cannot occur in a full
window of five cells. -/
theorem five_cell_exclusion (T : ℕ → Finset V) {n : ℕ}
    (hbudget : ∀ v, ((Finset.range (n+1)).filter fun j => v ∈ T j).card ≤ 4)
    {k : ℕ} (hk : k+4 ≤ n) (v : V) :
    ¬ ∀ t ≤ 4, v ∈ T (k+t) := by
  intro hv
  have hsub : Finset.Icc k (k+4) ⊆ (Finset.range (n+1)).filter (fun j => v ∈ T j) := by
    intro j hj
    obtain ⟨hkj, hjk⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by simpa only [Nat.add_sub_of_le hkj] using hv (j-k) (by omega)⟩
  have hle := (Finset.card_le_card hsub).trans (hbudget v)
  rw [Nat.card_Icc] at hle
  omega

private theorem interval_four (k : ℕ) : Finset.Icc k (k+3) = {k,k+1,k+2,k+3} := by
  ext i
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem four_drops_cover_cell (T : ℕ → Finset V) (drop born : ℕ → V) {n : ℕ}
    (hcard : ∀ k ≤ n, (T k).card = 4)
    (hmove : ∀ k < n, T (k+1) = insert (born k) ((T k).erase (drop k)))
    (hbudget : ∀ v, ((Finset.range (n+1)).filter fun j => v ∈ T j).card ≤ 4)
    {k : ℕ} (hk : k+4 ≤ n) :
    T k = {drop k, drop (k+1), drop (k+2), drop (k+3)} := by
  have heq : T k = (Finset.Icc k (k+3)).image drop := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      by_contra hnot
      apply five_cell_exclusion T hbudget hk v
      intro t ht
      induction t with
      | zero => simpa using hv
      | succ t ih =>
          have hne : v ≠ drop (k+t) := by
            intro he
            exact hnot (Finset.mem_image.mpr ⟨k+t, Finset.mem_Icc.mpr
              ⟨by omega, by omega⟩, he.symm⟩)
          rw [show k+t.succ = (k+t)+1 by omega, hmove (k+t) (by omega)]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, ih (by omega)⟩)
    · have hl := Finset.card_image_le (f := drop) (s := Finset.Icc k (k+3))
      rw [Nat.card_Icc] at hl
      rw [hcard k (by omega)]
      omega
  simpa only [interval_four, Finset.image_insert, Finset.image_singleton] using heq

theorem birth_is_fourth_later_drop (T : ℕ → Finset V) (drop born : ℕ → V) {n : ℕ}
    (hcard : ∀ k ≤ n, (T k).card = 4)
    (hmove : ∀ k < n, T (k+1) = insert (born k) ((T k).erase (drop k)))
    (hfresh : ∀ k < n, born k ∉ T k)
    (hbudget : ∀ v, ((Finset.range (n+1)).filter fun j => v ∈ T j).card ≤ 4)
    {k : ℕ} (hk : k+5 ≤ n) : born k = drop (k+4) := by
  have hbefore := four_drops_cover_cell T drop born hcard hmove hbudget (k := k) (by omega)
  have hafter := four_drops_cover_cell T drop born hcard hmove hbudget (k := k+1) (by omega)
  have hnew : born k ∈ T (k+1) := by rw [hmove k (by omega)]; simp
  have hf := hfresh k (by omega)
  rw [hbefore] at hf
  rw [hafter] at hnew
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.add_assoc] at hf hnew
  tauto

/-- Index the original vertices in drop order and append the births in order.
Every cell is then a four-term window, through the terminal cell. -/
theorem helical_order (T : ℕ → Finset V) (drop born : ℕ → V) {n : ℕ} (hn : 4 ≤ n)
    (hcard : ∀ k ≤ n, (T k).card = 4)
    (hmove : ∀ k < n, T (k+1) = insert (born k) ((T k).erase (drop k)))
    (hfresh : ∀ k < n, born k ∉ T k)
    (hbudget : ∀ v, ((Finset.range (n+1)).filter fun j => v ∈ T j).card ≤ 4) :
    let q := fun i : ℕ => if i < 4 then drop i else born (i-4)
    (∀ k < n, q k = drop k) ∧
    (∀ k, q (k+4) = born k) ∧
    ∀ k ≤ n, T k = {q k, q (k+1), q (k+2), q (k+3)} := by
  let q := fun i : ℕ => if i < 4 then drop i else born (i-4)
  have hdrop (k : ℕ) (hk : k < n) : q k = drop k := by
    by_cases hs : k < 4
    · simp [q, hs]
    · have he := birth_is_fourth_later_drop T drop born hcard hmove hfresh hbudget
        (k := k-4) (by omega)
      simpa [q, hs, Nat.sub_add_cancel (show 4 ≤ k by omega)] using he
  have hbirth (k : ℕ) : q (k+4) = born k := by simp [q, show ¬ k+4 < 4 by omega]
  refine ⟨hdrop, hbirth, ?_⟩
  change ∀ k ≤ n, T k = {q k, q (k+1), q (k+2), q (k+3)}
  intro k hk
  induction k with
  | zero =>
      simpa [q] using four_drops_cover_cell T drop born hcard hmove hbudget (k := 0) (by omega)
  | succ k ih =>
      have hh := ih (by omega)
      have hnext : q k ∉ ({q (k+1), q (k+2), q (k+3)} : Finset V) := by
        intro hm
        have he := Finset.insert_eq_of_mem hm
        have hc := hcard k (by omega)
        rw [hh, he] at hc
        have hs := Finset.card_insert_le (q (k+1)) ({q (k+2), q (k+3)} : Finset V)
        have ht := Finset.card_insert_le (q (k+2)) ({q (k+3)} : Finset V)
        simp only [Finset.card_singleton] at ht
        omega
      rw [hmove k (by omega), hh, ← hdrop k (by omega), ← hbirth k]
      simp only [Nat.add_assoc, Finset.erase_insert hnext]
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto

end IdealPrime.Nonprime
