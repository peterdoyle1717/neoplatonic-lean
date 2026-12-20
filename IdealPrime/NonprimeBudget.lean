import FixedSep.Statement

/-! Degree arithmetic at triangular seams in a prime block decomposition. -/
namespace IdealPrime.Nonprime

theorem seam_neighbor_card {V : Type*} [DecidableEq V] (left right joined : Finset V)
    {a b : V} (hab : a ≠ b) (hu : joined = left ∪ right) (hi : left ∩ right = {a,b}) :
    joined.card + 2 = left.card + right.card := by
  have h := Finset.card_union_add_card_inter left right
  rw [← hu, hi] at h
  simpa [hab] using h

theorem degree_fold (degrees : List ℕ) (start : ℕ) :
    degrees.foldl (fun total d => total + (d - 2)) start =
      start + (degrees.map fun d => d - 2).sum := by
  induction degrees generalizing start with
  | nil => simp
  | cons d rest ih => simp [ih, Nat.add_assoc]

theorem length_le_degree_excess (degrees : List ℕ)
    (hmin : ∀ d ∈ degrees, 3 ≤ d) :
    degrees.length ≤ (degrees.map fun d => d - 2).sum := by
  induction degrees with
  | nil => simp
  | cons d rest ih =>
      have hd := hmin d (by simp)
      have hr := ih (fun t ht => hmin t (List.mem_cons_of_mem d ht))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

theorem incident_blocks_le_four (degrees : List ℕ)
    (hmin : ∀ d ∈ degrees, 3 ≤ d)
    (hbudget : degrees.foldl (fun total d => total + (d - 2)) 2 ≤ 6) :
    degrees.length ≤ 4 := by
  rw [degree_fold] at hbudget
  have hlen := length_le_degree_excess degrees hmin
  omega

theorem two_non_tetrahedral_degrees {a b : ℕ} (rest : List ℕ)
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hr : ∀ d ∈ rest, 3 ≤ d)
    (hbudget : 2 + (a-2) + (b-2) + (rest.map fun d => d-2).sum ≤ 6) :
    a = 4 ∧ b = 4 ∧ rest = [] := by
  have hl := length_le_degree_excess rest hr
  refine ⟨by omega, by omega, List.length_eq_zero_iff.1 ?_⟩
  omega

theorem core_two_tetrahedra_degree {a : ℕ} (rest : List ℕ)
    (ha : 4 ≤ a) (hr : ∀ d ∈ rest, 3 ≤ d)
    (hbudget : 2 + (a-2) + 1 + 1 + (rest.map fun d => d-2).sum ≤ 6) :
    a = 4 ∧ rest = [] := by
  have hl := length_le_degree_excess rest hr
  exact ⟨by omega, List.length_eq_zero_iff.1 (by omega)⟩

theorem tetrahedron_blocks_second_core {a b : ℕ}
    (ha : 4 ≤ a) (hb : 4 ≤ b) : 6 < 2 + (a-2) + 1 + (b-2) := by omega

theorem saturated_degree_rules_out_join {total d : ℕ}
    (ht : 6 ≤ total) (hd : 3 ≤ d) : 6 < total + (d-2) := by omega

end IdealPrime.Nonprime
