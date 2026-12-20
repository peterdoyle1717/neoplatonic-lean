import IdealPrime.NonprimeLongPath

/-! Short tetrahedral paths in the ordered labels of their first cell. -/
namespace IdealPrime.Nonprime

variable {V : Type*} [DecidableEq V]

theorem short_path_labels (C : ℕ → Finset V) (drop born : ℕ → V)
    {n : ℕ} (hn : 1 ≤ n) (hcard : (C 0).card = 4)
    (hd : ∀ k < n, drop k ∈ C k) (hfresh : ∀ k < n, born k ∉ C k)
    (hm : ∀ k < n, C (k+1) = insert (born k) ((C k).erase (drop k)))
    (hback : ∀ k, k+1 < n → born k ≠ drop (k+1))
    (hinterval : ∀ i j k, i ≤ j → j ≤ k → k ≤ n →
      ∀ v ∈ C i, v ∈ C k → v ∈ C j) :
    ∃ b c d,
      (C 0 = {drop 0,b,c,d}) ∧
      drop 0 ≠ b ∧ drop 0 ≠ c ∧ drop 0 ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (C 1 = {b,c,d,born 0}) ∧
      (2 ≤ n → drop 1 = b ∧ C 2 = {c,d,born 0,born 1}) ∧
      (3 ≤ n → drop 2 = c ∨ drop 2 = d ∨ drop 2 = born 0) ∧
      ∀ j < n, ∀ i ≤ j, born j ∉ C i := by
  have h0 : 0 < n := by omega
  let A := (C 0).erase (drop 0)
  have hA : A.card = 3 := by
    rw [show A = _ from rfl,Finset.card_erase_of_mem (hd 0 h0),hcard]
  have hb' : ∃ b ∈ A, 2 ≤ n → drop 1 = b := by
    by_cases hn₂ : 2 ≤ n
    · have h := hd 1 (by omega)
      rw [show C 1 = _ from hm 0 h0] at h
      exact ⟨drop 1,(Finset.mem_insert.mp h).resolve_left (fun he => hback 0 (by omega) he.symm),
        fun _ => rfl⟩
    · obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
      exact ⟨b,hb,fun hh => (hn₂ hh).elim⟩
  obtain ⟨b,hb,hdb⟩ := hb'
  have hbc₂ : (A.erase b).card = 2 := by rw [Finset.card_erase_of_mem hb,hA]
  obtain ⟨c,d,hcd,hcdset⟩ := Finset.card_eq_two.mp hbc₂
  have hAset : A = {b,c,d} := by rw [← hcdset,Finset.insert_erase hb]
  have hleft : C 0 = {drop 0,b,c,d} := by rw [← hAset,Finset.insert_erase (hd 0 h0)]
  have hcb : c ∈ A.erase b := by rw [hcdset]; simp
  have hdb' : d ∈ A.erase b := by rw [hcdset]; simp
  have hb₀ : drop 0 ≠ b := (Finset.mem_erase.mp hb).1.symm
  have hc₀ : drop 0 ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hcb).2).1.symm
  have hd₀ : drop 0 ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp hdb').2).1.symm
  have hbc : b ≠ c := (Finset.mem_erase.mp hcb).1.symm
  have hbd : b ≠ d := (Finset.mem_erase.mp hdb').1.symm
  have hC1 : C 1 = {b,c,d,born 0} := by
    rw [show C 1 = insert (born 0) A from hm 0 h0,hAset]
    ext v
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hbirth (j : ℕ) (hj : j < n) : born j ∈ C (j+1) := by rw [hm j hj]; simp
  have hprior (j : ℕ) (hj : j < n) (i : ℕ) (hi : i ≤ j) : born j ∉ C i :=
    fun h => hfresh j hj (hinterval i j (j+1) hi (by omega) (by omega) _ h (hbirth j hj))
  have hC2 (hn₂ : 2 ≤ n) : C 2 = {c,d,born 0,born 1} := by
    have heb : born 0 ≠ b := fun he => hprior 0 h0 0 le_rfl (by rw [hleft,he]; simp)
    rw [show C 2 = _ from hm 1 (by omega),hdb hn₂,hC1]
    ext v
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  refine ⟨b,c,d,hleft,hb₀,hc₀,hd₀,hbc,hbd,hcd,hC1,
    fun h => ⟨hdb h,hC2 h⟩,?_,hprior⟩
  intro hn₃
  have h := hd 2 (by omega)
  rw [hC2 (by omega)] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  exact h.elim Or.inl (fun h' => h'.elim (fun he => Or.inr (Or.inl he))
    (fun h'' => Or.inr (Or.inr (h''.resolve_right (fun he => hback 1 (by omega) he.symm)))))

end IdealPrime.Nonprime
