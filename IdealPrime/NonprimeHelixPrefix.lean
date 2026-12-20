import IdealPrime.NonprimeHelix

/-! The helical separating signs only need recurrence along the actual finite path. -/
namespace IdealPrime.Nonprime

private noncomputable def universalScalar (m : ℕ) : ℝ :=
  if h : m < 4 then ![8,4,2,1] (⟨m,h⟩ : Fin 4)
  else -universalScalar (m-4) + universalScalar (m-3) +
    universalScalar (m-2) + universalScalar (m-1)
termination_by m
decreasing_by all_goals omega

private theorem universalScalar_step (j : ℕ) :
    universalScalar (j+4) = -universalScalar j + universalScalar (j+1) +
      universalScalar (j+2) + universalScalar (j+3) := by
  conv_lhs => rw [universalScalar]
  rw [dif_neg (show ¬ j+4 < 4 by omega)]
  congr 2

theorem helix_scalar_tail_bounded (h : ℕ → ℝ) {n : ℕ}
    (h0 : h 0 = 8) (h1 : h 1 = 4) (h2 : h 2 = 2) (h3 : h 3 = 1)
    (hstep : ∀ j < n, h (j+4) = -h j + h (j+1) + h (j+2) + h (j+3))
    {m : ℕ} (hm : 4 ≤ m) (hmn : m < n+4) : h m < 0 := by
  have s0 : universalScalar 0 = 8 := by rw [universalScalar]; norm_num
  have s1 : universalScalar 1 = 4 := by rw [universalScalar]; norm_num
  have s2 : universalScalar 2 = 2 := by rw [universalScalar]; norm_num
  have s3 : universalScalar 3 = 1 := by rw [universalScalar]; norm_num
  have agree (k : ℕ) : k < n+4 → h k = universalScalar k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hsmall : k < 4
      · interval_cases k
        · exact h0.trans s0.symm
        · exact h1.trans s1.symm
        · exact h2.trans s2.symm
        · exact h3.trans s3.symm
      · obtain ⟨j,rfl⟩ : ∃ j, k = j+4 := ⟨k-4,(Nat.sub_add_cancel (by omega)).symm⟩
        rw [hstep j (by omega),universalScalar_step,
          ih j (by omega) (by omega),ih (j+1) (by omega) (by omega),
          ih (j+2) (by omega) (by omega),ih (j+3) (by omega) (by omega)]
  rw [agree m hmn]
  exact helix_scalar_tail universalScalar s0 s1 s2 s3 universalScalar_step m hm

end IdealPrime.Nonprime
