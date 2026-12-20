import IdealPrime.NonprimeTetPath

/-! Exact common conical faces for the five short tetrahedral paths. -/
namespace IdealPrime.Nonprime

private def shortLabel (r : Fin 5) (j : Fin 4) : ℕ := shortLastLabels r j

private def realColumn (r : Fin 5) (j : Fin 4) (i : Fin 4) : ℝ :=
  shortLastCell r j i

private def shortForm (r : Fin 5) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i, (shortSeparator r i : ℝ) * x i

private theorem shortForm_sum (r : Fin 5) (b : Fin 4 → ℝ) :
    shortForm r (∑ j, b j • realColumn r j) =
      ∑ j, b j * shortForm r (realColumn r j) := by
  simp only [shortForm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem shortForm_column (r : Fin 5) (j : Fin 4) :
    shortForm r (realColumn r j) =
      (↑(dotProduct (shortSeparator r) (shortLastCell r j) : ℤ) : ℝ) := by
  simp [shortForm, realColumn, dotProduct]

private theorem shortLabel_injective (r : Fin 5) : Function.Injective (shortLabel r) := by
  revert r
  decide

private theorem realColumn_shared (r : Fin 5) (j i : Fin 4) (h : shortLabel r j < 4) :
    realColumn r j i = if shortLabel r j = (i : ℕ) then 1 else 0 := by
  have hcol : ∀ (r : Fin 5) (j i : Fin 4), shortLabel r j < 4 →
      shortLastCell r j i = if shortLabel r j = (i : ℕ) then 1 else 0 := by decide
  unfold realColumn
  rw [hcol r j i h]
  split <;> norm_num

private theorem short_sum_apply (r : Fin 5) (b : Fin 4 → ℝ) (i : Fin 4)
    (hb : ∀ j, ¬ shortLabel r j < 4 → b j = 0) :
    (∑ j, b j • realColumn r j) i =
      ∑ j, if shortLabel r j = (i : ℕ) then b j else 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : shortLabel r j < 4
  · rw [realColumn_shared r j i h]
    split <;> simp
  · simp [hb j h]

private theorem short_sum_at_label (r : Fin 5) (b : Fin 4 → ℝ) (i j : Fin 4)
    (hb : ∀ j, ¬ shortLabel r j < 4 → b j = 0) (h : shortLabel r j = (i : ℕ)) :
    (∑ j, b j • realColumn r j) i = b j := by
  rw [short_sum_apply r b i hb, Fintype.sum_eq_single j]
  · simp [h]
  · intro k hkj
    exact if_neg fun hki => hkj (shortLabel_injective r (hki.trans h.symm))

/-- The first and last cones meet exactly on the basis rays with shared labels. -/
theorem short_cone_intersection (r : Fin 5) (a b : Fin 4 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    a = (∑ j : Fin 4, b j • fun i : Fin 4 => (shortLastCell r j i : ℝ)) ↔
      (∀ i : Fin 4, (¬ ∃ j : Fin 4, (shortLastLabels r j : ℕ) = (i : ℕ)) → a i = 0) ∧
      ∀ j : Fin 4, b j = if h : (shortLastLabels r j : ℕ) < 4
        then a ⟨(shortLastLabels r j : ℕ), h⟩ else 0 := by
  change a = (∑ j, b j • realColumn r j) ↔
    (∀ i : Fin 4, (¬ ∃ j : Fin 4, shortLabel r j = (i : ℕ)) → a i = 0) ∧
    ∀ j : Fin 4, b j = if h : shortLabel r j < 4 then a ⟨shortLabel r j, h⟩ else 0
  constructor
  · intro he
    have heval := congrArg (shortForm r) he
    rw [shortForm_sum] at heval
    have hap (i : Fin 4) : 0 ≤ (shortSeparator r i : ℝ) * a i :=
      mul_nonneg (by exact_mod_cast (short_first_signs r i).1) (ha i)
    have hbq (j : Fin 4) : b j * shortForm r (realColumn r j) ≤ 0 := by
      rw [shortForm_column]
      exact mul_nonpos_of_nonneg_of_nonpos (hb j) (by exact_mod_cast (short_last_signs r j).1)
    have haz : shortForm r a = 0 := by
      apply le_antisymm
      · rw [heval]
        exact Finset.sum_nonpos fun j _ => hbq j
      · exact Finset.sum_nonneg fun i _ => hap i
    have hbz : (∑ j, -(b j * shortForm r (realColumn r j))) = 0 := by
      rw [Finset.sum_neg_distrib, ← heval, haz, neg_zero]
    have hbu (j : Fin 4) (hj : ¬ shortLabel r j < 4) : b j = 0 := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => neg_nonneg.mpr (hbq j)).mp
        hbz j (Finset.mem_univ j)
      have hn : shortForm r (realColumn r j) ≠ 0 := by
        rw [shortForm_column]
        exact_mod_cast mt (short_last_signs r j).2.mp hj
      exact (mul_eq_zero.mp (neg_eq_zero.mp hz)).resolve_right hn
    refine ⟨?_, ?_⟩
    · intro i hi
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hap i).mp haz i (Finset.mem_univ i)
      have hn : (shortSeparator r i : ℝ) ≠ 0 := by
        exact_mod_cast mt (short_first_signs r i).2.mp hi
      exact (mul_eq_zero.mp hz).resolve_left hn
    · intro j
      split
      next h =>
        have hcoord := congrFun he (⟨shortLabel r j, h⟩ : Fin 4)
        exact (hcoord.trans (short_sum_at_label r b _ j hbu rfl)).symm
      next h => exact hbu j h
  · rintro ⟨has, hbs⟩
    have hbu (j : Fin 4) (h : ¬ shortLabel r j < 4) : b j = 0 :=
      (hbs j).trans (dif_neg h)
    funext i
    by_cases h : ∃ j : Fin 4, shortLabel r j = (i : ℕ)
    · obtain ⟨j, hj⟩ := h
      rw [short_sum_at_label r b i j hbu hj, hbs j]
      have hlt : shortLabel r j < 4 := by rw [hj]; exact i.isLt
      rw [dif_pos hlt]
      exact congrArg a (Fin.ext hj.symm)
    · rw [has i h, short_sum_apply r b i hbu]
      symm
      apply Finset.sum_eq_zero
      intro j _
      exact if_neg fun hj => h ⟨j, hj⟩

end IdealPrime.Nonprime
