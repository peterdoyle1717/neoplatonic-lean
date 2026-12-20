import FixedSep.Statement

/-! A rational separating form for all helical tetrahedral paths. -/
namespace IdealPrime.Nonprime

theorem helix_scalar_tail (h : ℕ → ℝ)
    (h0 : h 0 = 8) (h1 : h 1 = 4) (h2 : h 2 = 2) (h3 : h 3 = 1)
    (hstep : ∀ j, h (j+4) = -h j + h (j+1) + h (j+2) + h (j+3)) :
    ∀ m, 4 ≤ m → h m < 0 := by
  have h4 : h 4 = -1 := by
    have hs := hstep 0
    norm_num at hs
    linarith
  have h5 : h 5 = -2 := by
    have hs := hstep 1
    norm_num at hs
    linarith
  have h6 : h 6 = -4 := by
    have hs := hstep 2
    norm_num at hs
    linarith
  have h7 : h 7 = -8 := by
    have hs := hstep 3
    norm_num at hs
    linarith
  have window (k : ℕ) :
      h (k+4) < 0 ∧ h (k+5) ≤ h (k+4) ∧ h (k+6) ≤ h (k+5) ∧ h (k+7) ≤ h (k+6) := by
    induction k with
    | zero => norm_num [h4,h5,h6,h7]
    | succ k ih =>
        obtain ⟨hn,h54,h65,h76⟩ := ih
        have h8 := hstep (k+4)
        simp only [Nat.add_assoc] at h8
        have h87 : h (k+8) ≤ h (k+7) := by linarith
        simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using
          (show h (k+5) < 0 ∧ h (k+6) ≤ h (k+5) ∧ h (k+7) ≤ h (k+6) ∧
            h (k+8) ≤ h (k+7) from ⟨lt_of_le_of_lt h54 hn,h65,h76,h87⟩)
  intro m hm
  simpa only [Nat.sub_add_cancel hm] using (window (m-4)).1

/-- The separating form in the initial tetrahedron's coefficient basis. -/
def helicalForm : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := 8*x 0 + 4*x 1 + 2*x 2 + x 3
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' r x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem helix_form_initial (i : Fin 4) :
    helicalForm (Pi.single i 1) = (![8,4,2,1] : Fin 4 → ℝ) i := by
  fin_cases i <;> simp [helicalForm, Fin.ext_iff]

/-- Closed conical cells at distance at least four cannot have equal nonzero
positive-scale combinations. No coefficient besides their sum needs to be positive. -/
theorem helix_separates_closed_cells
    (p : ℕ → Fin 4 → ℝ)
    (hbase : ∀ i : Fin 4, p i = Pi.single i 1)
    (hstep : ∀ j, p (j+4) = -p j + p (j+1) + p (j+2) + p (j+3))
    {m : ℕ} (hm : 4 ≤ m) (a b : Fin 4 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (has : 0 < ∑ i, a i) :
    (∑ i : Fin 4, a i • p i) ≠ ∑ i : Fin 4, b i • p (m+i) := by
  let h : ℕ → ℝ := fun n => helicalForm (p n)
  have hi (i : Fin 4) : h i = (![8,4,2,1] : Fin 4 → ℝ) i := by
    rw [show h i = helicalForm (p i) from rfl,hbase,helix_form_initial]
  have hr (j : ℕ) : h (j+4) = -h j + h (j+1) + h (j+2) + h (j+3) := by
    dsimp only [h]
    rw [hstep]
    simp only [map_add,map_neg]
  have ht := helix_scalar_tail h (hi 0) (hi 1) (hi 2) (hi 3) hr
  have hpos : 0 < ∑ i : Fin 4, a i * h i := by
    have hle (i : Fin 4) : a i ≤ a i * h i := by
      have hi' : 1 ≤ h i := by rw [hi]; fin_cases i <;> norm_num
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hi' (ha i)
    exact lt_of_lt_of_le has (Finset.sum_le_sum fun i _ => hle i)
  have hneg : ∑ i : Fin 4, b i * h (m+i) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hb i) (ht _ (by omega)).le
  intro he
  have hf := congrArg helicalForm he
  simp only [map_sum,map_smul,smul_eq_mul] at hf
  change (∑ i : Fin 4, a i * h i) = ∑ i : Fin 4, b i * h (m+i) at hf
  linarith

end IdealPrime.Nonprime
