import IdealPrime.Runs

/-!
# Monotone runs in the fan at a vertex

Second proof, the row picture (notes/idealprime/second-proof-plan.md, Refinements 2026-11-06). `Runs.lean` leaves one
turn open, a valley at label 2: spokes `ell i, v, ell (i+2)` with `λ(x, v) = 2` between nonunit labels. Then both
far labels are 1 and both neighbours have label 5, so in the fan at `v` the spoke `x` sits between two unit spokes with
corners `5/2, 5/2`, which `no_five` excludes (`no_two_valley`). Hence every run of nonunit spokes is strictly monotone
(`fan_run`).
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn Finset

noncomputable section

section Net

variable {N : Net} {R : RivinWitness N}

/-- Positive integers with equal squares are equal. -/
theorem int_eq_of_sq {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (h : ((a : ℤ) : ℝ) ^ 2 = ((b : ℤ) : ℝ) ^ 2) : a = b := by
  have h' : a ^ 2 = b ^ 2 := by exact_mod_cast h
  have : (a - b) * (a + b) = 0 := by linear_combination h'
  rcases mul_eq_zero.1 this with e | e <;> omega

/-- The near label of face `j` of the fan at `x`: `λ(x, ell j)² = −⟨x, ell j⟩`. -/
theorem near_sq (F₀ : TFace R) (j : ℕ) :
    ((tlam R (fseq F₀ j).t (fseq F₀ j).i : ℤ) : ℝ) ^ 2 = -mink (R.vec F₀.labs.1) (R.vec (ell F₀ j)) := by
  rw [← neg_mink_tlam R (fseq F₀ j).mem]
  have := fseq_labs F₀ j
  simp only [TFace.labs] at this
  rw [this]; rfl

/-- The far label of face `j` of the fan at `x`: `λ(ell j, ell (j+1))² = −⟨ell j, ell (j+1)⟩`. -/
theorem far_sq (F₀ : TFace R) (j : ℕ) :
    ((tlam R (fseq F₀ j).t ((fseq F₀ j).i + 1) : ℤ) : ℝ) ^ 2 =
      -mink (R.vec (ell F₀ j)) (R.vec (ell F₀ (j + 1))) := by
  rw [← neg_mink_tlam R (fseq F₀ j).mem, rot3_iter_succ]
  have := fseq_labs F₀ j
  simp only [TFace.labs] at this
  rw [this]; rfl

/-- The fan at the far spoke `v = ell (i+1)`, started at face `i + 1` turned to `v`: its spokes begin
`ell (i+2), x, ell i`. -/
theorem fan_at_spoke (F₀ : TFace R) (i : ℕ) :
    let H := (fseq F₀ (i + 1)).rot
    H.labs.1 = ell F₀ (i + 1) ∧ ell H 0 = ell F₀ (i + 2) ∧ ell H 1 = F₀.labs.1 ∧ ell H 2 = ell F₀ i := by
  intro H
  have hl : H.labs = (ell F₀ (i + 1), ell F₀ (i + 2), F₀.labs.1) := by
    simp only [H, TFace.labs_rot, fseq_labs]; rfl
  have h0 : (fseq H 0).labs = H.labs := rfl
  have e0 := fseq_labs H 0
  rw [h0, hl] at e0
  simp only [Prod.mk.injEq] at e0
  obtain ⟨ex, e0, e1⟩ := e0
  refine ⟨by rw [hl], e0.symm, e1.symm, ?_⟩
  have G := ((fseq F₀ i).rot.rot).arc_mem
  rw [TFace.labs_rot, TFace.labs_rot, fseq_labs] at G
  simp only [rot3] at G
  have e1' : ell H 1 = F₀.labs.1 := e1.symm
  rw [ell_succ, e1', show H.labs.1 = ell F₀ (i + 1) by rw [hl]]
  exact linkNext_eq_of_mem R.closed G

/-- **No valley at two**: in the fan at `x`, a spoke of label 2 between two nonunit spokes is impossible (the fan at
the label-2 spoke would carry two corners `5/2` after a unit spoke). -/
theorem no_two_valley (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 1 / 2 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {i : ℕ}
    (h0 : 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i) (h1 : tlam R (fseq F₀ (i + 1)).t (fseq F₀ (i + 1)).i = 2)
    (h2 : 2 ≤ tlam R (fseq F₀ (i + 2)).t (fseq F₀ (i + 2)).i) : False := by
  obtain ⟨hk, hc, hd, hn, hu, hm, hone⟩ := fan_ladder hN hP hL hM hE hmin hq hq1 F₀ hXY
  simp only at hk hc hd hn hu hm hone
  -- the labels about `v`
  have c0 := Ladder.far_one hone h0 (by omega)
  have c1 := Ladder.far_one hone (i := i + 1) (by omega) h2
  have k0 : tlam R (fseq F₀ i).t (fseq F₀ i).i = 5 := by
    have m := hm i
    rw [c0, h1] at m
    have : (tlam R (fseq F₀ i).t (fseq F₀ i).i - 1) * (tlam R (fseq F₀ i).t (fseq F₀ i).i - 5) = 0 := by
      linear_combination m
    rcases mul_eq_zero.1 this with e | e <;> omega
  have k2 : tlam R (fseq F₀ (i + 2)).t (fseq F₀ (i + 2)).i = 5 := by
    have m := hm (i + 1)
    rw [c1, h1] at m
    have : (tlam R (fseq F₀ (i + 2)).t (fseq F₀ (i + 2)).i - 1) *
        (tlam R (fseq F₀ (i + 2)).t (fseq F₀ (i + 2)).i - 5) = 0 := by linear_combination m
    rcases mul_eq_zero.1 this with e | e <;> omega
  -- the fan at `v`
  obtain ⟨hv, e0, e1, e2⟩ := fan_at_spoke F₀ i
  set H := (fseq F₀ (i + 1)).rot
  obtain ⟨Y₁, hY, hb0, hb1⟩ := exists_aligned H
  obtain ⟨-, -, hd', -, -, -, -⟩ := fan_ladder hN hP hL hM hE hmin hq hq1 H hY
  simp only at hd'
  have pos := fun j => tlam_pos R (fseq H j).mem (fseq H j).i
  have pos' := fun j => tlam_pos R (fseq H j).mem ((fseq H j).i + 1)
  have posF := fun j => tlam_pos R (fseq F₀ j).mem (fseq F₀ j).i
  have posF' := fun j => tlam_pos R (fseq F₀ j).mem ((fseq F₀ j).i + 1)
  have n0 : tlam R (fseq H 0).t (fseq H 0).i = 1 := by
    refine int_eq_of_sq (pos 0) one_pos ?_
    have fa := far_sq F₀ (i + 1)
    rw [show i + 1 + 1 = i + 2 from rfl] at fa
    rw [near_sq, hv, e0, ← fa, c1]
  have n1 : tlam R (fseq H 1).t (fseq H 1).i = 2 := by
    refine int_eq_of_sq (pos 1) two_pos ?_
    rw [near_sq, hv, e1, mink_comm, ← near_sq F₀ (i + 1), h1]
  have n2 : tlam R (fseq H 2).t (fseq H 2).i = 1 := by
    refine int_eq_of_sq (pos 2) one_pos ?_
    rw [near_sq, hv, e2, mink_comm, ← far_sq F₀ i, c0]
  have f0 : tlam R (fseq H 0).t ((fseq H 0).i + 1) = 5 := by
    refine int_eq_of_sq (pos' 0) (by norm_num) ?_
    rw [far_sq H 0, e0, show ell H (0 + 1) = F₀.labs.1 from e1, mink_comm, ← near_sq F₀ (i + 2), k2]
  have f1 : tlam R (fseq H 1).t ((fseq H 1).i + 1) = 5 := by
    refine int_eq_of_sq (pos' 1) (by norm_num) ?_
    rw [far_sq H 1, e1, show ell H (1 + 1) = ell F₀ i from e2, ← near_sq F₀ i, k0]
  have d0 := hd' 0
  have d1 := hd' 1
  rw [n0, n1, f0] at d0
  rw [n1, n2, f1] at d1
  exact no_five hN hP hL hM hmin (by linarith) H hY hb0 hb1 (j := 0) n0 (by norm_num at d0 ⊢; linarith)
    (by norm_num at d1 ⊢; linarith)

/-- **Runs are monotone**: in the fan at `x`, labels along a run of nonunit spokes are strictly increasing or strictly
decreasing. -/
theorem fan_run (hN : N.ClosedOriented) (hP : PolyhedronFaces R.T R.vec) (hL : ∀ v, N.linkCycleB v = true)
    (hM : N.maxDeg ≤ 6) (hE : N.eulerB = true) {q : ℝ} (hmin : ∀ u v, u ≠ v → q ≤ -mink (R.vec u) (R.vec v))
    (hq : 1 / 2 < q) (hq1 : q < 1) (F₀ : TFace R) {Y₀ : Z2} (hXY : det2 F₀.pts.1 Y₀ = 1) {a b : ℕ} (hab : a < b)
    (hmid : ∀ i, a ≤ i → i ≤ b → 2 ≤ tlam R (fseq F₀ i).t (fseq F₀ i).i) :
    (∀ i, a ≤ i → i + 1 ≤ b →
        tlam R (fseq F₀ i).t (fseq F₀ i).i < tlam R (fseq F₀ (i + 1)).t (fseq F₀ (i + 1)).i) ∨
      (∀ i, a ≤ i → i + 1 ≤ b →
        tlam R (fseq F₀ (i + 1)).t (fseq F₀ (i + 1)).i < tlam R (fseq F₀ i).t (fseq F₀ i).i) := by
  obtain ⟨hk, hc, hd, hn, hu, hm, hone⟩ := fan_ladder hN hP hL hM hE hmin hq hq1 F₀ hXY
  exact Ladder.run_dir hd hn hm hone hab hmid fun i hai hib h =>
    no_two_valley hN hP hL hM hE hmin hq hq1 F₀ hXY (i := i) (hmid i hai (by omega)) h (hmid (i + 2) (by omega) hib)

end Net

end

end IdealPrime
