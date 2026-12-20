import Lob.Net

/-- Per-corner indicator partition. Architect production, strict Lean checked 14 December. -/
theorem checkpoint_corner_partition (N : Net) (f : Fin N.V × Fin N.V × Fin N.V)
    (j : Fin 3) (w : Fin N.V)
    (h01 : f.1 ≠ f.2.1) (h12 : f.2.1 ≠ f.2.2) (h20 : f.2.2 ≠ f.1) :
    (if N.faceVertex f j = w then (1 : ℕ) else 0) +
      (if N.faceVertex f (j + 1) = w ∨ N.faceVertex f (j + 2) = w then 1 else 0) =
      if f.1 = w ∨ f.2.1 = w ∨ f.2.2 = w then 1 else 0 := by
  fin_cases j <;>
    simp only [Net.faceVertex, Fin.zero_eta, Fin.mk_one, Fin.reduceAdd, Fin.isValue] <;>
    by_cases hf1 : f.1 = w <;> by_cases hf21 : f.2.1 = w <;> by_cases hf22 : f.2.2 = w <;>
      simp_all
