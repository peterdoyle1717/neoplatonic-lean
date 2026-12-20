import IdealPrime.HeadPoly

/-!
# The physical angle in lambda lengths

G1 `notes/g1-specs/2026-11-06-physl.md`. The physical angle at the corner `v` of the cusp at `u`, between the corners
`w` and `w'`, as a function of the four vertices: the right side of `cos_physAt_chart` under `arccos`. It agrees with
the interior angle of any chart polygon (`physAt_eq_physL`) and is symmetric under `u ↔ v`, `w ↔ w'` (`physL_swap`),
so the angle at the end of one head's cap is the angle at the tail of the next.
-/

namespace IdealPrime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn
open scoped Real

noncomputable section

/-- The physical angle at the corner `v` of the cusp at `u`, between the corners `w` and `w'`. -/
def physL (u v w w' : Fin 4 → ℝ) : ℝ :=
  Real.arccos ((-mink v w * ht u w' + -mink v w' * ht u w - -mink w w' * ht u v) /
    (2 * √(-mink v w * -mink v w' * ht u w * ht u w')))

/-- **The polygon's interior angle is `physL`.** -/
theorem physAt_eq_physL {ℓ m e₁ e₂ : Fin 4 → ℝ} (hF : CuspFrame ℓ m e₁ e₂) {c : ℕ → ℂ} {j : ℕ} {g : ℂ}
    {w v w' : Fin 4 → ℝ} (hw0 : mink w w = 0) (hv0 : mink v v = 0) (hw'0 : mink w' w' = 0)
    (hw : 0 < ht ℓ w) (hv : 0 < ht ℓ v) (hw' : 0 < ht ℓ w')
    (hc0 : c j = chart ℓ e₁ e₂ w - g) (hc1 : c (j + 1) = chart ℓ e₁ e₂ v - g)
    (hc2 : c (j + 2) = chart ℓ e₁ e₂ w' - g) (h0 : pside c j ≠ 0) (h1 : pside c (j + 1) ≠ 0)
    (hm : 0 < physAt c j ∧ physAt c j ≤ π) : physAt c j = physL ℓ v w w' := by
  rw [physL, ← cos_physAt_chart hF hw0 hv0 hw'0 hw hv hw' hc0 hc1 hc2 h0 h1, Real.arccos_cos hm.1.le hm.2]

/-- **Cross-chart symmetry of `physL`.** -/
theorem physL_swap (u v w w' : Fin 4 → ℝ) : physL u v w w' = physL v u w' w := by
  simp only [physL, ht]
  rw [mink_comm u v, mink_comm w' w, mink_comm w u, mink_comm w' u, mink_comm w v, mink_comm w' v]
  congr 1
  congr 1
  · ring
  · congr 2; ring

theorem physL_comm (u v w w' : Fin 4 → ℝ) : physL u v w w' = physL u v w' w := by
  simp only [physL]
  rw [mink_comm w' w]
  congr 1
  congr 1
  · ring
  · congr 2; ring

theorem physL_mem (u v w w' : Fin 4 → ℝ) : 0 ≤ physL u v w w' ∧ physL u v w w' ≤ π :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

end

end IdealPrime
