import IdealPrime.Turning

/-!
# The physical angle in lambda lengths

Package R wiring (G1 `notes/g1-specs/2026-11-06-turning.md`, fix 4). The cosine of the interior angle at a corner of
a polygon is the law of cosines in its three corners (`cos_physAt`). In a cusp chart at `u`, with
`Q a b = −⟨a, b⟩` (`= λ_ab²`) and `‖z_a − z_b‖² = Q a b / (Q a u · Q b u)` (`CuspFrame.neg_mink_chart`), the corner
`z_v` between `z_w` and `z_w'` has
`cos = (Q v w · Q u w' + Q v w' · Q u w − Q w w' · Q u v) / (2 √(Q v w · Q v w' · Q u w · Q u w'))` (`cos_physAt_chart`),
symmetric under `u ↔ v` and `w ↔ w'`. So the physical angle at corner `v` of `Q_u` equals that at corner `u` of
`Q_v` (`physAt_eq_of_cos`): it is the dihedral angle of the edge `uv`.
-/

namespace IdealPrime

open Complex Finset FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn
open scoped Real

noncomputable section

/-- **Law of cosines at a corner.** -/
theorem cos_physAt {c : ℕ → ℂ} {j : ℕ} (h0 : pside c j ≠ 0) (h1 : pside c (j + 1) ≠ 0) :
    Real.cos (physAt c j) = (‖c j - c (j + 1)‖ ^ 2 + ‖c (j + 2) - c (j + 1)‖ ^ 2 - ‖c j - c (j + 2)‖ ^ 2) /
      (2 * ‖c j - c (j + 1)‖ * ‖c (j + 2) - c (j + 1)‖) := by
  have hr : pside c (j + 1) / pside c j ≠ 0 := div_ne_zero h1 h0
  simp only [physAt, turnAt, Real.cos_pi_sub, Complex.cos_arg hr, norm_div]
  have e0 : ‖c j - c (j + 1)‖ = ‖pside c j‖ := by rw [pside, norm_sub_rev]
  have e1 : ‖c (j + 2) - c (j + 1)‖ = ‖pside c (j + 1)‖ := by rw [pside]
  have hC : ‖c j - c (j + 2)‖ = ‖pside c j + pside c (j + 1)‖ := by
    rw [← norm_neg, show -(c j - c (j + 2)) = pside c j + pside c (j + 1) by simp only [pside]; ring]
  rw [e0, e1, hC]
  generalize pside c j = p0 at h0 ⊢
  generalize pside c (j + 1) = p1 at h1 ⊢
  have n0 : 0 < ‖p0‖ := norm_pos_iff.2 h0
  have n1 : 0 < ‖p1‖ := norm_pos_iff.2 h1
  have hre : (p1 / p0).re = (p1.re * p0.re + p1.im * p0.im) / ‖p0‖ ^ 2 := by
    rw [Complex.div_re, Complex.sq_norm]; ring
  have hsum : ‖p0 + p1‖ ^ 2 = ‖p0‖ ^ 2 + ‖p1‖ ^ 2 + 2 * (p0.re * p1.re + p0.im * p1.im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
  rw [hre, hsum]
  field_simp
  ring

variable {ℓ m e₁ e₂ : Fin 4 → ℝ}

/-- `‖z_a − z_b‖² = Q a b / (h a · h b)` in a cusp chart. -/
theorem chart_dist_sq (hF : CuspFrame ℓ m e₁ e₂) {a b : Fin 4 → ℝ} (ha0 : mink a a = 0) (hb0 : mink b b = 0)
    (ha : 0 < ht ℓ a) (hb : 0 < ht ℓ b) :
    ‖chart ℓ e₁ e₂ a - chart ℓ e₁ e₂ b‖ ^ 2 = -mink a b / (ht ℓ a * ht ℓ b) := by
  rw [hF.neg_mink_chart ha0 hb0 ha.ne' hb.ne']
  field_simp

/-- **The physical angle in lambda lengths.** In a cusp chart at `ℓ` (`= u`), at a corner `z_v` between `z_w` and
`z_w'` of a translated polygon. -/
theorem cos_physAt_chart (hF : CuspFrame ℓ m e₁ e₂) {c : ℕ → ℂ} {j : ℕ} {g : ℂ} {w v w' : Fin 4 → ℝ}
    (hw0 : mink w w = 0) (hv0 : mink v v = 0) (hw'0 : mink w' w' = 0)
    (hw : 0 < ht ℓ w) (hv : 0 < ht ℓ v) (hw' : 0 < ht ℓ w')
    (hc0 : c j = chart ℓ e₁ e₂ w - g) (hc1 : c (j + 1) = chart ℓ e₁ e₂ v - g)
    (hc2 : c (j + 2) = chart ℓ e₁ e₂ w' - g) (h0 : pside c j ≠ 0) (h1 : pside c (j + 1) ≠ 0) :
    Real.cos (physAt c j) = (-mink v w * ht ℓ w' + -mink v w' * ht ℓ w - -mink w w' * ht ℓ v) /
      (2 * √(-mink v w * -mink v w' * ht ℓ w * ht ℓ w')) := by
  rw [cos_physAt h0 h1, hc0, hc1, hc2, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    sub_sub_sub_cancel_right]
  set z := chart ℓ e₁ e₂
  have dA := chart_dist_sq hF hw0 hv0 hw hv
  have dB := chart_dist_sq hF hw'0 hv0 hw' hv
  have dC := chart_dist_sq hF hw0 hw'0 hw hw'
  have hA : 0 < ‖z w - z v‖ := by
    rw [show z w - z v = -(pside c j) by rw [pside, hc0, hc1]; ring, norm_neg]
    exact norm_pos_iff.2 h0
  have hB : 0 < ‖z w' - z v‖ := by
    rw [show z w' - z v = pside c (j + 1) by rw [pside, hc2, hc1]; ring]
    exact norm_pos_iff.2 h1
  have hQA : 0 < -mink w v := by
    have := mul_pos (mul_pos hw hv) (pow_pos hA 2)
    rw [dA] at this; field_simp at this; linarith
  have hQB : 0 < -mink w' v := by
    have := mul_pos (mul_pos hw' hv) (pow_pos hB 2)
    rw [dB] at this; field_simp at this; linarith
  -- `‖z w − z v‖ ‖z w' − z v‖ · h v h w h w' = √(Q v w Q v w' h w h w')`
  have hprod : ‖z w - z v‖ * ‖z w' - z v‖ * (ht ℓ v * ht ℓ w * ht ℓ w') =
      √(-mink v w * -mink v w' * ht ℓ w * ht ℓ w') := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by rw [mink_comm v w, mink_comm v w']; positivity)
      (by positivity)]
    have : (‖z w - z v‖ * ‖z w' - z v‖ * (ht ℓ v * ht ℓ w * ht ℓ w')) *
        (‖z w - z v‖ * ‖z w' - z v‖ * (ht ℓ v * ht ℓ w * ht ℓ w')) =
        ‖z w - z v‖ ^ 2 * ‖z w' - z v‖ ^ 2 * (ht ℓ v * ht ℓ w * ht ℓ w') ^ 2 := by ring
    rw [this, dA, dB, mink_comm v w, mink_comm v w']
    field_simp
  rw [← hprod, dA, dB, dC, mink_comm v w, mink_comm v w']
  field_simp

/-- Two interior angles in `(0, π]` with equal cosines are equal. -/
theorem physAt_eq_of_cos {c c' : ℕ → ℂ} {j j' : ℕ} (h : 0 < physAt c j ∧ physAt c j ≤ π)
    (h' : 0 < physAt c' j' ∧ physAt c' j' ≤ π) (hcos : Real.cos (physAt c j) = Real.cos (physAt c' j')) :
    physAt c j = physAt c' j' :=
  Real.injOn_cos ⟨h.1.le, h.2⟩ ⟨h'.1.le, h'.2⟩ hcos

/-- **Cross-chart symmetry.** The faces `(u, v, w)` and `(u, v, w')` meet along `uv`. The physical angle at the
corner `z_v` (between `z_w`, `z_w'`) of the polygon `c` in the chart at `u` equals that at the corner `z_u` (between
`z_w'`, `z_w`) of the polygon `c'` in the chart at `v`. -/
theorem phys_swap {u v w w' m e₁ e₂ m' f₁ f₂ : Fin 4 → ℝ} (hF : CuspFrame u m e₁ e₂) (hF' : CuspFrame v m' f₁ f₂)
    {c c' : ℕ → ℂ} {j j' : ℕ} {g g' : ℂ}
    (hu0 : mink u u = 0) (hv0 : mink v v = 0) (hw0 : mink w w = 0) (hw'0 : mink w' w' = 0)
    (huv : 0 < ht u v) (huw : 0 < ht u w) (huw' : 0 < ht u w')
    (hvu : 0 < ht v u) (hvw : 0 < ht v w) (hvw' : 0 < ht v w')
    (hc0 : c j = chart u e₁ e₂ w - g) (hc1 : c (j + 1) = chart u e₁ e₂ v - g)
    (hc2 : c (j + 2) = chart u e₁ e₂ w' - g) (h0 : pside c j ≠ 0) (h1 : pside c (j + 1) ≠ 0)
    (hc0' : c' j' = chart v f₁ f₂ w' - g') (hc1' : c' (j' + 1) = chart v f₁ f₂ u - g')
    (hc2' : c' (j' + 2) = chart v f₁ f₂ w - g') (h0' : pside c' j' ≠ 0) (h1' : pside c' (j' + 1) ≠ 0)
    (hm : 0 < physAt c j ∧ physAt c j ≤ π) (hm' : 0 < physAt c' j' ∧ physAt c' j' ≤ π) :
    physAt c j = physAt c' j' := by
  refine physAt_eq_of_cos hm hm' ?_
  rw [cos_physAt_chart hF hw0 hv0 hw'0 huw huv huw' hc0 hc1 hc2 h0 h1,
    cos_physAt_chart hF' hw'0 hu0 hw0 hvw' hvu hvw hc0' hc1' hc2' h0' h1']
  simp only [ht]
  rw [mink_comm u v, mink_comm w' w, mink_comm w u, mink_comm w' u, mink_comm w v, mink_comm w' v]
  congr 1
  · ring
  · congr 2; ring

end

end IdealPrime
