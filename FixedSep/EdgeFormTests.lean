import FixedSep.EdgeForm
/-!
# The edge form of (U5) and the star hypotheses of the seam lemma (C4c part 3a): controls

The exact model `μ E` has (U5)'s representation with `Λ = 0` and `δ = 0`. For the period
`c = (101, 0)`, of length `101 ≥ 32π`, its triangles in the strip coordinate are therefore positively
oriented with exactly the model's angles, in every sector of every star (positive control). For
`c = (1, 0)`, of length `1 < 32π`, the same model's first chord from `0` vanishes, so its triangle in
the sector `0` at `0` is degenerate (negative control: `32π ≤ ℓ` is needed). For `c = (101, 0)`,
`G(z) = e^{2πiz}` has the representation with `‖Λ‖ ≤ 7` on both edges of that sector, and its first
chord vanishes too (negative control: a bound on `δ` is needed).
-/

set_option autoImplicit false

namespace FixedSep.EdgeFormTests

noncomputable section

open FixedSep Complex Seam FixedSep.EdgeForm
open scoped Real

/-- The exact model `μ E` has (U5)'s representation with `Λ = 0`, on every set. -/
theorem cylRep_model {ℓ : ℝ} (hℓ0 : 0 < ℓ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (lam₀ : ℂ) (s : Set ℂ) :
    CylRep (fun z => cylMu ℓ ε lam₀ * cylE ℓ ε z) (fun _ => 0) lam₀ ℓ ε 0 s := by
  intro z _
  have hε0 := intSign_ne_zero hε
  have hℓc : (ℓ : ℂ) ≠ 0 := ofReal_ne_zero.2 hℓ0.ne'
  have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have h := (hasDerivAt_cylE ℓ ε z).const_mul (cylMu ℓ ε lam₀)
  refine ⟨h.differentiableAt, ?_, by simp⟩
  rw [h.deriv, add_zero, Complex.exp_add]
  unfold cylE cylMu
  field_simp

theorem ell_101 : ellOf 101 0 = 101 := by
  simp [ellOf, latPt]

theorem ell_one : ellOf 1 0 = 1 := by
  simp [ellOf, latPt]

theorem hℓ_101 : 32 * π ≤ ellOf 101 0 := by
  rw [ell_101]; have := Real.pi_lt_d2; linarith

theorem stripPt_101 (v : ℤ × ℤ) : stripPt (101, 0) 0 v = latPt v.1 v.2 := by
  simp [stripPt, latPt]

/-- **Positive control.** For `c = (101, 0)`, `ε = 1` and every `λ₀`, `z₀`, the exact model read in
the strip coordinate has, in every sector of every star, a positively oriented triangle whose angle is
the model's. -/
theorem seam_star_model (lam₀ z₀ : ℂ) (v : ℤ × ℤ) (k : Fin 6) :
    Ccw (fun u => cylMu (ellOf 101 0) 1 lam₀ * cylE (ellOf 101 0) 1 (stripPt (101, 0) z₀ u)) v k ∧
      chordAngle (fun u => cylMu (ellOf 101 0) 1 lam₀ * cylE (ellOf 101 0) 1 (stripPt (101, 0) z₀ u))
          (sector v k).1 (sector v k).2 =
        chordAngle (devX (expE 101 0 1) (ω * expE 101 0 1)) (sector v k).1 (sector v k).2 := by
  have h := seam_star_of_cyl (G := fun z => cylMu (ellOf 101 0) 1 lam₀ * cylE (ellOf 101 0) 1 z)
    (Λ := fun _ => 0) (lam₀ := lam₀) (z₀ := z₀) (ε := 1) (Or.inl rfl) hℓ_101 (δ := 0) (by norm_num)
    v k (fun j _ => cylRep_model (by rw [ell_101]; norm_num) (Or.inl rfl) lam₀ _)
  push_cast at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [mul_zero] at h2
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)

/-- **Negative control: `32π ≤ ℓ` is needed.** For `c = (1, 0)` (`ℓ = 1`) the exact model has the
representation with `δ = 0` on every set, but its first chord from `0` vanishes, so its triangle in
the sector `0` at `0` is not positively oriented. -/
theorem seam_star_needs_hℓ :
    ellOf 1 0 < 32 * π ∧
      (∀ s : Set ℂ,
        CylRep (fun z => cylMu (ellOf 1 0) 1 0 * cylE (ellOf 1 0) 1 z) (fun _ => 0) 0 (ellOf 1 0) 1 0 s) ∧
      ¬ Ccw (fun u => cylMu (ellOf 1 0) 1 0 * cylE (ellOf 1 0) 1 (stripPt (1, 0) 0 u)) 0 0 := by
  refine ⟨?_, fun s => cylRep_model (by rw [ell_one]; norm_num) (Or.inl rfl) 0 s, ?_⟩
  · rw [ell_one]; have := Real.pi_gt_three; linarith
  · have h0 : stripPt (1, 0) 0 ((0 : ℤ × ℤ) + ustep 0) = 1 := by simp [stripPt, latPt, ustep]
    have h00 : stripPt (1, 0) 0 (0 : ℤ × ℤ) = 0 := by simp [stripPt, latPt]
    have hE : cylE (ellOf 1 0) 1 1 = cylE (ellOf 1 0) 1 0 := by
      rw [ell_one]; simp [cylE]
    unfold Ccw
    simp only [h0, h00, hE, sub_self, div_zero, Complex.zero_im, lt_self_iff_false,
      not_false_eq_true]

/-- **Negative control: a bound on `δ` is needed.** For `c = (101, 0)` (so `32π ≤ ℓ`), `ε = 1` and
`λ₀ = log 2πi`, the map `G(z) = e^{2πiz}` has (U5)'s representation with `Λ(z) = (200/101)πiz`, of
norm at most `7` on both edges of the sector `0` at `0` in the strip coordinate; but its first chord
from `0` vanishes, so its triangle there is not positively oriented. -/
theorem seam_star_needs_hδ :
    32 * π ≤ ellOf 101 0 ∧
      (∀ j : Fin 6, (j = 0 ∨ j = 0 + 1) →
        CylRep (fun z => cexp (2 * π * I * z)) (fun z => 200 * π * I * z / 101)
          (Complex.log (2 * π * I)) (ellOf 101 0) 1 7
          (segment ℝ (stripPt (101, 0) 0 0) (stripPt (101, 0) 0 (0 + ustep j)))) ∧
      ¬ Ccw (fun u => cexp (2 * π * I * stripPt (101, 0) 0 u)) 0 0 := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d2
  have h2πI : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hπ.ne')) I_ne_zero
  refine ⟨hℓ_101, fun j _ => ?_, ?_⟩
  · have hsub : segment ℝ (stripPt (101, 0) 0 0) (stripPt (101, 0) 0 (0 + ustep j)) ⊆
        Metric.closedBall 0 1 := by
      refine (convex_closedBall 0 1).segment_subset ?_ ?_
      · rw [stripPt_101]; simp [latPt]
      · rw [stripPt_101, mem_closedBall_zero_iff, zero_add, norm_latPt_ustep]
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 (hsub hz)
    have hd := ((hasDerivAt_id z).const_mul (2 * π * I)).cexp
    simp only [id, mul_one] at hd
    refine ⟨hd.differentiableAt, ?_, ?_⟩
    · rw [hd.deriv, ell_101]
      have e : Complex.log (2 * π * I) + 2 * π * I * ((1 : ℤ) : ℂ) * z / ((101 : ℝ) : ℂ) +
          200 * π * I * z / 101 = Complex.log (2 * π * I) + 2 * π * I * z := by
        push_cast; ring
      rw [e, Complex.exp_add, Complex.exp_log h2πI, mul_comm]
    · rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hπ]
      norm_num
      nlinarith [norm_nonneg z]
  · have h0 : stripPt (101, 0) 0 ((0 : ℤ × ℤ) + ustep 0) = 1 := by
      rw [stripPt_101]; simp [latPt, ustep]
    have h00 : stripPt (101, 0) 0 (0 : ℤ × ℤ) = 0 := by
      rw [stripPt_101]; simp [latPt]
    unfold Ccw
    simp only [h0, h00, mul_one, mul_zero, Complex.exp_zero, Complex.exp_two_pi_mul_I, sub_self,
      div_zero, Complex.zero_im, lt_self_iff_false, not_false_eq_true]

end

end FixedSep.EdgeFormTests
