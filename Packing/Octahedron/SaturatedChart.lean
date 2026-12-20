import Packing.Octahedron.CompletionAlgebra
import Mathlib

/-!
# The saturated chart relations

For every rank-four completion with all `B_i ≠ 0` and `w := 2 - Σ δ_i²/B_i`,
the relations

`A_i L_i(w) = 2 σ_i`,   `B_i L_i(w) = 2 R_i(w)`   (all `i`)

hold on every stratum (lemma-spec C2c).  This file proves the algebraic
cores stratum by stratum from the completion equations of Sections 4 and 8:

* distinct sums: from the three chart equations (4.0c)–(4.0d) written with
  `u_i = 2/A_i`, i.e. `Σ u_i = 1`, `Σ s_i u_i = 0`,
  `Σ s_i²/A_i = 2 - Σ δ_i²/B_i`;
* the two-tie all-nonzero pattern (8.6e) and the two-tie two-zero pattern
  `A_2 (2w + S²) = 2(S-T)²`;
* the all-tie nonwall pattern `A = 0` and the all-tie wall pattern
  `A_0 = A_1 = 0`, `A_2 = a`, `w = -s²/2`.

`B_i L_i = 2 R_i` follows from `A_i L_i = 2 σ_i` and `2 L_i - σ_i = R_i` in
every case.  The relations are the closed bridge used for folded Gram limits
in E2: they pass to limits by continuity, and a limit violating them is not a
limit of selected completions.
-/

namespace Packing.Octahedron

noncomputable section

/-- `B_i L_i = 2 R_i` follows from `A_i L_i = 2 σ_i` with `B_i = 4 - A_i`. -/
theorem B_rel_of_A_rel0 (s0 s1 s2 A w : ℝ) (h : A * L0 s0 s1 s2 w = 2 * sigma0 s0 s1 s2) :
    (4 - A) * L0 s0 s1 s2 w = 2 * R0 s0 s1 s2 w := by
  have := two_L0_sub_sigma0 s0 s1 s2 w
  linear_combination (-1 : ℝ) * h + 2 * this

theorem B_rel_of_A_rel1 (s0 s1 s2 A w : ℝ) (h : A * L1 s0 s1 s2 w = 2 * sigma1 s0 s1 s2) :
    (4 - A) * L1 s0 s1 s2 w = 2 * R1 s0 s1 s2 w := by
  have := two_L1_sub_sigma1 s0 s1 s2 w
  linear_combination (-1 : ℝ) * h + 2 * this

theorem B_rel_of_A_rel2 (s0 s1 s2 A w : ℝ) (h : A * L2 s0 s1 s2 w = 2 * sigma2 s0 s1 s2) :
    (4 - A) * L2 s0 s1 s2 w = 2 * R2 s0 s1 s2 w := by
  have := two_L2_sub_sigma2 s0 s1 s2 w
  linear_combination (-1 : ℝ) * h + 2 * this

/-! ## Distinct sums: the chart equations force the saturated relations -/

/-- With `u_i = 2/A_i`: the two affine equations `Σ u_i = 1`, `Σ s_i u_i = 0`
and distinct sums force `u_i σ_i - π_i` to be one common value `2w'`. -/
theorem chart_common_value (s0 s1 s2 u0 u1 u2 : ℝ)
    (hsum : u0 + u1 + u2 = 1) (hs : s0 * u0 + s1 * u1 + s2 * u2 = 0) :
    u0 * sigma0 s0 s1 s2 - s1 * s2 = u1 * sigma1 s0 s1 s2 - s0 * s2 ∧
    u1 * sigma1 s0 s1 s2 - s0 * s2 = u2 * sigma2 s0 s1 s2 - s0 * s1 := by
  unfold sigma0 sigma1 sigma2
  constructor
  · linear_combination (s0 - s1) * hs - (s0 - s1) * s2 * hsum
  · linear_combination (s1 - s2) * hs - (s1 - s2) * s0 * hsum

/-- `Σ s_i² / σ_i = 1` and `Σ s_i² π_i / σ_i = 0` on distinct sums. -/
theorem sum_sq_div_sigma {s0 s1 s2 : ℝ} (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2) :
    s0 ^ 2 / sigma0 s0 s1 s2 + s1 ^ 2 / sigma1 s0 s1 s2 + s2 ^ 2 / sigma2 s0 s1 s2 = 1 := by
  have h01' : s0 - s1 ≠ 0 := sub_ne_zero.2 h01
  have h02' : s0 - s2 ≠ 0 := sub_ne_zero.2 h02
  have h12' : s1 - s2 ≠ 0 := sub_ne_zero.2 h12
  have h10' : s1 - s0 ≠ 0 := sub_ne_zero.2 h01.symm
  have h20' : s2 - s0 ≠ 0 := sub_ne_zero.2 h02.symm
  have h21' : s2 - s1 ≠ 0 := sub_ne_zero.2 h12.symm
  unfold sigma0 sigma1 sigma2
  field_simp
  ring

theorem sum_sq_pi_div_sigma {s0 s1 s2 : ℝ} (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2) :
    s0 ^ 2 * (s1 * s2) / sigma0 s0 s1 s2 + s1 ^ 2 * (s0 * s2) / sigma1 s0 s1 s2 +
      s2 ^ 2 * (s0 * s1) / sigma2 s0 s1 s2 = 0 := by
  have h01' : s0 - s1 ≠ 0 := sub_ne_zero.2 h01
  have h02' : s0 - s2 ≠ 0 := sub_ne_zero.2 h02
  have h12' : s1 - s2 ≠ 0 := sub_ne_zero.2 h12
  have h10' : s1 - s0 ≠ 0 := sub_ne_zero.2 h01.symm
  have h20' : s2 - s0 ≠ 0 := sub_ne_zero.2 h02.symm
  have h21' : s2 - s1 ≠ 0 := sub_ne_zero.2 h12.symm
  unfold sigma0 sigma1 sigma2
  field_simp
  ring

/-- Distinct sums: the three chart equations (4.0b), written with
`u_i = 2/A_i` and `w = 2 - Σ δ_i²/B_i`, force `A_i L_i(w) = 2 σ_i`. -/
theorem saturated_distinct (s0 s1 s2 d0 d1 d2 A0 A1 A2 : ℝ)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2)
    (hA0 : A0 ≠ 0) (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0)
    (_hB0 : 4 - A0 ≠ 0) (_hB1 : 4 - A1 ≠ 0) (_hB2 : 4 - A2 ≠ 0)
    (hsum : 2 / A0 + 2 / A1 + 2 / A2 = 1)
    (hs : s0 * (2 / A0) + s1 * (2 / A1) + s2 * (2 / A2) = 0)
    (hw : s0 ^ 2 / A0 + s1 ^ 2 / A1 + s2 ^ 2 / A2 =
      2 - (d0 ^ 2 / (4 - A0) + d1 ^ 2 / (4 - A1) + d2 ^ 2 / (4 - A2))) :
    A0 * L0 s0 s1 s2 (2 - (d0 ^ 2 / (4 - A0) + d1 ^ 2 / (4 - A1) + d2 ^ 2 / (4 - A2))) =
        2 * sigma0 s0 s1 s2 ∧
    A1 * L1 s0 s1 s2 (2 - (d0 ^ 2 / (4 - A0) + d1 ^ 2 / (4 - A1) + d2 ^ 2 / (4 - A2))) =
        2 * sigma1 s0 s1 s2 ∧
    A2 * L2 s0 s1 s2 (2 - (d0 ^ 2 / (4 - A0) + d1 ^ 2 / (4 - A1) + d2 ^ 2 / (4 - A2))) =
        2 * sigma2 s0 s1 s2 := by
  set w := 2 - (d0 ^ 2 / (4 - A0) + d1 ^ 2 / (4 - A1) + d2 ^ 2 / (4 - A2)) with hwdef
  obtain ⟨hc01, hc12⟩ := chart_common_value s0 s1 s2 (2 / A0) (2 / A1) (2 / A2) hsum hs
  set c := 2 / A0 * sigma0 s0 s1 s2 - s1 * s2 with hc
  have hc1 : 2 / A1 * sigma1 s0 s1 s2 = c + s0 * s2 := by linarith
  have hc2 : 2 / A2 * sigma2 s0 s1 s2 = c + s0 * s1 := by linarith
  have hc0 : 2 / A0 * sigma0 s0 s1 s2 = c + s1 * s2 := by rw [hc]; ring
  have hσ0 := sigma0_ne_zero h01 h02
  have hσ1 := sigma1_ne_zero h01 h12
  have hσ2 := sigma2_ne_zero h02 h12
  -- w = c/2 from the third equation and the divided-difference sums
  have hu0 : 2 / A0 = (c + s1 * s2) / sigma0 s0 s1 s2 := by
    rw [← hc0]; field_simp
  have hu1 : 2 / A1 = (c + s0 * s2) / sigma1 s0 s1 s2 := by
    rw [← hc1]; field_simp
  have hu2 : 2 / A2 = (c + s0 * s1) / sigma2 s0 s1 s2 := by
    rw [← hc2]; field_simp
  have hinv0 : 1 / A0 = (c + s1 * s2) / (2 * sigma0 s0 s1 s2) := by
    have : 1 / A0 = (2 / A0) / 2 := by field_simp
    rw [this, hu0]; field_simp
  have hinv1 : 1 / A1 = (c + s0 * s2) / (2 * sigma1 s0 s1 s2) := by
    have : 1 / A1 = (2 / A1) / 2 := by field_simp
    rw [this, hu1]; field_simp
  have hinv2 : 1 / A2 = (c + s0 * s1) / (2 * sigma2 s0 s1 s2) := by
    have : 1 / A2 = (2 / A2) / 2 := by field_simp
    rw [this, hu2]; field_simp
  have hS1 := sum_sq_div_sigma h01 h02 h12
  have hS2 := sum_sq_pi_div_sigma h01 h02 h12
  have hlhs : s0 ^ 2 / A0 + s1 ^ 2 / A1 + s2 ^ 2 / A2 = c / 2 := by
    have e0 : s0 ^ 2 / A0 = s0 ^ 2 * (1 / A0) := by ring
    have e1 : s1 ^ 2 / A1 = s1 ^ 2 * (1 / A1) := by ring
    have e2 : s2 ^ 2 / A2 = s2 ^ 2 * (1 / A2) := by ring
    rw [e0, e1, e2, hinv0, hinv1, hinv2]
    have : s0 ^ 2 * ((c + s1 * s2) / (2 * sigma0 s0 s1 s2)) +
        s1 ^ 2 * ((c + s0 * s2) / (2 * sigma1 s0 s1 s2)) +
        s2 ^ 2 * ((c + s0 * s1) / (2 * sigma2 s0 s1 s2)) =
        (c / 2) * (s0 ^ 2 / sigma0 s0 s1 s2 + s1 ^ 2 / sigma1 s0 s1 s2 + s2 ^ 2 / sigma2 s0 s1 s2) +
        (1 / 2) * (s0 ^ 2 * (s1 * s2) / sigma0 s0 s1 s2 + s1 ^ 2 * (s0 * s2) / sigma1 s0 s1 s2 +
          s2 ^ 2 * (s0 * s1) / sigma2 s0 s1 s2) := by
      field_simp
      ring
    rw [this, hS1, hS2]; ring
  have hwc : w = c / 2 := hw.symm.trans hlhs
  refine ⟨?_, ?_, ?_⟩
  · unfold L0; rw [hwc]
    have : A0 * (2 * (c / 2) + s1 * s2) = A0 * (2 / A0 * sigma0 s0 s1 s2) := by rw [hc0]; ring
    rw [this]; field_simp
  · unfold L1; rw [hwc]
    have : A1 * (2 * (c / 2) + s0 * s2) = A1 * (2 / A1 * sigma1 s0 s1 s2) := by rw [hc1]; ring
    rw [this]; field_simp
  · unfold L2; rw [hwc]
    have : A2 * (2 * (c / 2) + s0 * s1) = A2 * (2 / A2 * sigma2 s0 s1 s2) := by rw [hc2]; ring
    rw [this]; field_simp

/-! ## Tied strata -/

/-- Two-tie, all-nonzero pattern (8.6e) at `w = -ST/2`: `A_2 S = 2(S-T)`. -/
theorem saturated_two_tie_onchart (S T A0 A1 A2 : ℝ) (hA2 : A2 * S = 2 * (S - T)) :
    A0 * L0 S S T (-(S * T) / 2) = 2 * sigma0 S S T ∧
    A1 * L1 S S T (-(S * T) / 2) = 2 * sigma1 S S T ∧
    A2 * L2 S S T (-(S * T) / 2) = 2 * sigma2 S S T := by
  unfold L0 L1 L2 sigma0 sigma1 sigma2
  refine ⟨by ring, by ring, ?_⟩
  linear_combination (S - T) * hA2

/-- Two-tie, two-zero pattern: `A_0 = A_1 = 0` and `A_2 (2w + S²) = 2(S-T)²`. -/
theorem saturated_two_tie_phi (S T A2 w : ℝ) (hA2 : A2 * (2 * w + S ^ 2) = 2 * (S - T) ^ 2) :
    0 * L0 S S T w = 2 * sigma0 S S T ∧ 0 * L1 S S T w = 2 * sigma1 S S T ∧
    A2 * L2 S S T w = 2 * sigma2 S S T := by
  unfold L0 L1 L2 sigma0 sigma1 sigma2
  refine ⟨by ring, by ring, ?_⟩
  linear_combination hA2

/-- All-tie nonwall pattern `A = 0` (any `w`) and all-tie wall pattern
`A_0 = A_1 = 0`, `A_2 = a`, `w = -s²/2`. -/
theorem saturated_all_tie_nonwall (s w : ℝ) :
    0 * L0 s s s w = 2 * sigma0 s s s ∧ 0 * L1 s s s w = 2 * sigma1 s s s ∧
    0 * L2 s s s w = 2 * sigma2 s s s := by
  unfold L0 L1 L2 sigma0 sigma1 sigma2
  exact ⟨by ring, by ring, by ring⟩

theorem saturated_all_tie_wall (s a : ℝ) :
    0 * L0 s s s (-(s ^ 2) / 2) = 2 * sigma0 s s s ∧ 0 * L1 s s s (-(s ^ 2) / 2) = 2 * sigma1 s s s ∧
    a * L2 s s s (-(s ^ 2) / 2) = 2 * sigma2 s s s := by
  unfold L0 L1 L2 sigma0 sigma1 sigma2
  exact ⟨by ring, by ring, by ring⟩

/-! ## Fixtures -/

/-- The distinct fixture satisfies both relations for all three pairs. -/
example : (1/5 : ℝ) * L0 3 4 5 0 = 2 * sigma0 3 4 5 ∧ (-2/15 : ℝ) * L1 3 4 5 0 = 2 * sigma1 3 4 5 ∧
    (1/3 : ℝ) * L2 3 4 5 0 = 2 * sigma2 3 4 5 := by
  norm_num [L0, L1, L2, sigma0, sigma1, sigma2]

example : (19/5 : ℝ) * L0 3 4 5 0 = 2 * R0 3 4 5 0 ∧ (62/15 : ℝ) * L1 3 4 5 0 = 2 * R1 3 4 5 0 ∧
    (11/3 : ℝ) * L2 3 4 5 0 = 2 * R2 3 4 5 0 := by
  norm_num [L0, L1, L2, R0, R1, R2, wWall0, wWall1, wWall2, eTwo]

/-- The on-chart collision fixture `s=(11,11,3)`, `A=(-384/443, 384/371, 16/11)`,
`w=-33/2`. -/
example : (-384/443 : ℝ) * L0 11 11 3 (-33/2) = 2 * sigma0 11 11 3 ∧
    (384/371 : ℝ) * L1 11 11 3 (-33/2) = 2 * sigma1 11 11 3 ∧
    (16/11 : ℝ) * L2 11 11 3 (-33/2) = 2 * sigma2 11 11 3 := by
  norm_num [L0, L1, L2, sigma0, sigma1, sigma2]

/-- The recorded counterexample `s=(6,6,3)`, `δ=0`, `A=(4,1,19/96)` has `B_0 = 0`,
and no common `w` satisfies the relations: pair 1 forces `w = -9`, while at
`w = -9` the pair-2 relation fails.  It is therefore not a limit of selected
completions. -/
example : (4 : ℝ) - 4 = 0 := by norm_num

example (w : ℝ) (h : (1 : ℝ) * L1 6 6 3 w = 2 * sigma1 6 6 3) : w = -9 := by
  unfold L1 sigma1 at h; linarith

example : (19/96 : ℝ) * L2 6 6 3 (-9) ≠ 2 * sigma2 6 6 3 := by
  norm_num [L2, sigma2]

end

end Packing.Octahedron
