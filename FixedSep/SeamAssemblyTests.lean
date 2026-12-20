import FixedSep.SeamAssembly

/-!
# The seam lemmas assembled (C4c, the seam assembly): controls

The exact exponential `E` of the period `(5000, 0)` as the map `Z`, with `θ = 0` and Lemma P's
`(A, B)`, meets every hypothesis of `seam_lemmas_two_sided`, and `0` is a near seam vertex (positive
control: the hypotheses are satisfiable and the seam is nonempty), and for every `c` with `‖c‖ ≥ 4644`
and `ε = ±1` Lemma P's `(A, B)` meets the pair hypotheses of `seam_lemmas_placed` (positive control).
For `c = (1, 0)` and `T = −1` the
vertex `0` is on both seams when `Tf = 2`, one less than the gap `T + 2 offsBound c = 3`, and on the
near seam only when `Tf = 3` (negative control: the gap of `not_isSeam_far_of_isSeam_near` is sharp).
With `Tf = 30`, the star of `(0, 5)` is all two-sided deep and the star of `(0, 20)` is not, so both
alternatives of `refDefect2_off_seams` occur; at `(0, 20)` the one-sided defect is `P`'s chord excess
and the two-sided one is `Z`'s (negative control: `refDefect2_eq_near` needs a seam vertex). The
curvature term of `seam_bound_le` exceeds `7290/ℓ²` at every `ℓ > 0` (negative control: its constant
`7300` is within 0.14% of sharp).
-/

set_option autoImplicit false

namespace FixedSep.SeamAssemblyTests

noncomputable section

open FixedSep Complex Seam FixedSep.SeamBand FixedSep.SeamAssembly
open scoped Real

theorem ellOf_5000_0 : ellOf 5000 0 = 5000 := by
  simp [ellOf, latPt]

/-- **Positive control.** The exact exponential of the period `(5000, 0)` as `Z`, with `θ = 0`,
Lemma P's `(A, B)`, `T = 0` and `Tf = 2 offsBound (5000, 0)`, meets every hypothesis of
`seam_lemmas_two_sided`; `(0, 0)` is a near seam vertex, so its conclusions hold on a nonempty seam. -/
theorem seam_lemmas_model :
    ∃ A B : ℂ, IsSeam (5000, 0) 0 (0, 0) ∧
      |refDefect2 (devX (expE 5000 0 1) (ω * expE 5000 0 1)) (devX A B) (5000, 0) 0
          (2 * offsBound (5000, 0)) (0, 0)| ≤ 6 * (0 + 160 / (3 * √3) * kappaOf 5000 0 ^ 2) ∧
      ∀ (N : ℕ) (j : ℤ), 1 ≤ N → (N : ℝ) ≤ 4 * ellOf 5000 0 →
        (seamNext (5000, 0) 0)^[N] (0, 0) = (0, 0) + j • (5000, 0) →
        ∑ i ∈ Finset.range N, refDefect2 (devX (expE 5000 0 1) (ω * expE 5000 0 1)) (devX A B)
          (5000, 0) 0 (2 * offsBound (5000, 0)) ((seamNext (5000, 0) 0)^[i] (0, 0)) = 0 := by
  have hπ := Real.pi_pos
  have hℓ : (4644 : ℝ) ≤ ellOf 5000 0 := by rw [ellOf_5000_0]; norm_num
  have hℓ32 : 32 * π ≤ ellOf 5000 0 := by linarith [Real.pi_lt_d2]
  have hℓ8 : 8 * π ≤ ellOf 5000 0 := by linarith
  have hℓ0 : 0 < ellOf 5000 0 := by linarith
  have hε : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  obtain ⟨A, B, hcl, hM, -, hc, -⟩ := lemmaP (mc := 5000) (nc := 0) hε hℓ8
  have hκ0 : 0 < kappaOf 5000 0 := div_pos (by positivity) hℓ0
  have hκ : kappaOf 5000 0 ≤ 1 / 16 := by
    rw [kappaOf, div_le_iff₀ hℓ0]; linarith [Real.pi_lt_d2]
  have hAE : ‖expE 5000 0 1‖ = kappaOf 5000 0 := norm_expE hε
  have hZ : ∀ v, devX (expE 5000 0 1) (ω * expE 5000 0 1) (v + (5000, 0)) =
      devX (expE 5000 0 1) (ω * expE 5000 0 1) v :=
    devX_add_period _ _ (exp_closing_eq_one hε (expE_closing hℓ0))
  have hccw : ∀ v k, Ccw (devX (expE 5000 0 1) (ω * expE 5000 0 1)) v k :=
    ccw_devX hκ0 hκ hAE (by simp only [sub_self, norm_zero, add_zero]; exact pow_nonneg hκ0.le 3)
  have hsm : 24 * ellOf 5000 0 * (0 + 160 / (3 * √3) * kappaOf 5000 0 ^ 2) < 2 * π := by
    have h := hsmall_seam (mc := 5000) (nc := 0) hℓ
    have hd : 0 ≤ seamDelta (ellOf 5000 0) := by unfold seamDelta; positivity
    have h24 : 0 < 24 * ellOf 5000 0 := by positivity
    nlinarith
  have hs : IsSeam (5000, 0) 0 (0, 0) := by
    refine ⟨⟨0, ?_⟩, ⟨3, ?_⟩⟩ <;> simp [Deep, fH_sector, offs, cH]
  obtain ⟨n1, -, n3, -⟩ := seam_lemmas_two_sided (mc := 5000) (nc := 0) hε hℓ32 hcl hM hc
    (T := 0) (Tf := 2 * offsBound (5000, 0)) (by omega) hZ (θ := 0)
    (fun v _ k _ => hccw v k) (fun v _ k _ => by simp) (fun v _ k _ => hccw v k)
    (fun v _ k _ => by simp) hsm
  exact ⟨A, B, hs, n1 _ hs, n3 _ hs⟩

/-- **Positive control: the pair hypotheses of `seam_lemmas_placed` are met.** For every `c` with
`‖latZ c‖ ≥ 4644` and every integer `ε = ±1`, Lemma P's `(A, B)` satisfies them. -/
theorem placed_pair_exists (c : ℤ × ℤ) (hℓ : 4644 ≤ ‖LatChart.latZ c‖) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) :
    ∃ A B : ℂ, (c.1 : ℂ) * A + c.2 * B = 2 * π * I * ((ε : ℝ) : ℂ) ∧ ModulusEq A B ∧
      ‖A - expE c.1 c.2 ε‖ + ‖B - ω * expE c.1 c.2 ε‖ ≤ kappaOf c.1 c.2 ^ 3 := by
  have hε' : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by
    rcases hε with rfl | rfl <;> norm_num
  have hell : ellOf c.1 c.2 = ‖LatChart.latZ c‖ := rfl
  have hℓ8 : 8 * π ≤ ellOf c.1 c.2 := by rw [hell]; linarith [Real.pi_lt_d2]
  obtain ⟨A, B, hcl, hM, -, hc, -⟩ := lemmaP hε' hℓ8
  exact ⟨A, B, hcl, hM, hc⟩

theorem offsBound_1_0 : offsBound (1, 0) = 2 := by
  norm_num [offsBound]

/-- **Negative control: the gap is sharp.** For `c = (1, 0)` and `T = −1`, the vertex `0` is on the
near seam and, for `Tf = 2 = T + 2 offsBound c − 1`, on the far seam too; for `Tf = 3` it is not on
the far seam (`not_isSeam_far_of_isSeam_near`). -/
theorem seams_meet_below_gap :
    offsBound (1, 0) = 2 ∧ IsSeam (1, 0) (-1) (0, 0) ∧ IsSeam (-1, -0) (1 - 2) (0, 0) ∧
      ¬IsSeam (-1, -0) (1 - 3) (0, 0) := by
  have hs : IsSeam (1, 0) (-1) (0, 0) := by
    refine ⟨⟨0, ?_⟩, ⟨4, ?_⟩⟩ <;> simp [Deep, fH_sector, offs, cH]
  refine ⟨offsBound_1_0, hs, ?_,
    not_isSeam_far_of_isSeam_near (by rw [offsBound_1_0]; norm_num) hs⟩
  refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩ <;> simp [Deep, fH_sector, offs, cH]

/-- **Positive control: both alternatives off the seams occur.** For `c = (1, 0)`, `T = −1` and
`Tf = 30`, every face of the star of `(0, 5)` is two-sided deep, so the defect there is `P`'s chord
excess. -/
theorem refDefect2_between_seams (Z P : ℤ × ℤ → ℂ) :
    refDefect2 Z P (1, 0) (-1) 30 (0, 5) = chordExcess P (0, 5) := by
  unfold refDefect2 chordExcess
  rw [starSum_eq_sum_sector]
  refine congrArg (· - 2 * π) (Finset.sum_congr rfl fun k _ => if_pos ?_)
  have h := offs_bounds (1, 0) k
  rw [offsBound_1_0] at h
  rw [Deep2, fH_sector]
  norm_num [cH]
  omega

/-- No face of the star of `(0, 20)` is two-sided deep (for `c = (1, 0)`, `T = −1`, `Tf = 30`), so
the defect there is `Z`'s chord excess. -/
theorem refDefect2_beyond_far_seam (Z P : ℤ × ℤ → ℂ) :
    refDefect2 Z P (1, 0) (-1) 30 (0, 20) = chordExcess Z (0, 20) := by
  unfold refDefect2 chordExcess
  rw [starSum_eq_sum_sector]
  refine congrArg (· - 2 * π) (Finset.sum_congr rfl fun k _ => if_neg ?_)
  have h := offs_bounds (1, 0) k
  rw [offsBound_1_0] at h
  rw [Deep2, fH_sector]
  norm_num [cH]
  omega

/-- **Negative control: off the seams the one-sided and two-sided defects differ.** At `(0, 20)`
every face is one-sided deep for `T = −1`, so the one-sided defect is `P`'s chord excess, while the
two-sided one is `Z`'s (`refDefect2_beyond_far_seam`). -/
theorem refDefect_beyond_far_seam (Z P : ℤ × ℤ → ℂ) :
    refDefect Z P (1, 0) (-1) (0, 20) = chordExcess P (0, 20) := by
  unfold refDefect chordExcess
  rw [starSum_eq_sum_sector]
  refine congrArg (· - 2 * π) (Finset.sum_congr rfl fun k _ => if_pos ?_)
  have h := offs_bounds (1, 0) k
  rw [offsBound_1_0] at h
  rw [Deep, fH_sector]
  norm_num [cH]
  omega

/-- **Negative control: the constant of `seam_bound_le`.** The curvature term alone exceeds
`7290/ℓ²` at every `ℓ > 0` (`(1280/√3) π² > 7293`), so `7300` cannot be lowered to `7290`. -/
theorem seam_bound_curv_gt (ℓ : ℝ) (hℓ : 0 < ℓ) :
    7290 / ℓ ^ 2 < 6 * (160 / (3 * √3) * (2 * π / ℓ) ^ 2) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have hs3 : √3 < 1.7321 := by
    rw [show (1.7321 : ℝ) = √(1.7321 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hπ := Real.pi_gt_d4
  have hπ2 : (3.1415 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  rw [show 6 * (160 / (3 * √3) * (2 * π / ℓ) ^ 2) = (1280 * π ^ 2 / √3) / ℓ ^ 2 by
    field_simp; ring]
  gcongr
  rw [lt_div_iff₀ h3]
  nlinarith

end

end FixedSep.SeamAssemblyTests
