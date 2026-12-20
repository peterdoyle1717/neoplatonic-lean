import FixedSep.Seam

/-! # Controls for the seam lemma -/

namespace FixedSep.SeamTests

noncomputable section

open FixedSep FixedSep.Seam Complex
open scoped Real

theorem ellOf_5000 : ellOf 5000 0 = 5000 := by
  simp [ellOf, latPt]

theorem ell_5000_ge : 32 * π ≤ ellOf 5000 0 := by
  rw [ellOf_5000]; linarith [Real.pi_lt_d2]

/-- The smallness condition of `seam_lemma` holds at `ℓ = 5000` with `θ = 0`. -/
theorem hsmall_5000 :
    24 * ellOf 5000 0 * (0 + 160 / (3 * √3) * kappaOf 5000 0 ^ 2) < 2 * π := by
  have hπ := Real.pi_pos
  have hπ' := Real.pi_lt_d2
  have hs3 : (173 / 100 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs0 : 0 < √3 := by positivity
  rw [kappaOf, ellOf_5000, zero_add,
    show (24 : ℝ) * 5000 * (160 / (3 * √3) * (2 * π / 5000) ^ 2) = 128 / 125 * π ^ 2 / √3 by
      field_simp; ring,
    div_lt_iff₀ hs0]
  nlinarith [mul_pos hπ (by linarith : (0 : ℝ) < 2 * √3 - 128 / 125 * π)]

/-- A seam vertex: at threshold `0` the origin has deep and shallow faces for `c = (5000, 0)`. -/
theorem isSeam_origin : IsSeam (5000, 0) 0 (0, 0) := by
  refine ⟨⟨0, ?_⟩, ⟨3, ?_⟩⟩ <;> simp [Deep, fH_sector, offs, cH]

/-- The model `E` satisfies the hypotheses of `seam_lemma` with `θ = 0` at the holonomy
`c = (5000, 0)`: for Lemma P's `(A, B)`, the reference defect of `E` against `P` sums to zero along
every seam cycle (the proof's measured check with `E` in place of `Z`, as a theorem). -/
theorem seam_control_exp : ∃ A B : ℂ, ∀ T : ℤ, ∀ v, IsSeam (5000, 0) T v →
    ∃ N : ℕ, ∃ j : ℤ, 1 ≤ N ∧ (N : ℝ) ≤ 4 * ellOf 5000 0 ∧ 0 < j ∧
      (seamNext (5000, 0) T)^[N] v = v + j • (5000, 0) ∧
      ∑ i ∈ Finset.range N, refDefect (devX (expE 5000 0 1) (ω * expE 5000 0 1)) (devX A B)
        (5000, 0) T ((seamNext (5000, 0) T)^[i] v) = 0 := by
  have hℓ := ell_5000_ge
  have hℓ0 : 0 < ellOf 5000 0 := by rw [ellOf_5000]; norm_num
  have hε : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  obtain ⟨A, B, hcl, hM, -, hc, -⟩ :=
    lemmaP hε (by linarith [Real.pi_pos] : 8 * π ≤ ellOf 5000 0)
  refine ⟨A, B, fun T v hv => ?_⟩
  have hκ0 : 0 < kappaOf 5000 0 := div_pos (by positivity) hℓ0
  have hκ : kappaOf 5000 0 ≤ 1 / 16 := by rw [kappaOf, div_le_iff₀ hℓ0]; linarith
  have hEper : ∀ w, devX (expE 5000 0 1) (ω * expE 5000 0 1) (w + (5000, 0)) =
      devX (expE 5000 0 1) (ω * expE 5000 0 1) w :=
    devX_add_period _ _ (exp_closing_eq_one hε (expE_closing hℓ0))
  have h0 : ‖expE 5000 0 1 - expE 5000 0 1‖ + ‖ω * expE 5000 0 1 - ω * expE 5000 0 1‖ ≤
      kappaOf 5000 0 ^ 3 := by
    rw [sub_self, sub_self, norm_zero, add_zero]; exact pow_nonneg hκ0.le 3
  have hS := seam_lemma hε hℓ hcl hM hc T hEper (θ := 0)
    (fun w _ k _ => ccw_devX hκ0 hκ (norm_expE hε) h0 w k)
    (fun w _ k _ => by rw [sub_self, abs_zero]) hsmall_5000
  obtain ⟨N, j, h1, h2, h3, h4⟩ := hS.2.1 v hv
  exact ⟨N, j, h1, h2, h3, h4, hS.2.2 v hv N j h1 h2 h4⟩

/-- Not vacuous: an actual seam cycle through the origin, with zero total reference defect. -/
theorem seam_control_origin : ∃ A B : ℂ, ∃ N : ℕ, ∃ j : ℤ, 1 ≤ N ∧ 0 < j ∧
    (seamNext (5000, 0) 0)^[N] (0, 0) = (0, 0) + j • (5000, 0) ∧
    ∑ i ∈ Finset.range N, refDefect (devX (expE 5000 0 1) (ω * expE 5000 0 1)) (devX A B)
      (5000, 0) 0 ((seamNext (5000, 0) 0)^[i] (0, 0)) = 0 := by
  obtain ⟨A, B, h⟩ := seam_control_exp
  obtain ⟨N, j, h1, -, h3, h4, h5⟩ := h 0 (0, 0) isSeam_origin
  exact ⟨A, B, N, j, h1, h3, h4, h5⟩

/-- The orientation hypothesis of `triAngle_eq_arg` is needed: for the clockwise pair `1, -i` the
unsigned angle is `π/2` and `arg (-i / 1) = -π/2`. -/
theorem triAngle_ne_arg_clockwise :
    triAngle ‖(1 : ℂ) - -I‖ ‖-I‖ ‖(1 : ℂ)‖ ≠ arg (-I / 1) := by
  have h2 : ‖(1 : ℂ) - -I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
  have e : triAngle ‖(1 : ℂ) - -I‖ ‖-I‖ ‖(1 : ℂ)‖ = π / 2 := by
    rw [triAngle, h2]; simp; norm_num
  rw [e, div_one, Complex.arg_neg_I]
  linarith [Real.pi_pos]

/-- The far seam's deep faces: for `c = (5000, 0)` and far threshold `1`, the face `upFace 0 0`
(`fH = 5000`) is not deep and `upFace 0 (-1)` (`fH = -10000`) is. -/
theorem deep_far_example :
    ¬Deep (-(5000 : ℤ), -(0 : ℤ)) (1 - 1) (upFace 0 0) ∧
      Deep (-(5000 : ℤ), -(0 : ℤ)) (1 - 1) (upFace 0 (-1)) := by
  rw [deep_neg_iff (5000, 0) 1, deep_neg_iff (5000, 0) 1]
  simp [Deep, fH, cH, upFace]

end

end FixedSep.SeamTests
