import Packing.Octahedron.GaleParam
import Packing.Octahedron.GaleRowVanishing
import Mathlib

/-!
# The Gale rows of the joint parameters

On the all-nonzero stratum (`A_i ≠ 0`, `4 - A_i ≠ 0`) with a two-dimensional kernel, the (8.6e)
equations of `KernelPatterns` give the Gale rows in this repository's normalization: with
`y_i = 1/A_i` (so `Σ y_i = 1/2`, the paper's (3.2a)), `p_i = s_i/2`, `m_i = δ_i/2` and
`λ = lamOf p m y`, both Gale columns `pairVector y 0` and
`pairVector (y p) (y m/(4y - 1))` are kernel vectors of the normalized Gram, and they are linearly
independent (`α, β` values `(1, 0)` and `(0, 1)`).  For a realization whose factor is surjective the
hypotheses of `GaleParam` are therefore discharged from the joint parameters: the kernel of the
factor annihilates `galeK`, `galeK.mulVec` is injective, and a common nonzero corner sign gives
C3a's `CommonOrientation (-c) (galeY A) (galeLam x A)`.

Normalization: the paper's `p_i = s_i/√2`, `m_i = δ_i/√2` are `√2` times these, so the paper's
(3.2b) `Σ p_i² y_i + Σ m_i² y_i/(4y_i - 1) = 1` reads `= 1/2` here (the third (8.6e) equation);
the kernel bases differ by `diag(1, 1/√2)`, which changes no minor sign or endpoint order.
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

/-! ## Existence of the Gale rows on the all-nonzero stratum -/

section existence

variable {x : OctVertex → ℝ} {A : OppositeParams}

/-- The Gale data of the joint parameters: `y_i = 1/A_i`, `p_i = s_i/2`, `m_i = δ_i/2`. -/
def galeY (A : OppositeParams) : Fin 3 → ℝ := fun i => 1 / A i
def galeHalfSum (x : OctVertex → ℝ) : Fin 3 → ℝ := fun i => sOf x i / 2
def galeHalfDiff (x : OctVertex → ℝ) : Fin 3 → ℝ := fun i => dOf x i / 2

/-- The first Gale column is `pairVector y 0`. -/
theorem galeK_col0 (y : Fin 3 → ℝ) (lam : Fin 6 → ℝ) :
    (fun v => galeK y lam v 0) = pairVector y 0 := by
  funext v; simp [galeK, pairVector]

/-- The second Gale column is `pairVector (y p) (y m/(4y-1))` for `lam = lamOf p m y`. -/
theorem galeK_col1 (p m y : Fin 3 → ℝ) :
    (fun v => galeK y (lamOf p m y) v 1) =
      pairVector (fun i => y i * p i) (fun i => y i * (m i / (4 * y i - 1))) := by
  funext v
  rcases v with ⟨i, b⟩
  cases b
  · show y i * lamOf p m y (labelA i) = y i * p i + y i * (m i / (4 * y i - 1))
    rw [lamOf_A]; ring
  · show y i * lamOf p m y (labelB i) = y i * p i - y i * (m i / (4 * y i - 1))
    rw [lamOf_B]; ring

/-- The first Gale column `pairVector y 0` with `y_i = 1/A_i` is a kernel vector under the first
two (8.6e) equations. -/
theorem galeCol0_mem_kerSpace (hA : ∀ i, A i ≠ 0)
    (e1 : 2 * (1 / A 0 + 1 / A 1 + 1 / A 2) = 1)
    (e2 : sOf x 0 / A 0 + sOf x 1 / A 1 + sOf x 2 / A 2 = 0) :
    pairVector (galeY A) 0 ∈ kerSpace x A := by
  rw [mem_kerSpace_iff, kernel_iff]
  have hβ : x ⬝ᵥ pairVector (galeY A) 0 = 0 := by
    have := betaOf_pairVector x (galeY A) 0
    unfold betaOf at this
    rw [this]
    simp only [galeY, Pi.zero_apply, mul_zero, add_zero]
    have : sOf x 0 * (1 / A 0) + sOf x 1 * (1 / A 1) + sOf x 2 * (1 / A 2) =
        sOf x 0 / A 0 + sOf x 1 / A 1 + sOf x 2 / A 2 := by ring
    rw [this, e2]
  intro i
  rw [hβ]
  refine ⟨?_, by simp⟩
  simp only [galeY, zero_mul, zero_div, add_zero]
  rw [mul_one_div_cancel (hA i)]
  linarith

/-- The second Gale column `pairVector (y p) (y m/(4y - 1))` with `p_i = s_i/2`, `m_i = δ_i/2` is a
kernel vector under the (8.6e) equations. -/
theorem galeCol1_mem_kerSpace (hA : ∀ i, A i ≠ 0) (hB : ∀ i, 4 - A i ≠ 0)
    (e2 : sOf x 0 / A 0 + sOf x 1 / A 1 + sOf x 2 / A 2 = 0)
    (e3 : sOf x 0 ^ 2 / A 0 + sOf x 1 ^ 2 / A 1 + sOf x 2 ^ 2 / A 2 = wOf x A) :
    pairVector (fun i => galeY A i * galeHalfSum x i)
      (fun i => galeY A i * (galeHalfDiff x i / (4 * galeY A i - 1))) ∈ kerSpace x A := by
  -- the entries in closed form
  have hP : ∀ i, galeY A i * galeHalfSum x i = sOf x i / (2 * A i) := by
    intro i; have hi := hA i; simp only [galeY, galeHalfSum]; field_simp
  have hQ : ∀ i, galeY A i * (galeHalfDiff x i / (4 * galeY A i - 1)) = dOf x i / (2 * (4 - A i)) := by
    intro i
    have hi := hA i
    have hb := hB i
    simp only [galeY, galeHalfDiff]
    have h4 : 4 * (1 / A i) - 1 = (4 - A i) / A i := by field_simp; try ring
    rw [h4]
    field_simp
    try ring
  have t1 : ∀ i, sOf x i * (sOf x i / (2 * A i)) = (sOf x i ^ 2 / A i) / 2 := by
    intro i; have hi := hA i; field_simp; try ring
  have t2 : ∀ i, dOf x i * (dOf x i / (2 * (4 - A i))) = (dOf x i ^ 2 / (4 - A i)) / 2 := by
    intro i; have hb := hB i; field_simp; try ring
  rw [mem_kerSpace_iff, kernel_iff]
  have hβ : x ⬝ᵥ pairVector (fun i => galeY A i * galeHalfSum x i)
      (fun i => galeY A i * (galeHalfDiff x i / (4 * galeY A i - 1))) = 1 := by
    have := betaOf_pairVector x (fun i => galeY A i * galeHalfSum x i)
      (fun i => galeY A i * (galeHalfDiff x i / (4 * galeY A i - 1)))
    unfold betaOf at this
    rw [this, hP, hP, hP, hQ, hQ, hQ, t1, t1, t1, t2, t2, t2]
    unfold wOf at e3
    linarith
  intro i
  rw [hβ, hP, hP, hP, hP, hQ]
  have e2' : sOf x 0 / (2 * A 0) + sOf x 1 / (2 * A 1) + sOf x 2 / (2 * A 2) = 0 := by
    have h0 := hA 0; have h1 := hA 1; have h2 := hA 2
    have : sOf x 0 / (2 * A 0) + sOf x 1 / (2 * A 1) + sOf x 2 / (2 * A 2) =
        (sOf x 0 / A 0 + sOf x 1 / A 1 + sOf x 2 / A 2) / 2 := by field_simp; try ring
    rw [this, e2]; ring
  rw [e2']
  have hi := hA i
  have hb := hB i
  constructor
  · calc A i * (sOf x i / (2 * A i)) = sOf x i / 2 := by field_simp; try ring
      _ = 2 * 0 + 1 * (x (i, false) + x (i, true)) / 2 := by simp [sOf]
  · calc (4 - A i) * (dOf x i / (2 * (4 - A i))) = dOf x i / 2 := by field_simp; try ring
      _ = 1 * (x (i, false) - x (i, true)) / 2 := by simp [dOf]

/-- The Gale rows of the joint parameters. -/
def galeLam (x : OctVertex → ℝ) (A : OppositeParams) : Fin 6 → ℝ :=
  lamOf (galeHalfSum x) (galeHalfDiff x) (galeY A)

/-- Both Gale columns are kernel vectors on the all-nonzero stratum with a two-dimensional kernel. -/
theorem galeK_cols_mem_kerSpace (hA : ∀ i, A i ≠ 0) (hB : ∀ i, 4 - A i ≠ 0)
    (hdim : Module.finrank ℝ (kerSpace x A) = 2) (k : Fin 2) :
    (fun v => galeK (galeY A) (galeLam x A) v k) ∈ kerSpace x A := by
  obtain ⟨e1, e2, e3⟩ := kernel_8_6e_of_finrank_two x A hA hB hdim
  fin_cases k
  · show (fun v => galeK (galeY A) (galeLam x A) v 0) ∈ kerSpace x A
    rw [galeK_col0]
    exact galeCol0_mem_kerSpace hA e1 e2
  · show (fun v => galeK (galeY A) (galeLam x A) v 1) ∈ kerSpace x A
    rw [galeLam, galeK_col1]
    exact galeCol1_mem_kerSpace hA hB e2 e3

theorem galeK_mulVec (y : Fin 3 → ℝ) (lam : Fin 6 → ℝ) (c : Fin 2 → ℝ) :
    galeK y lam *ᵥ c = c 0 • (fun v => galeK y lam v 0) + c 1 • (fun v => galeK y lam v 1) := by
  funext v
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The Gale columns are linearly independent: `α(col 0) = 1`, `α(col 1) = 0`, `β(col 1) = 1`. -/
theorem galeK_injective (hA : ∀ i, A i ≠ 0) (hB : ∀ i, 4 - A i ≠ 0)
    (hdim : Module.finrank ℝ (kerSpace x A) = 2) :
    Function.Injective (galeK (galeY A) (galeLam x A)).mulVec := by
  obtain ⟨e1, e2, e3⟩ := kernel_8_6e_of_finrank_two x A hA hB hdim
  have hcol0 : (fun v => galeK (galeY A) (galeLam x A) v 0) = pairVector (galeY A) 0 :=
    galeK_col0 _ _
  have hcol1 : (fun v => galeK (galeY A) (galeLam x A) v 1) =
      pairVector (fun i => galeY A i * galeHalfSum x i)
        (fun i => galeY A i * (galeHalfDiff x i / (4 * galeY A i - 1))) := galeK_col1 _ _ _
  -- α and β of the two columns
  have hα0 : alphaOf (fun v => galeK (galeY A) (galeLam x A) v 0) = 1 := by
    rw [hcol0, alphaOf_pairVector]
    simpa [galeY] using e1
  have hα1 : alphaOf (fun v => galeK (galeY A) (galeLam x A) v 1) = 0 := by
    rw [hcol1, alphaOf_pairVector]
    have h0 := hA 0; have h1 := hA 1; have h2 := hA 2
    have : galeY A 0 * galeHalfSum x 0 + galeY A 1 * galeHalfSum x 1 + galeY A 2 * galeHalfSum x 2 =
        (sOf x 0 / A 0 + sOf x 1 / A 1 + sOf x 2 / A 2) / 2 := by
      simp only [galeY, galeHalfSum]; field_simp; try ring
    rw [this, e2]; ring
  have hβ1 : betaOf x (fun v => galeK (galeY A) (galeLam x A) v 1) = 1 := by
    rw [hcol1, betaOf_pairVector]
    have hP : ∀ i, galeY A i * galeHalfSum x i = sOf x i / (2 * A i) := by
      intro i; have hi := hA i; simp only [galeY, galeHalfSum]; field_simp
    have hQ : ∀ i, galeY A i * (galeHalfDiff x i / (4 * galeY A i - 1)) = dOf x i / (2 * (4 - A i)) := by
      intro i
      have hi := hA i
      have hb := hB i
      simp only [galeY, galeHalfDiff]
      have h4 : 4 * (1 / A i) - 1 = (4 - A i) / A i := by field_simp; try ring
      rw [h4]
      field_simp
      try ring
    have t1 : ∀ i, sOf x i * (sOf x i / (2 * A i)) = (sOf x i ^ 2 / A i) / 2 := by
      intro i; have hi := hA i; field_simp; try ring
    have t2 : ∀ i, dOf x i * (dOf x i / (2 * (4 - A i))) = (dOf x i ^ 2 / (4 - A i)) / 2 := by
      intro i; have hb := hB i; field_simp; try ring
    rw [hP, hP, hP, hQ, hQ, hQ, t1, t1, t1, t2, t2, t2]
    unfold wOf at e3
    linarith
  intro c d hcd
  have h0 : galeK (galeY A) (galeLam x A) *ᵥ (c - d) = 0 := by rw [mulVec_sub, hcd, sub_self]
  rw [galeK_mulVec] at h0
  -- apply α: the coefficient of column 0 vanishes
  have hα : alphaOf (galeK (galeY A) (galeLam x A) *ᵥ (c - d)) = 0 := by
    rw [galeK_mulVec] at *; rw [h0]; simp [alphaOf]
  have hlin : alphaOf ((c - d) 0 • (fun v => galeK (galeY A) (galeLam x A) v 0) +
      (c - d) 1 • (fun v => galeK (galeY A) (galeLam x A) v 1)) =
      (c - d) 0 * alphaOf (fun v => galeK (galeY A) (galeLam x A) v 0) +
        (c - d) 1 * alphaOf (fun v => galeK (galeY A) (galeLam x A) v 1) := by
    simp [alphaOf, Finset.sum_add_distrib, Finset.mul_sum]
  have hc0 : (c - d) 0 = 0 := by
    have := congrArg alphaOf h0
    rw [hlin, hα0, hα1, mul_one, mul_zero, add_zero] at this
    rw [this]; simp [alphaOf]
  have hlinβ : betaOf x ((c - d) 0 • (fun v => galeK (galeY A) (galeLam x A) v 0) +
      (c - d) 1 • (fun v => galeK (galeY A) (galeLam x A) v 1)) =
      (c - d) 0 * betaOf x (fun v => galeK (galeY A) (galeLam x A) v 0) +
        (c - d) 1 * betaOf x (fun v => galeK (galeY A) (galeLam x A) v 1) := by
    simp only [betaOf, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hc1 : (c - d) 1 = 0 := by
    have := congrArg (betaOf x) h0
    rw [hlinβ, hc0, hβ1, zero_mul, zero_add, mul_one] at this
    rw [this]; simp [betaOf]
  funext k
  have : (c - d) k = 0 := by fin_cases k <;> assumption
  simpa [sub_eq_zero] using this

end existence

/-! ## Discharging the Gale-row hypotheses for a realization -/

section discharge

variable {r : OctVertex → ℝ} {A : OppositeParams}

/-- The factor of a realization annihilates the Gale rows of its joint parameters. -/
theorem lam_mul_galeK (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsurj : Function.Surjective (R.lorentzGram hr).Λ.mulVec)
    (hA : ∀ i, A i ≠ 0) (hB : ∀ i, 4 - A i ≠ 0)
    (hdim : Module.finrank ℝ (kerSpace (xOfRadius r) A) = 2) :
    R.lam * galeK (galeY A) (galeLam (xOfRadius r) A) = 0 := by
  have hker := (R.lorentzGram hr).kerSpace_eq_ker hsurj
  have hΛ : ∀ k : Fin 2, R.lam *ᵥ (fun v => galeK (galeY A) (galeLam (xOfRadius r) A) v k) = 0 := by
    intro k
    have := galeK_cols_mem_kerSpace hA hB hdim k
    rw [hker, LinearMap.mem_ker, Matrix.toLin'_apply] at this
    exact this
  ext a k
  have := congrFun (hΛ k) a
  simp only [mulVec, dotProduct, Pi.zero_apply] at this
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  exact this

/-- A common nonzero corner sign gives C3a's common orientation of the Gale rows of the joint
parameters, on the all-nonzero stratum with a two-dimensional kernel. -/
theorem commonOrientation_of_commonCornerSign_params (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsurj : Function.Surjective (R.lorentzGram hr).Λ.mulVec)
    (hA : ∀ i, A i ≠ 0) (hB : ∀ i, 4 - A i ≠ 0)
    (hdim : Module.finrank ℝ (kerSpace (xOfRadius r) A) = 2) (hcorner : CommonCornerSign R) :
    ∃ c : ℝ, c ≠ 0 ∧ CommonOrientation (-c) (galeY A) (galeLam (xOfRadius r) A) :=
  commonOrientation_of_commonCornerSign R hr hsurj (galeY A) (galeLam (xOfRadius r) A)
    (lam_mul_galeK R hr hsurj hA hB hdim) (galeK_injective hA hB hdim) hcorner

end discharge

end

end Packing.Octahedron
