import Packing.Octahedron.HyperbolicRadius
import Mathlib

/-!
# The normalized octahedral Gram matrix

For abstract `x : OctVertex → ℝ` and opposite parameters `A : Fin 3 → ℝ`
(with `t_i = 2 - A_i` and `B_i = 4 - A_i`), the normalized Gram matrix is
defined entrywise by (A.3):

* diagonal `1 - x_v²`,
* adjacent entry `-1 - x_u x_v`,
* opposite-pair entry `-t_i - 1 - x_u x_v = A_i - 3 - x_u x_v`.

Equivalently `Ĝ = M₀ - x xᵀ - 1 1ᵀ` with `M₀` block diagonal with blocks
`[[2, -t_i], [-t_i, 2]]` (A.4).  For `x = coth r` the raw Lorentz Gram matrix
with the prescribed entries `-1` on the diagonal and `-cosh (r_u + r_v)` on
edges is `G = D Ĝ D`, `D = diag (sinh r)` (A.5); the raw opposite-pair entry is
`-cosh (r_u + r_v) - t_i sinh r_u sinh r_v`.  Signature convention `(3+,1-)`,
`G_uv = ⟨X_u, X_v⟩_L`.  This is a theorem, never a rewrite assumption.
-/

namespace Packing.Octahedron

open OctVertex Matrix

/-- The three opposite-pair parameters `A_i`. -/
abbrev OppositeParams := Fin 3 → ℝ

/-- `t_i = 2 - A_i`, the normalized free entry. -/
def tOfA (A : OppositeParams) (i : Fin 3) : ℝ := 2 - A i

/-- `B_i = 4 - A_i = 2 + t_i`, the antisymmetric block eigenvalue. -/
def BOfA (A : OppositeParams) (i : Fin 3) : ℝ := 4 - A i

theorem BOfA_eq (A : OppositeParams) (i : Fin 3) : BOfA A i = 2 + tOfA A i := by
  simp [BOfA, tOfA]; ring

/-- The normalized Gram matrix (A.3). -/
def normalizedGram (x : OctVertex → ℝ) (A : OppositeParams) :
    Matrix OctVertex OctVertex ℝ :=
  fun u v =>
    if u = v then 1 - x u ^ 2
    else if u.1 = v.1 then A u.1 - 3 - x u * x v
    else -1 - x u * x v

/-- The block-diagonal matrix `M₀`, blocks `[[2, -t_i], [-t_i, 2]]`. -/
def blockM0 (A : OppositeParams) : Matrix OctVertex OctVertex ℝ :=
  fun u v => if u = v then 2 else if u.1 = v.1 then A u.1 - 2 else 0

theorem normalizedGram_diag (x : OctVertex → ℝ) (A : OppositeParams) (v : OctVertex) :
    normalizedGram x A v v = 1 - x v ^ 2 := by
  simp [normalizedGram]

theorem normalizedGram_adjacent (x : OctVertex → ℝ) (A : OppositeParams)
    {u v : OctVertex} (h : Adjacent u v) :
    normalizedGram x A u v = -1 - x u * x v := by
  have huv : u ≠ v := fun e => h (by rw [e])
  have h' : u.1 ≠ v.1 := h
  simp [normalizedGram, huv, h']

theorem normalizedGram_opposite (x : OctVertex → ℝ) (A : OppositeParams) (v : OctVertex) :
    normalizedGram x A v (opposite v) = -(tOfA A v.1) - 1 - x v * x (opposite v) := by
  have hne : v ≠ (v.1, !v.2) := by
    cases v with
    | mk i b => cases b <;> simp
  simp only [normalizedGram, opposite, tOfA, hne, if_false, if_true]
  ring

theorem normalizedGram_symm (x : OctVertex → ℝ) (A : OppositeParams) :
    (normalizedGram x A).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, normalizedGram]
  by_cases h1 : u = v
  · subst h1; rfl
  · have h2 : v ≠ u := fun e => h1 e.symm
    rw [if_neg h1, if_neg h2]
    by_cases h3 : u.1 = v.1
    · rw [if_pos h3, if_pos h3.symm, h3]; ring
    · have h4 : v.1 ≠ u.1 := fun e => h3 e.symm
      rw [if_neg h3, if_neg h4]; ring

/-- (A.4): `Ĝ = M₀ - x xᵀ - 1 1ᵀ`. -/
theorem normalizedGram_eq_blockM0 (x : OctVertex → ℝ) (A : OppositeParams) :
    normalizedGram x A = blockM0 A - vecMulVec x x - vecMulVec 1 1 := by
  ext u v
  simp only [normalizedGram, blockM0, Matrix.sub_apply, vecMulVec_apply, Pi.one_apply]
  by_cases h1 : u = v
  · subst h1; simp; ring
  · simp only [h1, if_false]
    by_cases h3 : u.1 = v.1
    · simp [h3]; ring
    · simp [h3]; ring

/-! ## The raw Lorentz Gram matrix -/

/-- The prescribed raw Gram matrix: `-1` on the diagonal, `-cosh (r_u + r_v)`
on edges, and `-cosh (r_u + r_v) - t_i sinh r_u sinh r_v` on the opposite
pair `i`. -/
noncomputable def rawGram (r : OctVertex → ℝ) (A : OppositeParams) :
    Matrix OctVertex OctVertex ℝ :=
  fun u v =>
    if u = v then -1
    else if u.1 = v.1 then
      -(Real.cosh (r u + r v)) - tOfA A u.1 * Real.sinh (r u) * Real.sinh (r v)
    else -(Real.cosh (r u + r v))

theorem rawGram_diag (r : OctVertex → ℝ) (A : OppositeParams) (v : OctVertex) :
    rawGram r A v v = -1 := by
  simp [rawGram]

theorem rawGram_adjacent (r : OctVertex → ℝ) (A : OppositeParams)
    {u v : OctVertex} (h : Adjacent u v) :
    rawGram r A u v = -(Real.cosh (cpLength r u v)) := by
  have huv : u ≠ v := fun e => h (by rw [e])
  have h' : u.1 ≠ v.1 := h
  simp [rawGram, huv, h', cpLength]

/-- (A.5): `G = diag (sinh r) · Ĝ(coth r) · diag (sinh r)`. -/
theorem rawGram_factorization (r : OctVertex → ℝ) (hr : ∀ v, 0 < r v) (A : OppositeParams) :
    rawGram r A =
      Matrix.diagonal (fun v => Real.sinh (r v)) *
        normalizedGram (xOfRadius r) A *
      Matrix.diagonal (fun v => Real.sinh (r v)) := by
  ext u v
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hsu : Real.sinh (r u) ≠ 0 := (sinh_pos_of_pos (hr u)).ne'
  have hsv : Real.sinh (r v) ≠ 0 := (sinh_pos_of_pos (hr v)).ne'
  simp only [rawGram, normalizedGram, xOfRadius, tOfA]
  by_cases h1 : u = v
  · subst h1
    simp only [if_true]
    field_simp
    nlinarith [Real.cosh_sq (r u)]
  · simp only [h1, if_false]
    by_cases h3 : u.1 = v.1
    · simp only [h3, if_true]
      rw [Real.cosh_add]
      field_simp
      ring
    · simp only [h3, if_false]
      rw [Real.cosh_add]
      field_simp
      ring

/-- The raw and normalized determinants differ by `(∏ sinh r_v)²`. -/
theorem rawGram_det (r : OctVertex → ℝ) (hr : ∀ v, 0 < r v) (A : OppositeParams) :
    (rawGram r A).det =
      (∏ v, Real.sinh (r v)) ^ 2 * (normalizedGram (xOfRadius r) A).det := by
  rw [rawGram_factorization r hr A, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  ring

end Packing.Octahedron
