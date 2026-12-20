import Packing.Octahedron.NormalizedGram
import Packing.Octahedron.CompletionAlgebra
import Packing.Octahedron.GaleTangent
import Mathlib

/-!
# The two-tie kernel equations and the Gale determinant (Section 8, (8.6b)–(8.6))

For a vector `v` with entries `p_i ± q_i` on pair `i` (`+` at `A_i = (i, false)`,
`-` at `B_i = (i, true)`, the convention of `Combinatorics.lean`), put `α = 2 Σ p_i` and `β = xᵀ v`.  The six entries of `Ĝ v` are
`A_i p_i ± B_i q_i - x_{A_i/B_i} β - α`, so `Ĝ v = 0` holds exactly when

```
A_i p_i = α + β s_i / 2,      B_i q_i = β δ_i / 2      (8.6b)
```

for all three pairs.  In the two-zero case `A_0 = A_1 = 0`, `s_0 = s_1 = S`,
`s_2 = T`, with the normalization `β = 2`, the equations give
`p_2 = (T - S)/A_2`, `p_0 + p_1 = -S/2 - p_2`, `w = S(p_0+p_1) + T p_2`
(the second equation of (8.6d)), hence the division-free consistency
`A_2 (2w + S²) = 2 (S - T)²` and `p_0 + p_1 = (2w + ST)/(2(S - T))`.  With
the first kernel vector `u = (1,1,-1,-1,0,0)` the Gale tangent determinant is
`det M̂ = -n_2 L_h / (2(S - T))`, `n_2 = (p_2+q_2)(p_2-q_2)`, `L_h = 2w + ST`
(8.6).
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

/-- The vector with entries `p_i + q_i` at `A_i = (i, false)` and `p_i - q_i` at
`B_i = (i, true)` (the endpoint convention of `Combinatorics.lean`). -/
def pairVector (p q : Fin 3 → ℝ) : OctVertex → ℝ :=
  fun v => if v.2 then p v.1 - q v.1 else p v.1 + q v.1

/-- The endpoint convention, fixed explicitly: `A i = (i, false)`, `B i = (i, true)`. -/
theorem A_eq_false (i : Fin 3) : OctVertex.A i = (i, false) := rfl
theorem B_eq_true (i : Fin 3) : OctVertex.B i = (i, true) := rfl

theorem pairVector_A (p q : Fin 3 → ℝ) (i : Fin 3) : pairVector p q (OctVertex.A i) = p i + q i := rfl
theorem pairVector_B (p q : Fin 3 → ℝ) (i : Fin 3) : pairVector p q (OctVertex.B i) = p i - q i := rfl

/-- `1ᵀ v = 2 Σ p_i`. -/
theorem sum_pairVector (p q : Fin 3 → ℝ) : ∑ v, pairVector p q v = 2 * (p 0 + p 1 + p 2) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, pairVector]; ring

/-- `(x yᵀ v)_u = x_u (yᵀ v)`. -/
theorem vecMulVec_mulVec_apply' (x y v : OctVertex → ℝ) (u : OctVertex) :
    (vecMulVec x y *ᵥ v) u = x u * (y ⬝ᵥ v) := by
  simp [mulVec, vecMulVec_apply, dotProduct, Finset.mul_sum, mul_assoc]

/-- The `A_i = (i, false)` entry of `Ĝ v`. -/
theorem normalizedGram_mulVec_A (x : OctVertex → ℝ) (A : OppositeParams) (p q : Fin 3 → ℝ)
    (i : Fin 3) :
    (normalizedGram x A *ᵥ pairVector p q) (i, false) =
      A i * p i + (4 - A i) * q i - x (i, false) * (x ⬝ᵥ pairVector p q) -
        2 * (p 0 + p 1 + p 2) := by
  rw [normalizedGram_eq_blockM0]
  simp only [sub_mulVec, Pi.sub_apply, vecMulVec_mulVec_apply', Pi.one_apply, one_mul]
  rw [show (1 : OctVertex → ℝ) ⬝ᵥ pairVector p q = ∑ v, pairVector p q v by simp [dotProduct],
    sum_pairVector]
  have hM : (blockM0 A *ᵥ pairVector p q) (i, false) = A i * p i + (4 - A i) * q i := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool,
      blockM0, pairVector]
    fin_cases i <;> simp <;> ring
  rw [hM]

/-- The `B_i = (i, true)` entry of `Ĝ v`. -/
theorem normalizedGram_mulVec_B (x : OctVertex → ℝ) (A : OppositeParams) (p q : Fin 3 → ℝ)
    (i : Fin 3) :
    (normalizedGram x A *ᵥ pairVector p q) (i, true) =
      A i * p i - (4 - A i) * q i - x (i, true) * (x ⬝ᵥ pairVector p q) -
        2 * (p 0 + p 1 + p 2) := by
  rw [normalizedGram_eq_blockM0]
  simp only [sub_mulVec, Pi.sub_apply, vecMulVec_mulVec_apply', Pi.one_apply, one_mul]
  rw [show (1 : OctVertex → ℝ) ⬝ᵥ pairVector p q = ∑ v, pairVector p q v by simp [dotProduct],
    sum_pairVector]
  have hM : (blockM0 A *ᵥ pairVector p q) (i, true) = A i * p i - (4 - A i) * q i := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool,
      blockM0, pairVector]
    fin_cases i <;> simp <;> ring
  rw [hM]

/-- (8.6b): `Ĝ v = 0` on pair `i` iff `A_i p_i = α + β s_i/2` and
`B_i q_i = β δ_i/2`, with `α = 2 Σ p_i`, `β = xᵀ v`, `s_i = x_{A_i} + x_{B_i}`,
`δ_i = x_{A_i} - x_{B_i}`, `A_i = (i, false)`, `B_i = (i, true)`. -/
theorem kernel_pair_iff (x : OctVertex → ℝ) (A : OppositeParams) (p q : Fin 3 → ℝ) (i : Fin 3) :
    ((normalizedGram x A *ᵥ pairVector p q) (i, false) = 0 ∧
      (normalizedGram x A *ᵥ pairVector p q) (i, true) = 0) ↔
    (A i * p i = 2 * (p 0 + p 1 + p 2) +
        (x ⬝ᵥ pairVector p q) * (x (i, false) + x (i, true)) / 2 ∧
      (4 - A i) * q i = (x ⬝ᵥ pairVector p q) * (x (i, false) - x (i, true)) / 2) := by
  rw [normalizedGram_mulVec_A, normalizedGram_mulVec_B]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination (h1 + h2) / 2
    · linear_combination (h1 - h2) / 2
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination h1 + h2
    · linear_combination h1 - h2

/-- (8.6b) for all six entries. -/
theorem kernel_iff (x : OctVertex → ℝ) (A : OppositeParams) (p q : Fin 3 → ℝ) :
    normalizedGram x A *ᵥ pairVector p q = 0 ↔
    ∀ i : Fin 3,
      A i * p i = 2 * (p 0 + p 1 + p 2) +
          (x ⬝ᵥ pairVector p q) * (x (i, false) + x (i, true)) / 2 ∧
        (4 - A i) * q i = (x ⬝ᵥ pairVector p q) * (x (i, false) - x (i, true)) / 2 := by
  constructor
  · intro h i
    exact (kernel_pair_iff x A p q i).1 ⟨congrFun h (i, false), congrFun h (i, true)⟩
  · intro h
    funext v
    rcases v with ⟨i, b⟩
    have := (kernel_pair_iff x A p q i).2 (h i)
    cases b
    · exact this.1
    · exact this.2

/-! ## The two-zero normal form -/

/-- With `A_0 = A_1 = 0`, `s_0 = s_1 = S`, `s_2 = T`, `β = 2`: `p_2 A_2 = T - S`,
`p_0 + p_1 = -S/2 - p_2`, and `w = S (p_0 + p_1) + T p_2` gives
`w = -S²/2 + (T - S) p_2`. -/
theorem twoZero_normal_form (p0 p1 p2 A2 S T w : ℝ)
    (h0 : 0 = 2 * (p0 + p1 + p2) + 2 * S / 2)
    (h2 : A2 * p2 = 2 * (p0 + p1 + p2) + 2 * T / 2)
    (hw : w = S * (p0 + p1) + T * p2) :
    A2 * p2 = T - S ∧ p0 + p1 = -S / 2 - p2 ∧ w = -S ^ 2 / 2 + (T - S) * p2 := by
  refine ⟨by linarith, by linarith, ?_⟩
  have : p0 + p1 = -S / 2 - p2 := by linarith
  rw [hw, this]; ring

/-- The division-free consistency `A_2 (2w + S²) = 2 (S - T)²`. -/
theorem twoZero_consistency (p2 A2 S T w : ℝ) (hp : A2 * p2 = T - S)
    (hw : w = -S ^ 2 / 2 + (T - S) * p2) :
    A2 * (2 * w + S ^ 2) = 2 * (S - T) ^ 2 := by
  rw [hw]
  linear_combination (2 * (T - S)) * hp

/-- `p_0 + p_1 = (2w + ST)/(2(S - T))` on an exact two-tie. -/
theorem twoZero_p_sum (p0 p1 p2 S T w : ℝ) (hST : S ≠ T)
    (hsum : p0 + p1 = -S / 2 - p2)
    (hw : w = -S ^ 2 / 2 + (T - S) * p2) :
    p0 + p1 = (2 * w + S * T) / (2 * (S - T)) := by
  have hD : S - T ≠ 0 := sub_ne_zero.2 hST
  rw [hsum, hw]
  field_simp
  ring

/-! ## The Gale determinant (8.6) -/

/-- The displayed two-tie kernel basis: first column `(1,1,-1,-1,0,0)`, second
column with pair entries `p_i ± q_i`. -/
def twoTieBasis (p q : Fin 3 → ℝ) : Matrix OctVertex (Fin 2) ℝ :=
  fun v j => if j = 0 then (if v.1 = 0 then 1 else if v.1 = 1 then -1 else 0)
    else pairVector p q v

/-- `det M̂ = -n_2 (p_0 + p_1)` with `n_2 = (p_2 + q_2)(p_2 - q_2)`. -/
theorem galeTangentMatrix_twoTie_det (p q : Fin 3 → ℝ) :
    (galeTangentMatrix (twoTieBasis p q)).det =
      -((p 2 + q 2) * (p 2 - q 2)) * (p 0 + p 1) := by
  simp [galeTangentMatrix, twoTieBasis, galeProd, pairVector, Matrix.det_fin_three]
  ring

/-- (8.6): on an exact two-tie in the displayed basis,
`det M̂ = -n_2 L_h / (2 (S - T))`. -/
theorem galeTangentMatrix_twoTie_det_Lh (p q : Fin 3 → ℝ) (S T w : ℝ) (hST : S ≠ T)
    (hsum : p 0 + p 1 = (2 * w + S * T) / (2 * (S - T))) :
    (galeTangentMatrix (twoTieBasis p q)).det =
      -((p 2 + q 2) * (p 2 - q 2)) * Lh S T w / (2 * (S - T)) := by
  rw [galeTangentMatrix_twoTie_det, hsum]
  unfold Lh
  have hD : S - T ≠ 0 := sub_ne_zero.2 hST
  field_simp

end

end Packing.Octahedron
