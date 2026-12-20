import Packing.Octahedron.NormalizedGram
import Mathlib

/-!
# The auxiliary sphere-vector Gram and the bridge (3.2a0)

For a hyperboloid realization `X`, the sphere vectors
`s_v = (X_v, cosh r_v)/sinh r_v ∈ ℝ^{4,1}` have Gram entries

```
⟨s_u, s_v⟩ = G_uv/(sinh r_u sinh r_v) + coth r_u coth r_v,
```

`G` the prescribed raw Lorentz Gram.  Removing the height direction,
`H = G⁽⁵⁾ - q qᵀ` with `q_v = coth r_v`, gives entrywise
`H_uv = G_uv/(sinh r_u sinh r_v) = Ĝ_uv` (3.2a0).  The auxiliary Gram and the
normalized hyperbolic Gram are kept as separate typed objects joined by this
identity, which follows from the factorization `G = D Ĝ D` (A.5).
-/

namespace Packing.Octahedron

open Matrix

/-- The sphere-vector Gram matrix `G⁽⁵⁾`, defined through the raw Gram entries. -/
noncomputable def auxGram (r : OctVertex → ℝ) (A : OppositeParams) :
    Matrix OctVertex OctVertex ℝ :=
  fun u v => rawGram r A u v / (Real.sinh (r u) * Real.sinh (r v)) +
    xOfRadius r u * xOfRadius r v

/-- (3.2a0): `H = G⁽⁵⁾ - q qᵀ = Ĝ` entrywise. -/
theorem auxGram_sub_height (r : OctVertex → ℝ) (hr : ∀ v, 0 < r v) (A : OppositeParams) :
    auxGram r A - vecMulVec (xOfRadius r) (xOfRadius r) = normalizedGram (xOfRadius r) A := by
  ext u v
  have hsu : Real.sinh (r u) ≠ 0 := (sinh_pos_of_pos (hr u)).ne'
  have hsv : Real.sinh (r v) ≠ 0 := (sinh_pos_of_pos (hr v)).ne'
  have hG := congrFun (congrFun (rawGram_factorization r hr A) u) v
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hG
  simp only [auxGram, Matrix.sub_apply, vecMulVec_apply, hG]
  field_simp
  ring

/-- The auxiliary diagonal entry is `coth² r_v - 1/sinh² r_v = 1`: the sphere
vectors are unit spacelike. -/
theorem auxGram_diag (r : OctVertex → ℝ) (hr : ∀ v, 0 < r v) (A : OppositeParams)
    (v : OctVertex) : auxGram r A v v = 1 := by
  have hs : Real.sinh (r v) ≠ 0 := (sinh_pos_of_pos (hr v)).ne'
  simp only [auxGram, rawGram_diag, xOfRadius]
  field_simp
  nlinarith [Real.cosh_sq (r v)]

end Packing.Octahedron
