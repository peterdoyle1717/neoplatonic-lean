import Packing.Octahedron.Combinatorics
import Mathlib

/-!
# Gale tangent algebra (lemma C6, the algebraic part)

* The Schur kernel pairing: for a block matrix `G = [[P, Q], [Qᵀ, R]]`, a
  symmetric `N` (to be `P⁻¹`), kernel-shaped vectors
  `u = (-(N Q) e, e)`, `v = (-(N Q) f, f)`, and a perturbation
  `Ġ = [[Ṗ, Q̇], [Q̇ᵀ, Ṙ]]`, one has `uᵀ Ġ v = eᵀ Ṡ f` with
  `Ṡ = Ṙ - Q̇ᵀ N Q - Qᵀ N Q̇ + Qᵀ N Ṗ N Q`, the derivative of the Schur
  complement `R - Qᵀ N Q`.
* The normalized Gale product `(a,b) ⊙ (c,d) = (ac, (ad+bc)/2, bd)`, the
  Gale tangent matrix of a `6 × 2` kernel basis `K` (columns indexed by the
  three opposite pairs), and the basis change `K' = K T`: the columns
  transform by `Sym²(T)` and the determinant by exactly `(det T)³`.
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

/-! ## The Schur kernel pairing -/

/-- `uᵀ Ġ v = eᵀ Ṡ f` for kernel-shaped `u = (-(NQ)e, e)`, `v = (-(NQ)f, f)`,
with `Ṡ = Ṙ - Q̇ᵀ N Q - Qᵀ N Q̇ + Qᵀ N Ṗ N Q` and `N` symmetric. -/
theorem schur_kernel_pairing {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (N : Matrix m m ℝ) (hN : Nᵀ = N) (Q : Matrix m n ℝ)
    (Pd : Matrix m m ℝ) (Qd : Matrix m n ℝ) (Rd : Matrix n n ℝ) (e f : n → ℝ) :
    Sum.elim (-((N * Q) *ᵥ e)) e ⬝ᵥ
        (fromBlocks Pd Qd Qdᵀ Rd *ᵥ Sum.elim (-((N * Q) *ᵥ f)) f) =
      e ⬝ᵥ ((Rd - Qdᵀ * N * Q - Qᵀ * N * Qd + Qᵀ * N * Pd * N * Q) *ᵥ f) := by
  have h1 : ((N * Q) *ᵥ e) ⬝ᵥ (Pd *ᵥ ((N * Q) *ᵥ f)) =
      e ⬝ᵥ ((Qᵀ * N * Pd * N * Q) *ᵥ f) := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, transpose_mul, hN]
    congr 2
    simp only [Matrix.mul_assoc]
  have h2 : ((N * Q) *ᵥ e) ⬝ᵥ (Qd *ᵥ f) = e ⬝ᵥ ((Qᵀ * N * Qd) *ᵥ f) := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, transpose_mul, hN]
  have h3 : e ⬝ᵥ (Qdᵀ *ᵥ ((N * Q) *ᵥ f)) = e ⬝ᵥ ((Qdᵀ * N * Q) *ᵥ f) := by
    rw [mulVec_mulVec, Matrix.mul_assoc]
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  simp only [mulVec_neg, dotProduct_neg, neg_dotProduct, dotProduct_add, neg_neg]
  rw [h1, h2, h3]
  simp only [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add]
  abel

/-! ## The normalized Gale product and the tangent matrix -/

/-- `(a,b) ⊙ (c,d) = (ac, (ad+bc)/2, bd)` in `Sym²(ℝ²)`. -/
def galeProd (g h : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![g 0 * h 0, (g 0 * h 1 + g 1 * h 0) / 2, g 1 * h 1]

/-- The induced matrix of `T` on `Sym²(ℝ²)` in the `galeProd` coordinates. -/
def sym2Mat (T : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![T 0 0 ^ 2, 2 * T 0 0 * T 1 0, T 1 0 ^ 2;
     T 0 0 * T 0 1, T 0 0 * T 1 1 + T 0 1 * T 1 0, T 1 0 * T 1 1;
     T 0 1 ^ 2, 2 * T 0 1 * T 1 1, T 1 1 ^ 2]

/-- Covariance of the Gale product under a row basis change `g ↦ g T`. -/
theorem galeProd_vecMul (g h : Fin 2 → ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ) :
    galeProd (g ᵥ* T) (h ᵥ* T) = sym2Mat T *ᵥ galeProd g h := by
  ext j
  fin_cases j <;>
    simp [galeProd, sym2Mat, vecMul, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;>
    ring

/-- `det Sym²(T) = (det T)³`. -/
theorem sym2Mat_det (T : Matrix (Fin 2) (Fin 2) ℝ) : (sym2Mat T).det = T.det ^ 3 := by
  simp [sym2Mat, Matrix.det_fin_three, Matrix.det_fin_two]
  ring

/-- The Gale tangent matrix of a kernel basis `K` (rows `g_v`), columns the
Gale products of the three opposite pairs. -/
def galeTangentMatrix (K : Matrix OctVertex (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun j i => galeProd (K (i, true)) (K (i, false)) j

/-- Under `K' = K T`, `M' = Sym²(T) M`. -/
theorem galeTangentMatrix_mul (K : Matrix OctVertex (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ) :
    galeTangentMatrix (K * T) = sym2Mat T * galeTangentMatrix K := by
  ext j i
  have h : ∀ v, (K * T) v = K v ᵥ* T := fun v => by
    ext k; simp [Matrix.mul_apply, vecMul, dotProduct]
  simp only [galeTangentMatrix, h, galeProd_vecMul, Matrix.mul_apply, mulVec, dotProduct]

/-- The basis-change factor: `det M(K T) = (det T)³ det M(K)`. -/
theorem galeTangentMatrix_det_mul (K : Matrix OctVertex (Fin 2) ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ) :
    (galeTangentMatrix (K * T)).det = T.det ^ 3 * (galeTangentMatrix K).det := by
  rw [galeTangentMatrix_mul, Matrix.det_mul, sym2Mat_det]

end

end Packing.Octahedron
