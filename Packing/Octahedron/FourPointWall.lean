import Packing.Octahedron.HyperbolicRadius
import Mathlib

/-!
# The four-point planar walls and the fold branch selector

For an edge `e = uv` with opposite apices `k, k'`, the four-point Gram block
`C₄(m)` has the Schur identity (6.1a)

`det C₄(m) = (1 - q²)((1 - a)(1 - c) - (m - b)²)`,

with `a = pᵀA⁻¹p`, `b = pᵀA⁻¹p'`, `c = p'ᵀA⁻¹p'`, `A = [[1,q],[q,1]]`,
`p = (x,y)`, `p' = (x',y')`.  Its two roots `m± = b ± √((a-1)(c-1))` are the
zero-bend wall (`m₊`) and the complete-fold wall (`m₋`); which is which is a
geometric statement proved later from the bend interpolation formula, not
from the root order.  Here we record the algebra: the Schur identity, the
face-determinant form of `a - 1` and `c - 1`, the root characterization, and
the separation (6.1d).

The unsquared branch selector (6.1e)–(6.1g) is also algebraic: for endpoint
variables `u, v > 1` and apex variables `a, b > 1`, with `T = u + v`,
`C = uv + 1`, `S = a + b`, `H_a² = aT + C`, `H_b² = bT + C`, the two coplanarity
roots `η± = ((H_a ± H_b)/T)²` satisfy `χ(η₋) > 0 > χ(η₊)` for
`χ(η) = S - ηT - 2`.  The squared coplanarity relation alone is not a branch
selector; the sign of `χ` is.
-/

namespace Packing.Octahedron

noncomputable section

open Matrix

/-- The four-point Gram block with unknown apex entry `m`. -/
def fourPointBlock (q x y x' y' m : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, q, x, x'; q, 1, y, y'; x, y, 1, m; x', y', m, 1]

/-- `a = pᵀ A⁻¹ p` with `A⁻¹ = [[1,-q],[-q,1]]/(1-q²)`. -/
def schurA (q x y : ℝ) : ℝ := (x ^ 2 - 2 * q * x * y + y ^ 2) / (1 - q ^ 2)

/-- `b = pᵀ A⁻¹ p'`. -/
def schurB (q x y x' y' : ℝ) : ℝ := (x * x' - q * (x * y' + y * x') + y * y') / (1 - q ^ 2)

/-- The face determinant `Δ_k = 1 + 2qxy - q² - x² - y²`. -/
def faceDet (q x y : ℝ) : ℝ := 1 + 2 * q * x * y - q ^ 2 - x ^ 2 - y ^ 2

/-- The blocks of the four-point matrix. -/
def fpA (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, q; q, 1]
def fpB (x y x' y' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![x, x'; y, y']
def fpD (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, m; m, 1]
def fpAinv (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (1 / (1 - q ^ 2)) • !![1, -q; -q, 1]

theorem fourPointBlock_eq_blocks (q x y x' y' m : ℝ) :
    fourPointBlock q x y x' y' m =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (fpA q) (fpB x y x' y') (fpB x y x' y')ᵀ (fpD m)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem fpA_mul_fpAinv (q : ℝ) (hq : 1 - q ^ 2 ≠ 0) : fpA q * fpAinv q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fpA, fpAinv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- (6.1a): the Schur identity, by block elimination over `A = [[1,q],[q,1]]`. -/
theorem fourPointBlock_det_schur (q x y x' y' m : ℝ) (hq : 1 - q ^ 2 ≠ 0) :
    (fourPointBlock q x y x' y' m).det =
      (1 - q ^ 2) * ((1 - schurA q x y) * (1 - schurA q x' y') - (m - schurB q x y x' y') ^ 2) := by
  rw [fourPointBlock_eq_blocks, Matrix.det_reindex_self]
  letI : Invertible (fpA q) := invertibleOfRightInverse _ _ (fpA_mul_fpAinv q hq)
  rw [Matrix.det_fromBlocks₁₁]
  have hInv : ⅟(fpA q) = fpAinv q := invOf_eq_right_inv (fpA_mul_fpAinv q hq)
  rw [hInv, Matrix.det_fin_two, Matrix.det_fin_two]
  simp [fpA, fpB, fpD, fpAinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  unfold schurA schurB
  field_simp
  ring

/-- `a - 1 = Δ_k / (q² - 1)`. -/
theorem schurA_sub_one (q x y : ℝ) (hq : 1 - q ^ 2 ≠ 0) :
    schurA q x y - 1 = faceDet q x y / (q ^ 2 - 1) := by
  have hq' : q ^ 2 - 1 ≠ 0 := by intro h; apply hq; linarith
  unfold schurA faceDet
  field_simp
  ring

/-- With `q² > 1` and positive face determinants, `(a-1)(c-1) > 0`. -/
theorem schurA_sub_one_mul_pos (q x y x' y' : ℝ) (hq : 1 < q ^ 2)
    (hk : 0 < faceDet q x y) (hk' : 0 < faceDet q x' y') :
    0 < (schurA q x y - 1) * (schurA q x' y' - 1) := by
  have hq' : 1 - q ^ 2 ≠ 0 := by intro h; linarith
  rw [schurA_sub_one q x y hq', schurA_sub_one q x' y' hq']
  have : 0 < q ^ 2 - 1 := by linarith
  positivity

/-- The two planar walls (6.1b). -/
noncomputable def wallPlus (q x y x' y' : ℝ) : ℝ :=
  schurB q x y x' y' + Real.sqrt ((schurA q x y - 1) * (schurA q x' y' - 1))

noncomputable def wallMinus (q x y x' y' : ℝ) : ℝ :=
  schurB q x y x' y' - Real.sqrt ((schurA q x y - 1) * (schurA q x' y' - 1))

/-- The walls are exactly the roots of the four-point determinant. -/
theorem fourPointBlock_det_eq_zero_iff (q x y x' y' m : ℝ) (hq : 1 < q ^ 2)
    (hk : 0 < faceDet q x y) (hk' : 0 < faceDet q x' y') :
    (fourPointBlock q x y x' y' m).det = 0 ↔
      m = wallPlus q x y x' y' ∨ m = wallMinus q x y x' y' := by
  have hq' : 1 - q ^ 2 ≠ 0 := by intro h; linarith
  rw [fourPointBlock_det_schur q x y x' y' m hq']
  have hpos := schurA_sub_one_mul_pos q x y x' y' hq hk hk'
  have hsq : Real.sqrt ((schurA q x y - 1) * (schurA q x' y' - 1)) ^ 2 =
      (schurA q x y - 1) * (schurA q x' y' - 1) := Real.sq_sqrt hpos.le
  unfold wallPlus wallMinus
  constructor
  · intro h
    have h2 : (1 - schurA q x y) * (1 - schurA q x' y') - (m - schurB q x y x' y') ^ 2 = 0 :=
      (mul_eq_zero.1 h).resolve_left hq'
    have h4 : (m - schurB q x y x' y' -
        Real.sqrt ((schurA q x y - 1) * (schurA q x' y' - 1))) *
        (m - schurB q x y x' y' +
        Real.sqrt ((schurA q x y - 1) * (schurA q x' y' - 1))) = 0 := by
      linear_combination (-1 : ℝ) * h2 - hsq
    rcases mul_eq_zero.1 h4 with h5 | h5
    · left; linarith
    · right; linarith
  · intro h
    rcases h with h | h <;>
    · rw [h, mul_eq_zero]
      right
      linear_combination (-1 : ℝ) * hsq

/-- (6.1d): the wall separation is `2 √(Δ_k Δ_k') / (q² - 1)`. -/
theorem wallPlus_sub_wallMinus (q x y x' y' : ℝ) (hq : 1 < q ^ 2)
    (hk : 0 < faceDet q x y) (hk' : 0 < faceDet q x' y') :
    wallPlus q x y x' y' - wallMinus q x y x' y' =
      2 * Real.sqrt (faceDet q x y * faceDet q x' y') / (q ^ 2 - 1) := by
  have hq' : 1 - q ^ 2 ≠ 0 := by intro h; linarith
  have hq2 : 0 < q ^ 2 - 1 := by linarith
  unfold wallPlus wallMinus
  rw [schurA_sub_one q x y hq', schurA_sub_one q x' y' hq']
  have : faceDet q x y / (q ^ 2 - 1) * (faceDet q x' y' / (q ^ 2 - 1)) =
      faceDet q x y * faceDet q x' y' / (q ^ 2 - 1) ^ 2 := by
    field_simp
  rw [this, Real.sqrt_div (by positivity), Real.sqrt_sq hq2.le]
  ring

theorem wallMinus_lt_wallPlus (q x y x' y' : ℝ) (hq : 1 < q ^ 2)
    (hk : 0 < faceDet q x y) (hk' : 0 < faceDet q x' y') :
    wallMinus q x y x' y' < wallPlus q x y x' y' := by
  have h := wallPlus_sub_wallMinus q x y x' y' hq hk hk'
  have hq2 : 0 < q ^ 2 - 1 := by linarith
  have hs : 0 < Real.sqrt (faceDet q x y * faceDet q x' y') :=
    Real.sqrt_pos.2 (mul_pos hk hk')
  have : 0 < wallPlus q x y x' y' - wallMinus q x y x' y' := by
    rw [h]; positivity
  linarith

/-! ## The unsquared branch selector (6.1e)–(6.1g) -/

/-- `χ(η) = S - ηT - 2`. -/
def chiSel (S T η : ℝ) : ℝ := S - η * T - 2

/-- (6.1f), lower branch: `χ(η₋) T = 2 (H_a H_b - C - T)` where
`η₋ = ((H_a - H_b)/T)²`, given `H_a² = aT + C`, `H_b² = bT + C`, `S = a + b`. -/
theorem chiSel_lower (a b T C Ha Hb : ℝ) (hT : T ≠ 0)
    (ha : Ha ^ 2 = a * T + C) (hb : Hb ^ 2 = b * T + C) :
    chiSel (a + b) T (((Ha - Hb) / T) ^ 2) * T = 2 * (Ha * Hb - C - T) := by
  unfold chiSel
  field_simp
  linear_combination (-1 : ℝ) * ha + (-1 : ℝ) * hb

/-- (6.1f), upper branch: `χ(η₊) T = -2 (H_a H_b + C + T)`. -/
theorem chiSel_upper (a b T C Ha Hb : ℝ) (hT : T ≠ 0)
    (ha : Ha ^ 2 = a * T + C) (hb : Hb ^ 2 = b * T + C) :
    chiSel (a + b) T (((Ha + Hb) / T) ^ 2) * T = -2 * (Ha * Hb + C + T) := by
  unfold chiSel
  field_simp
  linear_combination (-1 : ℝ) * ha + (-1 : ℝ) * hb

/-- (6.1g): `(H_a H_b)² - (C + T)² = T((ab - 1)T + C(S - 2))`. -/
theorem selector_square_identity (a b T C Ha Hb : ℝ)
    (ha : Ha ^ 2 = a * T + C) (hb : Hb ^ 2 = b * T + C) :
    (Ha * Hb) ^ 2 - (C + T) ^ 2 = T * ((a * b - 1) * T + C * (a + b - 2)) := by
  have : (Ha * Hb) ^ 2 = Ha ^ 2 * Hb ^ 2 := by ring
  rw [this, ha, hb]
  ring

/-- With `u, v, a, b > 1`, `T = u + v`, `C = uv + 1`: the lower branch has
`χ(η₋) > 0`. -/
theorem chiSel_lower_pos (u v a b Ha Hb : ℝ) (hu : 1 < u) (hv : 1 < v) (ha1 : 1 < a)
    (hb1 : 1 < b) (hHa : 0 < Ha) (hHb : 0 < Hb)
    (ha : Ha ^ 2 = a * (u + v) + (u * v + 1)) (hb : Hb ^ 2 = b * (u + v) + (u * v + 1)) :
    0 < chiSel (a + b) (u + v) (((Ha - Hb) / (u + v)) ^ 2) := by
  have hT : 0 < u + v := by linarith
  have hkey := selector_square_identity a b (u + v) (u * v + 1) Ha Hb ha hb
  have hpos : 0 < (u + v) * ((a * b - 1) * (u + v) + (u * v + 1) * (a + b - 2)) := by
    have : 0 < a * b - 1 := by nlinarith
    have : 0 < a + b - 2 := by linarith
    positivity
  have hprod : u * v + 1 + (u + v) < Ha * Hb := by
    by_contra hcon
    push Not at hcon
    have h1 : 0 < Ha * Hb := mul_pos hHa hHb
    have := mul_self_le_mul_self h1.le hcon
    nlinarith [hkey, hpos]
  have h := chiSel_lower a b (u + v) (u * v + 1) Ha Hb hT.ne' ha hb
  have : 0 < chiSel (a + b) (u + v) (((Ha - Hb) / (u + v)) ^ 2) * (u + v) := by
    rw [h]; linarith
  exact pos_of_mul_pos_left this hT.le

/-- The upper branch has `χ(η₊) < 0`. -/
theorem chiSel_upper_neg (u v a b Ha Hb : ℝ) (hu : 1 < u) (hv : 1 < v)
    (hHa : 0 < Ha) (hHb : 0 < Hb)
    (ha : Ha ^ 2 = a * (u + v) + (u * v + 1)) (hb : Hb ^ 2 = b * (u + v) + (u * v + 1)) :
    chiSel (a + b) (u + v) (((Ha + Hb) / (u + v)) ^ 2) < 0 := by
  have hT : 0 < u + v := by linarith
  have h := chiSel_upper a b (u + v) (u * v + 1) Ha Hb hT.ne' ha hb
  have hneg : chiSel (a + b) (u + v) (((Ha + Hb) / (u + v)) ^ 2) * (u + v) < 0 := by
    rw [h]
    have : 0 < Ha * Hb := mul_pos hHa hHb
    nlinarith
  exact neg_of_mul_neg_left hneg hT.le

end

end Packing.Octahedron
