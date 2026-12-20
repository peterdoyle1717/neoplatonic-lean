import Packing.Octahedron.NormalizedGram
import Mathlib

/-!
# The rank-five denominator boundary (lemma C3a1, second half)

At a denominator boundary with `A_0 = A_1 = 0`, `A_2 = a`, and pair sums
`s_0 = s_1 = S`, `s_2 = T`, the normalized Gram `Ĝ` restricted to the plane
spanned by the pair-sum vectors `e_{A0}+e_{B0}+e_{A1}+e_{B1}` and
`e_{A2}+e_{B2}` is twice

```
[[-2S²-8, -ST-4], [-ST-4, a - T²/2 - 2]].
```

Its determinant is `4(S-T)² - 2(S²+4)a`, so `det ≤ 0 ↔ a ≥ 2(S-T)²/(S²+4)`,
and `B_2 = 4 - a > 0 ↔ a < 4`.  The inertia consumer is recorded as the
completed-square criterion: a symmetric `2×2` form with negative first entry
and positive determinant is negative definite on the whole plane, which is
two negative directions.  (That `Ĝ` has only one negative direction on the
physical chart is the analytic input of C3a1, consumed later.)

Only pair sums enter these identities; the pair differences are free.
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

/-- Indicator of the vertices of pair `i`. -/
def pairVec (i : Fin 3) : OctVertex → ℝ := fun v => if v.1 = i then 1 else 0

/-- The quadratic-form pairing `uᵀ M v`. -/
def gramPair (M : Matrix OctVertex OctVertex ℝ) (u v : OctVertex → ℝ) : ℝ :=
  u ⬝ᵥ (M *ᵥ v)

/-- The restricted `2×2` boundary form (paper, C3a1). -/
def boundaryForm (S T a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-2 * S ^ 2 - 8, -S * T - 4; -S * T - 4, a - T ^ 2 / 2 - 2]

/-- Its determinant. -/
theorem boundaryForm_det (S T a : ℝ) :
    (boundaryForm S T a).det = 4 * (S - T) ^ 2 - 2 * (S ^ 2 + 4) * a := by
  simp [boundaryForm, Matrix.det_fin_two]
  ring

/-- `det ≤ 0 ↔ a ≥ 2(S-T)²/(S²+4)`. -/
theorem boundaryForm_det_nonpos_iff (S T a : ℝ) :
    (boundaryForm S T a).det ≤ 0 ↔ 2 * (S - T) ^ 2 / (S ^ 2 + 4) ≤ a := by
  rw [boundaryForm_det]
  have hpos : 0 < S ^ 2 + 4 := by positivity
  rw [div_le_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

/-- `B_2 > 0 ↔ a < 4`. -/
theorem BOfA_two_pos_iff (A : OppositeParams) : 0 < BOfA A 2 ↔ A 2 < 4 := by
  unfold BOfA; constructor <;> intro h <;> linarith

/-- A symmetric `2×2` form with `m₁₁ < 0` and positive determinant is
negative on every nonzero vector: two negative directions. -/
theorem negdef_of_neg_entry_pos_det {m11 m12 m22 : ℝ} (h11 : m11 < 0)
    (hdet : 0 < m11 * m22 - m12 ^ 2) (u v : ℝ) (huv : u ≠ 0 ∨ v ≠ 0) :
    m11 * u ^ 2 + 2 * m12 * u * v + m22 * v ^ 2 < 0 := by
  have key : m11 * (m11 * u ^ 2 + 2 * m12 * u * v + m22 * v ^ 2) =
      (m11 * u + m12 * v) ^ 2 + (m11 * m22 - m12 ^ 2) * v ^ 2 := by ring
  have hpos : 0 < (m11 * u + m12 * v) ^ 2 + (m11 * m22 - m12 ^ 2) * v ^ 2 := by
    rcases huv with hu | hv
    · by_cases hv : v = 0
      · subst hv
        have : m11 * u ≠ 0 := mul_ne_zero h11.ne hu
        simp only [mul_zero, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
        positivity
      · have : 0 < (m11 * m22 - m12 ^ 2) * v ^ 2 := by positivity
        nlinarith [sq_nonneg (m11 * u + m12 * v)]
    · have : 0 < (m11 * m22 - m12 ^ 2) * v ^ 2 := by positivity
      nlinarith [sq_nonneg (m11 * u + m12 * v)]
  rw [← key] at hpos
  exact neg_of_mul_pos_right hpos h11.le

/-! ## The restriction identities -/

/-- Pair-sum hypotheses: `x_{A0}+x_{B0} = x_{A1}+x_{B1} = S`, `x_{A2}+x_{B2} = T`. -/
structure BoundarySums (x : OctVertex → ℝ) (S T : ℝ) : Prop where
  s0 : x (0, true) + x (0, false) = S
  s1 : x (1, true) + x (1, false) = S
  s2 : x (2, true) + x (2, false) = T

theorem gramPair_expand (M : Matrix OctVertex OctVertex ℝ) (u v : OctVertex → ℝ) :
    gramPair M u v = ∑ a : OctVertex, ∑ b : OctVertex, u a * M a b * v b := by
  simp only [gramPair, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `(e₀+e₁)ᵀ Ĝ (e₀+e₁) = 2(-2S²-8)` at `A_0 = A_1 = 0`. -/
theorem boundary_form_00 (x : OctVertex → ℝ) (A : OppositeParams) (S T : ℝ)
    (hx : BoundarySums x S T) (h0 : A 0 = 0) (h1 : A 1 = 0) :
    gramPair (normalizedGram x A) (pairVec 0 + pairVec 1) (pairVec 0 + pairVec 1) =
      2 * (-2 * S ^ 2 - 8) := by
  rw [gramPair_expand]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, pairVec,
    normalizedGram, Pi.add_apply, h0, h1]
  simp
  linear_combination
    (-(x (0, true) + x (0, false) + x (1, true) + x (1, false)) - 2 * S) * (hx.s0 + hx.s1)

/-- `(e₀+e₁)ᵀ Ĝ e₂ = 2(-ST-4)`. -/
theorem boundary_form_02 (x : OctVertex → ℝ) (A : OppositeParams) (S T : ℝ)
    (hx : BoundarySums x S T) :
    gramPair (normalizedGram x A) (pairVec 0 + pairVec 1) (pairVec 2) = 2 * (-S * T - 4) := by
  rw [gramPair_expand]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, pairVec,
    normalizedGram, Pi.add_apply]
  simp
  linear_combination (-(x (2, true) + x (2, false))) * (hx.s0 + hx.s1) - 2 * S * hx.s2

/-- `e₂ᵀ Ĝ e₂ = 2(a - T²/2 - 2)` at `A_2 = a`. -/
theorem boundary_form_22 (x : OctVertex → ℝ) (A : OppositeParams) (S T a : ℝ)
    (hx : BoundarySums x S T) (h2 : A 2 = a) :
    gramPair (normalizedGram x A) (pairVec 2) (pairVec 2) = 2 * (a - T ^ 2 / 2 - 2) := by
  rw [gramPair_expand]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, pairVec,
    normalizedGram, h2]
  simp
  linear_combination (-(x (2, true) + x (2, false) + T)) * hx.s2

/-- The restricted form is `2 · boundaryForm`. -/
theorem boundary_form_matrix (x : OctVertex → ℝ) (A : OppositeParams) (S T a : ℝ)
    (hx : BoundarySums x S T) (h0 : A 0 = 0) (h1 : A 1 = 0) (h2 : A 2 = a) :
    !![gramPair (normalizedGram x A) (pairVec 0 + pairVec 1) (pairVec 0 + pairVec 1),
        gramPair (normalizedGram x A) (pairVec 0 + pairVec 1) (pairVec 2);
       gramPair (normalizedGram x A) (pairVec 0 + pairVec 1) (pairVec 2),
        gramPair (normalizedGram x A) (pairVec 2) (pairVec 2)] =
      (2 : ℝ) • boundaryForm S T a := by
  rw [boundary_form_00 x A S T hx h0 h1, boundary_form_02 x A S T hx,
    boundary_form_22 x A S T a hx h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boundaryForm]

end

end Packing.Octahedron
