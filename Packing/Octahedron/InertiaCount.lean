import Packing.Octahedron.BoundaryInertia
import Packing.Octahedron.KernelPatterns
import Packing.Octahedron.GaleMidpoint
import Mathlib

/-!
# The inertia count and relabeling (lemma C3a1, first half)

`M₀ = Ĝ + x xᵀ + 1 1ᵀ` is block diagonal with eigenvalue `A_i` on the
pair-sum vector `pairVec i` and `B_i = 4 - A_i` on the pair-difference vector
`pairDiffVec i` (`blockM0_mulVec_pairVec`, `blockM0_mulVec_pairDiffVec`,
`quadForm_blockM0`).  The inertia hypothesis of A3 enters through the
Lorentz Gram factorization `Ĝ = Λᵀ J Λ`, `J = diag(1,1,1,-1)` (`LorentzGram`;
a realization supplies `Λ` with columns `X_v / sinh r_v`).  This
factorization is a consequence of A3's inertia `(3+,1-,2 zero)`, weaker
than it (with full row rank four of `Λ` it is equivalent to that inertia by
Sylvester's law; no rank is assumed or needed below).  Then

* no two `A_i` are negative (`not_two_negative`): otherwise `Ĝ` would be
  negative definite on the pair-sum plane, which meets the kernel of the
  time coordinate, where the Lorentz form is `≥ 0`;
* some `A_i` is negative when all `A_i ≠ 0` and all `A_i < 4`
  (`exists_negative`): otherwise `M₀` is positive definite and `Ĝ` is
  positive on the four-dimensional subspace `x ⬝ v = 0 = 1 ⬝ v`, which
  meets the three conditions `(Λ v)_{0,1,2} = 0` in a nonzero vector, where
  the Lorentz form is `≤ 0`.

Hence exactly one `A_i` is negative and the other two lie in `(0, 4)`, i.e.
`y_i = 1/A_i` is negative once and exceeds `1/4` twice.  Pair permutations
act by `pairPerm`, the normalized Gram is equivariant
(`normalizedGram_relabel`), `LorentzGram` transports, and the negative pair
can be moved to index `1` (`exists_relabel_neg_one`), the sorted physical
cell of C3a.
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

section blockStructure

variable (x : OctVertex → ℝ) (A : OppositeParams)

/-- The pair-difference vector: `+1` at `A_i = (i,false)`, `-1` at `B_i = (i,true)`. -/
def pairDiffVec (i : Fin 3) : OctVertex → ℝ := fun v => if v.1 = i then (if v.2 then -1 else 1) else 0

theorem blockM0_mulVec_pairVec (i : Fin 3) : blockM0 A *ᵥ pairVec i = A i • pairVec i := by
  funext u
  rcases u with ⟨a, b⟩
  simp only [mulVec, dotProduct, blockM0, pairVec, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fintype.sum_bool, Pi.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> simp

theorem blockM0_mulVec_pairDiffVec (i : Fin 3) : blockM0 A *ᵥ pairDiffVec i = BOfA A i • pairDiffVec i := by
  funext u
  rcases u with ⟨a, b⟩
  simp only [mulVec, dotProduct, blockM0, pairDiffVec, BOfA, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fintype.sum_bool, Pi.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> simp <;> ring

/-- The quadratic form of `M₀` in pair-sum and pair-difference coordinates. -/
theorem quadForm_blockM0 (v : OctVertex → ℝ) :
    v ⬝ᵥ (blockM0 A *ᵥ v) =
      ∑ i : Fin 3, (A i * (v (i, false) + v (i, true)) ^ 2 +
        BOfA A i * (v (i, false) - v (i, true)) ^ 2) / 2 := by
  simp only [mulVec, dotProduct, blockM0, BOfA, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fintype.sum_bool]
  simp
  ring

/-- `v ⬝ Ĝ v = v ⬝ M₀ v - (x ⬝ v)² - (Σ v)²`. -/
theorem quadForm_normalizedGram (v : OctVertex → ℝ) :
    v ⬝ᵥ (normalizedGram x A *ᵥ v) = v ⬝ᵥ (blockM0 A *ᵥ v) - (x ⬝ᵥ v) ^ 2 - (∑ u, v u) ^ 2 := by
  simp only [mulVec, dotProduct, normalizedGram, blockM0, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fintype.sum_bool]
  simp
  ring

end blockStructure

/-! ## The Lorentz Gram hypothesis -/

section lorentz

/-- `J = diag(1,1,1,-1)`: signature `(3,1)`, time coordinate last. -/
def lorentzJ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 1, -1]

/-- The normalized Gram is the Lorentz Gram of six vectors of `ℝ^{3,1}` (the columns of `Λ`;
for a realization, `X_v / sinh r_v`).  A consequence of A3's inertia `(3+,1-,2 zero)`, weaker
than it: it does not fix the rank (with full row rank four it is equivalent to that inertia by
Sylvester's law).  Data, used only as a hypothesis; nothing asserts its existence. -/
structure LorentzGram (x : OctVertex → ℝ) (A : OppositeParams) where
  Λ : Matrix (Fin 4) OctVertex ℝ
  gram : normalizedGram x A = Λᵀ * lorentzJ * Λ

variable {x : OctVertex → ℝ} {A : OppositeParams}

theorem LorentzGram.quadForm (h : LorentzGram x A) (v : OctVertex → ℝ) :
    v ⬝ᵥ (normalizedGram x A *ᵥ v) =
      (h.Λ *ᵥ v) 0 ^ 2 + (h.Λ *ᵥ v) 1 ^ 2 + (h.Λ *ᵥ v) 2 ^ 2 - (h.Λ *ᵥ v) 3 ^ 2 := by
  rw [h.gram, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [lorentzJ, mulVec_diagonal, dotProduct, Fin.sum_univ_four]
  simp
  ring

/-- No two `A_i` are negative. -/
theorem not_two_negative (h : LorentzGram x A) {i j : Fin 3} (hij : i ≠ j) (hi : A i < 0)
    (hj : A j < 0) : False := by
  obtain ⟨a, b, hab, hlin⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      (h.Λ *ᵥ pairVec i) 3 * a + (h.Λ *ᵥ pairVec j) 3 * b = 0 := by
    by_cases hf : (h.Λ *ᵥ pairVec i) 3 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hf]⟩
    · exact ⟨(h.Λ *ᵥ pairVec j) 3, -(h.Λ *ᵥ pairVec i) 3, Or.inr (neg_ne_zero.mpr hf), by ring⟩
  set w : OctVertex → ℝ := a • pairVec i + b • pairVec j with hw
  have hw3 : (h.Λ *ᵥ w) 3 = 0 := by
    simp only [hw, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hlin
  have hlor : 0 ≤ w ⬝ᵥ (normalizedGram x A *ᵥ w) := by
    rw [h.quadForm w, hw3]
    nlinarith [sq_nonneg ((h.Λ *ᵥ w) 0), sq_nonneg ((h.Λ *ᵥ w) 1), sq_nonneg ((h.Λ *ᵥ w) 2)]
  have hsum : ∑ k : Fin 3, (A k * (w (k, false) + w (k, true)) ^ 2 +
      BOfA A k * (w (k, false) - w (k, true)) ^ 2) / 2 = 2 * A i * a ^ 2 + 2 * A j * b ^ 2 := by
    simp only [hw, pairVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> ring
  have hneg : w ⬝ᵥ (normalizedGram x A *ᵥ w) < 0 := by
    rw [quadForm_normalizedGram, quadForm_blockM0, hsum]
    have hstrict : 2 * A i * a ^ 2 + 2 * A j * b ^ 2 < 0 := by
      rcases hab with ha | hb
      · have h1 : 0 < a ^ 2 * (-A i) := mul_pos (by positivity) (neg_pos.mpr hi)
        have h2 : 0 ≤ b ^ 2 * (-A j) := mul_nonneg (sq_nonneg b) (neg_nonneg.mpr hj.le)
        nlinarith
      · have h1 : 0 ≤ a ^ 2 * (-A i) := mul_nonneg (sq_nonneg a) (neg_nonneg.mpr hi.le)
        have h2 : 0 < b ^ 2 * (-A j) := mul_pos (by positivity) (neg_pos.mpr hj)
        nlinarith
    nlinarith [sq_nonneg (x ⬝ᵥ w), sq_nonneg (∑ u, w u)]
  linarith

theorem card_octVertex : Fintype.card OctVertex = 6 := by decide

/-- Some `A_i` is negative when every `A_i` is nonzero and below `4`. -/
theorem exists_negative (h : LorentzGram x A) (hne : ∀ i, A i ≠ 0) (hB : ∀ i, A i < 4) :
    ∃ i, A i < 0 := by
  by_contra hcon
  have hpos : ∀ i, 0 < A i := fun i =>
    lt_of_le_of_ne (not_lt.mp fun h' => hcon ⟨i, h'⟩) (hne i).symm
  let C : Matrix (Fin 5) OctVertex ℝ := Matrix.of ![x, 1, h.Λ 0, h.Λ 1, h.Λ 2]
  have hker : LinearMap.ker (Matrix.toLin' C) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, card_octVertex]
    simp
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hw
  have hrow : ∀ r : Fin 5, (C *ᵥ w) r = 0 := fun r => congrFun hw r
  have hx : x ⬝ᵥ w = 0 := by simpa [C, mulVec] using hrow 0
  have h1 : ∑ u, w u = 0 := by simpa [C, mulVec, dotProduct] using hrow 1
  have hL0 : (h.Λ *ᵥ w) 0 = 0 := by simpa [C, mulVec] using hrow 2
  have hL1 : (h.Λ *ᵥ w) 1 = 0 := by simpa [C, mulVec] using hrow 3
  have hL2 : (h.Λ *ᵥ w) 2 = 0 := by simpa [C, mulVec] using hrow 4
  have hle : w ⬝ᵥ (normalizedGram x A *ᵥ w) ≤ 0 := by
    rw [h.quadForm w, hL0, hL1, hL2]
    nlinarith [sq_nonneg ((h.Λ *ᵥ w) 3)]
  have hgt : 0 < w ⬝ᵥ (normalizedGram x A *ᵥ w) := by
    rw [quadForm_normalizedGram, hx, h1, quadForm_blockM0]
    simp only [sub_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    obtain ⟨⟨k, b⟩, hkb⟩ := Function.ne_iff.mp hw0
    have hterm : ∀ k : Fin 3, 0 ≤ (A k * (w (k, false) + w (k, true)) ^ 2 +
        BOfA A k * (w (k, false) - w (k, true)) ^ 2) / 2 := fun k => by
      have hBk : 0 < BOfA A k := by unfold BOfA; linarith [hB k]
      exact div_nonneg (add_nonneg (mul_nonneg (hpos k).le (sq_nonneg _))
        (mul_nonneg hBk.le (sq_nonneg _))) (by norm_num)
    apply Finset.sum_pos' (fun k _ => hterm k) ⟨k, Finset.mem_univ k, ?_⟩
    have hBk : 0 < BOfA A k := by unfold BOfA; linarith [hB k]
    have hsd : (w (k, false) + w (k, true)) ≠ 0 ∨ (w (k, false) - w (k, true)) ≠ 0 := by
      by_contra hboth
      simp only [not_or, not_not] at hboth
      have hf : w (k, false) = 0 := by linarith [hboth.1, hboth.2]
      have ht : w (k, true) = 0 := by linarith [hboth.1, hboth.2]
      cases b
      · exact hkb (by simpa using hf)
      · exact hkb (by simpa using ht)
    rcases hsd with hs | hd
    · have hs2 : 0 < (w (k, false) + w (k, true)) ^ 2 := by positivity
      have := mul_pos (hpos k) hs2
      nlinarith [mul_nonneg hBk.le (sq_nonneg (w (k, false) - w (k, true)))]
    · have hd2 : 0 < (w (k, false) - w (k, true)) ^ 2 := by positivity
      have := mul_pos hBk hd2
      nlinarith [mul_nonneg (hpos k).le (sq_nonneg (w (k, false) + w (k, true)))]
  linarith

/-- Exactly one `A_i` is negative. -/
theorem unique_negative (h : LorentzGram x A) (hne : ∀ i, A i ≠ 0) (hB : ∀ i, A i < 4) :
    ∃! i, A i < 0 := by
  obtain ⟨i, hi⟩ := exists_negative h hne hB
  exact ⟨i, hi, fun j hj => by_contra fun hne' => not_two_negative h hne' hj hi⟩

/-- The other two pairs have `0 < A_j < 4`. -/
theorem positive_of_ne (h : LorentzGram x A) (hne : ∀ i, A i ≠ 0) (hB : ∀ i, A i < 4) {i : Fin 3}
    (hi : A i < 0) {j : Fin 3} (hj : j ≠ i) : 0 < A j ∧ A j < 4 :=
  ⟨lt_of_le_of_ne (not_lt.mp fun hj' => not_two_negative h hj hj' hi) (hne j).symm, hB j⟩

/-- `y = 1/A > 1/4` for a positive pair. -/
theorem inv_gt_quarter {a : ℝ} (h0 : 0 < a) (h4 : a < 4) : 1 / 4 < 1 / a :=
  one_div_lt_one_div_of_lt h0 h4

/-- `y = 1/A < 0` for the negative pair. -/
theorem inv_neg_of_neg {a : ℝ} (h : a < 0) : 1 / a < 0 := one_div_neg.mpr h

/-- `y_j = 1/A_j > 1/4` for every pair other than the negative one. -/
theorem inv_gt_quarter_of_ne (h : LorentzGram x A) (hne : ∀ i, A i ≠ 0) (hB : ∀ i, A i < 4)
    {i : Fin 3} (hi : A i < 0) {j : Fin 3} (hj : j ≠ i) : 1 / 4 < 1 / A j :=
  (positive_of_ne h hne hB hi hj).elim fun h0 h4 => inv_gt_quarter h0 h4

/-- The consumer contract of C3a/D2 (`GaleSigns` of `GaleMidpoint.lean`): `y = 1/A` has exactly
one negative pair.  `hne` is essential because of Lean's `1/0 = 0`. -/
theorem galeSigns_inv (h : LorentzGram x A) (hne : ∀ i, A i ≠ 0) (hB : ∀ i, A i < 4) :
    ∃! i, GaleSigns i (fun j => 1 / A j) := by
  obtain ⟨i, hi, huniq⟩ := unique_negative h hne hB
  refine ⟨i, ⟨inv_neg_of_neg hi, fun j hj => one_div_pos.mpr (positive_of_ne h hne hB hi hj).1⟩,
    fun k hk => huniq k (one_div_neg.mp hk.1)⟩

end lorentz

/-! ## Relabeling by pair permutations -/

section relabel

variable (x : OctVertex → ℝ) (A : OppositeParams)

/-- The pair permutation `(i, b) ↦ (σ i, b)`. -/
def pairPerm (σ : Equiv.Perm (Fin 3)) : Equiv.Perm OctVertex := σ.prodCongr (Equiv.refl Bool)

theorem pairPerm_apply (σ : Equiv.Perm (Fin 3)) (v : OctVertex) : pairPerm σ v = (σ v.1, v.2) := rfl

/-- The normalized Gram is equivariant under pair permutations. -/
theorem normalizedGram_relabel (σ : Equiv.Perm (Fin 3)) :
    normalizedGram (x ∘ pairPerm σ) (A ∘ σ) =
      (normalizedGram x A).submatrix (pairPerm σ) (pairPerm σ) := by
  ext u v
  simp only [normalizedGram, submatrix_apply, Function.comp, pairPerm_apply]
  have h1 : ((σ u.1, u.2) = (σ v.1, v.2)) ↔ u = v := by
    rw [Prod.ext_iff, Prod.ext_iff, σ.injective.eq_iff]
  have h2 : (σ u.1 = σ v.1) ↔ u.1 = v.1 := σ.injective.eq_iff
  simp only [h1, h2]

theorem blockM0_relabel (σ : Equiv.Perm (Fin 3)) :
    blockM0 (A ∘ σ) = (blockM0 A).submatrix (pairPerm σ) (pairPerm σ) := by
  ext u v
  simp only [blockM0, submatrix_apply, Function.comp, pairPerm_apply]
  have h1 : ((σ u.1, u.2) = (σ v.1, v.2)) ↔ u = v := by
    rw [Prod.ext_iff, Prod.ext_iff, σ.injective.eq_iff]
  have h2 : (σ u.1 = σ v.1) ↔ u.1 = v.1 := σ.injective.eq_iff
  simp only [h1, h2]

/-- `LorentzGram` transports along a pair permutation. -/
def LorentzGram.relabel {x : OctVertex → ℝ} {A : OppositeParams} (h : LorentzGram x A)
    (σ : Equiv.Perm (Fin 3)) : LorentzGram (x ∘ pairPerm σ) (A ∘ σ) where
  Λ := h.Λ.submatrix id (pairPerm σ)
  gram := by
    rw [normalizedGram_relabel, h.gram]
    ext u v
    simp [Matrix.mul_apply, submatrix_apply, transpose_apply]

/-- The pair sums `sOf` and differences `dOf` of `KernelPatterns.lean` permute with the labels. -/
theorem sOf_relabel (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    sOf (x ∘ pairPerm σ) i = sOf x (σ i) := rfl

theorem dOf_relabel (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    dOf (x ∘ pairPerm σ) i = dOf x (σ i) := rfl

/-- After relabeling by `swap i 1`, the negative pair is pair `1` and the others lie in `(0,4)`. -/
theorem exists_relabel_neg_one {x : OctVertex → ℝ} {A : OppositeParams} (h : LorentzGram x A)
    (hne : ∀ i, A i ≠ 0) (hB : ∀ i, A i < 4) :
    ∃ σ : Equiv.Perm (Fin 3), (A ∘ σ) 1 < 0 ∧ ∀ j, j ≠ 1 → 0 < (A ∘ σ) j ∧ (A ∘ σ) j < 4 := by
  obtain ⟨i, hi⟩ := exists_negative h hne hB
  refine ⟨Equiv.swap i 1, ?_, ?_⟩
  · simpa [Function.comp, Equiv.swap_apply_right] using hi
  · intro j hj
    have hji : Equiv.swap i 1 j ≠ i := by
      intro heq
      exact hj ((Equiv.swap i 1).injective (heq.trans (Equiv.swap_apply_right i 1).symm))
    exact positive_of_ne h hne hB hi hji

/-- D2d's relabel: with `0 < A 2` the negative pair is among `0, 1`; `swap i 1` fixes pair `2`,
puts the negative pair at `1` and the positive pair at `0`, in the `y = 1/A` form. -/
theorem exists_relabel_fix_two {x : OctVertex → ℝ} {A : OppositeParams} (h : LorentzGram x A)
    (hne : ∀ i, A i ≠ 0) (hB : ∀ i, A i < 4) (h2 : 0 < A 2) :
    ∃ σ : Equiv.Perm (Fin 3), σ 2 = 2 ∧ 1 / 4 < 1 / (A ∘ σ) 0 ∧ 1 / (A ∘ σ) 1 < 0 := by
  obtain ⟨i, hi⟩ := exists_negative h hne hB
  have hi2 : i ≠ 2 := fun h' => by rw [h'] at hi; linarith
  refine ⟨Equiv.swap i 1, Equiv.swap_apply_of_ne_of_ne hi2.symm (by decide), ?_, ?_⟩
  · have hne0 : Equiv.swap i 1 0 ≠ i := fun heq => by
      have h01 := (Equiv.swap i 1).injective (heq.trans (Equiv.swap_apply_right i 1).symm)
      exact absurd h01 (by decide)
    exact inv_gt_quarter_of_ne h hne hB hi hne0
  · simpa [Function.comp, Equiv.swap_apply_right] using inv_neg_of_neg hi

end relabel

end

end Packing.Octahedron
