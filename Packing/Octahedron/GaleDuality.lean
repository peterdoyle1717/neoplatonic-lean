import Packing.Octahedron.CornerBridge
import Mathlib

/-!
# Gale duality for the Lorentz factor

For `Λ : Matrix (Fin 4) OctVertex ℝ` with a right inverse `W` (`Λ * W = 1`) and a kernel matrix
`K : Matrix OctVertex (Fin 2) ℝ` (`Λ * K = 0`, injective columns), every block split `e` gives
`det (Λ restricted to the block columns) = c · sign(e ∘ e₀⁻¹) · det (K restricted to the
complementary rows)` with one nonzero constant `c` (depending on the reference split `e₀`).
Proof: with `N e = fromBlocks Λ_I Λ_J 0 1` and `P e = fromBlocks W_I K_I W_J K_J`,
`N e * P e = fromBlocks 1 0 W_J K_J`, so `det Λ_I · det (P e) = det K_J`, and `P e` is a row
permutation of `P e₀`, which is invertible.
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

section duality

variable (Λ : Matrix (Fin 4) OctVertex ℝ) (K : Matrix OctVertex (Fin 2) ℝ)
  (W : Matrix OctVertex (Fin 4) ℝ)

/-- The block columns of `Λ`. -/
def blockCols (e : BlockSplit) : Matrix (Fin 4) (Fin 4) ℝ := Λ.submatrix id (e ∘ Sum.inl)

/-- The complementary columns of `Λ`. -/
def compCols (e : BlockSplit) : Matrix (Fin 4) (Fin 2) ℝ := Λ.submatrix id (e ∘ Sum.inr)

/-- The complementary rows of the kernel matrix. -/
def compRows (e : BlockSplit) : Matrix (Fin 2) (Fin 2) ℝ := K.submatrix (e ∘ Sum.inr) id

/-- The matrix `P e = [W | K]` with rows reindexed by the split. -/
def dualP (e : BlockSplit) : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ :=
  fromBlocks (W.submatrix (e ∘ Sum.inl) id) (K.submatrix (e ∘ Sum.inl) id)
    (W.submatrix (e ∘ Sum.inr) id) (K.submatrix (e ∘ Sum.inr) id)

theorem dualP_eq_fromCols (e : BlockSplit) :
    dualP K W e = fromCols (W.submatrix e id) (K.submatrix e id) := by
  ext (i | i) (j | j) <;> rfl

theorem dualP_reindex (e₀ e : BlockSplit) :
    dualP K W e = (dualP K W e₀).submatrix (e.trans e₀.symm) id := by
  rw [dualP_eq_fromCols, dualP_eq_fromCols]
  ext i (j | j) <;> simp [Matrix.submatrix_apply]

/-- `Λ_I W_I + Λ_J W_J = Λ W` and `Λ_I K_I + Λ_J K_J = Λ K` (the product over `OctVertex`
split along `e`). -/
theorem blockCols_mul_add (e : BlockSplit) (M : Matrix OctVertex (Fin 4) ℝ) :
    blockCols Λ e * M.submatrix (e ∘ Sum.inl) id + compCols Λ e * M.submatrix (e ∘ Sum.inr) id =
      Λ * M := by
  have h1 : Λ.submatrix id e = fromCols (blockCols Λ e) (compCols Λ e) := by
    ext i (j | j) <;> rfl
  have h2 : M.submatrix e id = fromRows (M.submatrix (e ∘ Sum.inl) id) (M.submatrix (e ∘ Sum.inr) id) := by
    ext (i | i) j <;> rfl
  have h3 : Λ.submatrix id e * M.submatrix e id = Λ * M := by
    rw [← Matrix.submatrix_id_id (Λ * M), ← Matrix.submatrix_mul_equiv Λ M id e id]
  rw [← h3, h1, h2, fromCols_mul_fromRows]

theorem blockCols_mul_add' (e : BlockSplit) (M : Matrix OctVertex (Fin 2) ℝ) :
    blockCols Λ e * M.submatrix (e ∘ Sum.inl) id + compCols Λ e * M.submatrix (e ∘ Sum.inr) id =
      Λ * M := by
  have h1 : Λ.submatrix id e = fromCols (blockCols Λ e) (compCols Λ e) := by
    ext i (j | j) <;> rfl
  have h2 : M.submatrix e id = fromRows (M.submatrix (e ∘ Sum.inl) id) (M.submatrix (e ∘ Sum.inr) id) := by
    ext (i | i) j <;> rfl
  have h3 : Λ.submatrix id e * M.submatrix e id = Λ * M := by
    rw [← Matrix.submatrix_id_id (Λ * M), ← Matrix.submatrix_mul_equiv Λ M id e id]
  rw [← h3, h1, h2, fromCols_mul_fromRows]

/-- The key block identity `N e * P e = fromBlocks 1 0 W_J K_J`. -/
theorem dual_block_identity (hΛK : Λ * K = 0) (hΛW : Λ * W = 1) (e : BlockSplit) :
    fromBlocks (blockCols Λ e) (compCols Λ e) 0 1 * dualP K W e =
      fromBlocks 1 0 (W.submatrix (e ∘ Sum.inr) id) (compRows K e) := by
  unfold dualP compRows
  rw [fromBlocks_multiply]
  congr 1
  · rw [blockCols_mul_add, hΛW]
  · rw [blockCols_mul_add', hΛK]
  · simp
  · simp

theorem det_blockCols_mul_det_dualP (hΛK : Λ * K = 0) (hΛW : Λ * W = 1) (e : BlockSplit) :
    (blockCols Λ e).det * (dualP K W e).det = (compRows K e).det := by
  have h := congrArg Matrix.det (dual_block_identity Λ K W hΛK hΛW e)
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, det_one, mul_one,
    one_mul] at h
  exact h

/-- `P e₀` is invertible: its kernel is trivial. -/
theorem det_dualP_ne_zero (hΛK : Λ * K = 0) (hΛW : Λ * W = 1)
    (hK : Function.Injective K.mulVec) (e : BlockSplit) : (dualP K W e).det ≠ 0 := by
  have hinj : Function.Injective (dualP K W e).mulVec := by
    rw [dualP_eq_fromCols]
    intro u v huv
    -- reduce to a kernel statement
    suffices hker : ∀ z : Fin 4 ⊕ Fin 2 → ℝ,
        fromCols (W.submatrix e id) (K.submatrix e id) *ᵥ z = 0 → z = 0 by
      have := hker (u - v) (by rw [mulVec_sub, huv, sub_self])
      exact sub_eq_zero.mp this
    intro z hz
    obtain ⟨z₁, z₂, rfl⟩ : ∃ z₁ z₂, z = Sum.elim z₁ z₂ := ⟨z ∘ Sum.inl, z ∘ Sum.inr, by
      funext i; cases i <;> rfl⟩
    rw [fromCols_mulVec_sumElim] at hz
    -- un-reindex the rows
    have hz' : W *ᵥ z₁ + K *ᵥ z₂ = 0 := by
      funext v
      have := congrFun hz (e.symm v)
      simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, Matrix.submatrix_apply,
        Equiv.apply_symm_apply] at this ⊢
      exact this
    have h1 : z₁ = 0 := by
      have := congrArg (fun y => Λ *ᵥ y) hz'
      simp only [mulVec_add, mulVec_mulVec, hΛW, hΛK, one_mulVec, zero_mulVec, add_zero,
        mulVec_zero] at this
      exact this
    have h2 : z₂ = 0 := by
      rw [h1, mulVec_zero, zero_add] at hz'
      exact hK (by rw [hz', mulVec_zero])
    rw [h1, h2]; funext i; cases i <;> rfl
  exact (Matrix.isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hinj) |>.ne_zero

/-- Gale duality: one nonzero constant relates every block minor of `Λ` to the complementary
kernel minor, with the sign of the relabeling permutation. -/
theorem gale_duality (hΛK : Λ * K = 0) (hΛW : Λ * W = 1) (hK : Function.Injective K.mulVec)
    (e₀ : BlockSplit) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ e : BlockSplit,
      (blockCols Λ e).det = c * (Equiv.Perm.sign (e.trans e₀.symm) : ℤ) * (compRows K e).det := by
  have h0 := det_dualP_ne_zero Λ K W hΛK hΛW hK e₀
  refine ⟨(dualP K W e₀).det⁻¹, inv_ne_zero h0, fun e => ?_⟩
  have hdet := det_blockCols_mul_det_dualP Λ K W hΛK hΛW e
  have hperm : (dualP K W e).det = (Equiv.Perm.sign (e.trans e₀.symm) : ℤ) * (dualP K W e₀).det := by
    rw [dualP_reindex K W e₀ e, det_permute]
  rw [hperm] at hdet
  have hs2 : ((Equiv.Perm.sign (e.trans e₀.symm) : ℤ) : ℝ) *
      ((Equiv.Perm.sign (e.trans e₀.symm) : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (e.trans e₀.symm)) with h | h <;> simp [h]
  apply mul_left_cancel₀ h0
  have e1 : (dualP K W e₀).det * ((dualP K W e₀).det⁻¹ *
      ((Equiv.Perm.sign (e.trans e₀.symm) : ℤ) : ℝ) * (compRows K e).det) =
      ((Equiv.Perm.sign (e.trans e₀.symm) : ℤ) : ℝ) * (compRows K e).det := by
    field_simp
  rw [e1, ← hdet]
  linear_combination (-((blockCols Λ e).det * (dualP K W e₀).det)) * hs2

end duality


set_option linter.unusedSimpArgs false in
/-- Row operations: subtracting multiples of the first row and scaling the other rows. -/
theorem det_rowops (a b₀ b₁ b₂ : Fin 4 → ℝ) (c₀ c₁ c₂ k₀ k₁ k₂ : ℝ) :
    (Matrix.of ![a, c₀ • (b₀ - k₀ • a), c₁ • (b₁ - k₁ • a), c₂ • (b₂ - k₂ • a)]).det =
      c₀ * c₁ * c₂ * (Matrix.of ![a, b₀, b₁, b₂]).det := by
  set M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![a, b₀, b₁, b₂] with hM
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  set M₁ := updateRow M 1 (M 1 + (-k₀) • M 0) with hM₁
  set M₂ := updateRow M₁ 2 (M₁ 2 + (-k₁) • M₁ 0) with hM₂
  set M₃ := updateRow M₂ 3 (M₂ 3 + (-k₂) • M₂ 0) with hM₃
  have d1 : M₁.det = M.det := det_updateRow_add_smul_self M h10 (-k₀)
  have d2 : M₂.det = M₁.det := det_updateRow_add_smul_self M₁ h20 (-k₁)
  have d3 : M₃.det = M₂.det := det_updateRow_add_smul_self M₂ h30 (-k₂)
  set N₁ := updateRow M₃ 1 (c₀ • M₃ 1) with hN₁
  set N₂ := updateRow N₁ 2 (c₁ • N₁ 2) with hN₂
  set N₃ := updateRow N₂ 3 (c₂ • N₂ 3) with hN₃
  have s1 : N₁.det = c₀ * M₃.det := by rw [hN₁, det_updateRow_smul, updateRow_eq_self]
  have s2 : N₂.det = c₁ * N₁.det := by rw [hN₂, det_updateRow_smul, updateRow_eq_self]
  have s3 : N₃.det = c₂ * N₂.det := by rw [hN₃, det_updateRow_smul, updateRow_eq_self]
  have hfinal : Matrix.of ![a, c₀ • (b₀ - k₀ • a), c₁ • (b₁ - k₁ • a), c₂ • (b₂ - k₂ • a)] = N₃ := by
    have r0 : N₃ 0 = a := by
      simp +decide only [hN₃, hN₂, hN₁, hM₃, hM₂, hM₁, hM, updateRow_ne, ne_eq]
      rfl
    have r1 : N₃ 1 = c₀ • (b₀ - k₀ • a) := by
      simp +decide only [hN₃, hN₂, hN₁, hM₃, hM₂, hM₁, hM, updateRow_ne, updateRow_self, ne_eq]
      funext l
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, neg_mul]
      ring
    have r2 : N₃ 2 = c₁ • (b₁ - k₁ • a) := by
      simp +decide only [hN₃, hN₂, hN₁, hM₃, hM₂, hM₁, hM, updateRow_ne, updateRow_self, ne_eq]
      funext l
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, neg_mul]
      ring
    have r3 : N₃ 3 = c₂ • (b₂ - k₂ • a) := by
      simp +decide only [hN₃, hN₂, hN₁, hM₃, hM₂, hM₁, hM, updateRow_ne, updateRow_self, ne_eq]
      funext l
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, neg_mul]
      ring
    ext i l
    fin_cases i
    · show (Matrix.of ![a, c₀ • (b₀ - k₀ • a), c₁ • (b₁ - k₁ • a), c₂ • (b₂ - k₂ • a)]) 0 l = N₃ 0 l
      rw [r0]; rfl
    · show (Matrix.of ![a, c₀ • (b₀ - k₀ • a), c₁ • (b₁ - k₁ • a), c₂ • (b₂ - k₂ • a)]) 1 l = N₃ 1 l
      rw [r1]; rfl
    · show (Matrix.of ![a, c₀ • (b₀ - k₀ • a), c₁ • (b₁ - k₁ • a), c₂ • (b₂ - k₂ • a)]) 2 l = N₃ 2 l
      rw [r2]; rfl
    · show (Matrix.of ![a, c₀ • (b₀ - k₀ • a), c₁ • (b₁ - k₁ • a), c₂ • (b₂ - k₂ • a)]) 3 l = N₃ 3 l
      rw [r3]; rfl
  rw [hfinal, s3, s2, s1, d3, d2, d1]
  ring

section corner

variable {r : OctVertex → ℝ}

/-- The corner determinant is the column minor `[X v̄, X w_j, X w_{j+1}, X w_{j+2}]` times the
positive product of the reciprocal `sinh` factors. -/
theorem cornerDetRaw_eq_minor (X : OctVertex → Fin 4 → ℝ) (v₀ : OctVertex) (j : Fin 4) :
    cornerDetRaw X r v₀ j =
      (Real.sinh (r (OctVertex.opposite v₀) + r (octLink (OctVertex.opposite v₀) j)))⁻¹ *
      (Real.sinh (r (OctVertex.opposite v₀) + r (octLink (OctVertex.opposite v₀) (j + 1))))⁻¹ *
      (Real.sinh (r (OctVertex.opposite v₀) + r (octLink (OctVertex.opposite v₀) (j + 2))))⁻¹ *
      (Matrix.of ![X (OctVertex.opposite v₀), X (octLink (OctVertex.opposite v₀) j),
        X (octLink (OctVertex.opposite v₀) (j + 1)), X (octLink (OctVertex.opposite v₀) (j + 2))]).det := by
  unfold cornerDetRaw linkDirRaw tangentDirRaw
  exact det_rowops _ _ _ _ _ _ _ _ _ _

theorem cornerDetRaw_eq_minor_pos (X : OctVertex → Fin 4 → ℝ) (hr : ∀ v, 0 < r v) (v₀ : OctVertex)
    (j : Fin 4) : ∃ c : ℝ, 0 < c ∧ cornerDetRaw X r v₀ j =
      c * (Matrix.of ![X (OctVertex.opposite v₀), X (octLink (OctVertex.opposite v₀) j),
        X (octLink (OctVertex.opposite v₀) (j + 1)), X (octLink (OctVertex.opposite v₀) (j + 2))]).det := by
  refine ⟨_, ?_, cornerDetRaw_eq_minor X v₀ j⟩
  have h : ∀ w, 0 < (Real.sinh (r (OctVertex.opposite v₀) + r w))⁻¹ := fun w =>
    inv_pos.2 (sinh_pos_of_pos (by linarith [hr (OctVertex.opposite v₀), hr w]))
  exact mul_pos (mul_pos (h _) (h _)) (h _)

end corner

/-- The block split of the corner at `(v₀, j)`: block columns `v̄₀, w_j, w_{j+1}, w_{j+2}`,
complement `v₀, w_{j+3}`. -/
def cornerSplitFun (v₀ : OctVertex) (j : Fin 4) : Fin 4 ⊕ Fin 2 → OctVertex :=
  Sum.elim ![OctVertex.opposite v₀, octLink (OctVertex.opposite v₀) j,
    octLink (OctVertex.opposite v₀) (j + 1), octLink (OctVertex.opposite v₀) (j + 2)]
    ![v₀, octLink (OctVertex.opposite v₀) (j + 3)]

/-- The computable inverse: search the six positions. -/
def cornerSplitInv (v₀ : OctVertex) (j : Fin 4) (v : OctVertex) : Fin 4 ⊕ Fin 2 :=
  if v = OctVertex.opposite v₀ then Sum.inl 0
  else if v = octLink (OctVertex.opposite v₀) j then Sum.inl 1
  else if v = octLink (OctVertex.opposite v₀) (j + 1) then Sum.inl 2
  else if v = octLink (OctVertex.opposite v₀) (j + 2) then Sum.inl 3
  else if v = v₀ then Sum.inr 0
  else Sum.inr 1

theorem cornerSplit_left_inv (v₀ : OctVertex) (j : Fin 4) :
    Function.LeftInverse (cornerSplitInv v₀ j) (cornerSplitFun v₀ j) := by
  revert v₀ j; decide

theorem cornerSplit_right_inv (v₀ : OctVertex) (j : Fin 4) :
    Function.RightInverse (cornerSplitInv v₀ j) (cornerSplitFun v₀ j) := by
  revert v₀ j; decide

def cornerSplit (v₀ : OctVertex) (j : Fin 4) : BlockSplit :=
  ⟨cornerSplitFun v₀ j, cornerSplitInv v₀ j, cornerSplit_left_inv v₀ j, cornerSplit_right_inv v₀ j⟩

/-- Consecutive corners at the same vertex differ by a `4`-cycle. -/
theorem cornerSplit_succ_perm (v₀ : OctVertex) (j : Fin 4) :
    (cornerSplit v₀ (j + 1)).trans (cornerSplit v₀ j).symm =
      Equiv.swap (Sum.inl 1) (Sum.inl 2) * Equiv.swap (Sum.inl 2) (Sum.inl 3) *
        Equiv.swap (Sum.inl 3) (Sum.inr 1) := by
  revert v₀ j; decide

theorem sign_cornerSplit_succ (v₀ : OctVertex) (j : Fin 4) :
    Equiv.Perm.sign ((cornerSplit v₀ (j + 1)).trans (cornerSplit v₀ j).symm) = -1 := by
  rw [cornerSplit_succ_perm, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  decide

/-- The relabeling between the base corners of the two vertices of pair `2`. -/
theorem cornerSplit_A2_B2_perm :
    (cornerSplit (OctVertex.B 2) 0).trans (cornerSplit (OctVertex.A 2) 0).symm =
      Equiv.swap (Sum.inl 0) (Sum.inr 0) * Equiv.swap (Sum.inl 2) (Sum.inr 1) := by
  decide

/-- A matrix with surjective `mulVec` has a right inverse. -/
theorem exists_right_inverse {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (Λ : Matrix m n ℝ) (hsurj : Function.Surjective Λ.mulVec) :
    ∃ W : Matrix n m ℝ, Λ * W = 1 := by
  classical
  choose w hw using fun i : m => hsurj (Pi.single i 1)
  refine ⟨Matrix.of fun j i => w i j, ?_⟩
  ext i k
  have := congrFun (hw k) i
  simp only [mulVec, dotProduct] at this
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [this, Pi.single_apply]

/-! ## The corner determinant through Gale duality -/

section cornerGale

variable {r : OctVertex → ℝ} {A : OppositeParams}

/-- The column minor `[X v̄, X w_j, X w_{j+1}, X w_{j+2}]` is the block minor of `lam` at the corner
split, scaled by the `sinh` factors of the four columns. -/
theorem minor_eq_blockCols (R : Realization r A) (hr : ∀ v, 0 < r v) (v₀ : OctVertex) (j : Fin 4) :
    (Matrix.of ![R.X (OctVertex.opposite v₀), R.X (octLink (OctVertex.opposite v₀) j),
        R.X (octLink (OctVertex.opposite v₀) (j + 1)), R.X (octLink (OctVertex.opposite v₀) (j + 2))]).det =
      (∏ k : Fin 4, Real.sinh (r (cornerSplit v₀ j (Sum.inl k)))) * (blockCols R.lam (cornerSplit v₀ j)).det := by
  have hX : ∀ v a, R.X v a = Real.sinh (r v) * R.lam a v := by
    intro v a
    have hs : Real.sinh (r v) ≠ 0 := (sinh_pos_of_pos (hr v)).ne'
    simp only [Realization.lam]
    field_simp
  have hM : Matrix.of ![R.X (OctVertex.opposite v₀), R.X (octLink (OctVertex.opposite v₀) j),
        R.X (octLink (OctVertex.opposite v₀) (j + 1)), R.X (octLink (OctVertex.opposite v₀) (j + 2))] =
      Matrix.of fun k a => Real.sinh (r (cornerSplit v₀ j (Sum.inl k))) * (blockCols R.lam (cornerSplit v₀ j))ᵀ k a := by
    ext k a
    fin_cases k <;> simp [hX, blockCols, cornerSplit, cornerSplitFun]
  rw [hM, det_mul_column, det_transpose]

/-- Every corner determinant is a positive multiple of `c · sign · det (kernel rows)`. -/
theorem cornerDet_eq_gale (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsurj : Function.Surjective R.lam.mulVec) (K : Matrix OctVertex (Fin 2) ℝ)
    (hΛK : R.lam * K = 0) (hK : Function.Injective K.mulVec) (e₀ : BlockSplit) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v₀ j, ∃ κ : ℝ, 0 < κ ∧
      cornerDet R v₀ j = κ * (c * (Equiv.Perm.sign ((cornerSplit v₀ j).trans e₀.symm) : ℤ) *
        (compRows K (cornerSplit v₀ j)).det) := by
  obtain ⟨W, hW⟩ := exists_right_inverse R.lam hsurj
  obtain ⟨c, hc, hgale⟩ := gale_duality R.lam K W hΛK hW hK e₀
  refine ⟨c, hc, fun v₀ j => ?_⟩
  obtain ⟨κ₁, hκ₁, hcorner⟩ := cornerDetRaw_eq_minor_pos R.X hr v₀ j
  refine ⟨κ₁ * ∏ k : Fin 4, Real.sinh (r (cornerSplit v₀ j (Sum.inl k))), ?_, ?_⟩
  · exact mul_pos hκ₁ (Finset.prod_pos fun k _ => sinh_pos_of_pos (hr _))
  · show cornerDetRaw R.X r v₀ j = _
    rw [hcorner, minor_eq_blockCols R hr v₀ j, hgale (cornerSplit v₀ j)]
    ring

end cornerGale


/-! ## The two-tie kernel: the sign of `n₂` from one corner product -/

section twoTie

variable {r : OctVertex → ℝ} {A : OppositeParams}

/-- The kernel matrix of the displayed two-tie basis: columns `tiedDiff` and `pairVector p q`. -/
def twoTieK (p q : Fin 3 → ℝ) : Matrix OctVertex (Fin 2) ℝ :=
  Matrix.of fun v k => (![tiedDiff, pairVector p q] : Fin 2 → OctVertex → ℝ) k v

theorem twoTieK_mulVec (p q : Fin 3 → ℝ) (c : Fin 2 → ℝ) :
    twoTieK p q *ᵥ c = c 0 • tiedDiff + c 1 • pairVector p q := by
  funext v
  simp [twoTieK, mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem lam_mul_twoTieK (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsurj : Function.Surjective (R.lorentzGram hr).Λ.mulVec) (p q : Fin 3 → ℝ)
    (hspan : kerSpace (xOfRadius r) A = Submodule.span ℝ (Set.range ![tiedDiff, pairVector p q])) :
    R.lam * twoTieK p q = 0 := by
  have hker := (R.lorentzGram hr).kerSpace_eq_ker hsurj
  have hmem : ∀ k : Fin 2, (![tiedDiff, pairVector p q] : Fin 2 → OctVertex → ℝ) k ∈
      kerSpace (xOfRadius r) A := by
    intro k; rw [hspan]; exact Submodule.subset_span (Set.mem_range_self k)
  have hΛ : ∀ k : Fin 2, R.lam *ᵥ (![tiedDiff, pairVector p q] : Fin 2 → OctVertex → ℝ) k = 0 := by
    intro k
    have := hmem k
    rw [hker, LinearMap.mem_ker, Matrix.toLin'_apply] at this
    exact this
  ext a k
  have := congrFun (hΛ k) a
  simp only [mulVec, dotProduct, Pi.zero_apply] at this
  simp only [Matrix.mul_apply, twoTieK, Matrix.of_apply, Matrix.zero_apply]
  exact this

theorem twoTieK_injective (p q : Fin 3 → ℝ)
    (hspan : kerSpace (xOfRadius r) A = Submodule.span ℝ (Set.range ![tiedDiff, pairVector p q]))
    (hfin : Module.finrank ℝ (kerSpace (xOfRadius r) A) = 2) :
    Function.Injective (twoTieK p q).mulVec := by
  have hli : LinearIndependent ℝ (![tiedDiff, pairVector p q] : Fin 2 → OctVertex → ℝ) := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    unfold Set.finrank
    rw [← hspan, hfin]
    simp
  intro c d hcd
  have h0 : twoTieK p q *ᵥ (c - d) = 0 := by rw [mulVec_sub, hcd, sub_self]
  rw [twoTieK_mulVec] at h0
  have := Fintype.linearIndependent_iff.mp hli (c - d) (by
    rw [Fin.sum_univ_two]; simpa using h0)
  funext k
  have := this k
  simpa [sub_eq_zero] using this

theorem cornerSplit_A2_0_self :
    (cornerSplit (OctVertex.A 2) 0).trans (cornerSplit (OctVertex.A 2) 0).symm = 1 := by
  decide

/-- The complementary kernel minors at the base corners of `A 2` and `B 2`. -/
theorem compRows_twoTieK_A2 (p q : Fin 3 → ℝ) :
    (compRows (twoTieK p q) (cornerSplit (OctVertex.A 2) 0)).det = p 2 + q 2 := by
  have h3 : octLink (OctVertex.opposite ((2 : Fin 3), false)) 3 = ((1 : Fin 3), false) := by decide
  simp only [compRows, cornerSplit, Equiv.coe_fn_mk, cornerSplitFun]
  rw [Matrix.det_fin_two]
  simp [twoTieK, h3, tiedDiff, pairVector, OctVertex.A]

theorem compRows_twoTieK_B2 (p q : Fin 3 → ℝ) :
    (compRows (twoTieK p q) (cornerSplit (OctVertex.B 2) 0)).det = p 2 - q 2 := by
  have h3 : octLink (OctVertex.opposite ((2 : Fin 3), true)) 3 = ((1 : Fin 3), true) := by decide
  simp only [compRows, cornerSplit, Equiv.coe_fn_mk, cornerSplitFun]
  rw [Matrix.det_fin_two]
  simp [twoTieK, h3, tiedDiff, pairVector, OctVertex.B]

/-- On a two-tie kernel, a positive product of the base corner determinants indexed by `A 2` and
`B 2` (`cornerDet R v₀ j` is built from the link at `opposite v₀`, so these are the links at `B 2`
and at `A 2`) forces `n₂ = (p₂ + q₂)(p₂ - q₂) > 0`.  In the paper's normalized second kernel
vector `p₂ + q₂ = c_A` and `p₂ - q₂ = c_B`, so this reads `c_A c_B > 0`; that identification, and
the derivation of the corner hypothesis from simple, fold-free, supplied-orientation links, are
not typed here.  The conclusion is invariant under `v ↦ a • tiedDiff + b • v` (`b ≠ 0`) and under
the ambient mirror. -/
theorem n2_pos_of_corner_product (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsurj : Function.Surjective (R.lorentzGram hr).Λ.mulVec) (p q : Fin 3 → ℝ)
    (hspan : kerSpace (xOfRadius r) A = Submodule.span ℝ (Set.range ![tiedDiff, pairVector p q]))
    (hfin : Module.finrank ℝ (kerSpace (xOfRadius r) A) = 2)
    (hprod : 0 < cornerDet R (OctVertex.A 2) 0 * cornerDet R (OctVertex.B 2) 0) :
    0 < (p 2 + q 2) * (p 2 - q 2) := by
  have hΛK := lam_mul_twoTieK R hr hsurj p q hspan
  have hK := twoTieK_injective p q hspan hfin
  obtain ⟨c, hc, hgale⟩ := cornerDet_eq_gale R hr hsurj (twoTieK p q) hΛK hK (cornerSplit (OctVertex.A 2) 0)
  obtain ⟨κ₁, hκ₁, h1⟩ := hgale (OctVertex.A 2) 0
  obtain ⟨κ₂, hκ₂, h2⟩ := hgale (OctVertex.B 2) 0
  have hs1 : ((Equiv.Perm.sign ((cornerSplit (OctVertex.A 2) 0).trans
      (cornerSplit (OctVertex.A 2) 0).symm) : ℤ) : ℝ) = 1 := by
    rw [cornerSplit_A2_0_self]; simp
  have hs2 : ((Equiv.Perm.sign ((cornerSplit (OctVertex.B 2) 0).trans
      (cornerSplit (OctVertex.A 2) 0).symm) : ℤ) : ℝ) = 1 := by
    rw [cornerSplit_A2_B2_perm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]; simp
  rw [hs1, compRows_twoTieK_A2, mul_one] at h1
  rw [hs2, compRows_twoTieK_B2, mul_one] at h2
  rw [h1, h2] at hprod
  have hpos : 0 < κ₁ * κ₂ * c ^ 2 := by positivity
  have key : κ₁ * (c * (p 2 + q 2)) * (κ₂ * (c * (p 2 - q 2))) =
      (κ₁ * κ₂ * c ^ 2) * ((p 2 + q 2) * (p 2 - q 2)) := by ring
  rw [key] at hprod
  exact (mul_pos_iff_of_pos_left hpos).mp hprod

/-- The corollary from a common nonzero corner sign. -/
theorem n2_pos_of_commonCornerSign (R : Realization r A) (hr : ∀ v, 0 < r v)
    (hsurj : Function.Surjective (R.lorentzGram hr).Λ.mulVec) (p q : Fin 3 → ℝ)
    (hspan : kerSpace (xOfRadius r) A = Submodule.span ℝ (Set.range ![tiedDiff, pairVector p q]))
    (hfin : Module.finrank ℝ (kerSpace (xOfRadius r) A) = 2) (hcorner : CommonCornerSign R) :
    0 < (p 2 + q 2) * (p 2 - q 2) :=
  n2_pos_of_corner_product R hr hsurj p q hspan hfin (hcorner (OctVertex.A 2) 0 (OctVertex.B 2) 0)

end twoTie

end

end Packing.Octahedron
