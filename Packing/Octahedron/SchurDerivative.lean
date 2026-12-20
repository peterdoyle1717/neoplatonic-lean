import Packing.Octahedron.GaleTangent
import Packing.Octahedron.KernelPatterns
import Mathlib

/-!
# The typed Schur map and its derivative (lemma C6; paper Section 8)

For a block split `e : Fin 4 ⊕ Fin 2 ≃ OctVertex`, the normalized Gram
reindexed by `e` is `fromBlocks P Q Qᵀ R`; the Schur map is
`S = R - Qᵀ P⁻¹ Q` and `schurVec = (S₀₀, S₀₁, S₁₁)`.  The frame vectors
`u_j = (-P⁻¹ Q e_j, e_j)` (reindexed) satisfy `Ĝ u_j = (0, S e_j)`, so when
`det P ≠ 0` and `S = 0` they form a basis of the kernel (`galeBasis`), and
`galeM` is the Gale tangent matrix of that frame.

Along the coordinate line `A + t e_i` the Gram changes by `t E_i`, and the
formal derivative `schurDeriv` of the Schur complement equals, entry by
entry, `u_k ⬝ (E_i u_l)`, which is `2 · galeProd (g_{A_i}) (g_{B_i})`: the
derivative in the `A_i` coordinate is twice the `i`-th column of `galeM`.
The analytic part (Fréchet differentiability and the identification of the
derivative) is in the second half of the file.
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

/-- The normalized Gale product is symmetric. -/
theorem galeProd_comm (g h : Fin 2 → ℝ) : galeProd g h = galeProd h g := by
  funext k
  fin_cases k <;> simp [galeProd] <;> ring

/-- A block split of the six vertices: four block vertices and two complement vertices. -/
abbrev BlockSplit := Fin 4 ⊕ Fin 2 ≃ OctVertex

section blocks

variable (e : BlockSplit) (x : OctVertex → ℝ) (A : OppositeParams)

/-- The principal block `P`, the off-diagonal block `Q`, and the complement block `R`. -/
def blockP : Matrix (Fin 4) (Fin 4) ℝ := (normalizedGram x A).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
def blockQ : Matrix (Fin 4) (Fin 2) ℝ := (normalizedGram x A).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
def blockR : Matrix (Fin 2) (Fin 2) ℝ := (normalizedGram x A).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)

theorem blockP_symm : (blockP e x A)ᵀ = blockP e x A := by
  ext i j
  simp only [blockP, transpose_apply, submatrix_apply, Function.comp]
  exact (normalizedGram_symm x A).apply _ _

/-- The reindexed Gram is the block matrix. -/
theorem submatrix_eq_fromBlocks :
    (normalizedGram x A).submatrix e e =
      fromBlocks (blockP e x A) (blockQ e x A) (blockQ e x A)ᵀ (blockR e x A) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rfl
  · simp only [submatrix_apply, fromBlocks_apply₂₁, transpose_apply, blockQ, Function.comp]
    exact ((normalizedGram_symm x A).apply _ _).symm
  · rfl

/-- The Schur complement `R - Qᵀ P⁻¹ Q`. -/
def schurMap : Matrix (Fin 2) (Fin 2) ℝ :=
  blockR e x A - (blockQ e x A)ᵀ * (blockP e x A)⁻¹ * blockQ e x A

/-- `(S₀₀, S₀₁, S₁₁)`. -/
def schurVec : Fin 3 → ℝ := ![schurMap e x A 0 0, schurMap e x A 0 1, schurMap e x A 1 1]

/-- The frame vector `u_j = (-P⁻¹ Q e_j, e_j)` in vertex coordinates. -/
def frameVec (j : Fin 2) : OctVertex → ℝ :=
  fun v => Sum.elim (-(((blockP e x A)⁻¹ * blockQ e x A) *ᵥ Pi.single j 1)) (Pi.single j 1) (e.symm v)

/-- The frame in block coordinates. -/
theorem frameVec_comp (j : Fin 2) :
    frameVec e x A j ∘ e = Sum.elim (-(((blockP e x A)⁻¹ * blockQ e x A) *ᵥ Pi.single j 1)) (Pi.single j 1) := by
  funext s; simp [frameVec]

/-- Reindexing a matrix-vector product through the split. -/
theorem mulVec_reindex (M : Matrix OctVertex OctVertex ℝ) (w : OctVertex → ℝ) (s : Fin 4 ⊕ Fin 2) :
    (M *ᵥ w) (e s) = ((M.submatrix e e) *ᵥ (w ∘ e)) s := by
  simp only [mulVec, dotProduct, submatrix_apply, Function.comp]
  exact (Equiv.sum_comp e (fun u => M (e s) u * w u)).symm

theorem dotProduct_reindex (u w : OctVertex → ℝ) : u ⬝ᵥ w = (u ∘ e) ⬝ᵥ (w ∘ e) := by
  simp only [dotProduct, Function.comp]
  exact (Equiv.sum_comp e (fun v => u v * w v)).symm

theorem mulVec_reindex_comp (M : Matrix OctVertex OctVertex ℝ) (w : OctVertex → ℝ) :
    (M *ᵥ w) ∘ e = (M.submatrix e e) *ᵥ (w ∘ e) := by
  funext s; exact mulVec_reindex e M w s

/-- `Ĝ u_j = (0, S e_j)` when `det P ≠ 0`. -/
theorem mulVec_frameVec (hP : (blockP e x A).det ≠ 0) (j : Fin 2) :
    normalizedGram x A *ᵥ frameVec e x A j =
      fun v => Sum.elim (0 : Fin 4 → ℝ) (schurMap e x A *ᵥ Pi.single j 1) (e.symm v) := by
  funext v
  obtain ⟨s, rfl⟩ := e.surjective v
  rw [mulVec_reindex, submatrix_eq_fromBlocks, frameVec_comp, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Equiv.symm_apply_apply]
  have hunit : IsUnit (blockP e x A).det := isUnit_iff_ne_zero.2 hP
  have h1 : blockP e x A *ᵥ (-(((blockP e x A)⁻¹ * blockQ e x A) *ᵥ Pi.single j 1)) +
      blockQ e x A *ᵥ Pi.single j 1 = 0 := by
    rw [mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
    exact neg_add_cancel _
  have h2 : (blockQ e x A)ᵀ *ᵥ (-(((blockP e x A)⁻¹ * blockQ e x A) *ᵥ Pi.single j 1)) +
      blockR e x A *ᵥ Pi.single j 1 = schurMap e x A *ᵥ Pi.single j 1 := by
    rw [mulVec_neg, mulVec_mulVec, schurMap, sub_mulVec, Matrix.mul_assoc]
    abel
  rcases s with s | s
  · simp only [Sum.elim_inl]; rw [h1]
  · simp only [Sum.elim_inr]; rw [h2]

/-- With `S = 0`, the frame vectors are kernel vectors. -/
theorem frameVec_mem_kerSpace (hP : (blockP e x A).det ≠ 0) (hS : schurMap e x A = 0) (j : Fin 2) :
    frameVec e x A j ∈ kerSpace x A := by
  rw [mem_kerSpace_iff, mulVec_frameVec e x A hP j, hS]
  funext v
  rw [Matrix.zero_mulVec]
  rcases e.symm v with s | s <;> rfl

/-- The frame as a `6 × 2` matrix (rows are the Gale rows `g_v`). -/
def schurFrameMatrix : Matrix OctVertex (Fin 2) ℝ := fun v j => frameVec e x A j v

/-- The Gale tangent matrix of the frame. -/
def galeM : Matrix (Fin 3) (Fin 3) ℝ := galeTangentMatrix (schurFrameMatrix e x A)

end blocks

/-! ## The kernel is spanned by the frame (certified Gale basis) -/

section galeBasis

variable (e : BlockSplit) (x : OctVertex → ℝ) (A : OppositeParams)

/-- The complement coordinates of a vector. -/
def complCoords (v : OctVertex → ℝ) : Fin 2 → ℝ := fun j => v (e (Sum.inr j))

/-- The frame combination `(-P⁻¹ Q z, z)` in vertex coordinates. -/
def frameComb (z : Fin 2 → ℝ) : OctVertex → ℝ :=
  fun u => Sum.elim (-(((blockP e x A)⁻¹ * blockQ e x A) *ᵥ z)) z (e.symm u)

theorem frameComb_comp (z : Fin 2 → ℝ) :
    frameComb e x A z ∘ e = Sum.elim (-(((blockP e x A)⁻¹ * blockQ e x A) *ᵥ z)) z := by
  funext s; simp [frameComb]

theorem frameComb_single (j : Fin 2) : frameComb e x A (Pi.single j 1) = frameVec e x A j := rfl

theorem complCoords_frameComb (z : Fin 2 → ℝ) : complCoords e (frameComb e x A z) = z := by
  funext j; simp [complCoords, frameComb]

/-- `Ĝ (frameComb z) = (0, S z)` when `det P ≠ 0`. -/
theorem mulVec_frameComb (hP : (blockP e x A).det ≠ 0) (z : Fin 2 → ℝ) :
    normalizedGram x A *ᵥ frameComb e x A z =
      fun v => Sum.elim (0 : Fin 4 → ℝ) (schurMap e x A *ᵥ z) (e.symm v) := by
  funext v
  obtain ⟨s, rfl⟩ := e.surjective v
  rw [mulVec_reindex, submatrix_eq_fromBlocks, frameComb_comp, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Equiv.symm_apply_apply]
  have hunit : IsUnit (blockP e x A).det := isUnit_iff_ne_zero.2 hP
  have h1 : blockP e x A *ᵥ (-(((blockP e x A)⁻¹ * blockQ e x A) *ᵥ z)) + blockQ e x A *ᵥ z = 0 := by
    rw [mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
    exact neg_add_cancel _
  have h2 : (blockQ e x A)ᵀ *ᵥ (-(((blockP e x A)⁻¹ * blockQ e x A) *ᵥ z)) + blockR e x A *ᵥ z =
      schurMap e x A *ᵥ z := by
    rw [mulVec_neg, mulVec_mulVec, schurMap, sub_mulVec, Matrix.mul_assoc]
    abel
  rcases s with s | s
  · simp only [Sum.elim_inl]; rw [h1]
  · simp only [Sum.elim_inr]; rw [h2]

theorem frameComb_mem_kerSpace (hP : (blockP e x A).det ≠ 0) (hS : schurMap e x A = 0) (z : Fin 2 → ℝ) :
    frameComb e x A z ∈ kerSpace x A := by
  rw [mem_kerSpace_iff, mulVec_frameComb e x A hP z, hS]
  funext v
  rw [Matrix.zero_mulVec]
  rcases e.symm v with s | s <;> rfl

/-- Every kernel vector is the frame combination of its complement coordinates (`det P ≠ 0`). -/
theorem kernel_eq_frameComb (hP : (blockP e x A).det ≠ 0) (v : OctVertex → ℝ) (hv : v ∈ kerSpace x A) :
    v = frameComb e x A (complCoords e v) := by
  have hv' : normalizedGram x A *ᵥ v = 0 := (mem_kerSpace_iff x A v).1 hv
  have hunit : IsUnit (blockP e x A).det := isUnit_iff_ne_zero.2 hP
  set vb : Fin 4 → ℝ := fun s => v (e (Sum.inl s)) with hvb_def
  have hvc : (v ∘ e) ∘ Sum.inr = complCoords e v := by funext j; rfl
  have hvb : (v ∘ e) ∘ Sum.inl = vb := by funext s; rfl
  have hblock : blockP e x A *ᵥ vb + blockQ e x A *ᵥ complCoords e v = 0 := by
    funext s
    have h0 : (normalizedGram x A).submatrix e e *ᵥ (v ∘ e) = 0 := by
      funext t; rw [← mulVec_reindex, hv']; rfl
    have h := congrFun h0 (Sum.inl s)
    rw [submatrix_eq_fromBlocks, fromBlocks_mulVec] at h
    simp only [Sum.elim_inl, hvb, hvc] at h
    exact h
  have hvb' : vb = -(((blockP e x A)⁻¹ * blockQ e x A) *ᵥ complCoords e v) := by
    have h2 : blockP e x A *ᵥ vb = -(blockQ e x A *ᵥ complCoords e v) :=
      eq_neg_of_add_eq_zero_left hblock
    calc vb = (blockP e x A)⁻¹ *ᵥ (blockP e x A *ᵥ vb) := by
          rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, one_mulVec]
      _ = (blockP e x A)⁻¹ *ᵥ (-(blockQ e x A *ᵥ complCoords e v)) := by rw [h2]
      _ = -(((blockP e x A)⁻¹ * blockQ e x A) *ᵥ complCoords e v) := by
          rw [mulVec_neg, mulVec_mulVec]
  funext u
  obtain ⟨s, rfl⟩ := e.surjective u
  simp only [frameComb, Equiv.symm_apply_apply]
  rcases s with s | s
  · simp only [Sum.elim_inl]; rw [← hvb']
  · rfl

/-- The frame combination as a linear map into the kernel (`det P ≠ 0`, `S = 0`). -/
def frameLin (hP : (blockP e x A).det ≠ 0) (hS : schurMap e x A = 0) :
    (Fin 2 → ℝ) →ₗ[ℝ] kerSpace x A where
  toFun z := ⟨frameComb e x A z, frameComb_mem_kerSpace e x A hP hS z⟩
  map_add' z w := by
    apply Subtype.ext
    funext u
    simp only [frameComb, Submodule.coe_add, Pi.add_apply, mulVec_add, neg_add]
    rcases e.symm u with s | s <;> simp
  map_smul' c z := by
    apply Subtype.ext
    funext u
    simp only [frameComb, Submodule.coe_smul, Pi.smul_apply, mulVec_smul, RingHom.id_apply]
    rcases e.symm u with s | s <;> simp

theorem frameLin_bijective (hP : (blockP e x A).det ≠ 0) (hS : schurMap e x A = 0) :
    Function.Bijective (frameLin e x A hP hS) := by
  constructor
  · intro z w hzw
    have h := congrArg (fun v : kerSpace x A => complCoords e v) hzw
    simpa [frameLin, complCoords_frameComb] using h
  · rintro ⟨v, hv⟩
    refine ⟨complCoords e v, ?_⟩
    apply Subtype.ext
    exact (kernel_eq_frameComb e x A hP v hv).symm

/-- The certified Gale basis: `(Fin 2 → ℝ) ≃ₗ[ℝ] ker Ĝ` when `det P ≠ 0` and `S = 0`. -/
def galeBasis (hP : (blockP e x A).det ≠ 0) (hS : schurMap e x A = 0) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] kerSpace x A :=
  LinearEquiv.ofBijective (frameLin e x A hP hS) (frameLin_bijective e x A hP hS)

theorem finrank_kerSpace_eq_two_of_schur (hP : (blockP e x A).det ≠ 0) (hS : schurMap e x A = 0) :
    Module.finrank ℝ (kerSpace x A) = 2 := by
  rw [← (galeBasis e x A hP hS).finrank_eq, Module.finrank_fin_fun]

end galeBasis

/-! ## The coordinate line, `E_i`, and the formal Schur derivative -/

section line

variable (e : BlockSplit) (x : OctVertex → ℝ) (A : OppositeParams)

/-- The pair-`i` off-diagonal unit matrix. -/
def Ei (i : Fin 3) : Matrix OctVertex OctVertex ℝ :=
  fun u v => if u.1 = i ∧ v.1 = i ∧ u ≠ v then 1 else 0

theorem Ei_symm (i : Fin 3) : (Ei i)ᵀ = Ei i := by
  ext u v
  simp only [Ei, transpose_apply]
  by_cases h : u.1 = i ∧ v.1 = i ∧ u ≠ v
  · rw [if_pos h, if_pos ⟨h.2.1, h.1, h.2.2.symm⟩]
  · rw [if_neg h, if_neg]; rintro ⟨h1, h2, h3⟩; exact h ⟨h2, h1, h3.symm⟩

/-- Along `A + t e_i` the Gram changes by `t E_i`. -/
theorem normalizedGram_line (i : Fin 3) (t : ℝ) :
    normalizedGram x (A + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) = normalizedGram x A + t • Ei i := by
  ext u v
  simp only [normalizedGram, Ei, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; simp
  · rw [if_neg huv, if_neg huv]
    by_cases hp : u.1 = v.1
    · rw [if_pos hp, if_pos hp]
      by_cases hi : u.1 = i
      · have hv : v.1 = i := hp ▸ hi
        rw [if_pos ⟨hi, hv, huv⟩, Pi.add_apply, Pi.smul_apply, hi, Pi.single_eq_same, smul_eq_mul]
        ring
      · rw [if_neg (fun h => hi h.1), Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero,
          add_zero]
        ring
    · rw [if_neg hp, if_neg hp, if_neg (fun h => hp (h.1.trans h.2.1.symm))]
      ring

/-- `u ⬝ (E_i w) = u(A_i) w(B_i) + u(B_i) w(A_i)`. -/
theorem Ei_pairing (i : Fin 3) (u w : OctVertex → ℝ) :
    u ⬝ᵥ (Ei i *ᵥ w) = u (i, false) * w (i, true) + u (i, true) * w (i, false) := by
  simp only [Ei, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  fin_cases i <;> simp <;> ring

/-- The blocks of `E_i` in the split. -/
def blockPd (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ := (Ei i).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
def blockQd (i : Fin 3) : Matrix (Fin 4) (Fin 2) ℝ := (Ei i).submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
def blockRd (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ := (Ei i).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)

theorem Ei_submatrix_eq_fromBlocks (i : Fin 3) :
    (Ei i).submatrix e e = fromBlocks (blockPd e i) (blockQd e i) (blockQd e i)ᵀ (blockRd e i) := by
  ext a b
  rcases a with a | a <;> rcases b with b | b
  · rfl
  · rfl
  · simp only [submatrix_apply, fromBlocks_apply₂₁, transpose_apply, blockQd, Function.comp]
    have := congrFun (congrFun (Ei_symm i) (e (Sum.inr a))) (e (Sum.inl b))
    simpa [transpose_apply] using this.symm
  · rfl

/-- The formal derivative of the Schur complement along `A_i`. -/
def schurDeriv (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  blockRd e i - (blockQd e i)ᵀ * (blockP e x A)⁻¹ * blockQ e x A -
    (blockQ e x A)ᵀ * (blockP e x A)⁻¹ * blockQd e i +
    (blockQ e x A)ᵀ * (blockP e x A)⁻¹ * blockPd e i * (blockP e x A)⁻¹ * blockQ e x A

/-- The Schur kernel pairing applied to the frame: `schurDeriv i k l = u_k ⬝ (E_i u_l)`. -/
theorem schurDeriv_eq_pairing (i : Fin 3) (k l : Fin 2) :
    schurDeriv e x A i k l = frameVec e x A k ⬝ᵥ (Ei i *ᵥ frameVec e x A l) := by
  have hN : ((blockP e x A)⁻¹)ᵀ = (blockP e x A)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, blockP_symm]
  rw [dotProduct_reindex e, mulVec_reindex_comp e, Ei_submatrix_eq_fromBlocks, frameVec_comp, frameVec_comp,
    schur_kernel_pairing ((blockP e x A)⁻¹) hN (blockQ e x A) (blockPd e i) (blockQd e i) (blockRd e i)]
  simp [schurDeriv, Matrix.mulVec_single, single_dotProduct]

/-- The derivative column: `(schurDeriv i)₀₀, ₀₁, ₁₁ = 2 · galeM · i`. -/
theorem schurDeriv_eq_galeM (i : Fin 3) (k : Fin 3) :
    (![schurDeriv e x A i 0 0, schurDeriv e x A i 0 1, schurDeriv e x A i 1 1] : Fin 3 → ℝ) k =
      2 * galeM e x A k i := by
  fin_cases k <;>
    simp [schurDeriv_eq_pairing, Ei_pairing, galeM, galeTangentMatrix, galeProd, schurFrameMatrix] <;> ring

end line

/-! ## Differentiability of determinant, adjugate, and inverse entries -/

section differentiability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pointwise finite sums of differentiable real functions are differentiable. -/
theorem differentiableAt_finset_sum' {ι : Type*} (u : Finset ι) (f : ι → X → ℝ) (x₀ : X)
    (h : ∀ i ∈ u, DifferentiableAt ℝ (f i) x₀) :
    DifferentiableAt ℝ (fun y => ∑ i ∈ u, f i y) x₀ := by
  have : (fun y => ∑ i ∈ u, f i y) = ∑ i ∈ u, f i := by
    funext y; simp [Finset.sum_apply]
  rw [this]
  exact DifferentiableAt.sum h

/-- Pointwise finite products of differentiable real functions are differentiable. -/
theorem differentiableAt_finset_prod' {ι : Type*} (u : Finset ι) (f : ι → X → ℝ) (x₀ : X)
    (h : ∀ i ∈ u, DifferentiableAt ℝ (f i) x₀) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ u, f i y) x₀ := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A determinant of a matrix with differentiable entries is differentiable. -/
theorem differentiableAt_det_of_entries {n : Type*} [Fintype n] [DecidableEq n]
    (M : X → Matrix n n ℝ) (x₀ : X) (h : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x₀) :
    DifferentiableAt ℝ (fun y => (M y).det) x₀ := by
  simp_rw [Matrix.det_apply']
  apply differentiableAt_finset_sum'
  intro σ _
  apply DifferentiableAt.const_mul
  apply differentiableAt_finset_prod'
  intro i _
  exact h (σ i) i

/-- Adjugate entries of a matrix with differentiable entries are differentiable. -/
theorem differentiableAt_adjugate_of_entries {n : Type*} [Fintype n] [DecidableEq n]
    (M : X → Matrix n n ℝ) (x₀ : X) (h : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x₀) (i j : n) :
    DifferentiableAt ℝ (fun y => (M y).adjugate i j) x₀ := by
  simp_rw [Matrix.adjugate_apply]
  apply differentiableAt_det_of_entries
  intro a b
  by_cases hab : a = j
  · simp only [Matrix.updateRow_apply, hab, if_true]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_apply, hab, if_false]
    exact h a b

/-- Inverse entries are differentiable where the determinant is nonzero. -/
theorem differentiableAt_inv_of_entries {n : Type*} [Fintype n] [DecidableEq n]
    (M : X → Matrix n n ℝ) (x₀ : X) (h : ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x₀)
    (hdet : (M x₀).det ≠ 0) (i j : n) :
    DifferentiableAt ℝ (fun y => (M y)⁻¹ i j) x₀ := by
  have hrep : ∀ y, (M y)⁻¹ i j = ((M y).det)⁻¹ * (M y).adjugate i j := by
    intro y
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  simp_rw [hrep]
  exact ((differentiableAt_det_of_entries M x₀ h).inv hdet).mul
    (differentiableAt_adjugate_of_entries M x₀ h i j)

end differentiability

section schurDifferentiable

variable (e : BlockSplit) (x : OctVertex → ℝ)

/-- Every entry of the normalized Gram is an affine function of `A`. -/
theorem differentiableAt_normalizedGram_entry (u v : OctVertex) (A₀ : OppositeParams) :
    DifferentiableAt ℝ (fun A : OppositeParams => normalizedGram x A u v) A₀ := by
  unfold normalizedGram
  by_cases huv : u = v
  · simp only [huv, if_true]; exact differentiableAt_const _
  · by_cases hp : u.1 = v.1
    · have hfun : (fun A : OppositeParams =>
          if u = v then 1 - x u ^ 2 else if u.1 = v.1 then A u.1 - 3 - x u * x v else -1 - x u * x v) =
          fun A => A u.1 - 3 - x u * x v := by
        funext A; rw [if_neg huv, if_pos hp]
      rw [hfun]
      exact ((differentiableAt_apply u.1 A₀).sub (differentiableAt_const _)).sub (differentiableAt_const _)
    · simp only [huv, hp, if_false]; exact differentiableAt_const _

theorem differentiableAt_blockP_entry (a b : Fin 4) (A₀ : OppositeParams) :
    DifferentiableAt ℝ (fun A => blockP e x A a b) A₀ :=
  differentiableAt_normalizedGram_entry x _ _ A₀

theorem differentiableAt_blockQ_entry (a : Fin 4) (b : Fin 2) (A₀ : OppositeParams) :
    DifferentiableAt ℝ (fun A => blockQ e x A a b) A₀ :=
  differentiableAt_normalizedGram_entry x _ _ A₀

theorem differentiableAt_blockR_entry (a b : Fin 2) (A₀ : OppositeParams) :
    DifferentiableAt ℝ (fun A => blockR e x A a b) A₀ :=
  differentiableAt_normalizedGram_entry x _ _ A₀

theorem differentiableAt_blockPinv_entry (A₀ : OppositeParams) (hP : (blockP e x A₀).det ≠ 0)
    (a b : Fin 4) : DifferentiableAt ℝ (fun A => (blockP e x A)⁻¹ a b) A₀ :=
  differentiableAt_inv_of_entries (fun A => blockP e x A) A₀
    (fun a b => differentiableAt_blockP_entry e x a b A₀) hP a b

/-- The Schur entries as explicit finite sums. -/
theorem schurMap_entry_eq (A : OppositeParams) (k l : Fin 2) :
    schurMap e x A k l =
      blockR e x A k l - ∑ b, (∑ a, blockQ e x A a k * (blockP e x A)⁻¹ a b) * blockQ e x A b l := by
  simp [schurMap, Matrix.sub_apply, Matrix.mul_apply, transpose_apply]

/-- The Schur entries are differentiable where `det P ≠ 0`. -/
theorem differentiableAt_schurMap_entry (A₀ : OppositeParams) (hP : (blockP e x A₀).det ≠ 0)
    (k l : Fin 2) : DifferentiableAt ℝ (fun A => schurMap e x A k l) A₀ := by
  simp_rw [schurMap_entry_eq]
  apply (differentiableAt_blockR_entry e x k l A₀).sub
  apply differentiableAt_finset_sum'
  intro b _
  apply DifferentiableAt.mul _ (differentiableAt_blockQ_entry e x b l A₀)
  apply differentiableAt_finset_sum'
  intro a _
  exact (differentiableAt_blockQ_entry e x a k A₀).mul (differentiableAt_blockPinv_entry e x A₀ hP a b)

theorem differentiableAt_schurVec (A₀ : OppositeParams) (hP : (blockP e x A₀).det ≠ 0) :
    DifferentiableAt ℝ (schurVec e x) A₀ := by
  rw [differentiableAt_pi]
  intro k
  fin_cases k <;> simp only [schurVec] <;> exact differentiableAt_schurMap_entry e x A₀ hP _ _

end schurDifferentiable

/-! ## Line derivatives and the Fréchet derivative of the Schur coordinates -/

section lineDerivative

variable (e : BlockSplit) (x : OctVertex → ℝ) (A : OppositeParams) (i : Fin 3)

/-- The coordinate line `A + t e_i`. -/
def lineA (t : ℝ) : OppositeParams := A + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)

@[simp] theorem lineA_zero : lineA A i 0 = A := by simp [lineA]

theorem hasDerivAt_lineA (t : ℝ) :
    HasDerivAt (lineA A i) (Pi.single i (1 : ℝ) : Fin 3 → ℝ) t := by
  have h := (hasDerivAt_const t A).add
    ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
  simp only [zero_add, one_smul, id] at h
  exact h

theorem blockP_lineA (t : ℝ) : blockP e x (lineA A i t) = blockP e x A + t • blockPd e i := by
  ext a b; simp [blockP, blockPd, lineA, normalizedGram_line]

theorem blockQ_lineA (t : ℝ) : blockQ e x (lineA A i t) = blockQ e x A + t • blockQd e i := by
  ext a b; simp [blockQ, blockQd, lineA, normalizedGram_line]

theorem blockR_lineA (t : ℝ) : blockR e x (lineA A i t) = blockR e x A + t • blockRd e i := by
  ext a b; simp [blockR, blockRd, lineA, normalizedGram_line]

theorem hasDerivAt_blockP_entry (a b : Fin 4) :
    HasDerivAt (fun t => blockP e x (lineA A i t) a b) (blockPd e i a b) 0 := by
  have hf : (fun t => blockP e x (lineA A i t) a b) = fun t => blockP e x A a b + t * blockPd e i a b := by
    funext t; simp [blockP_lineA]
  rw [hf]
  simpa using (hasDerivAt_id (0 : ℝ)).mul_const (blockPd e i a b)

theorem hasDerivAt_blockQ_entry (a : Fin 4) (b : Fin 2) :
    HasDerivAt (fun t => blockQ e x (lineA A i t) a b) (blockQd e i a b) 0 := by
  have hf : (fun t => blockQ e x (lineA A i t) a b) = fun t => blockQ e x A a b + t * blockQd e i a b := by
    funext t; simp [blockQ_lineA]
  rw [hf]
  simpa using (hasDerivAt_id (0 : ℝ)).mul_const (blockQd e i a b)

theorem hasDerivAt_blockR_entry (a b : Fin 2) :
    HasDerivAt (fun t => blockR e x (lineA A i t) a b) (blockRd e i a b) 0 := by
  have hf : (fun t => blockR e x (lineA A i t) a b) = fun t => blockR e x A a b + t * blockRd e i a b := by
    funext t; simp [blockR_lineA]
  rw [hf]
  simpa using (hasDerivAt_id (0 : ℝ)).mul_const (blockRd e i a b)

theorem differentiableAt_blockPinv_line (hP : (blockP e x A).det ≠ 0) (a b : Fin 4) :
    DifferentiableAt ℝ (fun t => (blockP e x (lineA A i t))⁻¹ a b) 0 := by
  have hg : DifferentiableAt ℝ (fun A' => (blockP e x A')⁻¹ a b) (lineA A i 0) := by
    rw [lineA_zero]; exact differentiableAt_blockPinv_entry e x A hP a b
  exact hg.comp 0 (hasDerivAt_lineA A i 0).differentiableAt

/-- The entrywise derivative matrix of `t ↦ P(A + t e_i)⁻¹` at `0`. -/
def blockPinvDeriv : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => deriv (fun t => (blockP e x (lineA A i t))⁻¹ a b) 0

theorem hasDerivAt_blockPinv_line_aux (hP : (blockP e x A).det ≠ 0) (a b : Fin 4) :
    HasDerivAt (fun t => (blockP e x (lineA A i t))⁻¹ a b) (blockPinvDeriv e x A i a b) 0 :=
  (differentiableAt_blockPinv_line e x A i hP a b).hasDerivAt

/-- `det P(t) ≠ 0` for `t` near `0`. -/
theorem eventually_det_blockP_line_ne (hP : (blockP e x A).det ≠ 0) :
    ∀ᶠ t in nhds (0 : ℝ), (blockP e x (lineA A i t)).det ≠ 0 := by
  have hc : ContinuousAt (fun t => (blockP e x (lineA A i t)).det) 0 :=
    (differentiableAt_det_of_entries (fun t => blockP e x (lineA A i t)) 0
      (fun a b => (hasDerivAt_blockP_entry e x A i a b).differentiableAt)).continuousAt
  have h0 : (blockP e x (lineA A i 0)).det ≠ 0 := by rw [lineA_zero]; exact hP
  exact hc.eventually_ne h0

/-- Differentiating `P(t) P(t)⁻¹ = 1` at `0`: `Ṗ N + P Ṅ = 0`. -/
theorem blockPd_mul_add_mul_blockPinvDeriv (hP : (blockP e x A).det ≠ 0) :
    blockPd e i * (blockP e x A)⁻¹ + blockP e x A * blockPinvDeriv e x A i = 0 := by
  ext a c
  have h1 : HasDerivAt
      (fun t => ∑ b, blockP e x (lineA A i t) a b * (blockP e x (lineA A i t))⁻¹ b c)
      (∑ b, (blockPd e i a b * (blockP e x A)⁻¹ b c + blockP e x A a b * blockPinvDeriv e x A i b c))
      0 := by
    refine HasDerivAt.fun_sum fun b _ => ?_
    have := (hasDerivAt_blockP_entry e x A i a b).mul (hasDerivAt_blockPinv_line_aux e x A i hP b c)
    simpa [lineA_zero] using this
  have h2 : HasDerivAt
      (fun t => ∑ b, blockP e x (lineA A i t) a b * (blockP e x (lineA A i t))⁻¹ b c) (0 : ℝ) 0 := by
    refine (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 4) (Fin 4) ℝ) a c)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_det_blockP_line_ne e x A i hP] with t ht
    have hmul := Matrix.mul_nonsing_inv (blockP e x (lineA A i t)) (isUnit_iff_ne_zero.mpr ht)
    have := congrFun (congrFun hmul a) c
    simpa [Matrix.mul_apply] using this
  have h3 := h1.unique h2
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, ← Finset.sum_add_distrib]
  exact h3

/-- `Ṅ = -N Ṗ N`. -/
theorem blockPinvDeriv_eq (hP : (blockP e x A).det ≠ 0) :
    blockPinvDeriv e x A i = -((blockP e x A)⁻¹ * blockPd e i * (blockP e x A)⁻¹) := by
  have hU : IsUnit (blockP e x A).det := isUnit_iff_ne_zero.mpr hP
  have h1 : blockP e x A * blockPinvDeriv e x A i = -(blockPd e i * (blockP e x A)⁻¹) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact blockPd_mul_add_mul_blockPinvDeriv e x A i hP
  calc blockPinvDeriv e x A i
      = (blockP e x A)⁻¹ * (blockP e x A * blockPinvDeriv e x A i) :=
        (Matrix.nonsing_inv_mul_cancel_left _ _ hU).symm
    _ = (blockP e x A)⁻¹ * -(blockPd e i * (blockP e x A)⁻¹) := by rw [h1]
    _ = -((blockP e x A)⁻¹ * blockPd e i * (blockP e x A)⁻¹) := by
        rw [Matrix.mul_neg, Matrix.mul_assoc]

/-- Entrywise: `d/dt P(A + t e_i)⁻¹ = -P⁻¹ E_i^{PP} P⁻¹` at `t = 0`. -/
theorem hasDerivAt_blockPinv_line (hP : (blockP e x A).det ≠ 0) (a b : Fin 4) :
    HasDerivAt (fun t => (blockP e x (lineA A i t))⁻¹ a b)
      (-((blockP e x A)⁻¹ * blockPd e i * (blockP e x A)⁻¹) a b) 0 := by
  have h := hasDerivAt_blockPinv_line_aux e x A i hP a b
  rwa [blockPinvDeriv_eq e x A i hP] at h

/-- The formal derivative in matrix form with `Ṅ = -N Ṗ N` substituted. -/
theorem schurDeriv_eq_matrix_form :
    schurDeriv e x A i =
      blockRd e i -
        (((blockQd e i)ᵀ * (blockP e x A)⁻¹ +
            (blockQ e x A)ᵀ * -((blockP e x A)⁻¹ * blockPd e i * (blockP e x A)⁻¹)) * blockQ e x A +
          (blockQ e x A)ᵀ * (blockP e x A)⁻¹ * blockQd e i) := by
  simp only [schurDeriv, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- Along `A + t e_i`, every Schur entry has derivative `schurDeriv i` at `t = 0`. -/
theorem hasDerivAt_schurMap_line (hP : (blockP e x A).det ≠ 0) (k l : Fin 2) :
    HasDerivAt (fun t => schurMap e x (lineA A i t) k l) (schurDeriv e x A i k l) 0 := by
  have h : HasDerivAt (fun t => schurMap e x (lineA A i t) k l)
      (blockRd e i k l -
        ∑ b, ((∑ a, (blockQd e i a k * (blockP e x A)⁻¹ a b +
              blockQ e x A a k * blockPinvDeriv e x A i a b)) * blockQ e x A b l +
          (∑ a, blockQ e x A a k * (blockP e x A)⁻¹ a b) * blockQd e i b l)) 0 := by
    simp_rw [schurMap_entry_eq]
    refine (hasDerivAt_blockR_entry e x A i k l).sub (HasDerivAt.fun_sum fun b _ => ?_)
    have h1 : HasDerivAt
        (fun t => ∑ a, blockQ e x (lineA A i t) a k * (blockP e x (lineA A i t))⁻¹ a b)
        (∑ a, (blockQd e i a k * (blockP e x A)⁻¹ a b +
          blockQ e x A a k * blockPinvDeriv e x A i a b)) 0 := by
      refine HasDerivAt.fun_sum fun a _ => ?_
      have := (hasDerivAt_blockQ_entry e x A i a k).mul (hasDerivAt_blockPinv_line_aux e x A i hP a b)
      simpa [lineA_zero] using this
    have := h1.mul (hasDerivAt_blockQ_entry e x A i b l)
    simpa [lineA_zero] using this
  refine h.congr_deriv ?_
  rw [blockPinvDeriv_eq e x A i hP, schurDeriv_eq_matrix_form]
  simp [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, transpose_apply,
    Finset.sum_add_distrib]

/-- Along `A + t e_i`, `schurVec` has derivative `2 · (galeM · e_i)` at `t = 0`. -/
theorem hasDerivAt_schurVec_line (hP : (blockP e x A).det ≠ 0) :
    HasDerivAt (fun t => schurVec e x (lineA A i t)) (fun k => 2 * galeM e x A k i) 0 := by
  rw [hasDerivAt_pi]
  intro k
  rw [← schurDeriv_eq_galeM e x A i k]
  fin_cases k <;> simp only [schurVec] <;> exact hasDerivAt_schurMap_line e x A i hP _ _

/-- The Fréchet derivative of `schurVec` at `A` is `Ȧ ↦ 2 galeM Ȧ` (lemma C6, derivative form). -/
theorem hasFDerivAt_schurVec (hP : (blockP e x A).det ≠ 0) :
    HasFDerivAt (schurVec e x)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of fun k i => 2 * galeM e x A k i))) A := by
  have hd := (differentiableAt_schurVec e x A hP).hasFDerivAt
  refine hd.congr_fderiv ?_
  have hcol : ∀ i : Fin 3,
      fderiv ℝ (schurVec e x) A (Pi.single i (1 : ℝ) : Fin 3 → ℝ) = fun k => 2 * galeM e x A k i := by
    intro i
    have h1 : HasDerivAt (fun t => schurVec e x (lineA A i t))
        (fderiv ℝ (schurVec e x) A (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) 0 :=
      hd.comp_hasDerivAt_of_eq 0 (hasDerivAt_lineA A i 0) (lineA_zero A i).symm
    exact h1.unique (hasDerivAt_schurVec_line e x A i hP)
  apply ContinuousLinearMap.coe_injective
  apply LinearMap.pi_ext
  intro i r
  have hr : (Pi.single i r : Fin 3 → ℝ) = r • (Pi.single i (1 : ℝ) : Fin 3 → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  simp only [ContinuousLinearMap.coe_coe, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    Matrix.mulVec_single]
  rw [hr, map_smul, hcol i]
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, Matrix.of_apply]
  ring

/-- Coordinate-line form of the derivative: along `A + t e_i`. -/
theorem hasDerivAt_schurVec (hP : (blockP e x A).det ≠ 0) :
    HasDerivAt (fun t : ℝ => schurVec e x (A + t • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)))
      (fun k => 2 * galeM e x A k i) 0 :=
  hasDerivAt_schurVec_line e x A i hP

/-- The `t_i` form (`A_i = 2 - t_i`): along `A - τ e_i` the coordinate derivative is `-2 galeM k i`. -/
theorem hasDerivAt_schurVec_t (hP : (blockP e x A).det ≠ 0) (k : Fin 3) :
    HasDerivAt (fun τ : ℝ => schurVec e x (A - τ • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) k)
      (-(2 * galeM e x A k i)) 0 := by
  have h := hasDerivAt_schurVec_line e x A i hP
  rw [hasDerivAt_pi] at h
  have hk := (h k).comp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) (by simp)
  refine (hk.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)).congr_deriv (by ring)
  simp [Function.comp, lineA, sub_eq_add_neg, neg_smul]

/-- The derivative matrix `2 galeM` has determinant `8 det galeM`. -/
theorem det_two_galeM :
    (Matrix.of fun k i => 2 * galeM e x A k i).det = 8 * (galeM e x A).det := by
  have h : (Matrix.of fun k i => 2 * galeM e x A k i) = (2 : ℝ) • galeM e x A := by
    ext k i; simp
  rw [h, Matrix.det_smul, Fintype.card_fin]
  norm_num

end lineDerivative

end

end Packing.Octahedron
