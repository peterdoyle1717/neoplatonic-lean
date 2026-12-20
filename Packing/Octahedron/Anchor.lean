import Packing.Octahedron.LinkOpen
import Mathlib

/-!
# The anchor: the regular octahedron as a regular locus point for a one-pair block split

`x_v = 2` for every vertex and `A = 0` (the opposite-pair block eigenvalue of the regular
octahedron vanishes for every common radius `r > 0` of the regular-octahedron family).  For the one-pair split `onePairSplit` (`A 0, B 0, A 1, A 2`
against `B 1, B 2`) the principal block has determinant `-160`, the Schur map vanishes (explicit
rational kernel vectors), the Gale matrix has determinant `-1`, and every face minor is `-52`.
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

/-- The anchor's `x` (all radii `arccoth 2`). -/
def anchorX : OctVertex → ℝ := fun _ => 2

/-- The anchor's opposite parameters (`A_i = 0`). -/
def anchorA : OppositeParams := fun _ => 0

/-- The one-pair block split: `A 0, B 0, A 1, A 2` in the block, `B 1, B 2` in the complement. -/
def onePairSplitFun : Fin 4 ⊕ Fin 2 → OctVertex :=
  Sum.elim ![OctVertex.A 0, OctVertex.B 0, OctVertex.A 1, OctVertex.A 2] ![OctVertex.B 1, OctVertex.B 2]

theorem onePairSplitFun_bijective : Function.Bijective onePairSplitFun := by
  unfold onePairSplitFun; decide

def onePairSplit : BlockSplit := Equiv.ofBijective onePairSplitFun onePairSplitFun_bijective

/-- The block part of a kernel vector with complementary part `e_j` is `-(P⁻¹ Q) e_j`. -/
theorem blockPart_of_kernel (e : BlockSplit) (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (j : Fin 2) (v : OctVertex → ℝ)
    (hv : normalizedGram x A *ᵥ v = 0)
    (hc : ∀ b, v (e (Sum.inr b)) = (Pi.single j (1 : ℝ) : Fin 2 → ℝ) b) :
    (fun a => v (e (Sum.inl a))) = -(((blockP e x A)⁻¹ * blockQ e x A) *ᵥ Pi.single j 1) ∧
    (blockQ e x A)ᵀ *ᵥ (fun a => v (e (Sum.inl a))) + blockR e x A *ᵥ Pi.single j 1 = 0 := by
  have hunit : IsUnit (blockP e x A).det := isUnit_iff_ne_zero.2 hP
  have hblock : (normalizedGram x A).submatrix e e *ᵥ (v ∘ e) = 0 := by
    rw [Matrix.submatrix_mulVec_equiv]
    have : (v ∘ e) ∘ e.symm = v := by funext u; simp
    rw [this, hv]; rfl
  have hsplit : v ∘ e = Sum.elim (fun a => v (e (Sum.inl a))) (Pi.single j (1 : ℝ)) := by
    funext s; rcases s with a | b
    · rfl
    · simp [hc b]
  have h := hblock
  rw [submatrix_eq_fromBlocks, hsplit, Matrix.fromBlocks_mulVec] at h
  have h1 : blockP e x A *ᵥ (fun a => v (e (Sum.inl a))) + blockQ e x A *ᵥ Pi.single j 1 = 0 :=
    funext fun a => by have := congrFun h (Sum.inl a); simpa using this
  have h2 : (blockQ e x A)ᵀ *ᵥ (fun a => v (e (Sum.inl a))) + blockR e x A *ᵥ Pi.single j 1 = 0 :=
    funext fun b => by have := congrFun h (Sum.inr b); simpa using this
  refine ⟨?_, h2⟩
  have h1' : blockP e x A *ᵥ (fun a => v (e (Sum.inl a))) = -(blockQ e x A *ᵥ Pi.single j 1) := by
    rw [← add_eq_zero_iff_eq_neg]; exact h1
  have := congrArg (fun w => (blockP e x A)⁻¹ *ᵥ w) h1'
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
    Matrix.mulVec_neg] at this
  exact this

/-- The Schur map vanishes when each complementary basis vector extends to a kernel vector. -/
theorem schurMap_eq_zero_of_kernel (e : BlockSplit) (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (v : Fin 2 → OctVertex → ℝ)
    (hv : ∀ j, normalizedGram x A *ᵥ v j = 0)
    (hc : ∀ j b, v j (e (Sum.inr b)) = (Pi.single j (1 : ℝ) : Fin 2 → ℝ) b) : schurMap e x A = 0 := by
  have hunit : IsUnit (blockP e x A).det := isUnit_iff_ne_zero.2 hP
  ext i j
  obtain ⟨ha, h2⟩ := blockPart_of_kernel e x A hP j (v j) (hv j) (hc j)
  have hq : (blockP e x A)⁻¹ *ᵥ (blockQ e x A *ᵥ Pi.single j 1) = -(fun a => v j (e (Sum.inl a))) := by
    rw [ha, neg_neg, Matrix.mulVec_mulVec]
  have hS : schurMap e x A *ᵥ Pi.single j 1 = 0 := by
    have hexp : schurMap e x A *ᵥ Pi.single j 1 = blockR e x A *ᵥ Pi.single j 1 -
        (blockQ e x A)ᵀ *ᵥ ((blockP e x A)⁻¹ *ᵥ (blockQ e x A *ᵥ Pi.single j 1)) := by
      simp only [schurMap, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hexp, hq, Matrix.mulVec_neg, sub_neg_eq_add, add_comm]; exact h2
  have := congrFun hS i
  simpa [Matrix.mulVec_single] using this

/-- The frame vector is the unique kernel vector with complementary part `e_j`. -/
theorem frameVec_eq_of_kernel (e : BlockSplit) (x : OctVertex → ℝ) (A : OppositeParams)
    (hP : (blockP e x A).det ≠ 0) (j : Fin 2) (v : OctVertex → ℝ)
    (hv : normalizedGram x A *ᵥ v = 0)
    (hc : ∀ b, v (e (Sum.inr b)) = (Pi.single j (1 : ℝ) : Fin 2 → ℝ) b) :
    frameVec e x A j = v := by
  obtain ⟨ha, -⟩ := blockPart_of_kernel e x A hP j v hv hc
  funext u
  obtain ⟨s, rfl⟩ := e.surjective u
  rcases s with a | b
  · have := congrFun ha a
    simp only [frameVec, Equiv.symm_apply_apply, Sum.elim_inl]
    rw [this]
  · simp only [frameVec, Equiv.symm_apply_apply, Sum.elim_inr]
    rw [hc b]

/-! ## The anchor data -/

/-- Kernel vectors at the anchor whose complementary parts (for `onePairSplit`) are `e₀`, `e₁`. -/
def anchorKer : Fin 2 → OctVertex → ℝ := ![pairVector ![-1, 1, 0] 0, pairVector ![-1, 0, 1] 0]

theorem anchorKer_kernel (j : Fin 2) : normalizedGram anchorX anchorA *ᵥ anchorKer j = 0 := by
  fin_cases j <;> (ext u; fin_cases u <;>
    simp [normalizedGram, anchorX, anchorA, anchorKer, pairVector, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_three] <;> norm_num)

theorem anchorKer_comp (j b : Fin 2) :
    anchorKer j (onePairSplit (Sum.inr b)) = (Pi.single j (1 : ℝ) : Fin 2 → ℝ) b := by
  fin_cases j <;> fin_cases b <;>
    simp [anchorKer, onePairSplit, onePairSplitFun, pairVector, OctVertex.B, Equiv.ofBijective_apply]

theorem anchor_blockP : blockP onePairSplit anchorX anchorA =
    !![-3, -7, -5, -5; -7, -3, -5, -5; -5, -5, -3, -5; -5, -5, -5, -3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockP, normalizedGram, anchorX, anchorA, onePairSplit, onePairSplitFun, OctVertex.A,
      OctVertex.B, Equiv.ofBijective_apply] <;> norm_num

theorem anchor_detP : (blockP onePairSplit anchorX anchorA).det = -160 := by
  rw [anchor_blockP]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

theorem anchor_detP_ne : (blockP onePairSplit anchorX anchorA).det ≠ 0 := by
  rw [anchor_detP]; norm_num

theorem anchor_schurMap : schurMap onePairSplit anchorX anchorA = 0 :=
  schurMap_eq_zero_of_kernel onePairSplit anchorX anchorA anchor_detP_ne anchorKer anchorKer_kernel
    anchorKer_comp

theorem anchor_frameVec (j : Fin 2) : frameVec onePairSplit anchorX anchorA j = anchorKer j :=
  frameVec_eq_of_kernel onePairSplit anchorX anchorA anchor_detP_ne j (anchorKer j)
    (anchorKer_kernel j) (anchorKer_comp j)

theorem anchor_galeM : galeM onePairSplit anchorX anchorA = !![1, 1, 0; 1, 0, 0; 1, 0, 1] := by
  have hframe : schurFrameMatrix onePairSplit anchorX anchorA = fun v j => anchorKer j v := by
    funext v j; simp [schurFrameMatrix, anchor_frameVec]
  rw [galeM, hframe]
  ext j i
  fin_cases j <;> fin_cases i <;>
    simp [galeTangentMatrix, galeProd, anchorKer, pairVector]

theorem anchor_detGaleM : (galeM onePairSplit anchorX anchorA).det = -1 := by
  rw [anchor_galeM]; simp [Matrix.det_fin_three]

theorem anchor_faces : FacesNondegenerate anchorX anchorA := by
  intro f hf
  simp only [octFaces, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [faceMinor, faceVerts, normalizedGram, anchorX, anchorA, octFinEquiv, Matrix.det_fin_three]
     ; norm_num)

theorem anchor_one_lt (v : OctVertex) : 1 < anchorX v := by simp [anchorX]

theorem anchor_schurVec : schurVec onePairSplit anchorX anchorA = 0 := by
  have h := anchor_schurMap
  ext k; fin_cases k <;> simp [schurVec, h]

/-- `faceAngle 2 2 2 < π / 2`, since `halfAngleSinSq 2 2 2 = 3/16 < 1/2 = sin² (π/4)`. -/
theorem faceAngle_anchor_lt : faceAngle 2 2 2 < Real.pi / 2 := by
  unfold faceAngle halfAngleSinSq
  have h316 : ((2:ℝ) ^ 2 - 1) / ((2 + 2) * (2 + 2)) = 3 / 16 := by norm_num
  rw [h316]
  have hsq : Real.sqrt (3 / 16) < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    rw [Real.sqrt_lt' (by positivity)]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  have hmem : Real.sqrt (3 / 16) ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · exact le_trans (by norm_num) (Real.sqrt_nonneg _)
    · rw [Real.sqrt_le_one]; norm_num
  have hlt : Real.arcsin (Real.sqrt (3 / 16)) < Real.pi / 4 := by
    rw [Real.arcsin_lt_iff_lt_sin hmem ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    exact hsq
  linarith

theorem anchor_strictVGP : StrictVGP anchorX := by
  intro v
  have hc : ∀ j : Fin 4, cornerAngle anchorX v j = faceAngle 2 2 2 := fun j => by
    simp [cornerAngle, anchorX]
  simp only [defect, hc, Fin.sum_univ_four]
  linarith [faceAngle_anchor_lt]

/-- The anchor's Lorentz factor: columns `(±√2 e_i, √5)`. -/
def anchorLam : Matrix (Fin 4) OctVertex ℝ := fun a v =>
  if a = 3 then Real.sqrt 5 else if (a : ℕ) = (v.1 : ℕ) then (if v.2 then -Real.sqrt 2 else Real.sqrt 2) else 0

theorem anchor_gram : normalizedGram anchorX anchorA = anchorLamᵀ * lorentzJ * anchorLam := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [Matrix.mul_apply, lorentzJ, anchorLam, normalizedGram, anchorX, anchorA, Fin.sum_univ_four,
      Matrix.diagonal, h2, h5] <;> norm_num [h2, h5]

def anchorLorentzGram : LorentzGram anchorX anchorA := ⟨anchorLam, anchor_gram⟩

theorem anchor_upperSheet : UpperSheet anchorLam := fun v => by
  simp [anchorLam]

/-- The anchor is a point of the partial physical region for the one-pair split. -/
theorem anchor_mem_physicalSet₁ : ((anchorX, anchorA) : JointParams) ∈ physicalSet₁ onePairSplit :=
  ⟨⟨anchor_detP_ne, by rw [anchor_detGaleM]; norm_num⟩, ⟨anchor_one_lt, anchor_strictVGP⟩,
    anchor_faces, ⟨anchorLorentzGram, anchor_upperSheet⟩⟩

theorem anchor_mem_physicalOpens₁ :
    (⟨((anchorX, anchorA) : JointParams), anchor_schurVec⟩ : schurZeroLocus onePairSplit) ∈
      physicalOpens₁ onePairSplit :=
  anchor_mem_physicalSet₁

/-- The partial physical region of the one-pair split is nonempty (as a set of the locus). -/
theorem physicalOpens₁_onePairSplit_nonempty :
    ((physicalOpens₁ onePairSplit : Set (schurZeroLocus onePairSplit))).Nonempty :=
  ⟨_, anchor_mem_physicalOpens₁⟩

/-- The partial physical region of the one-pair split is nonempty (as a type). -/
theorem nonempty_physicalOpens₁_onePairSplit : Nonempty (physicalOpens₁ onePairSplit) :=
  ⟨⟨_, anchor_mem_physicalOpens₁⟩⟩

end

end Packing.Octahedron
