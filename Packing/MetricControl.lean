import Packing.Metric
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Controls for the metric domains

Two individually valid triangles sharing an edge need not come from one
global vertex-radius assignment.  This finite example makes that distinction
build-checked.
-/

namespace Packing

open scoped BigOperators Matrix

abbrev twoFaceNet : Net where
  V := 4
  faces := [(0, 1, 2), (0, 2, 3)]

/-- All five edges have length `2`, except edge `03`, which has length `3`.
The value is zero on the diagonal and on nonedges. -/
def controlLength (i j : Fin 4) : ℝ :=
  if twoFaceNet.adjB i j then
    if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 3 else 2
  else 0

private theorem twoFace_adj01 : twoFaceNet.adjB 0 1 = true := by decide
private theorem twoFace_adj12 : twoFaceNet.adjB 1 2 = true := by decide
private theorem twoFace_adj02 : twoFaceNet.adjB 0 2 = true := by decide
private theorem twoFace_adj23 : twoFaceNet.adjB 2 3 = true := by decide
private theorem twoFace_adj03 : twoFaceNet.adjB 0 3 = true := by decide

def controlMetric : IntrinsicMetric twoFaceNet := by
  refine ⟨controlLength, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    unfold controlLength
    rw [adjB_comm twoFaceNet i j]
    by_cases h : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)
    · have h' : (j = 0 ∧ i = 3) ∨ (j = 3 ∧ i = 0) := by aesop
      simp [h, h']
    · have h' : ¬ ((j = 0 ∧ i = 3) ∨ (j = 3 ∧ i = 0)) := by
        intro hs
        apply h
        aesop
      simp [h, h']
  · intro i j hij
    simp [controlLength, hij]
  · intro i j hij
    simp only [controlLength, hij, if_true]
    split <;> norm_num
  · intro f hf
    simp [twoFaceNet] at hf
    rcases hf with rfl | rfl
    · norm_num [controlLength, twoFace_adj01, twoFace_adj02,
        twoFace_adj12, adjB_comm, Fin.ext_iff]
    · norm_num [controlLength, twoFace_adj02, twoFace_adj03,
        twoFace_adj23, adjB_comm, Fin.ext_iff]

/-- The two strict triangles have no common global additive radius assignment.
The first face forces radii `0` and `2` to agree; the second face forces their
difference to be `1`. -/
theorem control_not_cp :
    ¬ ∃ rho : CPMetric twoFaceNet,
      controlMetric.1 = cpLength twoFaceNet rho := by
  rintro ⟨rho, h⟩
  have h01 := congrFun (congrFun h (0 : Fin 4)) (1 : Fin 4)
  have h12 := congrFun (congrFun h (1 : Fin 4)) (2 : Fin 4)
  have h03 := congrFun (congrFun h (0 : Fin 4)) (3 : Fin 4)
  have h23 := congrFun (congrFun h (2 : Fin 4)) (3 : Fin 4)
  norm_num [controlMetric, controlLength, cpLength, twoFace_adj01,
    twoFace_adj12, twoFace_adj03, twoFace_adj23, Fin.ext_iff]
    at h01 h12 h03 h23
  linarith

/-! A closed tetrahedral control.  It has positive intrinsic defect but is
outside the additive positive-radius image. -/

abbrev tetraNet : Net where
  V := 4
  faces := [(0, 1, 2), (0, 3, 1), (1, 3, 2), (0, 2, 3)]

theorem tetraNet_closedOriented : tetraNet.ClosedOriented := by
  change tetraNet.closedOrientedB = true
  decide

/-- Every tetrahedral edge has length `2`, except edge `03`, which has length
`3`.  The diagonal is zero. -/
def tetraControlLength (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 3
  else 2

def tetraControlMetric : IntrinsicMetric tetraNet := by
  refine ⟨tetraControlLength, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [tetraControlLength, Fin.ext_iff]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [tetraNet, Net.adjB, Net.dedges, tetraControlLength,
        Fin.ext_iff]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [tetraNet, Net.adjB, Net.dedges, tetraControlLength,
        Fin.ext_iff]
  · intro f hf
    simp [tetraNet] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals norm_num [tetraControlLength, Fin.ext_iff]

private theorem tetraCorner012_0 :
    cornerAngle tetraNet tetraControlLength (0, 1, 2) 0 =
      Real.arccos (1 / 2 : ℝ) := by
  unfold cornerAngle
  dsimp [Net.faceVertex]
  norm_num [tetraControlLength, Fin.ext_iff]

private theorem tetraCorner031_0 :
    cornerAngle tetraNet tetraControlLength (0, 3, 1) 0 =
      Real.arccos (3 / 4 : ℝ) := by
  unfold cornerAngle
  dsimp [Net.faceVertex]
  norm_num [tetraControlLength, Fin.ext_iff]

private theorem tetraCorner012_1 :
    cornerAngle tetraNet tetraControlLength (0, 1, 2) 1 =
      Real.arccos (1 / 2 : ℝ) := by
  unfold cornerAngle
  dsimp [Net.faceVertex]
  norm_num [tetraControlLength, Fin.ext_iff]

private theorem tetraCorner132_0 :
    cornerAngle tetraNet tetraControlLength (1, 3, 2) 0 =
      Real.arccos (1 / 2 : ℝ) := by
  unfold cornerAngle
  dsimp [Net.faceVertex]
  norm_num [tetraControlLength, Fin.ext_iff]

private theorem tetraCorner012_2 :
    cornerAngle tetraNet tetraControlLength (0, 1, 2) 2 =
      Real.arccos (1 / 2 : ℝ) := by
  unfold cornerAngle
  dsimp [Net.faceVertex]
  norm_num [tetraControlLength, Fin.ext_iff]

private theorem tetraCorner132_2 :
    cornerAngle tetraNet tetraControlLength (1, 3, 2) 2 =
      Real.arccos (1 / 2 : ℝ) := by
  unfold cornerAngle
  dsimp [Net.faceVertex]
  norm_num [tetraControlLength, Fin.ext_iff]

private theorem tetraCorner031_1 :
    cornerAngle tetraNet tetraControlLength (0, 3, 1) 1 =
      Real.arccos (3 / 4 : ℝ) := by
  unfold cornerAngle
  dsimp [Net.faceVertex]
  norm_num [tetraControlLength, Fin.ext_iff]

private theorem tetraCorner132_1 :
    cornerAngle tetraNet tetraControlLength (1, 3, 2) 1 =
      Real.arccos (1 / 2 : ℝ) := by
  unfold cornerAngle
  dsimp [Net.faceVertex]
  norm_num [tetraControlLength, Fin.ext_iff]

private theorem tetraTotalAngle0 :
    totalAngle tetraNet tetraControlLength 0 =
      cornerAngle tetraNet tetraControlLength (0, 1, 2) 0 +
      cornerAngle tetraNet tetraControlLength (0, 3, 1) 0 +
      cornerAngle tetraNet tetraControlLength (0, 2, 3) 0 := by
  simp only [totalAngle, tetraNet, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_three]
  norm_num [Net.faceVertex, Fin.ext_iff]
  ring

private theorem tetraTotalAngle1 :
    totalAngle tetraNet tetraControlLength 1 =
      cornerAngle tetraNet tetraControlLength (0, 1, 2) 1 +
      cornerAngle tetraNet tetraControlLength (0, 3, 1) 2 +
      cornerAngle tetraNet tetraControlLength (1, 3, 2) 0 := by
  simp only [totalAngle, tetraNet, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_three]
  norm_num [Net.faceVertex, Fin.ext_iff]
  ring

private theorem tetraTotalAngle2 :
    totalAngle tetraNet tetraControlLength 2 =
      cornerAngle tetraNet tetraControlLength (0, 1, 2) 2 +
      cornerAngle tetraNet tetraControlLength (1, 3, 2) 2 +
      cornerAngle tetraNet tetraControlLength (0, 2, 3) 1 := by
  simp only [totalAngle, tetraNet, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_three]
  norm_num [Net.faceVertex, Fin.ext_iff]
  ring

private theorem tetraTotalAngle3 :
    totalAngle tetraNet tetraControlLength 3 =
      cornerAngle tetraNet tetraControlLength (0, 3, 1) 1 +
      cornerAngle tetraNet tetraControlLength (1, 3, 2) 1 +
      cornerAngle tetraNet tetraControlLength (0, 2, 3) 2 := by
  simp only [totalAngle, tetraNet, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_three]
  norm_num [Net.faceVertex, Fin.ext_iff]
  ring

private theorem tetraControl_defect_pos (i : Fin 4) :
    0 < defect tetraNet tetraControlLength i := by
  fin_cases i
  · have ha := Real.arccos_lt_pi_div_two.mpr (by norm_num : (0 : ℝ) < 1 / 2)
    have hb := Real.arccos_lt_pi_div_two.mpr (by norm_num : (0 : ℝ) < 3 / 4)
    have hc : cornerAngle tetraNet tetraControlLength (0, 2, 3) 0 ≤
        Real.pi := by
      unfold cornerAngle
      exact Real.arccos_le_pi _
    change 0 < 2 * Real.pi - totalAngle tetraNet tetraControlLength 0
    rw [tetraTotalAngle0, tetraCorner012_0, tetraCorner031_0]
    exact sub_pos.mpr (by linarith)
  · have ha := Real.arccos_lt_pi_div_two.mpr (by norm_num : (0 : ℝ) < 1 / 2)
    have hb := Real.arccos_lt_pi_div_two.mpr (by norm_num : (0 : ℝ) < 1 / 2)
    have hc : cornerAngle tetraNet tetraControlLength (0, 3, 1) 2 ≤
        Real.pi := by
      unfold cornerAngle
      exact Real.arccos_le_pi _
    change 0 < 2 * Real.pi - totalAngle tetraNet tetraControlLength 1
    rw [tetraTotalAngle1, tetraCorner012_1, tetraCorner132_0]
    exact sub_pos.mpr (by linarith)
  · have ha := Real.arccos_lt_pi_div_two.mpr (by norm_num : (0 : ℝ) < 1 / 2)
    have hb := Real.arccos_lt_pi_div_two.mpr (by norm_num : (0 : ℝ) < 1 / 2)
    have hc : cornerAngle tetraNet tetraControlLength (0, 2, 3) 1 ≤
        Real.pi := by
      unfold cornerAngle
      exact Real.arccos_le_pi _
    change 0 < 2 * Real.pi - totalAngle tetraNet tetraControlLength 2
    rw [tetraTotalAngle2, tetraCorner012_2, tetraCorner132_2]
    exact sub_pos.mpr (by linarith)
  · have ha := Real.arccos_lt_pi_div_two.mpr (by norm_num : (0 : ℝ) < 3 / 4)
    have hb := Real.arccos_lt_pi_div_two.mpr (by norm_num : (0 : ℝ) < 1 / 2)
    have hc : cornerAngle tetraNet tetraControlLength (0, 2, 3) 2 ≤
        Real.pi := by
      unfold cornerAngle
      exact Real.arccos_le_pi _
    change 0 < 2 * Real.pi - totalAngle tetraNet tetraControlLength 3
    rw [tetraTotalAngle3, tetraCorner031_1, tetraCorner132_1]
    exact sub_pos.mpr (by linarith)

noncomputable def tetraControlStrict : StrictIntrinsicMetric tetraNet :=
  ⟨tetraControlMetric, tetraControl_defect_pos⟩

/-- The strict intrinsic tetrahedral metric is not generated by one positive
radius at every vertex.  This is not a nonrealizability theorem. -/
theorem tetraControl_not_cp :
    ¬ (∃ rho : CPMetric tetraNet,
      tetraControlStrict.1.1 = cpLength tetraNet rho) := by
  rintro ⟨rho, h⟩
  have h01 := congrFun (congrFun h (0 : Fin 4)) (1 : Fin 4)
  have h02 := congrFun (congrFun h (0 : Fin 4)) (2 : Fin 4)
  have h12 := congrFun (congrFun h (1 : Fin 4)) (2 : Fin 4)
  have h03 := congrFun (congrFun h (0 : Fin 4)) (3 : Fin 4)
  have h13 := congrFun (congrFun h (1 : Fin 4)) (3 : Fin 4)
  norm_num [tetraControlStrict, tetraControlMetric, tetraControlLength,
    cpLength, tetraNet, Net.adjB, Net.dedges, Fin.ext_iff]
    at h01 h02 h12 h03 h13
  linarith

/-! The CP Cayley–Menger determinant has a fixed Lorentzian core. -/

private abbrev CM1 := Fin 1
private abbrev CM4 := Fin 4

/-- The Lorentz bracket shared by the Euclidean Cayley–Menger identity and
the normalized hyperbolic Gram determinant. -/
def cpLorentzBracket (x : Fin 4 → ℝ) : ℝ :=
  (∑ i, x i) ^ 2 - 2 * ∑ i, (x i) ^ 2

private def cmOneRow : Matrix CM1 CM4 ℝ := fun _ _ ↦ 1
private def cmOneCol : Matrix CM4 CM1 ℝ := fun _ _ ↦ 1

private def cmDistBlock (r : CM4 → ℝ) : Matrix CM4 CM4 ℝ :=
  fun i j ↦ if i = j then 0 else (r i + r j) ^ 2

private def cmBlock (r : CM4 → ℝ) : Matrix (CM1 ⊕ CM4) (CM1 ⊕ CM4) ℝ :=
  Matrix.fromBlocks 0 cmOneRow cmOneCol (cmDistBlock r)

/-- The Cayley–Menger matrix of four additive-radius distances, with the
border row and column at index zero. -/
def cpCayleyMenger (r : Fin 4 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (cmBlock r)

private def cmSqCol (r : CM4 → ℝ) : Matrix CM4 CM1 ℝ :=
  fun i _ ↦ -(r i) ^ 2

private def cmSqRow (r : CM4 → ℝ) : Matrix CM1 CM4 ℝ :=
  fun _ j ↦ -(r j) ^ 2

private def cmShear (r : CM4 → ℝ) :
    Matrix (CM1 ⊕ CM4) (CM1 ⊕ CM4) ℝ :=
  Matrix.fromBlocks 1 0 (cmSqCol r) 1

private def cmJ : Matrix CM4 CM4 ℝ := cmOneCol * cmOneRow
private def cmH : Matrix CM4 CM4 ℝ := cmJ - (2 : ℝ) • 1
private def cmD (r : CM4 → ℝ) : Matrix CM4 CM4 ℝ := Matrix.diagonal r

private def cmB (r : CM4 → ℝ) : Matrix CM4 CM4 ℝ :=
  fun i j ↦ if i = j then -2 * (r i) ^ 2 else 2 * r i * r j

private def cmTransformed (r : CM4 → ℝ) :
    Matrix (CM1 ⊕ CM4) (CM1 ⊕ CM4) ℝ :=
  Matrix.fromBlocks 0 cmOneRow cmOneCol (cmB r)

private theorem cmShear_det (r : CM4 → ℝ) : (cmShear r).det = 1 := by
  rw [cmShear, Matrix.det_fromBlocks_zero₁₂]
  simp

private theorem cmLower_reduction (r : CM4 → ℝ) :
    cmSqCol r * cmOneRow + cmDistBlock r + cmOneCol * cmSqRow r = cmB r := by
  ext i j
  simp [cmSqCol, cmSqRow, cmOneRow, cmOneCol, cmDistBlock, cmB,
    Matrix.mul_apply]
  split_ifs with hij
  · subst j
    ring
  · ring

private theorem cmB_factorization (r : CM4 → ℝ) :
    cmB r = (2 : ℝ) • (cmD r * cmH * cmD r) := by
  ext i j
  change cmB r i j =
    2 * ((Matrix.diagonal r * cmH * Matrix.diagonal r) i j)
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [cmB, cmH, cmJ, cmOneCol, cmOneRow, Matrix.mul_apply,
    Matrix.one_apply]
  split_ifs with hij
  · subst j
    ring
  · ring

private theorem cmShear_reduction (r : CM4 → ℝ) :
    cmShear r * cmBlock r * (cmShear r).transpose = cmTransformed r := by
  rw [cmShear, cmBlock, Matrix.fromBlocks_transpose]
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.transpose_zero, Matrix.transpose_one]
  change Matrix.fromBlocks 0 cmOneRow cmOneCol
      (cmOneCol * cmSqRow r + (cmSqCol r * cmOneRow + cmDistBlock r)) =
    cmTransformed r
  rw [show cmOneCol * cmSqRow r + (cmSqCol r * cmOneRow + cmDistBlock r) =
      cmB r by
    rw [← cmLower_reduction r]
    abel]
  rfl

private noncomputable def cmHinv : Matrix CM4 CM4 ℝ :=
  (1 / 4 : ℝ) • cmJ - (1 / 2 : ℝ) • 1

private theorem cmJ_mul_cmJ : cmJ * cmJ = (4 : ℝ) • cmJ := by
  ext i j
  simp [cmJ, cmOneCol, cmOneRow, Matrix.mul_apply]

private theorem cmH_mul_cmHinv : cmH * cmHinv = 1 := by
  rw [cmH, cmHinv]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, cmJ_mul_cmJ]
  module

private theorem cmH_det : cmH.det = -16 := by
  have hfactor : cmH = (-2 : ℝ) •
      (1 + cmOneCol * ((-1 / 2 : ℝ) • cmOneRow)) := by
    ext i j
    simp [cmH, cmJ, cmOneCol, cmOneRow, Matrix.mul_apply,
      Matrix.one_apply]
    split_ifs <;> norm_num
  calc
    cmH.det = ((-2 : ℝ) •
        (1 + cmOneCol * ((-1 / 2 : ℝ) • cmOneRow))).det :=
      congrArg Matrix.det hfactor
    _ = (-2 : ℝ) ^ 4 *
        (1 + cmOneCol * ((-1 / 2 : ℝ) • cmOneRow)).det := by
      rw [Matrix.det_smul]
      norm_num [Fintype.card_fin]
    _ = (-2 : ℝ) ^ 4 *
        (1 + ((-1 / 2 : ℝ) • cmOneRow) * cmOneCol).det := by
      rw [Matrix.det_one_add_mul_comm]
    _ = -16 := by
      simp [cmOneCol, cmOneRow, Matrix.mul_apply]
      norm_num

private noncomputable def cmDinv (r : CM4 → ℝ) : Matrix CM4 CM4 ℝ :=
  Matrix.diagonal fun i ↦ (r i)⁻¹

private noncomputable def cmBinv (r : CM4 → ℝ) : Matrix CM4 CM4 ℝ :=
  (1 / 2 : ℝ) • (cmDinv r * cmHinv * cmDinv r)

private theorem cmD_mul_cmDinv (r : CM4 → ℝ) (hr : ∀ i, r i ≠ 0) :
    cmD r * cmDinv r = 1 := by
  rw [cmD, cmDinv, Matrix.diagonal_mul_diagonal]
  ext i j
  simp [Matrix.one_apply, hr]

private theorem cmB_mul_cmBinv (r : CM4 → ℝ) (hr : ∀ i, r i ≠ 0) :
    cmB r * cmBinv r = 1 := by
  rw [cmB_factorization, cmBinv]
  rw [Matrix.smul_mul, Matrix.mul_smul]
  simp only [smul_smul]
  norm_num
  rw [show cmD r * cmH * cmD r * (cmDinv r * cmHinv * cmDinv r) =
      cmD r * (cmH * (cmD r * cmDinv r) * cmHinv) * cmDinv r by
    noncomm_ring]
  rw [cmD_mul_cmDinv r hr, Matrix.mul_one, cmH_mul_cmHinv,
    Matrix.mul_one, cmD_mul_cmDinv r hr]

private theorem cmB_det (r : CM4 → ℝ) :
    (cmB r).det = -256 * (∏ i, r i) ^ 2 := by
  rw [cmB_factorization]
  simp only [Matrix.det_smul, Fintype.card_fin]
  rw [Matrix.det_mul, Matrix.det_mul, cmD, Matrix.det_diagonal, cmH_det]
  norm_num
  ring

private theorem cmRow_Binv_col (r : CM4 → ℝ) :
    cmOneRow * cmBinv r * cmOneCol =
      fun _ _ ↦ (1 / 8 : ℝ) *
        ((∑ i, (r i)⁻¹) ^ 2 - 2 * ∑ i, ((r i)⁻¹) ^ 2) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [cmOneRow, cmOneCol, cmBinv, cmDinv, cmHinv, cmJ,
    Matrix.mul_apply, Fin.sum_univ_succ]
  ring

/-- The additive-radius Cayley–Menger determinant is the reciprocal-radius
Lorentz form, times a positive square factor. -/
theorem cpCayleyMenger_det
    (r : Fin 4 → ℝ) (hr : ∀ i, r i ≠ 0) :
    (cpCayleyMenger r).det =
      32 * (∏ i, r i) ^ 2 *
        ((∑ i, (r i)⁻¹) ^ 2 - 2 * ∑ i, ((r i)⁻¹) ^ 2) := by
  rw [cpCayleyMenger, Matrix.det_reindex_self]
  have hs := congrArg Matrix.det (cmShear_reduction r)
  simp only [Matrix.det_mul, Matrix.det_transpose, cmShear_det,
    one_mul, mul_one] at hs
  rw [hs]
  letI : Invertible (cmB r) :=
    invertibleOfRightInverse (cmB r) (cmBinv r) (cmB_mul_cmBinv r hr)
  rw [cmTransformed, Matrix.det_fromBlocks₂₂, cmB_det]
  have hInv : ⅟(cmB r) = cmBinv r := invOf_eq_right_inv (cmB_mul_cmBinv r hr)
  rw [hInv, cmRow_Binv_col]
  simp
  ring

/-- The Cayley–Menger identity expressed through the named reciprocal-radius
Lorentz bracket. -/
theorem cpCayleyMenger_det_lorentz
    (r : Fin 4 → ℝ) (hr : ∀ i, r i ≠ 0) :
    (cpCayleyMenger r).det =
      32 * (∏ i, r i) ^ 2 *
        cpLorentzBracket (fun i ↦ (r i)⁻¹) := by
  rw [cpCayleyMenger_det r hr]
  rfl

theorem cpCayleyMenger_unit_det :
    (cpCayleyMenger (fun _ ↦ 1)).det = 256 := by
  rw [cpCayleyMenger_det]
  · norm_num [Fin.prod_univ_four, Fin.sum_univ_four]
  · intro i
    norm_num

theorem cpCayleyMenger_one_seven_det :
    (cpCayleyMenger (fun i ↦ if i.val = 0 then 1 else 7)).det = -307328 := by
  rw [cpCayleyMenger_det]
  · simp [Fin.prod_univ_four, Fin.sum_univ_four]
    norm_num
  · intro i
    split_ifs <;> norm_num

/-! The same Lorentz bracket controls the four-vertex hyperbolic Gram
matrix, shifted by the ambient-curvature constant `4`. -/

private abbrev HG2 := Fin 2

private def hgQRow (q : CM4 → ℝ) : Matrix CM1 CM4 ℝ := fun _ j ↦ q j
private def hgQCol (q : CM4 → ℝ) : Matrix CM4 CM1 ℝ := fun i _ ↦ q i

/-- The prescribed hyperbolic vertex Gram matrix for four additive radii,
in the Lorentz convention `(-,+,+,+)`.  It uses distances only, not vertex
coordinates. -/
noncomputable def hyperbolicCPGram
    (r : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j ↦ if i = j then -1 else -Real.cosh (r i + r j)

/-- The Gram matrix after diagonal normalization by the hyperbolic sines. -/
def hyperbolicCPH
    (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (2 : ℝ) • (1 : Matrix CM4 CM4 ℝ) - cmOneCol * cmOneRow -
    hgQCol q * hgQRow q

/-- The hyperbolic reciprocal-radius variable `cosh r / sinh r`. -/
noncomputable def hyperbolicCPQ
    (r : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  Real.cosh (r i) / Real.sinh (r i)

private def hgU (q : CM4 → ℝ) : Matrix CM4 HG2 ℝ :=
  fun i j ↦ if j = 0 then 1 else q i

private theorem hyperbolicCPH_apply (q : CM4 → ℝ) (i j : CM4) :
    hyperbolicCPH q i j =
      if i = j then 1 - q i ^ 2 else -(1 + q i * q j) := by
  simp [hyperbolicCPH, cmOneCol, cmOneRow, hgQCol, hgQRow,
    Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp
    ring
  · simp [hij]
    ring

/-- Diagonal sine normalization turns the prescribed hyperbolic Gram matrix
into `2I - 11ᵀ - qqᵀ`. -/
theorem hyperbolicCPGram_factorization
    (r : Fin 4 → ℝ) (hr : ∀ i, r i ≠ 0) :
    hyperbolicCPGram r =
      Matrix.diagonal (fun i ↦ Real.sinh (r i)) *
        hyperbolicCPH (hyperbolicCPQ r) *
      Matrix.diagonal (fun i ↦ Real.sinh (r i)) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hyperbolicCPH_apply]
  simp only [hyperbolicCPGram, hyperbolicCPQ]
  by_cases hij : i = j
  · subst j
    simp only [if_pos]
    have hs : Real.sinh (r i) ≠ 0 := by
      simpa [Real.sinh_eq_zero] using hr i
    field_simp
    nlinarith [Real.cosh_sq (r i)]
  · simp only [hij, if_false]
    have hsi : Real.sinh (r i) ≠ 0 := by
      simpa [Real.sinh_eq_zero] using hr i
    have hsj : Real.sinh (r j) ≠ 0 := by
      simpa [Real.sinh_eq_zero] using hr j
    rw [Real.cosh_add]
    field_simp
    ring

private theorem hyperbolicCPH_rankTwo (q : CM4 → ℝ) :
    hyperbolicCPH q =
      (2 : ℝ) • (1 + ((-1 / 2 : ℝ) • hgU q) * (hgU q).transpose) := by
  ext i j
  rw [hyperbolicCPH_apply]
  by_cases hij : i = j
  · subst j
    simp [hgU, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [hgU, Matrix.mul_apply, Fin.sum_univ_two, hij]
    ring

/-- The normalized hyperbolic determinant is the Euclidean Lorentz bracket
shifted by the ambient-curvature constant `4`. -/
theorem hyperbolicCPH_det (q : Fin 4 → ℝ) :
    (hyperbolicCPH q).det = -4 * (cpLorentzBracket q + 4) := by
  rw [hyperbolicCPH_rankTwo]
  calc
    ((2 : ℝ) •
        (1 + ((-1 / 2 : ℝ) • hgU q) * (hgU q).transpose)).det =
        (16 : ℝ) *
          (1 + ((-1 / 2 : ℝ) • hgU q) * (hgU q).transpose).det := by
      rw [Matrix.det_smul]
      norm_num [Fintype.card_fin]
    _ = (16 : ℝ) *
        (1 + (hgU q).transpose * ((-1 / 2 : ℝ) • hgU q)).det := by
      rw [Matrix.det_one_add_mul_comm]
    _ = -4 * (cpLorentzBracket q + 4) := by
      rw [Matrix.det_fin_two]
      simp [hgU, Matrix.mul_apply, cpLorentzBracket, Fin.sum_univ_four]
      ring

/-- Determinant of the prescribed hyperbolic Gram matrix, still without any
coordinate-factorization or realization assertion. -/
theorem hyperbolicCPGram_det
    (r : Fin 4 → ℝ) (hr : ∀ i, r i ≠ 0) :
    (hyperbolicCPGram r).det =
      -4 * (∏ i, Real.sinh (r i)) ^ 2 *
        (cpLorentzBracket (hyperbolicCPQ r) + 4) := by
  rw [hyperbolicCPGram_factorization r hr, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_diagonal, hyperbolicCPH_det]
  ring

theorem hyperbolicCPH_two_det :
    (hyperbolicCPH (fun _ ↦ 2)).det = -144 := by
  rw [hyperbolicCPH_det]
  norm_num [cpLorentzBracket, Fin.sum_univ_four]

/-- Exact algebraic form of the Euclidean scaling limit.  The analytic
substitution is `q_i = coth (t r_i)` with leading term `t⁻¹ r_i⁻¹`. -/
theorem hyperbolicCPH_scaled_det
    (x : Fin 4 → ℝ) (t : ℝ) (ht : t ≠ 0) :
    t ^ 2 * (hyperbolicCPH (fun i ↦ t⁻¹ * x i)).det =
      -4 * (cpLorentzBracket x + 4 * t ^ 2) := by
  rw [hyperbolicCPH_det]
  simp [cpLorentzBracket, Fin.sum_univ_four]
  field_simp

/-! Scalar Descartes chamber lemmas for tetrahedral CP defects. -/

private noncomputable def cpFaceCos (ri rj rk : ℝ) : ℝ :=
  (((ri + rj) ^ 2 + (ri + rk) ^ 2 - (rj + rk) ^ 2) /
    (2 * (ri + rj) * (ri + rk)))

private noncomputable def cpRadiusHalfTan (ri rj rk : ℝ) : ℝ :=
  Real.sqrt (rj * rk / (ri * (ri + rj + rk)))

private theorem cpFaceAngle_eq_two_arctan
    {ri rj rk : ℝ} (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) :
    Real.arccos (cpFaceCos ri rj rk) =
      2 * Real.arctan (cpRadiusHalfTan ri rj rk) := by
  have hden : 0 < ri * (ri + rj + rk) := mul_pos hi (by positivity)
  have hratio : 0 < rj * rk / (ri * (ri + rj + rk)) :=
    div_pos (mul_pos hj hk) hden
  have ht : 0 < cpRadiusHalfTan ri rj rk := Real.sqrt_pos.2 hratio
  have ht_sq : (cpRadiusHalfTan ri rj rk) ^ 2 =
      rj * rk / (ri * (ri + rj + rk)) := Real.sq_sqrt hratio.le
  apply Real.arccos_eq_of_eq_cos
  · positivity
  · have htop := Real.arctan_lt_pi_div_two (cpRadiusHalfTan ri rj rk)
    linarith
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow]
  norm_num
  rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + cpRadiusHalfTan ri rj rk ^ 2)]
  rw [ht_sq]
  unfold cpFaceCos
  field_simp
  ring

private noncomputable def cpCurvHalfTan (a p q : ℝ) : ℝ :=
  a / Real.sqrt (a * (p + q) + p * q)

private theorem cpCurvHalfTan_pos {a p q : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hq : 0 < q) :
    0 < cpCurvHalfTan a p q := by
  unfold cpCurvHalfTan
  positivity

private theorem cpCurvHalfTan_lt {a A p q : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hp : 0 < p) (hq : 0 < q) (haA : a < A) :
    cpCurvHalfTan a p q < cpCurvHalfTan A p q := by
  have hra : 0 < a * (p + q) + p * q := by positivity
  have hrA : 0 < A * (p + q) + p * q := by positivity
  have hta := cpCurvHalfTan_pos ha hp hq
  have htA := cpCurvHalfTan_pos hA hp hq
  apply (sq_lt_sq₀ hta.le htA.le).mp
  unfold cpCurvHalfTan
  rw [div_pow, div_pow, Real.sq_sqrt hra.le, Real.sq_sqrt hrA.le]
  apply (div_lt_div_iff₀ hra hrA).2
  nlinarith [mul_pos (sub_pos.mpr haA)
    (add_pos (mul_pos (mul_pos ha hA) (add_pos hp hq))
      (mul_pos (mul_pos hp hq) (add_pos hA ha)))]

private noncomputable def descartesUpperRoot (b c d : ℝ) : ℝ :=
  b + c + d + 2 * Real.sqrt (b * c + b * d + c * d)

private noncomputable def cpVertexDelta (a b c d : ℝ) : ℝ :=
  2 * (Real.pi -
    (Real.arctan (cpCurvHalfTan a b c) +
     Real.arctan (cpCurvHalfTan a b d) +
     Real.arctan (cpCurvHalfTan a c d)))

private theorem cpArctan_three_eq_pi {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x * y * z = x + y + z) :
    Real.arctan x + Real.arctan y + Real.arctan z = Real.pi := by
  have hxy : 1 < x * y := by nlinarith
  rw [Real.arctan_add_eq_add_pi hxy hx]
  have hden : 1 - x * y ≠ 0 := by nlinarith
  have hfrac : (x + y) / (1 - x * y) = -z := by
    apply (div_eq_iff hden).2
    nlinarith
  rw [hfrac, Real.arctan_neg]
  ring

private theorem cpVertexDelta_at_upper {b c d : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    cpVertexDelta (descartesUpperRoot b c d) b c d = 0 := by
  let u := Real.sqrt (b * c + b * d + c * d)
  let a := descartesUpperRoot b c d
  let X := b + c + u
  let Y := b + d + u
  let Z := c + d + u
  have hrad : 0 < b * c + b * d + c * d := by positivity
  have hu : 0 < u := Real.sqrt_pos.2 hrad
  have hu2 : u ^ 2 = b * c + b * d + c * d := Real.sq_sqrt hrad.le
  have ha : 0 < a := by unfold a descartesUpperRoot; positivity
  have hX : 0 < X := by unfold X; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hZ : 0 < Z := by unfold Z; positivity
  have hXsq : a * (b + c) + b * c = X ^ 2 := by
    unfold a X descartesUpperRoot
    nlinarith
  have hYsq : a * (b + d) + b * d = Y ^ 2 := by
    unfold a Y descartesUpperRoot
    nlinarith
  have hZsq : a * (c + d) + c * d = Z ^ 2 := by
    unfold a Z descartesUpperRoot
    nlinarith
  have htX : cpCurvHalfTan a b c = a / X := by
    unfold cpCurvHalfTan
    rw [hXsq, Real.sqrt_sq_eq_abs, abs_of_pos hX]
  have htY : cpCurvHalfTan a b d = a / Y := by
    unfold cpCurvHalfTan
    rw [hYsq, Real.sqrt_sq_eq_abs, abs_of_pos hY]
  have htZ : cpCurvHalfTan a c d = a / Z := by
    unfold cpCurvHalfTan
    rw [hZsq, Real.sqrt_sq_eq_abs, abs_of_pos hZ]
  have hsum : X * Y + X * Z + Y * Z = a ^ 2 := by
    unfold X Y Z a descartesUpperRoot
    nlinarith
  have hxyz : (a / X) * (a / Y) * (a / Z) = a / X + a / Y + a / Z := by
    field_simp
    nlinarith
  have hang := cpArctan_three_eq_pi
    (div_pos ha hX) (div_pos ha hY) (div_pos ha hZ) hxyz
  unfold cpVertexDelta
  rw [htX, htY, htZ, hang]
  ring

private theorem cpVertexDelta_pos_iff {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 < cpVertexDelta a b c d ↔ a < descartesUpperRoot b c d := by
  have hupper : 0 < descartesUpperRoot b c d := by
    unfold descartesUpperRoot
    positivity
  have hzero := cpVertexDelta_at_upper hb hc hd
  constructor
  · intro hdelta
    by_contra hnot
    have hle : descartesUpperRoot b c d ≤ a := le_of_not_gt hnot
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq] at hdelta
      linarith
    · have h1 := cpCurvHalfTan_lt hupper ha hb hc hlt
      have h2 := cpCurvHalfTan_lt hupper ha hb hd hlt
      have h3 := cpCurvHalfTan_lt hupper ha hc hd hlt
      have ha1 := Real.arctan_strictMono h1
      have ha2 := Real.arctan_strictMono h2
      have ha3 := Real.arctan_strictMono h3
      unfold cpVertexDelta at hdelta hzero
      linarith
  · intro hlt
    have h1 := cpCurvHalfTan_lt ha hupper hb hc hlt
    have h2 := cpCurvHalfTan_lt ha hupper hb hd hlt
    have h3 := cpCurvHalfTan_lt ha hupper hc hd hlt
    have ha1 := Real.arctan_strictMono h1
    have ha2 := Real.arctan_strictMono h2
    have ha3 := Real.arctan_strictMono h3
    unfold cpVertexDelta at hzero ⊢
    linarith

private theorem cpVertexDelta_neg_iff {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    cpVertexDelta a b c d < 0 ↔ descartesUpperRoot b c d < a := by
  have hupper : 0 < descartesUpperRoot b c d := by
    unfold descartesUpperRoot
    positivity
  have hzero := cpVertexDelta_at_upper hb hc hd
  constructor
  · intro hdelta
    by_contra hnot
    have hle : a ≤ descartesUpperRoot b c d := le_of_not_gt hnot
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hdelta
      linarith
    · have hpos := (cpVertexDelta_pos_iff ha hb hc hd).2 hlt
      linarith
  · intro hlt
    have h1 := cpCurvHalfTan_lt hupper ha hb hc hlt
    have h2 := cpCurvHalfTan_lt hupper ha hb hd hlt
    have h3 := cpCurvHalfTan_lt hupper ha hc hd hlt
    have ha1 := Real.arctan_strictMono h1
    have ha2 := Real.arctan_strictMono h2
    have ha3 := Real.arctan_strictMono h3
    unfold cpVertexDelta at hzero ⊢
    linarith

private theorem cpVertexDelta_eq_zero_iff {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    cpVertexDelta a b c d = 0 ↔ a = descartesUpperRoot b c d := by
  constructor
  · intro hzero
    rcases lt_trichotomy a (descartesUpperRoot b c d) with hlt | heq | hgt
    · have hpos := (cpVertexDelta_pos_iff ha hb hc hd).2 hlt
      linarith
    · exact heq
    · have hneg := (cpVertexDelta_neg_iff ha hb hc hd).2 hgt
      linarith
  · rintro rfl
    exact cpVertexDelta_at_upper hb hc hd

private noncomputable def descartesLowerRoot (b c d : ℝ) : ℝ :=
  b + c + d - 2 * Real.sqrt (b * c + b * d + c * d)

private def cpLorentzFour (a b c d : ℝ) : ℝ :=
  (a + b + c + d) ^ 2 - 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)

private theorem cpLorentzFour_factor {a b c d : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    cpLorentzFour a b c d =
      -(a - descartesUpperRoot b c d) * (a - descartesLowerRoot b c d) := by
  have hrad : 0 ≤ b * c + b * d + c * d := by positivity
  have hu2 := Real.sq_sqrt hrad
  unfold cpLorentzFour descartesUpperRoot descartesLowerRoot
  nlinarith

private theorem descartesLowerRoot_lt_of_ge {a b c d : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : b ≤ a) (hac : c ≤ a) (had : d ≤ a) :
    descartesLowerRoot b c d < a := by
  let u := Real.sqrt (b * c + b * d + c * d)
  have hrad : 0 < b * c + b * d + c * d := by positivity
  have hu : 0 < u := Real.sqrt_pos.2 hrad
  have hu2 : u ^ 2 = b * c + b * d + c * d := Real.sq_sqrt hrad.le
  rcases le_total c b with hcb | hbc
  · rcases le_total d b with hdb | hbd
    · have hsquares : (c + d) ^ 2 < (2 * u) ^ 2 := by
        nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hcb),
          mul_nonneg hd.le (sub_nonneg.mpr hdb), mul_pos hc hd]
      have hsum : c + d < 2 * u :=
        (sq_lt_sq₀ (by positivity) (by positivity)).mp hsquares
      change b + c + d - 2 * u < a
      linarith
    · have hdc : c ≤ d := le_trans hcb hbd
      have hsquares : (b + c) ^ 2 < (2 * u) ^ 2 := by
        nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hbd),
          mul_nonneg hc.le (sub_nonneg.mpr hdc), mul_pos hb hc]
      have hsum : b + c < 2 * u :=
        (sq_lt_sq₀ (by positivity) (by positivity)).mp hsquares
      change b + c + d - 2 * u < a
      linarith
  · rcases le_total d c with hdc | hcd
    · have hsquares : (b + d) ^ 2 < (2 * u) ^ 2 := by
        nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hbc),
          mul_nonneg hd.le (sub_nonneg.mpr hdc), mul_pos hb hd]
      have hsum : b + d < 2 * u :=
        (sq_lt_sq₀ (by positivity) (by positivity)).mp hsquares
      change b + c + d - 2 * u < a
      linarith
    · have hbd : b ≤ d := le_trans hbc hcd
      have hsquares : (b + c) ^ 2 < (2 * u) ^ 2 := by
        nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hbd),
          mul_nonneg hc.le (sub_nonneg.mpr hcd), mul_pos hb hc]
      have hsum : b + c < 2 * u :=
        (sq_lt_sq₀ (by positivity) (by positivity)).mp hsquares
      change b + c + d - 2 * u < a
      linarith

private theorem cpLorentzFour_pos_iff_delta_of_max {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : b ≤ a) (hac : c ≤ a) (had : d ≤ a) :
    0 < cpLorentzFour a b c d ↔ 0 < cpVertexDelta a b c d := by
  rw [cpVertexDelta_pos_iff ha hb hc hd]
  have hlow := descartesLowerRoot_lt_of_ge hb hc hd hab hac had
  rw [cpLorentzFour_factor hb hc hd]
  constructor
  · intro hL
    by_contra hnot
    have hge : descartesUpperRoot b c d ≤ a := le_of_not_gt hnot
    have hp : 0 ≤ (a - descartesUpperRoot b c d) *
        (a - descartesLowerRoot b c d) :=
      mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr hlow.le)
    linarith
  · intro hlt
    exact mul_pos (neg_pos.mpr (sub_neg.mpr hlt)) (sub_pos.mpr hlow)

private theorem lt_descartesUpperRoot_of_lt_sum {x p q r : ℝ}
    (h : x < p + q + r) : x < descartesUpperRoot p q r := by
  have hsqrt : 0 ≤ Real.sqrt (p * q + p * r + q * r) := Real.sqrt_nonneg _
  unfold descartesUpperRoot
  linarith

private theorem four_cpVertexDelta_pos_iff_lorentz {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (0 < cpVertexDelta a b c d ∧ 0 < cpVertexDelta b a c d ∧
      0 < cpVertexDelta c a b d ∧ 0 < cpVertexDelta d a b c) ↔
      0 < cpLorentzFour a b c d := by
  rcases le_total b a with hba | hab
  · rcases le_total c a with hca | hac
    · rcases le_total d a with hda | had
      · have hmain := cpLorentzFour_pos_iff_delta_of_max ha hb hc hd hba hca hda
        constructor
        · exact fun h ↦ hmain.mpr h.1
        · intro hL
          have hA := hmain.mp hL
          have hB : b < descartesUpperRoot a c d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hC : c < descartesUpperRoot a b d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hD : d < descartesUpperRoot a b c :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          exact ⟨hA, (cpVertexDelta_pos_iff hb ha hc hd).2 hB,
            (cpVertexDelta_pos_iff hc ha hb hd).2 hC,
            (cpVertexDelta_pos_iff hd ha hb hc).2 hD⟩
      · have hmain := cpLorentzFour_pos_iff_delta_of_max hd ha hb hc had
          (le_trans hba had) (le_trans hca had)
        rw [show cpLorentzFour d a b c = cpLorentzFour a b c d by
          unfold cpLorentzFour; ring] at hmain
        constructor
        · exact fun h ↦ hmain.mpr h.2.2.2
        · intro hL
          have hD := hmain.mp hL
          have hA : a < descartesUpperRoot b c d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hB : b < descartesUpperRoot a c d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hC : c < descartesUpperRoot a b d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          exact ⟨(cpVertexDelta_pos_iff ha hb hc hd).2 hA,
            (cpVertexDelta_pos_iff hb ha hc hd).2 hB,
            (cpVertexDelta_pos_iff hc ha hb hd).2 hC, hD⟩

    · rcases le_total d c with hdc | hcd
      · have hmain := cpLorentzFour_pos_iff_delta_of_max hc ha hb hd hac
          (le_trans hba hac) hdc
        rw [show cpLorentzFour c a b d = cpLorentzFour a b c d by
          unfold cpLorentzFour; ring] at hmain
        constructor
        · exact fun h ↦ hmain.mpr h.2.2.1
        · intro hL
          have hC := hmain.mp hL
          have hA : a < descartesUpperRoot b c d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hB : b < descartesUpperRoot a c d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hD : d < descartesUpperRoot a b c :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          exact ⟨(cpVertexDelta_pos_iff ha hb hc hd).2 hA,
            (cpVertexDelta_pos_iff hb ha hc hd).2 hB, hC,
            (cpVertexDelta_pos_iff hd ha hb hc).2 hD⟩
      · have hda : a ≤ d := le_trans hac hcd
        have hdb : b ≤ d := le_trans hba hda
        have hmain := cpLorentzFour_pos_iff_delta_of_max hd ha hb hc hda hdb hcd
        rw [show cpLorentzFour d a b c = cpLorentzFour a b c d by
          unfold cpLorentzFour; ring] at hmain
        constructor
        · exact fun h ↦ hmain.mpr h.2.2.2
        · intro hL
          have hD := hmain.mp hL
          have hA : a < descartesUpperRoot b c d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hB : b < descartesUpperRoot a c d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hC : c < descartesUpperRoot a b d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          exact ⟨(cpVertexDelta_pos_iff ha hb hc hd).2 hA,
            (cpVertexDelta_pos_iff hb ha hc hd).2 hB,
            (cpVertexDelta_pos_iff hc ha hb hd).2 hC, hD⟩
  · rcases le_total c b with hcb | hbc
    · rcases le_total d b with hdb | hbd
      · have hmain := cpLorentzFour_pos_iff_delta_of_max hb ha hc hd hab hcb hdb
        rw [show cpLorentzFour b a c d = cpLorentzFour a b c d by
          unfold cpLorentzFour; ring] at hmain
        constructor
        · exact fun h ↦ hmain.mpr h.2.1
        · intro hL
          have hB := hmain.mp hL
          have hA : a < descartesUpperRoot b c d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hC : c < descartesUpperRoot a b d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hD : d < descartesUpperRoot a b c :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          exact ⟨(cpVertexDelta_pos_iff ha hb hc hd).2 hA, hB,
            (cpVertexDelta_pos_iff hc ha hb hd).2 hC,
            (cpVertexDelta_pos_iff hd ha hb hc).2 hD⟩
      · have hmain := cpLorentzFour_pos_iff_delta_of_max hd ha hb hc
          (le_trans hab hbd) hbd (le_trans hcb hbd)
        rw [show cpLorentzFour d a b c = cpLorentzFour a b c d by
          unfold cpLorentzFour; ring] at hmain
        constructor
        · exact fun h ↦ hmain.mpr h.2.2.2
        · intro hL
          have hD := hmain.mp hL
          have hA : a < descartesUpperRoot b c d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hB : b < descartesUpperRoot a c d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hC : c < descartesUpperRoot a b d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          exact ⟨(cpVertexDelta_pos_iff ha hb hc hd).2 hA,
            (cpVertexDelta_pos_iff hb ha hc hd).2 hB,
            (cpVertexDelta_pos_iff hc ha hb hd).2 hC, hD⟩
    · rcases le_total d c with hdc | hcd
      · have hmain := cpLorentzFour_pos_iff_delta_of_max hc ha hb hd
          (le_trans hab hbc) hbc hdc
        rw [show cpLorentzFour c a b d = cpLorentzFour a b c d by
          unfold cpLorentzFour; ring] at hmain
        constructor
        · exact fun h ↦ hmain.mpr h.2.2.1
        · intro hL
          have hC := hmain.mp hL
          have hA : a < descartesUpperRoot b c d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hB : b < descartesUpperRoot a c d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hD : d < descartesUpperRoot a b c :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          exact ⟨(cpVertexDelta_pos_iff ha hb hc hd).2 hA,
            (cpVertexDelta_pos_iff hb ha hc hd).2 hB, hC,
            (cpVertexDelta_pos_iff hd ha hb hc).2 hD⟩
      · have hmain := cpLorentzFour_pos_iff_delta_of_max hd ha hb hc
          (le_trans (le_trans hab hbc) hcd) (le_trans hbc hcd) hcd
        rw [show cpLorentzFour d a b c = cpLorentzFour a b c d by
          unfold cpLorentzFour; ring] at hmain
        constructor
        · exact fun h ↦ hmain.mpr h.2.2.2
        · intro hL
          have hD := hmain.mp hL
          have hA : a < descartesUpperRoot b c d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hB : b < descartesUpperRoot a c d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          have hC : c < descartesUpperRoot a b d :=
            lt_descartesUpperRoot_of_lt_sum (by linarith)
          exact ⟨(cpVertexDelta_pos_iff ha hb hc hd).2 hA,
            (cpVertexDelta_pos_iff hb ha hc hd).2 hB,
            (cpVertexDelta_pos_iff hc ha hb hd).2 hC, hD⟩

private theorem cpRadiusHalfTan_eq_curv
    {ri rj rk : ℝ} (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) :
    cpRadiusHalfTan ri rj rk =
      cpCurvHalfTan ri⁻¹ rj⁻¹ rk⁻¹ := by
  have hradR : 0 < rj * rk / (ri * (ri + rj + rk)) := by positivity
  have hradC : 0 < ri⁻¹ * (rj⁻¹ + rk⁻¹) + rj⁻¹ * rk⁻¹ := by positivity
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (cpCurvHalfTan_pos
    (inv_pos.mpr hi) (inv_pos.mpr hj) (inv_pos.mpr hk)).le).mp
  rw [Real.sq_sqrt hradR.le]
  unfold cpCurvHalfTan
  rw [div_pow, Real.sq_sqrt hradC.le]
  field_simp
  ring

private theorem tetraCP_corner012_0 (rho : CPMetric tetraNet) :
    cornerAngle tetraNet (cpLength tetraNet rho) (0, 1, 2) 0 =
      Real.arccos (cpFaceCos (rho.1 0) (rho.1 1) (rho.1 2)) := by
  unfold cornerAngle cpFaceCos
  dsimp [Net.faceVertex]
  norm_num [cpLength, tetraNet, Net.adjB, Net.dedges, Fin.ext_iff]

private theorem tetraCP_corner031_0 (rho : CPMetric tetraNet) :
    cornerAngle tetraNet (cpLength tetraNet rho) (0, 3, 1) 0 =
      Real.arccos (cpFaceCos (rho.1 0) (rho.1 1) (rho.1 3)) := by
  unfold cornerAngle cpFaceCos
  dsimp [Net.faceVertex]
  norm_num [cpLength, tetraNet, Net.adjB, Net.dedges, Fin.ext_iff]
  ring

private theorem tetraCP_corner023_0 (rho : CPMetric tetraNet) :
    cornerAngle tetraNet (cpLength tetraNet rho) (0, 2, 3) 0 =
      Real.arccos (cpFaceCos (rho.1 0) (rho.1 2) (rho.1 3)) := by
  unfold cornerAngle cpFaceCos
  dsimp [Net.faceVertex]
  norm_num [cpLength, tetraNet, Net.adjB, Net.dedges, Fin.ext_iff]

private theorem tetraCP_corner012_1 (rho : CPMetric tetraNet) :
    cornerAngle tetraNet (cpLength tetraNet rho) (0, 1, 2) 1 =
      Real.arccos (cpFaceCos (rho.1 1) (rho.1 0) (rho.1 2)) := by
  unfold cornerAngle cpFaceCos
  dsimp [Net.faceVertex]
  norm_num [cpLength, tetraNet, Net.adjB, Net.dedges, Fin.ext_iff]
  ring

private theorem tetraCP_corner031_2 (rho : CPMetric tetraNet) :
    cornerAngle tetraNet (cpLength tetraNet rho) (0, 3, 1) 2 =
      Real.arccos (cpFaceCos (rho.1 1) (rho.1 0) (rho.1 3)) := by
  unfold cornerAngle cpFaceCos
  dsimp [Net.faceVertex]
  norm_num [cpLength, tetraNet, Net.adjB, Net.dedges, Fin.ext_iff]

private theorem tetraCP_corner132_0 (rho : CPMetric tetraNet) :
    cornerAngle tetraNet (cpLength tetraNet rho) (1, 3, 2) 0 =
      Real.arccos (cpFaceCos (rho.1 1) (rho.1 2) (rho.1 3)) := by
  unfold cornerAngle cpFaceCos
  dsimp [Net.faceVertex]
  norm_num [cpLength, tetraNet, Net.adjB, Net.dedges, Fin.ext_iff]
  ring

private theorem tetraCP_corner012_2 (rho : CPMetric tetraNet) :
    cornerAngle tetraNet (cpLength tetraNet rho) (0, 1, 2) 2 =
      Real.arccos (cpFaceCos (rho.1 2) (rho.1 0) (rho.1 1)) := by
  unfold cornerAngle cpFaceCos
  dsimp [Net.faceVertex]
  norm_num [cpLength, tetraNet, Net.adjB, Net.dedges, Fin.ext_iff]

private theorem tetraCP_corner132_2 (rho : CPMetric tetraNet) :
    cornerAngle tetraNet (cpLength tetraNet rho) (1, 3, 2) 2 =
      Real.arccos (cpFaceCos (rho.1 2) (rho.1 1) (rho.1 3)) := by
  unfold cornerAngle cpFaceCos
  dsimp [Net.faceVertex]
  norm_num [cpLength, tetraNet, Net.adjB, Net.dedges, Fin.ext_iff]

private theorem tetraCP_corner023_1 (rho : CPMetric tetraNet) :
    cornerAngle tetraNet (cpLength tetraNet rho) (0, 2, 3) 1 =
      Real.arccos (cpFaceCos (rho.1 2) (rho.1 0) (rho.1 3)) := by
  unfold cornerAngle cpFaceCos
  dsimp [Net.faceVertex]
  norm_num [cpLength, tetraNet, Net.adjB, Net.dedges, Fin.ext_iff]
  ring

private theorem tetraCP_corner031_1 (rho : CPMetric tetraNet) :
    cornerAngle tetraNet (cpLength tetraNet rho) (0, 3, 1) 1 =
      Real.arccos (cpFaceCos (rho.1 3) (rho.1 0) (rho.1 1)) := by
  unfold cornerAngle cpFaceCos
  dsimp [Net.faceVertex]
  norm_num [cpLength, tetraNet, Net.adjB, Net.dedges, Fin.ext_iff]
  ring

private theorem tetraCP_corner132_1 (rho : CPMetric tetraNet) :
    cornerAngle tetraNet (cpLength tetraNet rho) (1, 3, 2) 1 =
      Real.arccos (cpFaceCos (rho.1 3) (rho.1 1) (rho.1 2)) := by
  unfold cornerAngle cpFaceCos
  dsimp [Net.faceVertex]
  norm_num [cpLength, tetraNet, Net.adjB, Net.dedges, Fin.ext_iff]
  ring

private theorem tetraCP_corner023_2 (rho : CPMetric tetraNet) :
    cornerAngle tetraNet (cpLength tetraNet rho) (0, 2, 3) 2 =
      Real.arccos (cpFaceCos (rho.1 3) (rho.1 0) (rho.1 2)) := by
  unfold cornerAngle cpFaceCos
  dsimp [Net.faceVertex]
  norm_num [cpLength, tetraNet, Net.adjB, Net.dedges, Fin.ext_iff]

private theorem tetraCP_totalAngle0 (rho : CPMetric tetraNet) :
    totalAngle tetraNet (cpLength tetraNet rho) 0 =
      cornerAngle tetraNet (cpLength tetraNet rho) (0, 1, 2) 0 +
      cornerAngle tetraNet (cpLength tetraNet rho) (0, 3, 1) 0 +
      cornerAngle tetraNet (cpLength tetraNet rho) (0, 2, 3) 0 := by
  simp only [totalAngle, tetraNet, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_three]
  norm_num [Net.faceVertex, Fin.ext_iff]
  ring

private theorem tetraCP_totalAngle1 (rho : CPMetric tetraNet) :
    totalAngle tetraNet (cpLength tetraNet rho) 1 =
      cornerAngle tetraNet (cpLength tetraNet rho) (0, 1, 2) 1 +
      cornerAngle tetraNet (cpLength tetraNet rho) (0, 3, 1) 2 +
      cornerAngle tetraNet (cpLength tetraNet rho) (1, 3, 2) 0 := by
  simp only [totalAngle, tetraNet, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_three]
  norm_num [Net.faceVertex, Fin.ext_iff]
  ring

private theorem tetraCP_totalAngle2 (rho : CPMetric tetraNet) :
    totalAngle tetraNet (cpLength tetraNet rho) 2 =
      cornerAngle tetraNet (cpLength tetraNet rho) (0, 1, 2) 2 +
      cornerAngle tetraNet (cpLength tetraNet rho) (1, 3, 2) 2 +
      cornerAngle tetraNet (cpLength tetraNet rho) (0, 2, 3) 1 := by
  simp only [totalAngle, tetraNet, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_three]
  norm_num [Net.faceVertex, Fin.ext_iff]
  ring

private theorem tetraCP_totalAngle3 (rho : CPMetric tetraNet) :
    totalAngle tetraNet (cpLength tetraNet rho) 3 =
      cornerAngle tetraNet (cpLength tetraNet rho) (0, 3, 1) 1 +
      cornerAngle tetraNet (cpLength tetraNet rho) (1, 3, 2) 1 +
      cornerAngle tetraNet (cpLength tetraNet rho) (0, 2, 3) 2 := by
  simp only [totalAngle, tetraNet, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Fin.sum_univ_three]
  norm_num [Net.faceVertex, Fin.ext_iff]
  ring

private theorem cpFaceAngle_eq_curv
    {ri rj rk : ℝ} (hi : 0 < ri) (hj : 0 < rj) (hk : 0 < rk) :
    Real.arccos (cpFaceCos ri rj rk) =
      2 * Real.arctan (cpCurvHalfTan ri⁻¹ rj⁻¹ rk⁻¹) := by
  rw [cpFaceAngle_eq_two_arctan hi hj hk,
    cpRadiusHalfTan_eq_curv hi hj hk]

private theorem tetraCP_defect0_eq_delta (rho : CPMetric tetraNet) :
    defect tetraNet (cpLength tetraNet rho) 0 =
      cpVertexDelta (rho.1 0)⁻¹ (rho.1 1)⁻¹ (rho.1 2)⁻¹ (rho.1 3)⁻¹ := by
  unfold defect
  rw [tetraCP_totalAngle0, tetraCP_corner012_0, tetraCP_corner031_0,
    tetraCP_corner023_0]
  rw [cpFaceAngle_eq_curv (rho.2 0) (rho.2 1) (rho.2 2),
    cpFaceAngle_eq_curv (rho.2 0) (rho.2 1) (rho.2 3),
    cpFaceAngle_eq_curv (rho.2 0) (rho.2 2) (rho.2 3)]
  unfold cpVertexDelta
  ring

private theorem tetraCP_defect1_eq_delta (rho : CPMetric tetraNet) :
    defect tetraNet (cpLength tetraNet rho) 1 =
      cpVertexDelta (rho.1 1)⁻¹ (rho.1 0)⁻¹ (rho.1 2)⁻¹ (rho.1 3)⁻¹ := by
  unfold defect
  rw [tetraCP_totalAngle1, tetraCP_corner012_1, tetraCP_corner031_2,
    tetraCP_corner132_0]
  rw [cpFaceAngle_eq_curv (rho.2 1) (rho.2 0) (rho.2 2),
    cpFaceAngle_eq_curv (rho.2 1) (rho.2 0) (rho.2 3),
    cpFaceAngle_eq_curv (rho.2 1) (rho.2 2) (rho.2 3)]
  unfold cpVertexDelta
  ring

private theorem tetraCP_defect2_eq_delta (rho : CPMetric tetraNet) :
    defect tetraNet (cpLength tetraNet rho) 2 =
      cpVertexDelta (rho.1 2)⁻¹ (rho.1 0)⁻¹ (rho.1 1)⁻¹ (rho.1 3)⁻¹ := by
  unfold defect
  rw [tetraCP_totalAngle2, tetraCP_corner012_2, tetraCP_corner132_2,
    tetraCP_corner023_1]
  rw [cpFaceAngle_eq_curv (rho.2 2) (rho.2 0) (rho.2 1),
    cpFaceAngle_eq_curv (rho.2 2) (rho.2 1) (rho.2 3),
    cpFaceAngle_eq_curv (rho.2 2) (rho.2 0) (rho.2 3)]
  unfold cpVertexDelta cpCurvHalfTan
  ring

private theorem tetraCP_defect3_eq_delta (rho : CPMetric tetraNet) :
    defect tetraNet (cpLength tetraNet rho) 3 =
      cpVertexDelta (rho.1 3)⁻¹ (rho.1 0)⁻¹ (rho.1 1)⁻¹ (rho.1 2)⁻¹ := by
  unfold defect
  rw [tetraCP_totalAngle3, tetraCP_corner031_1, tetraCP_corner132_1,
    tetraCP_corner023_2]
  rw [cpFaceAngle_eq_curv (rho.2 3) (rho.2 0) (rho.2 1),
    cpFaceAngle_eq_curv (rho.2 3) (rho.2 1) (rho.2 2),
    cpFaceAngle_eq_curv (rho.2 3) (rho.2 0) (rho.2 2)]
  unfold cpVertexDelta cpCurvHalfTan
  ring

/-- For a tetrahedral additive-radius metric, positive Euclidean defect at
all four vertices is exactly the positive Descartes Lorentz chamber. -/
theorem tetra_cp_defects_pos_iff_lorentz (rho : CPMetric tetraNet) :
    (∀ i, 0 < defect tetraNet (cpLength tetraNet rho) i) ↔
      0 < cpLorentzBracket (fun i ↦ (rho.1 i)⁻¹) := by
  have h0 : 0 < (rho.1 0)⁻¹ := inv_pos.mpr (rho.2 0)
  have h1 : 0 < (rho.1 1)⁻¹ := inv_pos.mpr (rho.2 1)
  have h2 : 0 < (rho.1 2)⁻¹ := inv_pos.mpr (rho.2 2)
  have h3 : 0 < (rho.1 3)⁻¹ := inv_pos.mpr (rho.2 3)
  have hscalar := four_cpVertexDelta_pos_iff_lorentz h0 h1 h2 h3
  have hform : cpLorentzFour (rho.1 0)⁻¹ (rho.1 1)⁻¹
      (rho.1 2)⁻¹ (rho.1 3)⁻¹ =
      cpLorentzBracket (fun i ↦ (rho.1 i)⁻¹) := by
    simp [cpLorentzFour, cpLorentzBracket, Fin.sum_univ_four]
  rw [hform] at hscalar
  constructor
  · intro h
    apply hscalar.mp
    exact ⟨by simpa [tetraCP_defect0_eq_delta] using h 0,
      by simpa [tetraCP_defect1_eq_delta] using h 1,
      by simpa [tetraCP_defect2_eq_delta] using h 2,
      by simpa [tetraCP_defect3_eq_delta] using h 3⟩
  · intro h i
    have hd := hscalar.mpr h
    fin_cases i
    · simpa [tetraCP_defect0_eq_delta] using hd.1
    · simpa [tetraCP_defect1_eq_delta] using hd.2.1
    · simpa [tetraCP_defect2_eq_delta] using hd.2.2.1
    · simpa [tetraCP_defect3_eq_delta] using hd.2.2.2

/-- On tetrahedral CP lengths, the positive-defect chamber is exactly where
the first Euclidean distance obstruction is positive. -/
theorem tetra_cp_defects_pos_iff_cayleyMenger_pos (rho : CPMetric tetraNet) :
    (∀ i, 0 < defect tetraNet (cpLength tetraNet rho) i) ↔
      0 < (cpCayleyMenger rho.1).det := by
  rw [cpCayleyMenger_det_lorentz rho.1 (fun i ↦ ne_of_gt (rho.2 i))]
  have hprod : 0 < ∏ i, rho.1 i := Finset.prod_pos fun i _ ↦ rho.2 i
  have hfactor : 0 < 32 * (∏ i, rho.1 i) ^ 2 := by positivity
  rw [mul_pos_iff_of_pos_left hfactor]
  exact tetra_cp_defects_pos_iff_lorentz rho

/-- Equal unit radii, used as an exact positive-chamber control. -/
def tetraUnitRadii : CPMetric tetraNet :=
  ⟨fun _ ↦ 1, by intro i; norm_num⟩

/-- The asymmetric radius control `(1,7,7,7)`. -/
def tetraOneSevenRadii : CPMetric tetraNet :=
  ⟨fun i ↦ if i = 0 then 1 else 7, by
    intro i
    by_cases h : i = 0 <;> simp [h]⟩

private theorem arccos_half_eq_pi_div_three :
    Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
  apply Real.arccos_eq_of_eq_cos
  · positivity
  · have hpi := Real.pi_pos
    linarith
  · exact Real.cos_pi_div_three.symm

theorem tetraUnit_defect_eq_pi (i : Fin 4) :
    defect tetraNet (cpLength tetraNet tetraUnitRadii) i = Real.pi := by
  fin_cases i
  · change defect tetraNet (cpLength tetraNet tetraUnitRadii) 0 = Real.pi
    unfold defect
    rw [tetraCP_totalAngle0, tetraCP_corner012_0, tetraCP_corner031_0,
      tetraCP_corner023_0]
    norm_num [tetraUnitRadii, cpFaceCos]
    rw [arccos_half_eq_pi_div_three]
    ring
  · change defect tetraNet (cpLength tetraNet tetraUnitRadii) 1 = Real.pi
    unfold defect
    rw [tetraCP_totalAngle1, tetraCP_corner012_1, tetraCP_corner031_2,
      tetraCP_corner132_0]
    norm_num [tetraUnitRadii, cpFaceCos]
    rw [arccos_half_eq_pi_div_three]
    ring
  · change defect tetraNet (cpLength tetraNet tetraUnitRadii) 2 = Real.pi
    unfold defect
    rw [tetraCP_totalAngle2, tetraCP_corner012_2, tetraCP_corner132_2,
      tetraCP_corner023_1]
    norm_num [tetraUnitRadii, cpFaceCos]
    rw [arccos_half_eq_pi_div_three]
    ring
  · change defect tetraNet (cpLength tetraNet tetraUnitRadii) 3 = Real.pi
    unfold defect
    rw [tetraCP_totalAngle3, tetraCP_corner031_1, tetraCP_corner132_1,
      tetraCP_corner023_2]
    norm_num [tetraUnitRadii, cpFaceCos]
    rw [arccos_half_eq_pi_div_three]
    ring

theorem tetraUnit_lorentz :
    cpLorentzBracket (fun i ↦ (tetraUnitRadii.1 i)⁻¹) = 8 := by
  norm_num [tetraUnitRadii, cpLorentzBracket, Fin.sum_univ_four]

theorem tetraOneSeven_lorentz :
    cpLorentzBracket (fun i ↦ (tetraOneSevenRadii.1 i)⁻¹) = -4 / 49 := by
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  simp only [cpLorentzBracket, Fin.sum_univ_four]
  norm_num [tetraOneSevenRadii, h10, h20, h30]

theorem tetraOneSeven_defect_signs :
    defect tetraNet (cpLength tetraNet tetraOneSevenRadii) 0 < 0 ∧
      0 < defect tetraNet (cpLength tetraNet tetraOneSevenRadii) 1 ∧
      0 < defect tetraNet (cpLength tetraNet tetraOneSevenRadii) 2 ∧
      0 < defect tetraNet (cpLength tetraNet tetraOneSevenRadii) 3 := by
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have r0 : tetraOneSevenRadii.1 0 = 1 := by rfl
  have r1 : tetraOneSevenRadii.1 1 = 7 := by simp [tetraOneSevenRadii, h10]
  have r2 : tetraOneSevenRadii.1 2 = 7 := by simp [tetraOneSevenRadii, h20]
  have r3 : tetraOneSevenRadii.1 3 = 7 := by simp [tetraOneSevenRadii, h30]
  have hsqrt : Real.sqrt (3 / 49 : ℝ) < 2 / 7 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2 / 7)]
    norm_num
  have hroot : descartesUpperRoot (1 / 7) (1 / 7) (1 / 7) < 1 := by
    have hrad : (1 / 7 : ℝ) * (1 / 7) + (1 / 7) * (1 / 7) +
        (1 / 7) * (1 / 7) = 3 / 49 := by norm_num
    unfold descartesUpperRoot
    rw [hrad]
    linarith
  have hlarge : cpVertexDelta 1 (1 / 7) (1 / 7) (1 / 7) < 0 :=
    (cpVertexDelta_neg_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2 hroot
  have hsmall (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
      0 < cpVertexDelta (1 / 7) 1 p q := by
    apply (cpVertexDelta_pos_iff (by norm_num) (by norm_num) hp hq).2
    apply lt_descartesUpperRoot_of_lt_sum
    linarith
  rw [tetraCP_defect0_eq_delta, tetraCP_defect1_eq_delta,
    tetraCP_defect2_eq_delta, tetraCP_defect3_eq_delta, r0, r1, r2, r3]
  have hsigns : cpVertexDelta 1 (1 / 7) (1 / 7) (1 / 7) < 0 ∧
      0 < cpVertexDelta (1 / 7) 1 (1 / 7) (1 / 7) ∧
      0 < cpVertexDelta (1 / 7) 1 (1 / 7) (1 / 7) ∧
      0 < cpVertexDelta (1 / 7) 1 (1 / 7) (1 / 7) :=
    ⟨hlarge, hsmall (1 / 7) (1 / 7) (by norm_num) (by norm_num),
      hsmall (1 / 7) (1 / 7) (by norm_num) (by norm_num),
      hsmall (1 / 7) (1 / 7) (by norm_num) (by norm_num)⟩
  simpa only [inv_one, one_div] using hsigns

example : TopologicalSpace (StrictCPMetric twoFaceNet) := inferInstance
example : TopologicalSpace (StrictIntrinsicMetric tetraNet) := inferInstance

#print axioms Packing.IntrinsicMetric.ext_edges
#print axioms Packing.CPMetric.toIntrinsicMetric
#print axioms Packing.cpLength_recover_first
#print axioms Packing.cpLength_recover_second
#print axioms Packing.cpLength_recover_third
#print axioms Packing.control_not_cp
#print axioms Packing.tetraNet_closedOriented
#print axioms Packing.tetraControl_not_cp
#print axioms Packing.cpCayleyMenger_det
#print axioms Packing.cpCayleyMenger_unit_det
#print axioms Packing.cpCayleyMenger_one_seven_det
#print axioms Packing.tetra_cp_defects_pos_iff_lorentz
#print axioms Packing.tetra_cp_defects_pos_iff_cayleyMenger_pos
#print axioms Packing.tetraUnit_defect_eq_pi
#print axioms Packing.tetraUnit_lorentz
#print axioms Packing.tetraOneSeven_lorentz
#print axioms Packing.tetraOneSeven_defect_signs

end Packing
