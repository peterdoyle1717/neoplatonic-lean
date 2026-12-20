import Packing.Octahedron.CornerLinks
import Packing.Octahedron.Anchor
import Mathlib

/-!
# The anchor's corner signs: the regular octahedron in the oriented candidate region

At the anchor (`x = 2`, `A = 0`) the common radius has `sinh r = 1/√3`, `cosh r = 2/√3`,
`sinh 2r = 4/3`, `cosh 2r = 5/3`, so the realization built from `anchorLam` has the vectors
`(1/√3)·(±√2 e_i, √5)`.  Every one of the twenty-four corner determinants is an explicit positive
multiple of `√5·√2³/(√3)⁴` (each evaluates to `(3/16)√10`, proved for the first corner); hence the
anchor lies in `physicalOpensO onePairSplit` and in `physicalOpens₃ onePairSplit`, and both regions
are nonempty.  The corner determinants are computed by direct expansion, one lemma per corner.
-/

namespace Packing.Octahedron

open Matrix

noncomputable section

/-- `sinh (radiusOfX 2) = 1/√3`. -/
theorem sinh_radiusOfX_two : Real.sinh (radiusOfX 2) = 1 / Real.sqrt 3 := by
  have hr : 0 < radiusOfX 2 := radiusOfX_pos (by norm_num)
  have hs : Real.sinh (radiusOfX 2) ^ 2 = 1 / 3 := by
    have h := sinh_sq_eq_inv_coth hr
    rw [h, coth_radiusOfX (by norm_num : (1:ℝ) < 2)]; norm_num
  have hpos : 0 < Real.sinh (radiusOfX 2) := sinh_pos_of_pos hr
  have h3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact (pow_left_inj₀ hpos.le (by positivity) two_ne_zero).mp (hs.trans h3.symm)

theorem cosh_radiusOfX_two : Real.cosh (radiusOfX 2) = 2 / Real.sqrt 3 := by
  have hr : 0 < radiusOfX 2 := radiusOfX_pos (by norm_num)
  have h := coth_radiusOfX (by norm_num : (1:ℝ) < 2)
  have hs := sinh_radiusOfX_two
  have hne : Real.sinh (radiusOfX 2) ≠ 0 := (sinh_pos_of_pos hr).ne'
  field_simp at h
  rw [hs] at h
  rw [h]; ring


theorem cosh_two_radiusOfX_two : Real.cosh (2 * radiusOfX 2) = 5 / 3 := by
  rw [Real.cosh_two_mul, cosh_radiusOfX_two, sinh_radiusOfX_two, div_pow, div_pow,
    Real.sq_sqrt (by norm_num)]; norm_num

theorem sinh_two_radiusOfX_two : Real.sinh (2 * radiusOfX 2) = 4 / 3 := by
  rw [Real.sinh_two_mul, sinh_radiusOfX_two, cosh_radiusOfX_two]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- The anchor realization's vectors: `(±√2 e_i, √5) / √3`. -/
theorem anchor_X (v : OctVertex) (a : Fin 4) :
    (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt).X v a =
      (1 / Real.sqrt 3) * anchorLam a v := by
  show Real.sinh (radiusOfX (anchorX v)) * anchorLam a v = _
  rw [show anchorX v = 2 from rfl, sinh_radiusOfX_two]

theorem octVertex_cases (v : OctVertex) :
    v = OctVertex.A 0 ∨ v = OctVertex.B 0 ∨ v = OctVertex.A 1 ∨ v = OctVertex.B 1 ∨
      v = OctVertex.A 2 ∨ v = OctVertex.B 2 := by
  revert v; decide

theorem fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  revert j; decide

/-- The anchor realization (the columns `(1/√3)·anchorLam`), as a function. -/
theorem anchor_X_eq : (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt).X =
    fun v a => (1 / Real.sqrt 3) * anchorLam a v :=
  funext fun v => funext fun a => anchor_X v a

theorem anchor_radius (v : OctVertex) : radiusOfX (anchorX v) = radiusOfX 2 := rfl

theorem anchor_corner_A0_0 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 0) 0 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_A,
    octLink_B0, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_A0_1 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 0) 1 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_A,
    octLink_B0, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_A0_2 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 0) 2 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_A,
    octLink_B0, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_A0_3 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 0) 3 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_A,
    octLink_B0, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_positiveCorners_A0 :
    PositiveCorners (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 0) := by
  intro j
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  exacts [anchor_corner_A0_0, anchor_corner_A0_1, anchor_corner_A0_2, anchor_corner_A0_3]

theorem anchor_corner_B0_0 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.B 0) 0 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_B,
    octLink_A0, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_B0_1 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.B 0) 1 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_B,
    octLink_A0, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_B0_2 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.B 0) 2 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_B,
    octLink_A0, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_B0_3 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.B 0) 3 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_B,
    octLink_A0, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_positiveCorners_B0 :
    PositiveCorners (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.B 0) := by
  intro j
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  exacts [anchor_corner_B0_0, anchor_corner_B0_1, anchor_corner_B0_2, anchor_corner_B0_3]

theorem anchor_corner_A1_0 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 1) 0 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_A,
    octLink_B1, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_A1_1 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 1) 1 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_A,
    octLink_B1, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_A1_2 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 1) 2 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_A,
    octLink_B1, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_A1_3 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 1) 3 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_A,
    octLink_B1, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_positiveCorners_A1 :
    PositiveCorners (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 1) := by
  intro j
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  exacts [anchor_corner_A1_0, anchor_corner_A1_1, anchor_corner_A1_2, anchor_corner_A1_3]

theorem anchor_corner_B1_0 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.B 1) 0 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_B,
    octLink_A1, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_B1_1 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.B 1) 1 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_B,
    octLink_A1, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_B1_2 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.B 1) 2 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_B,
    octLink_A1, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_B1_3 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.B 1) 3 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_B,
    octLink_A1, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_positiveCorners_B1 :
    PositiveCorners (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.B 1) := by
  intro j
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  exacts [anchor_corner_B1_0, anchor_corner_B1_1, anchor_corner_B1_2, anchor_corner_B1_3]

theorem anchor_corner_A2_0 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 2) 0 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_A,
    octLink_B2, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_A2_1 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 2) 1 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_A,
    octLink_B2, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_A2_2 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 2) 2 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_A,
    octLink_B2, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_A2_3 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 2) 3 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_A,
    octLink_B2, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_positiveCorners_A2 :
    PositiveCorners (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 2) := by
  intro j
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  exacts [anchor_corner_A2_0, anchor_corner_A2_1, anchor_corner_A2_2, anchor_corner_A2_3]

theorem anchor_corner_B2_0 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.B 2) 0 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_B,
    octLink_A2, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_B2_1 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.B 2) 1 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_B,
    octLink_A2, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_B2_2 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.B 2) 2 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_B,
    octLink_A2, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_corner_B2_3 :
    0 < cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.B 2) 3 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius, OctVertex.opposite_B,
    octLink_A2, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  rw [← sub_pos]
  ring_nf
  positivity

theorem anchor_positiveCorners_B2 :
    PositiveCorners (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.B 2) := by
  intro j
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  exacts [anchor_corner_B2_0, anchor_corner_B2_1, anchor_corner_B2_2, anchor_corner_B2_3]

/-- Every corner determinant at the anchor is positive. -/
theorem anchor_positiveCorners (v₀ : OctVertex) :
    PositiveCorners (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) v₀ := by
  rcases octVertex_cases v₀ with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [anchor_positiveCorners_A0, anchor_positiveCorners_B0, anchor_positiveCorners_A1,
    anchor_positiveCorners_B1, anchor_positiveCorners_A2, anchor_positiveCorners_B2]

/-- The first corner determinant's exact value `(3/16)√10`. -/
theorem anchor_cornerDet_A0_0 :
    cornerDet (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) (OctVertex.A 0) 0 =
      3 / 16 * Real.sqrt 10 := by
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  simp only [cornerDet, cornerDetRaw, linkDirRaw, tangentDirRaw, anchor_X_eq, anchor_radius,
    OctVertex.opposite_A, octLink_B0, ← two_mul, cosh_two_radiusOfX_two, sinh_two_radiusOfX_two]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, anchorLam, OctVertex.A,
    OctVertex.B]
  norm_num
  have h34 : (Real.sqrt 3)⁻¹ ^ 4 = 1 / 9 := by
    rw [inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  have h23 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num)]
  have h10 : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [h10]
  ring_nf
  rw [h34, h23]
  ring

/-- The anchor has one common corner sign. -/
theorem anchor_commonCornerSign :
    CommonCornerSign (Realization.ofLorentzGram anchorLorentzGram anchor_one_lt) :=
  commonCornerSign_of_positive anchor_positiveCorners

/-- The anchor lies in the oriented candidate region of the one-pair split. -/
theorem anchor_mem_physicalSetO : ((anchorX, anchorA) : JointParams) ∈ physicalSetO onePairSplit :=
  ⟨⟨anchor_detP_ne, by rw [anchor_detGaleM]; norm_num⟩, anchor_strictVGP, anchor_faces,
    ⟨anchorLorentzGram, anchor_one_lt, anchor_upperSheet, anchor_positiveCorners⟩⟩

theorem anchor_mem_physicalOpensO :
    (⟨((anchorX, anchorA) : JointParams), anchor_schurVec⟩ : schurZeroLocus onePairSplit) ∈
      physicalOpensO onePairSplit :=
  anchor_mem_physicalSetO

theorem anchor_mem_physicalOpens₃ :
    (⟨((anchorX, anchorA) : JointParams), anchor_schurVec⟩ : schurZeroLocus onePairSplit) ∈
      physicalOpens₃ onePairSplit :=
  physicalOpensO_le_physicalOpens₃ onePairSplit anchor_mem_physicalOpensO

theorem physicalOpensO_onePairSplit_nonempty :
    ((physicalOpensO onePairSplit : Set (schurZeroLocus onePairSplit))).Nonempty :=
  ⟨_, anchor_mem_physicalOpensO⟩

theorem nonempty_physicalOpensO_onePairSplit : Nonempty (physicalOpensO onePairSplit) :=
  ⟨⟨_, anchor_mem_physicalOpensO⟩⟩

theorem physicalOpens₃_onePairSplit_nonempty :
    ((physicalOpens₃ onePairSplit : Set (schurZeroLocus onePairSplit))).Nonempty :=
  ⟨_, anchor_mem_physicalOpens₃⟩

end

end Packing.Octahedron
