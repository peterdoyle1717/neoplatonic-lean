import IdealPrime.NonprimeApex

/-! The five short tetrahedral paths and the advance of a helical path.
Coordinates in this module are coefficients in the first tetrahedron's basis. -/
namespace IdealPrime.Nonprime

open Matrix Polynomial

private def p0 : Fin 4 → ℤ := ![1,0,0,0]
private def p1 : Fin 4 → ℤ := ![0,1,0,0]
private def p2 : Fin 4 → ℤ := ![0,0,1,0]
private def p3 : Fin 4 → ℤ := ![0,0,0,1]
private def p4 : Fin 4 → ℤ := p1 + p2 + p3 - p0
private def p5 : Fin 4 → ℤ := p2 + p3 + p4 - p1

/-- Rows in drop order 0, 01, 012, 013, 014. Columns follow the surviving labels. -/
def shortLastCell : Fin 5 → Fin 4 → Fin 4 → ℤ :=
  ![![p1,p2,p3,p4],
    ![p2,p3,p4,p5],
    ![p3,p4,p5,p3+p4+p5-p2],
    ![p2,p4,p5,p2+p4+p5-p3],
    ![p2,p3,p5,p2+p3+p5-p4]]

/-- Labels of the last-cell vertices in the paper's five rows. -/
def shortLastLabels : Fin 5 → Fin 4 → Fin 7 :=
  ![![1,2,3,4], ![2,3,4,5], ![3,4,5,6], ![2,4,5,6], ![2,3,5,6]]

/-- Linear forms in the original tetrahedron's coefficient basis. -/
def shortSeparator : Fin 5 → Fin 4 → ℤ :=
  ![![1,0,0,0], ![2,1,0,0], ![3,1,1,0], ![3,1,0,1], ![1,1,0,0]]

theorem short_last_values :
    ∀ r j, dotProduct (shortSeparator r) (shortLastCell r j) =
      (![![0,0,0,-1], ![0,0,-1,-2], ![0,-1,-1,-3], ![0,-1,-1,-3], ![0,0,-1,-1]] :
        Fin 5 → Fin 4 → ℤ) r j := by decide

theorem short_first_signs :
    ∀ (r : Fin 5) (i : Fin 4), 0 ≤ shortSeparator r i ∧
      (shortSeparator r i = 0 ↔ ∃ j : Fin 4, (shortLastLabels r j : ℕ) = (i : ℕ)) := by decide

theorem short_last_signs :
    ∀ (r : Fin 5) (j : Fin 4), dotProduct (shortSeparator r) (shortLastCell r j) ≤ 0 ∧
      (dotProduct (shortSeparator r) (shortLastCell r j) = 0 ↔ (shortLastLabels r j : ℕ) < 4) := by
  decide

theorem short_shared_column :
    ∀ (r : Fin 5) (j : Fin 4) (i k : Fin 4),
      (shortLastLabels r j : ℕ) = (i : ℕ) →
      shortLastCell r j k = (![p0,p1,p2,p3] : Fin 4 → Fin 4 → ℤ) i k := by decide

/-- Gram matrix of the initial regular decorated ideal tetrahedron. -/
def tetGram : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,-1,-1,-1; -1,0,-1,-1; -1,-1,0,-1; -1,-1,-1,0]

theorem short_last_gram :
    ∀ (r : Fin 5) (i j : Fin 4),
      dotProduct (shortLastCell r i) (tetGram *ᵥ shortLastCell r j) = tetGram i j := by decide

/-- Column action advancing the four consecutive lifts by one. -/
def tetAdvance : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,0,0,-1; 1,0,0,1; 0,1,0,1; 0,0,1,1]

theorem tetAdvance_gram : tetAdvanceᵀ * tetGram * tetAdvance = tetGram := by decide

theorem tetAdvance_charpoly :
    tetAdvance.charpoly = X^4-X^3-X^2-X+1 := by
  have h : tetAdvance.charmatrix =
      (!![X,0,0,1; -1,X,0,-1; 0,-1,X,-1; 0,0,-1,X-1] :
        Matrix (Fin 4) (Fin 4) ℤ[X]) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.charmatrix_apply,tetAdvance,Matrix.diagonal_apply]
  rw [Matrix.charpoly,h,Matrix.det_succ_row_zero]
  have hlast0 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  have hlast1 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
  have hlast2 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    hlast0, hlast1, hlast2]
  norm_num [Fin.succAbove, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  ring

end IdealPrime.Nonprime
