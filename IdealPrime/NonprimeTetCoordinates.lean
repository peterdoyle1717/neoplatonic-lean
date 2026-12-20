import FixedSep.Nondeg

/-! Coefficient coordinates in a normalized ideal tetrahedron. -/
namespace IdealPrime.Nonprime

open FixedSep

noncomputable def tetrahedronCoordinates (p : Fin 4 → Fin 4 → ℝ) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x i := mink (p i) x - (∑ j, mink (p j) x) / 3
  map_add' x y := by
    funext i
    simp only [Fin.sum_univ_four,mink,Pi.add_apply]
    ring
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Fin.sum_univ_four,mink]
    ring

theorem tetrahedronCoordinates_on_frame (p : Fin 4 → Fin 4 → ℝ)
    (hdiag : ∀ i, mink (p i) (p i) = 0)
    (hoff : ∀ i j, i ≠ j → mink (p i) (p j) = -1) (k : Fin 4) :
    tetrahedronCoordinates p (p k) = Pi.single k 1 := by
  funext i
  change mink (p i) (p k) - (∑ j, mink (p j) (p k)) / 3 = _
  have gram (j : Fin 4) : mink (p j) (p k) = if j = k then 0 else -1 := by
    by_cases h : j = k
    · subst j
      simpa only [if_pos rfl] using hdiag k
    · simpa only [if_neg h] using hoff j k h
  simp only [gram, Fin.sum_univ_four, Pi.single_apply]
  fin_cases i <;> fin_cases k <;> norm_num [Fin.ext_iff]

end IdealPrime.Nonprime
