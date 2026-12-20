import IdealPrime.NonprimeExposedHulls

/-! A homogeneous separating plane gives an exact closed Klein intersection. -/
namespace IdealPrime.Nonprime

open FiniteRadius

theorem klein_hulls_inter_of_homogeneous_separator {N : Net}
    (Z : Fin N.V → Fin 4 → ℝ) (ht : ∀ v, 0 < Z v 3)
    (S U : Finset (Fin N.V)) (L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hS : ∀ v ∈ S, 0 ≤ L (Z v)) (hU : ∀ v ∈ U, L (Z v) ≤ 0)
    (hzero : ∀ v ∈ S, L (Z v) = 0 ↔ v ∈ U) :
    hull Z S ∩ hull Z U = hull Z (S ∩ U) := by
  let J : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun q => ![q 0,q 1,q 2,0]
      map_add' := by intro q r; funext i; fin_cases i <;> simp [Pi.add_apply]
      map_smul' := by intro r q; funext i; fin_cases i <;> simp [Pi.smul_apply] }
  let e : Fin 4 → ℝ := ![0,0,0,1]
  let A := L.comp J
  let b := -L e
  have hnormalize (v : Fin N.V) : Z v = Z v 3 • (J (klein (Z v)) + e) := by
    funext i
    fin_cases i <;> simp [J,e,klein,Pi.smul_apply] <;> field_simp [(ht v).ne']
  have hheight (v : Fin N.V) : L (Z v) = Z v 3 * (A (klein (Z v)) - b) := by
    conv_lhs => rw [hnormalize v]
    simp only [A,b,LinearMap.comp_apply,sub_neg_eq_add,map_smul,map_add,smul_eq_mul]
  refine finite_hulls_inter_of_separator (fun v => klein (Z v)) S U A b ?_ ?_ ?_
  · intro v hv
    have h := hS v hv
    rw [hheight v] at h
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (ht v)).mp h)
  · intro v hv
    have h := hU v hv
    rw [hheight v] at h
    apply sub_nonpos.mp
    by_contra! hh
    exact (not_lt_of_ge h) (mul_pos (ht v) hh)
  · intro v hv
    rw [← hzero v hv,hheight v,mul_eq_zero]
    simp [(ht v).ne',sub_eq_zero]

end IdealPrime.Nonprime
