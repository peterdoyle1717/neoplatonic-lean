import IdealPrime.NonprimeActualContact

/-! Exact separation by height contact in the closed Klein chart. -/
namespace IdealPrime.Nonprime

open FiniteRadius

theorem klein_eq_iff_positive_time_ray {x y : Fin 4 → ℝ} (hx : 0 < x 3) (hy : 0 < y 3) :
    klein x = klein y ↔ x = (x 3/y 3) • y := by
  constructor
  · intro h
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change x 3 = (x 3/y 3)*y 3
      exact (div_mul_cancel₀ _ hy.ne').symm
    · have he := congrFun h i
      change x i.castSucc/x 3 = y i.castSucc/y 3 at he
      change x i.castSucc = (x 3/y 3)*y i.castSucc
      field_simp [hx.ne',hy.ne'] at he
      field_simp [hy.ne']
      linear_combination he
  · intro h
    have hpos := div_pos hx hy
    funext i
    change x i.castSucc/x 3 = y i.castSucc/y 3
    conv_lhs => rw [h]
    change ((x 3/y 3)*y i.castSucc)/((x 3/y 3)*y 3) = y i.castSucc/y 3
    exact mul_div_mul_left _ _ hpos.ne'

theorem ideal_distinct_contacts_separate_klein {N : Net} (R : FixedSep.IdealRealization N)
    {x y q r : Fin 4 → ℝ} (hx : 0 < x 3) (hy : 0 < y 3)
    (hq : q ∈ idealUnitCore R) (hr : r ∈ idealUnitCore R) (hne : q ≠ r)
    (hX : ∀ z ∈ idealUnitCore R, -FixedSep.mink x q ≤ -FixedSep.mink x z ∧
      (-FixedSep.mink x z = -FixedSep.mink x q → z = q))
    (hY : ∀ z ∈ idealUnitCore R, -FixedSep.mink y r ≤ -FixedSep.mink y z) :
    klein x ≠ klein y := by
  intro he
  exact distinct_contacts_exclude_same_ray _ x y q r hq hr hne hX hY
    (x 3/y 3) (div_pos hx hy) ((klein_eq_iff_positive_time_ray hx hy).mp he)

end IdealPrime.Nonprime
