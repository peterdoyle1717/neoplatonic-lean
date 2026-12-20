import FiniteRadius.Statement
import Mathlib.Analysis.Convex.Combination

/-! Positive homogeneous combinations describe closed Klein hulls. -/
namespace IdealPrime.Nonprime

open FiniteRadius

theorem klein_mem_hull_iff_nonneg_sum
    {ι : Type*} [Fintype ι] (p : ι → Fin 4 → ℝ) (hp : ∀ i, 0 < p i 3)
    (x : Fin 4 → ℝ) (hx : 0 < x 3) :
    klein x ∈ convexHull ℝ (Set.range (klein ∘ p)) ↔
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • p i := by
  classical
  constructor
  · intro hm
    rw [convexHull_range_eq_exists_affineCombination] at hm
    obtain ⟨s,w₀,hw₀,h₀sum,h₀comb⟩ := hm
    rw [Finset.affineCombination_eq_linear_combination _ _ _ h₀sum] at h₀comb
    let w : ι → ℝ := fun i => if i ∈ s then w₀ i else 0
    have hw (i : ι) : 0 ≤ w i := by
      by_cases hi : i ∈ s
      · simpa [w,hi] using hw₀ i hi
      · simp [w,hi]
    have hwsum : ∑ i, w i = 1 := by
      calc
        ∑ i, w i = ∑ i ∈ s, w i :=
          (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [w,hi])).symm
        _ = ∑ i ∈ s, w₀ i := Finset.sum_congr rfl (fun i hi => by simp [w,hi])
        _ = 1 := h₀sum
    have hwcomb : ∑ i, w i • klein (p i) = klein x := by
      calc
        ∑ i, w i • klein (p i) = ∑ i ∈ s, w i • klein (p i) :=
          (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [w,hi])).symm
        _ = ∑ i ∈ s, w₀ i • klein (p i) := Finset.sum_congr rfl (fun i hi => by simp [w,hi])
        _ = klein x := h₀comb
    let c : ι → ℝ := fun i => x 3 * w i / p i 3
    refine ⟨c,fun i => div_nonneg (mul_nonneg hx.le (hw i)) (hp i).le,?_⟩
    have eval (j : Fin 4) : (∑ i, c i • p i) j = x 3 * ∑ i, w i * (p i j / p i 3) := by
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,c]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    have htime : (∑ i, c i • p i) 3 = x 3 := by
      simpa [hwsum,show ∀ i, p i 3 ≠ 0 from fun i => (hp i).ne'] using eval 3
    have hspace (j : Fin 3) : (∑ i, c i • p i) j.castSucc = x j.castSucc := by
      have he : (∑ i, w i * (p i j.castSucc / p i 3)) = x j.castSucc / x 3 := by
        simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,klein] using congrFun hwcomb j
      rw [eval,he]
      field_simp
    funext j
    fin_cases j
    · exact (hspace 0).symm
    · exact (hspace 1).symm
    · exact (hspace 2).symm
    · exact htime.symm
  · rintro ⟨c,hc,he⟩
    let w : ι → ℝ := fun i => c i * p i 3 / x 3
    have hw (i : ι) : 0 ≤ w i := div_nonneg (mul_nonneg (hc i) (hp i).le) hx.le
    have hsum (j : Fin 4) : ∑ i, c i * p i j = x j := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (congrFun he j).symm
    have hw1 : ∑ i, w i = 1 := by rw [show (∑ i, w i) = ∑ i, c i*p i 3/x 3 from rfl,
      ← Finset.sum_div,hsum,div_self hx.ne']
    have hmem (i : ι) : (klein ∘ p) i ∈ Set.range (klein ∘ p) := Set.mem_range_self i
    refine mem_convexHull_of_exists_fintype w (klein ∘ p) hw hw1 hmem ?_
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,klein,w]
    calc
      ∑ i, c i * p i 3 / x 3 * (p i j.castSucc / p i 3) =
          ∑ i, (c i * p i j.castSucc) / x 3 := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            field_simp [(hp i).ne']
      _ = _ := by rw [← Finset.sum_div,hsum]

end IdealPrime.Nonprime
