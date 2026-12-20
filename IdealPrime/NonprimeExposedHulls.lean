import FiniteRadius.Statement
import Mathlib.Analysis.Convex.Combination

/-! Exact supported sections and intersections in the closed Klein chart. -/
namespace IdealPrime.Nonprime

open scoped BigOperators

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem lower_on_convexHull (L : E →ₗ[ℝ] ℝ) {s : Set E} {b : ℝ}
    (h : ∀ p ∈ s, b ≤ L p) {x : E} (hx : x ∈ convexHull ℝ s) : b ≤ L x :=
  (convexHull_min h ((convex_Ici b).linear_preimage L)) hx

theorem finite_hull_exposed_section (P : ι → E) (S T : Finset ι) (L : E →ₗ[ℝ] ℝ) (b : ℝ)
    (hTS : T ⊆ S) (hS : ∀ i ∈ S, b ≤ L (P i))
    (hzero : ∀ i ∈ S, L (P i) = b ↔ i ∈ T) :
    convexHull ℝ (P '' (S : Set ι)) ∩ {x | L x = b} = convexHull ℝ (P '' (T : Set ι)) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hplane⟩
    change L x = b at hplane
    obtain ⟨J,hJ,w,z,hw,hw1,hz,hcomb⟩ := mem_convexHull_iff_exists_fintype.mp hx
    letI : Fintype J := hJ
    choose label hlabel hP using hz
    have hzn (j : J) : b ≤ L (z j) := by rw [← hP j]; exact hS _ (hlabel j)
    have hsum : ∑ j, w j * L (z j) = b := by
      simpa only [map_sum,map_smul,smul_eq_mul,hplane] using congrArg L hcomb
    have hzsum : ∑ j, w j * (L (z j) - b) = 0 := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hsum,hw1,one_mul,sub_self]
    have hterm (j : J) : w j * (L (z j)-b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw j) (sub_nonneg.mpr (hzn j)))).mp
        hzsum j (Finset.mem_univ j)
    let A := Finset.univ.filter fun j : J => label j ∈ T
    have hdiscard (j : J) (hj : j ∉ A) : w j = 0 := by
      refine (mul_eq_zero.mp (hterm j)).resolve_right ?_
      intro he
      apply hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hzero _ (hlabel j)).mp
        ((hP j) ▸ sub_eq_zero.mp he)⟩
    have hsumA : ∑ j ∈ A, w j = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hdiscard j hj)
    have hcombA : ∑ j ∈ A, w j • z j = x := by
      rw [← hcomb]
      exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by simp [hdiscard j hj])
    have hm := A.centerMass_mem_convexHull (fun j _ => hw j) (by rw [hsumA]; exact zero_lt_one)
      (fun j hj => show z j ∈ P '' (T : Set ι) from
        ⟨label j,(Finset.mem_filter.mp hj).2,hP j⟩)
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsumA,hcombA] at hm
    exact hm
  · intro x hx
    refine ⟨convexHull_mono (Set.image_mono hTS) hx,?_⟩
    change L x = b
    have heq : ∀ y ∈ P '' (T : Set ι), L y = b := by
      rintro _ ⟨i,hi,rfl⟩
      exact (hzero i (hTS hi)).mpr hi
    have hlo := lower_on_convexHull L (fun y hy => (heq y hy).ge) hx
    have hhi := lower_on_convexHull (-L) (b := -b) (fun y hy => by simp [heq y hy]) hx
    exact le_antisymm (by simpa using hhi) hlo

theorem finite_hulls_inter_of_separator [DecidableEq ι] (P : ι → E) (S U : Finset ι)
    (L : E →ₗ[ℝ] ℝ) (b : ℝ) (hS : ∀ i ∈ S, b ≤ L (P i))
    (hU : ∀ i ∈ U, L (P i) ≤ b) (heq : ∀ i ∈ S, L (P i) = b ↔ i ∈ U) :
    convexHull ℝ (P '' (S : Set ι)) ∩ convexHull ℝ (P '' (U : Set ι)) =
      convexHull ℝ (P '' (↑(S ∩ U) : Set ι)) := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨hxS,hxU⟩
    have hlo := lower_on_convexHull L (by rintro _ ⟨i,hi,rfl⟩; exact hS i hi) hxS
    have hhi := lower_on_convexHull (-L) (b := -b)
      (by rintro _ ⟨i,hi,rfl⟩; simpa using hU i hi) hxU
    have hplane : L x = b := le_antisymm (by simpa using hhi) hlo
    have hs := finite_hull_exposed_section P S (S ∩ U) L b Finset.inter_subset_left hS
      (fun i hi => (heq i hi).trans (by simp [hi]))
    rw [← hs]
    exact ⟨hxS,hplane⟩
  · intro x hx
    exact ⟨convexHull_mono (Set.image_mono (by exact Finset.inter_subset_left)) hx,
      convexHull_mono (Set.image_mono (by exact Finset.inter_subset_right)) hx⟩

end IdealPrime.Nonprime
