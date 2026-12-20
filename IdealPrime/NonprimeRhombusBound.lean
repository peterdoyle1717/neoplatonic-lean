import IdealPrime.Informal.TwoViews
import Mathlib.Analysis.Convex.Combination

/-! The planar part of the degree-four cusp argument. -/
namespace IdealPrime.Nonprime

open Complex
open scoped ComplexConjugate

theorem unit_quadrilateral_opposite {v u z : ℂ} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1)
    (hvu : v ≠ u) (hz : z ≠ 0) (hzv : ‖z-v‖ = 1) (hzu : ‖z-u‖ = 1) :
    z = v + u := by
  have hunit {w : ℂ} (hw : ‖w‖ = 1) : w * conj w = 1 := by
    rw [Complex.mul_conj',hw]
    norm_num
  have hcross {w : ℂ} (hw : ‖w‖ = 1) (hzw : ‖z-w‖ = 1) :
      z * conj w + conj z * w = z * conj z := by
    have h := hunit hzw
    rw [map_sub] at h
    linear_combination -h + hunit hw
  have h₁ := hcross hv hzv
  have h₂ := hcross hu hzu
  have hv' := hunit hv
  have hu' := hunit hu
  have hfactor : (v-u) * (v*u*conj z-z) = 0 := by
    linear_combination (v*u)*h₁ - (v*u)*h₂ - (z*u)*hv' + (z*v)*hu'
  have hc : v*u*conj z = z := sub_eq_zero.mp
    ((mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hvu))
  have hlast : z * (v+u-z) = 0 := by
    linear_combination (v*u)*h₁ - (z*u)*hv' - (v-z)*hc
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hlast).resolve_left hz)).symm

theorem norm_sum_ge_one_of_reciprocal_mem_hull {v u x : ℂ}
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (hne : v+u ≠ 0)
    (hx : x ∈ convexHull ℝ ({0,v,u,v+u} : Set ℂ)) (hnorm : ‖x‖ = 1/‖v+u‖) :
    1 ≤ ‖v+u‖ := by
  by_contra! hlt
  have hs : ({0,v,u,v+u} : Set ℂ) ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp
    · exact hv.le
    · exact hu.le
    · exact hlt.le
  have hh := mem_closedBall_zero_iff.mp
    ((convexHull_min hs (convex_closedBall (0 : ℂ) 1)) hx)
  rw [hnorm,div_le_iff₀ (norm_pos_iff.mpr hne),one_mul] at hh
  exact (not_le.mpr hlt) hh

theorem norm_sum_ge_one_of_inverted_mem_hull {v u : ℂ}
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (hne : v+u ≠ 0)
    (hx : IdealPrime.inv (conj (v+u)) ∈ convexHull ℝ ({0,v,u,v+u} : Set ℂ)) :
    1 ≤ ‖v+u‖ := by
  have hn : conj (v+u) ≠ 0 := fun h => hne (by simpa using congrArg (starRingEnd ℂ) h)
  apply norm_sum_ge_one_of_reciprocal_mem_hull hv hu hne hx
  rw [IdealPrime.norm_inv_pt hn,Complex.norm_conj]

end IdealPrime.Nonprime
