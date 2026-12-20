import IdealPrime.Cusp
import Mathlib.Analysis.Convex.Combination

/-! Closed supporting lines and the Klein cusp's planar parallelogram. -/
namespace IdealPrime.Nonprime

open FixedSep.ConvexTurn

private theorem edge_product_nonneg_on_hull (d : ℝ) (p q : ℂ) {S : Set ℂ}
    (hS : ∀ w ∈ S, 0 ≤ d * orient p q w) {z : ℂ} (hz : z ∈ convexHull ℝ S) :
    0 ≤ d * orient p q z := by
  let H := {w : ℂ | 0 ≤ d * orient p q w}
  have hc : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ d * orient p q x at hx
    change 0 ≤ d * orient p q y at hy
    change 0 ≤ d * orient p q (a • x + b • y)
    have h : d * orient p q (a • x + b • y) = a * (d * orient p q x) + b * (d * orient p q y) := by
      simp only [orient,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
        Complex.smul_re,Complex.smul_im,smul_eq_mul]
      linear_combination d * ((q.re-p.re)*p.im-(q.im-p.im)*p.re) * hab
    rw [h]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact convexHull_min hS hc hz

theorem mem_cusp_parallelogram_iff {v u z : ℂ} (hd : orient 0 v u ≠ 0) :
    let d := orient 0 v u
    z ∈ convexHull ℝ ({0,v,v+u,u} : Set ℂ) ↔
      0 ≤ d * orient 0 v z ∧ 0 ≤ d * orient v (v+u) z ∧
      0 ≤ d * orient (v+u) u z ∧ 0 ≤ d * orient u 0 z := by
  intro d
  constructor
  · intro hz
    refine ⟨edge_product_nonneg_on_hull d 0 v ?_ hz,
      edge_product_nonneg_on_hull d v (v+u) ?_ hz,
      edge_product_nonneg_on_hull d (v+u) u ?_ hz,
      edge_product_nonneg_on_hull d u 0 ?_ hz⟩
    all_goals
      intro w hw
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
      rcases hw with hw | hw | hw | hw <;> rw [hw] <;>
        simp [d,orient,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im] <;>
        nlinarith only [sq_nonneg (v.re*u.im-v.im*u.re)]
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    let a := orient 0 z u / d
    let b := orient 0 v z / d
    have hd' : d ≠ 0 := hd
    have hre : z = a • v + b • u := by
      apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,
        Complex.smul_im,smul_eq_mul,a,b]
      all_goals
        field_simp [hd']
        simp [d,orient]; ring
    have hvals :
        d * orient 0 v z = d^2 * b ∧
        d * orient v (v+u) z = d^2 * (1-a) ∧
        d * orient (v+u) u z = d^2 * (1-b) ∧
        d * orient u 0 z = d^2 * a := by
      rw [hre]
      simp only [d,orient,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
        Complex.smul_re,Complex.smul_im,Complex.zero_re,Complex.zero_im,smul_eq_mul,sub_zero]
      exact ⟨by ring,by ring,by ring,by ring⟩
    rw [hvals.1] at h₁
    rw [hvals.2.1] at h₂
    rw [hvals.2.2.1] at h₃
    rw [hvals.2.2.2] at h₄
    have hd₂ : 0 < d^2 := sq_pos_of_ne_zero hd'
    have ha : 0 ≤ a := nonneg_of_mul_nonneg_right h₄ hd₂
    have hb : 0 ≤ b := nonneg_of_mul_nonneg_right h₁ hd₂
    have ha' : 0 ≤ 1-a := nonneg_of_mul_nonneg_right h₂ hd₂
    have hb' : 0 ≤ 1-b := nonneg_of_mul_nonneg_right h₃ hd₂
    let W : Fin 4 → ℝ := ![(1-a)*(1-b),a*(1-b),a*b,(1-a)*b]
    let Z : Fin 4 → ℂ := ![0,v,v+u,u]
    have hm := (convex_convexHull ℝ ({0,v,v+u,u} : Set ℂ)).sum_mem (t := Finset.univ)
      (w := W) (z := Z) (by intro i _; fin_cases i <;> simp [W] <;> positivity)
      (by simp [Fin.sum_univ_four,W]; ring)
      (by intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simp [Z]))
    convert hm using 1
    rw [hre,Fin.sum_univ_four]
    change a • v + b • u = ((1-a)*(1-b)) • (0 : ℂ) + (a*(1-b)) • v +
      (a*b) • (v+u) + ((1-a)*b) • u
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,
      Complex.smul_im,Complex.zero_re,Complex.zero_im,smul_eq_mul] <;> ring

end IdealPrime.Nonprime
