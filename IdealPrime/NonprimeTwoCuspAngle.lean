import IdealPrime.NonprimeActualCuspHull

/-! The actual two-cusp bound at an edge with degree-four endpoints. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FixedSep.ConvexTurn
open scoped ComplexConjugate

private theorem inv_conj_of_unit {z : ℂ} (hz : ‖z‖ = 1) : IdealPrime.inv (conj z) = conj z := by
  rw [IdealPrime.inv_eq_mul,Complex.norm_conj,hz]
  norm_num

theorem ideal_degree_four_edge_wedge {N : Net} (hN : N.ClosedOriented) (R : IdealRealization N)
    (hR : FixedSep.StrictlyConvex R) {a b c u : Fin N.V} {e₁ e₂ : Fin 4 → ℝ}
    (hF : CuspFrame (R.vec b) (R.vec a) e₁ e₂)
    (hLa : N.linkCycleB a = true) (hLb : N.linkCycleB b = true)
    (ha : N.deg a = 4) (hb : N.deg b = 4)
    (hac : (a,c) ∈ N.linkArcs b) (hua : (u,a) ∈ N.linkArcs b) :
    let v := chart (R.vec b) e₁ e₂ (R.vec c)
    let w := chart (R.vec b) e₁ e₂ (R.vec u)
    ‖conj v*w‖ = 1 ∧ 0 < (conj v*w).im ∧ -(1/2 : ℝ) ≤ (conj v*w).re := by
  intro v w
  obtain ⟨d,hcd⟩ := exists_linkArcs_of_end hN hac
  obtain ⟨u',hdu'⟩ := exists_linkArcs_of_end hN hcd
  have hau' := (degree_four_link_close hN hLb hb hac hcd hdu').1
  have hdu : (d,u) ∈ N.linkArcs b := (linkArcs_end_unique hN hau' hua) ▸ hdu'
  obtain ⟨_,hv,hw,_,horient,hB⟩ := ideal_degree_four_cusp_hull hN R hR hF hLb hb hac hcd hdu
  change ‖v‖ = 1 at hv
  change ‖w‖ = 1 at hw
  change 0 < orient 0 v w at horient
  have hcb : (c,b) ∈ N.linkArcs a := (mem_linkArcs_rotate hN).mp hac
  have hab : (a,b) ∈ N.linkArcs u := (mem_linkArcs_rotate hN).mp hua
  have hbu : (b,u) ∈ N.linkArcs a := (mem_linkArcs_rotate hN).mp hab
  obtain ⟨x,hux⟩ := exists_linkArcs_of_end hN hbu
  obtain ⟨_,hl⟩ := degree_four_link_close hN hLa ha hcb hbu hux
  have hxb : x ≠ b := by simp at hl; tauto
  have hxa := (ne_of_mem_linkArcs hN hux).2.2
  have hFA : CuspFrame (R.vec a) (R.vec b) e₁ (-e₂) := by
    simpa only [one_smul,inv_one] using hF.swap (q := 1) (by norm_num)
  let W y := chart (R.vec a) e₁ (-e₂) (R.vec y)
  have hX' : W x = W u + W c := by
    have hxc : (x,c) ∈ N.linkArcs a := (degree_four_link_close hN hLa ha hcb hbu hux).1
    exact (ideal_degree_four_cusp_hull hN R hR hFA hLa ha hbu hux hxc).2.2.2.1
  have htpos {y z : Fin N.V} (hn : z ≠ y) : 0 < ht (R.vec y) (R.vec z) := by
    simpa only [ht,aV,mink_comm] using aV_pos hN hR hn
  have v0 : v ≠ 0 := by intro e; rw [e,norm_zero] at hv; norm_num at hv
  have w0 : w ≠ 0 := by intro e; rw [e,norm_zero] at hw; norm_num at hw
  have WC : W c = conj v := by
    have he := hF.chart_swap (q := 1) (by norm_num) (R.null c)
      (htpos (ne_of_mem_linkArcs hN hac).2.2).ne' v0
    have he' : W c = IdealPrime.inv (conj v) := by
      simpa only [one_smul,Complex.ofReal_one,div_one] using he
    exact he'.trans (inv_conj_of_unit hv)
  have WU : W u = conj w := by
    have he := hF.chart_swap (q := 1) (by norm_num) (R.null u)
      (htpos (ne_of_mem_linkArcs hN hua).1.symm).ne' w0
    have he' : W u = IdealPrime.inv (conj w) := by
      simpa only [one_smul,Complex.ofReal_one,div_one] using he
    exact he'.trans (inv_conj_of_unit hw)
  have hWX : W x = conj (v+w) := by rw [hX',WU,WC,map_add,add_comm]
  have hIm : 0 < (conj v * w).im := by
    have he : (conj v*w).im = orient 0 v w := by
      simp [orient,Complex.mul_im]
      ring
    rw [he]
    exact horient
  have hsum : v+w ≠ 0 := by
    intro he
    have huw : w = -v := by rw [eq_neg_iff_add_eq_zero,add_comm]; exact he
    rw [huw] at hIm
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im] at hIm
    nlinarith
  have hWX0 : W x ≠ 0 := by
    rw [hWX]
    exact fun he => hsum (by simpa using congrArg (starRingEnd ℂ) he)
  have hBack : chart (R.vec b) e₁ e₂ (R.vec x) = IdealPrime.inv (v+w) := by
    have he := hFA.chart_swap (q := 1) (by norm_num) (R.null x) (htpos hxa).ne' hWX0
    change chart ((1 : ℝ) • R.vec b) e₁ (-(-e₂)) (R.vec x) =
      IdealPrime.inv (conj (W x)) / ((1 : ℝ) : ℂ) at he
    simpa only [one_smul,neg_neg,Complex.ofReal_one,div_one,hWX,Complex.conj_conj] using he
  have hx := hB x hxb
  change chart (R.vec b) e₁ e₂ (R.vec x) ∈ convexHull ℝ ({0,v,v+w,w} : Set ℂ) at hx
  rw [hBack] at hx
  have hx' : IdealPrime.inv (v+w) ∈ convexHull ℝ ({0,v,w,v+w} : Set ℂ) := by
    have hset : ({0,v,w,v+w} : Set ℂ) = {0,v,v+w,w} := by
      ext z
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    rw [hset]
    exact hx
  have hnorm := norm_sum_ge_one_of_reciprocal_mem_hull hv hw hsum hx' (IdealPrime.norm_inv_pt hsum)
  have hsq : ‖v+w‖^2 = 2+2*(conj v*w).re := by
    have hv2 := congrArg (fun x : ℝ => x^2) hv
    have hw2 := congrArg (fun x : ℝ => x^2) hw
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.conj_re,Complex.conj_im,one_pow] at hv2 hw2 ⊢
    linear_combination hv2+hw2
  refine ⟨by rw [norm_mul,Complex.norm_conj,hv,hw,mul_one],hIm,?_⟩
  nlinarith only [hsq,mul_nonneg (sub_nonneg.mpr hnorm) (by positivity : 0 ≤ ‖v+w‖+1)]

end IdealPrime.Nonprime
