import IdealPrime.NonprimeCuspParallelogram
import IdealPrime.NonprimeFourLink
import IdealPrime.NonprimeRhombusBound
import FixedSep.Nondeg

/-! The actual ideal vertices project into the degree-four cusp's rhombus. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FixedSep.Tests FixedSep.ConvexTurn

private theorem cycle_det4 (a b c x : Fin 4 → ℝ) : det4 b c a x = det4 a b c x := by
  simp only [det4_eq]
  ring

private theorem cusp_arc_det_pos {N : Net} (hN : N.ClosedOriented) (R : IdealRealization N)
    (hR : FixedSep.StrictlyConvex R) {b j k x : Fin N.V} (hjk : (j,k) ∈ N.linkArcs b)
    (hx : x ≠ b) (hj : x ≠ j) (hk : x ≠ k) : 0 < det4 (R.vec b) (R.vec j) (R.vec k) (R.vec x) := by
  rcases (mem_linkArcs_iff hN).mp hjk with hf | hf | hf
  · exact hR _ hf x ⟨hx,hj,hk⟩
  · have hp := hR _ hf x ⟨hk,hx,hj⟩
    change 0 < det4 (R.vec k) (R.vec b) (R.vec j) (R.vec x) at hp
    rw [← cycle_det4 (R.vec b) (R.vec j) (R.vec k) (R.vec x),
      ← cycle_det4 (R.vec j) (R.vec k) (R.vec b) (R.vec x)]
    exact hp
  · have hp := hR _ hf x ⟨hj,hk,hx⟩
    change 0 < det4 (R.vec j) (R.vec k) (R.vec b) (R.vec x) at hp
    rwa [cycle_det4] at hp

private theorem cusp_arc_det_nonneg {N : Net} (hN : N.ClosedOriented) (R : IdealRealization N)
    (hR : FixedSep.StrictlyConvex R) {b j k x : Fin N.V} (hjk : (j,k) ∈ N.linkArcs b)
    (hx : x ≠ b) : 0 ≤ det4 (R.vec b) (R.vec j) (R.vec k) (R.vec x) := by
  by_cases hj : x = j
  · subst x
    exact (Matrix.det_zero_of_row_eq (i := (3 : Fin 4)) (j := 1) (by decide) rfl).ge
  by_cases hk : x = k
  · subst x
    exact (Matrix.det_zero_of_row_eq (i := (3 : Fin 4)) (j := 2) (by decide) rfl).ge
  exact (cusp_arc_det_pos hN R hR hjk hx hj hk).le

theorem ideal_degree_four_cusp_hull {N : Net} (hN : N.ClosedOriented) (R : IdealRealization N)
    (hR : FixedSep.StrictlyConvex R) {b a c d u : Fin N.V} {e₁ e₂ : Fin 4 → ℝ}
    (hF : CuspFrame (R.vec b) (R.vec a) e₁ e₂) (hL : N.linkCycleB b = true)
    (hdeg : N.deg b = 4) (hac : (a,c) ∈ N.linkArcs b) (hcd : (c,d) ∈ N.linkArcs b)
    (hdu : (d,u) ∈ N.linkArcs b) :
    let Z x := chart (R.vec b) e₁ e₂ (R.vec x)
    Z a = 0 ∧ ‖Z c‖ = 1 ∧ ‖Z u‖ = 1 ∧ Z d = Z c + Z u ∧ orient 0 (Z c) (Z u) > 0 ∧
    ∀ x, x ≠ b → Z x ∈ convexHull ℝ ({0,Z c,Z c + Z u,Z u} : Set ℂ) := by
  intro Z
  obtain ⟨hua,hnodup⟩ := degree_four_link_close hN hL hdeg hac hcd hdu
  have hZa : Z a = 0 := hF.chart_m
  have htpos (x : Fin N.V) (hx : x ≠ b) : 0 < ht (R.vec b) (R.vec x) := by
    simpa only [ht,aV,mink_comm] using aV_pos hN hR hx
  have hheight {j k : Fin N.V} (hjk : (j,k) ∈ N.linkArcs b) : ht (R.vec b) (R.vec j) = 1 := by
    rw [ht,mink_comm,R.equilateral _ _ (adj_of_dedge hN (dedges_of_mem_linkArcs hjk).1)]
    norm_num
  have hside {j k l : Fin N.V} (hjk : (j,k) ∈ N.linkArcs b) (hkl : (k,l) ∈ N.linkArcs b) :
      ‖Z j-Z k‖ = 1 := by
    have hj := hheight hjk
    have hk := hheight hkl
    have hh := hF.neg_mink_chart (R.null j) (R.null k)
      (by rw [hj]; norm_num) (by rw [hk]; norm_num)
    have hp := R.equilateral j k (adj_of_dedge hN (dedges_of_mem_linkArcs hjk).2.1)
    rw [hp,hj,hk,one_mul,one_mul,neg_neg] at hh
    change 1 = ‖Z j-Z k‖^2 at hh
    rw [← Real.sqrt_sq (norm_nonneg (Z j-Z k)),← hh,Real.sqrt_one]
  have hcNorm := hside hac hcd
  rw [hZa,zero_sub,norm_neg] at hcNorm
  have huNorm := hside hua hac
  rw [hZa,sub_zero] at huNorm
  have hne_ad : a ≠ d := by simp at hnodup; tauto
  have hne_uc : u ≠ c := by simp at hnodup; tauto
  have hne_ua : u ≠ a := (ne_of_mem_linkArcs hN hua).2.1
  have hub := (ne_of_mem_linkArcs hN hua).1.symm
  have hcb := (ne_of_mem_linkArcs hN hcd).1.symm
  have hab := (ne_of_mem_linkArcs hN hac).1.symm
  have hdu_strict : 0 < orient 0 (Z c) (Z u) := by
    rw [← hZa]
    exact (hF.det4_pos_iff (htpos a hab) (htpos c hcb) (htpos u hub)).mp
      (cusp_arc_det_pos hN R hR hac hub hne_ua hne_uc)
  have hcu : Z c ≠ Z u := by
    intro he
    rw [he,orient_self_right] at hdu_strict
    exact lt_irrefl _ hdu_strict
  have hd0 : Z d ≠ 0 := by
    intro he
    have hh := hF.neg_mink_chart (R.null a) (R.null d)
      (by rw [hheight hac]; norm_num) (by rw [hheight hdu]; norm_num)
    change -mink (R.vec a) (R.vec d) = ht (R.vec b) (R.vec a) * ht (R.vec b) (R.vec d) * ‖Z a-Z d‖^2 at hh
    simp only [he,hZa,sub_self,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,neg_eq_zero] at hh
    exact (convexRealization_of_strictlyConvex hN hR).1 a d hne_ad hh
  have hd_c : ‖Z d-Z c‖ = 1 := by rw [norm_sub_rev]; exact hside hcd hdu
  have hd_u : ‖Z d-Z u‖ = 1 := hside hdu hua
  have hd_eq := unit_quadrilateral_opposite hcNorm huNorm hcu hd0 hd_c hd_u
  refine ⟨hZa,hcNorm,huNorm,hd_eq,hdu_strict,?_⟩
  intro x hx
  have hsupport {j k : Fin N.V} (hjk : (j,k) ∈ N.linkArcs b) : 0 ≤ orient (Z j) (Z k) (Z x) :=
    (hF.det4_nonneg_iff (htpos j (ne_of_mem_linkArcs hN hjk).1.symm)
      (htpos k (ne_of_mem_linkArcs hN hjk).2.2) (htpos x hx)).mp
      (cusp_arc_det_nonneg hN R hR hjk hx)
  have hA := hsupport hac
  have hC := hsupport hcd
  have hD := hsupport hdu
  have hU := hsupport hua
  rw [hZa] at hA hU
  rw [hd_eq] at hC hD
  exact (mem_cusp_parallelogram_iff hdu_strict.ne').mpr
    ⟨mul_nonneg hdu_strict.le hA,mul_nonneg hdu_strict.le hC,
      mul_nonneg hdu_strict.le hD,mul_nonneg hdu_strict.le hU⟩

end IdealPrime.Nonprime
