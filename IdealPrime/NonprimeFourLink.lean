import FixedSep.Link

/-! Three consecutive arcs determine the fourth arc of a degree-four link. -/
namespace IdealPrime.Nonprime

open FixedSep

theorem degree_four_link_close {N : Net} (hN : N.ClosedOriented)
    {v p q r s : Fin N.V} (hL : N.linkCycleB v = true) (hd : N.deg v = 4)
    (hpq : (p,q) ∈ N.linkArcs v) (hqr : (q,r) ∈ N.linkArcs v) (hrs : (r,s) ∈ N.linkArcs v) :
    (s,p) ∈ N.linkArcs v ∧ [p,q,r,s].Nodup := by
  have hlen : (N.linkArcs v).length = 4 := (length_linkArcs hN v).trans hd
  obtain ⟨hper,hshort⟩ := linkIter_exact_period hN hL hpq
  obtain ⟨_,hshort'⟩ := linkIter_exact_period hN hL hqr
  rw [hlen] at hper hshort hshort'
  have h₁ : N.linkIter v p 1 = q := linkNext_eq_of_mem hN hpq
  have h₂ : N.linkIter v p 2 = r := by
    show N.linkNext v (N.linkIter v p 1) = r
    rw [h₁]
    exact linkNext_eq_of_mem hN hqr
  have h₃ : N.linkIter v p 3 = s := by
    show N.linkNext v (N.linkIter v p 2) = s
    rw [h₂]
    exact linkNext_eq_of_mem hN hrs
  obtain ⟨t,hst⟩ := exists_linkArcs_of_end hN hrs
  have h₄ : N.linkIter v p 4 = t := by
    show N.linkNext v (N.linkIter v p 3) = t
    rw [h₃]
    exact linkNext_eq_of_mem hN hst
  have hsp : (s,p) ∈ N.linkArcs v := (h₄.symm.trans hper) ▸ hst
  have h₂' : N.linkIter v q 2 = s := by
    show N.linkNext v (N.linkIter v q 1) = s
    rw [show N.linkIter v q 1 = r from linkNext_eq_of_mem hN hqr]
    exact linkNext_eq_of_mem hN hrs
  have npq := (ne_of_mem_linkArcs hN hpq).2.1
  have nqr := (ne_of_mem_linkArcs hN hqr).2.1
  have nrs := (ne_of_mem_linkArcs hN hrs).2.1
  have npr : p ≠ r := fun h => hshort 2 (by decide) (by decide) (h₂.trans h.symm)
  have nps : p ≠ s := fun h => hshort 3 (by decide) (by decide) (h₃.trans h.symm)
  have nqs : q ≠ s := fun h => hshort' 2 (by decide) (by decide) (h₂'.trans h.symm)
  exact ⟨hsp,by simp [npq,npr,nps,nqr,nqs,nrs]⟩

end IdealPrime.Nonprime
