import FixedSep.EvenBound

/-! Recognize one closed oriented link cycle by a common successor destination. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Topo Net

variable {N : Net}

theorem closed_linkNext_injective (hN : N.ClosedOriented) (v : Fin N.V) :
    Function.Injective (N.linkNext v) := by
  let S := (N.linkArcs v).map Prod.fst
  have off {x : Fin N.V} (hx : x ∉ S) : N.linkNext v x = x := by
    rcases linkNext_cases v x with h | h
    · exact (hx (List.mem_map.mpr ⟨_,h,rfl⟩)).elim
    · exact h
  intro x y hxy
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨c,d⟩,hcd,rfl⟩ := List.mem_map.mp hy
    rw [linkNext_eq_of_mem hN hab,linkNext_eq_of_mem hN hcd] at hxy
    subst d
    exact linkArcs_end_unique hN hab hcd
  · exact (hy ((hxy.trans (off hy)) ▸ starts_closed hN hx)).elim
  · exact (hx ((hxy.symm.trans (off hx)) ▸ starts_closed hN hy)).elim
  · rwa [off hx,off hy] at hxy

private theorem reverse_finite_iterate {α : Type*} [Finite α] {f : α → α}
    (hf : Function.Injective f) {x c : α} {k : ℕ} (h : f^[k] x = c) :
    ∃ j, f^[j] c = x := by
  let p := Function.minimalPeriod f x
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts x)
  have hmul (n : ℕ) : f^[n * p] x = x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,Function.iterate_add_apply,Function.iterate_minimalPeriod,ih]
  have hle : k ≤ (k + 1) * p := (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ hp)
  refine ⟨(k + 1) * p - k, ?_⟩
  rw [← h,← Function.iterate_add_apply,Nat.sub_add_cancel hle]
  exact hmul (k + 1)

theorem linkCycleB_of_common_destination (hN : N.ClosedOriented) {v c : Fin N.V}
    (hc : c ∈ (N.linkArcs v).map Prod.fst)
    (h : ∀ x ∈ (N.linkArcs v).map Prod.fst, ∃ k, (N.linkNext v)^[k] x = c) :
    N.linkCycleB v = true := by
  classical
  unfold Net.linkCycleB
  split
  · rename_i he
    simp [he] at hc
  · rename_i e l heq
    have he : e ∈ N.linkArcs v := by rw [heq]; exact List.mem_cons_self
    let S := (N.linkArcs v).map Prod.fst
    have hfirst : e.1 ∈ S := List.mem_map.mpr ⟨e,he,rfl⟩
    let f := N.linkNext v
    let p := Function.minimalPeriod f e.1
    have hf := closed_linkNext_injective hN v
    have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts e.1)
    have horb : (Finset.range p).image (fun k => f^[k] e.1) = S.toFinset := by
      ext x
      simp only [Finset.mem_image,Finset.mem_range,List.mem_toFinset]
      constructor
      · rintro ⟨k,_,rfl⟩
        exact iterate_mem_starts hN hfirst k
      · intro hx
        obtain ⟨i,hi⟩ := h _ hfirst
        obtain ⟨j,hj⟩ := h _ hx
        obtain ⟨k,hk⟩ := reverse_finite_iterate hf hj
        have hn : f^[k + i] e.1 = x := by rw [Function.iterate_add_apply,hi,hk]
        exact ⟨(k + i) % p,Nat.mod_lt _ hp,by rw [Function.iterate_mod_minimalPeriod_eq,hn]⟩
    have hcard := congrArg Finset.card horb
    rw [Finset.card_image_of_injOn,Finset.card_range,
      List.toFinset_card_of_nodup (starts_nodup hN v),List.length_map] at hcard
    · simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
        beq_iff_eq,bne_iff_ne,ne_eq,linkIter_eq_iterate]
      refine ⟨fun j hj => ?_,?_⟩
      · rcases Nat.eq_zero_or_pos j with hzero | hpos
        · exact Or.inl hzero
        · have hjp : j < p := hcard.symm ▸ hj
          exact Or.inr (Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hpos.ne' hjp)
      · rw [← hcard]
        exact Function.iterate_minimalPeriod
    · intro i hi j hj hij
      exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using hi) (by simpa using hj) hij

end IdealPrime.Nonprime
