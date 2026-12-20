import FixedSep.Link

/-!
# The reversed net

Second proof, mirror heads (G1 spec `notes/g1-specs/2026-11-06-reflection.md`). Reversing every face, `(a, b, c) ↦
(a, c, b)`, gives the mirror net `N.rev`. On a closed oriented net its directed edges are the reversed directed
edges, its link arcs the swapped arcs, its link successor the inverse successor; so `ClosedOriented`, the link
cycles, degrees, Euler's formula and connectivity all transfer.
-/

/-- Reverse a triple: `(a, b, c) ↦ (a, c, b)`. -/
def rev3 {α : Type*} (t : α × α × α) : α × α × α := (t.1, t.2.2, t.2.1)

theorem rev3_rev3 {α : Type*} (t : α × α × α) : rev3 (rev3 t) = t := rfl

/-- The mirror net: every face reversed. -/
abbrev Net.rev (N : Net) : Net := ⟨N.V, N.faces.map rev3⟩

namespace FixedSep

variable {N : Net}

theorem dedges_rev_perm : N.rev.dedges.Perm (N.dedges.map Prod.swap) := by
  simp only [Net.dedges, Net.rev, List.flatMap_map, List.map_flatMap]
  refine List.Perm.flatMap_left _ fun f _ => ?_
  obtain ⟨a, b, c⟩ := f
  simp only [rev3, List.map_cons, List.map_nil, Prod.swap_prod_mk]
  simpa using List.reverse_perm [(b, a), (c, b), (a, c)]

theorem mem_dedges_rev {e : Fin N.V × Fin N.V} : e ∈ N.rev.dedges ↔ (e.2, e.1) ∈ N.dedges := by
  constructor
  · intro h
    obtain ⟨d, hd, hde⟩ := List.mem_map.1 (dedges_rev_perm.subset h)
    subst hde; simpa using hd
  · intro h
    exact dedges_rev_perm.symm.subset (List.mem_map.2 ⟨_, h, rfl⟩)

theorem count_dedges_rev (e : Fin N.V × Fin N.V) :
    N.rev.dedges.count e = N.dedges.count (e.2, e.1) := by
  refine (dedges_rev_perm.count_eq e).trans ?_
  have := List.count_map_of_injective N.dedges Prod.swap Prod.swap_injective (e.2, e.1)
  simpa using this

theorem closedOriented_rev (hN : N.ClosedOriented) : N.rev.ClosedOriented := by
  have hN' := hN
  unfold Net.ClosedOriented Net.closedOrientedB at hN' ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_iff_mem, bne_iff_ne,
    decide_eq_true_eq, List.any_eq_true, List.mem_finRange, forall_const] at hN' ⊢
  obtain ⟨⟨⟨hV, hd⟩, hf⟩, hv⟩ := hN'
  refine ⟨⟨⟨hV, fun e he => ?_⟩, fun f hf' => ?_⟩, fun v => ?_⟩
  · rw [mem_dedges_rev] at he
    refine ⟨by rw [count_dedges_rev]; exact (hd _ he).1, ?_⟩
    rw [mem_dedges_rev]; simpa using (hd _ he).2
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hf g hg
    exact ⟨⟨fun e => h3 e.symm, fun e => h2 e.symm⟩, fun e => h1 e.symm⟩
  · obtain ⟨e, he, rfl⟩ := hv v
    refine ⟨(e.1, e.2), ?_, rfl⟩
    rw [mem_dedges_rev]; exact (hd _ he).2

/-- The face read from `v` in the mirror net is the swapped arc. -/
theorem rotAt_rev {v : Fin N.V} {f : Fin N.V × Fin N.V × Fin N.V} (h1 : f.1 ≠ f.2.1) (h2 : f.2.1 ≠ f.2.2)
    (h3 : f.2.2 ≠ f.1) : N.rev.rotAt v (rev3 f) = (N.rotAt v f).map Prod.swap := by
  obtain ⟨a, b, c⟩ := f
  simp only at h1 h2 h3
  unfold Net.rotAt
  simp only [rev3]
  split_ifs <;> first | rfl | simp_all [eq_comm]

theorem linkArcs_rev (hN : N.ClosedOriented) (v : Fin N.V) :
    N.rev.linkArcs v = (N.linkArcs v).map Prod.swap := by
  have hd := (closedOriented_parts hN).2.2
  unfold Net.linkArcs
  simp only [Net.rev, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun f hf => ?_
  obtain ⟨h1, h2, h3⟩ := hd f hf
  simp only [Function.comp]
  exact rotAt_rev h1 h2 h3

theorem mem_linkArcs_rev (hN : N.ClosedOriented) {v x y : Fin N.V} :
    (x, y) ∈ N.rev.linkArcs v ↔ (y, x) ∈ N.linkArcs v := by
  rw [linkArcs_rev hN, List.mem_map]
  constructor
  · rintro ⟨⟨p, q⟩, hd, e⟩
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact hd
  · intro h; exact ⟨(y, x), h, rfl⟩

theorem deg_rev (hN : N.ClosedOriented) (v : Fin N.V) : N.rev.deg v = N.deg v := by
  rw [← length_linkArcs (closedOriented_rev hN), ← length_linkArcs hN, linkArcs_rev hN, List.length_map]

theorem maxDeg_rev (hN : N.ClosedOriented) : N.rev.maxDeg = N.maxDeg := by
  unfold Net.maxDeg
  congr 1
  exact List.map_congr_left fun v _ => deg_rev hN v

/-- The mirror successor inverts the successor along the link. -/
theorem linkNext_rev_next (hN : N.ClosedOriented) {v a : Fin N.V} (ha : a ∈ (N.linkArcs v).map Prod.fst) :
    N.rev.linkNext v (N.linkNext v a) = a := by
  obtain ⟨⟨a', b⟩, hab, rfl⟩ := List.mem_map.1 ha
  rw [linkNext_eq_of_mem hN hab]
  exact linkNext_eq_of_mem (closedOriented_rev hN) ((mem_linkArcs_rev hN).2 hab)

theorem iterate_rev_next (hN : N.ClosedOriented) {v a : Fin N.V} (ha : a ∈ (N.linkArcs v).map Prod.fst)
    (k : ℕ) : (N.rev.linkNext v)^[k] ((N.linkNext v)^[k] a) = a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      linkNext_rev_next hN (iterate_mem_starts hN ha k), ih]

theorem linkCycleB_rev (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true) :
    N.rev.linkCycleB v = true := by
  have hlen : (N.rev.linkArcs v).length = (N.linkArcs v).length := by rw [linkArcs_rev hN, List.length_map]
  have hL' := hL
  unfold Net.linkCycleB at hL' ⊢
  rw [linkArcs_rev hN]
  rcases hl : N.linkArcs v with _ | ⟨e, rest⟩
  · rw [hl] at hL'; simp at hL'
  simp only [List.map_cons]
  have he : e ∈ N.linkArcs v := by rw [hl]; simp
  have hlen' : (N.linkArcs v).length = rest.length + 1 := by rw [hl]; rfl
  set n := (N.linkArcs v).length with hn
  simp only [List.length_map, List.length_cons, ← hlen', Prod.fst_swap]
  obtain ⟨hp, hne⟩ := linkIter_exact_period hN hL he
  rw [← hn] at hp hne
  have hs : e.1 ∈ (N.linkArcs v).map Prod.fst := List.mem_map.2 ⟨e, he, rfl⟩
  have he2 : e.2 = N.linkNext v e.1 := (linkNext_eq_of_mem hN (by simpa using he)).symm
  simp only [linkIter_eq_iterate] at hp hne ⊢
  -- `f'^[k] (f e.1) = f^[n + 1 - k] e.1`
  have key : ∀ k, k ≤ n → (N.rev.linkNext v)^[k] e.2 = (N.linkNext v)^[n + 1 - k] e.1 := fun k hk => by
    have e1 : e.2 = (N.linkNext v)^[k] ((N.linkNext v)^[n + 1 - k] e.1) := by
      rw [← Function.iterate_add_apply, show k + (n + 1 - k) = 1 + n by omega, Function.iterate_add_apply, hp,
        Function.iterate_one, he2]
    rw [e1, iterate_rev_next hN (iterate_mem_starts hN hs _)]
  have hpos : 0 < n := List.length_pos_of_mem he
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  refine ⟨fun k hk => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with h | h
    · exact Or.inl h
    · right
      rw [key k hk.le, he2]
      intro hc
      -- `f^[n + 1 - k] e₁ = f e₁` forces `f^[n - k] e₁ = e₁` by periodicity
      have L : (N.linkNext v)^[n - 1] ((N.linkNext v)^[n + 1 - k] e.1) = (N.linkNext v)^[n - k] e.1 := by
        rw [← Function.iterate_add_apply, show n - 1 + (n + 1 - k) = (n - k) + n by omega,
          Function.iterate_add_apply, hp]
      have Rr : (N.linkNext v)^[n - 1] (N.linkNext v e.1) = e.1 := by
        rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega, hp]
      rw [hc, Rr] at L
      exact hne (n - k) (by omega) (by omega) L.symm
  · rw [key n le_rfl, show n + 1 - n = 1 by omega, Function.iterate_one, he2]

theorem edges_rev_perm : N.rev.edges.Perm N.edges := by
  unfold Net.edges
  refine List.Perm.dedup ?_
  refine (dedges_rev_perm.map _).trans ?_
  rw [List.map_map]
  exact (List.map_congr_left fun d _ => by
    show N.rev.edgeOf (Prod.swap d) = N.edgeOf d
    exact edgeOf_swap (N := N) d).symm ▸ List.Perm.refl _

theorem eulerB_rev : N.rev.eulerB = N.eulerB := by
  unfold Net.eulerB
  rw [edges_rev_perm.length_eq]
  simp [Net.rev]

theorem adjB_rev (a b : Fin N.V) : N.rev.adjB a b = N.adjB a b := by
  unfold Net.adjB
  have h1 : N.rev.dedges.contains (a, b) = N.dedges.contains (b, a) := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, mem_dedges_rev]
  have h2 : N.rev.dedges.contains (b, a) = N.dedges.contains (a, b) := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, mem_dedges_rev]
  rw [h1, h2, Bool.or_comm]

theorem reach_rev (v₀ : Fin N.V) (k : ℕ) : N.rev.reach v₀ k = N.reach v₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Net.reach, ih]
    congr 1
    refine List.filter_congr fun w _ => ?_
    simp only [adjB_rev]

theorem connectedB_rev : N.rev.connectedB = N.connectedB := by
  unfold Net.connectedB
  simp only [reach_rev]

theorem sphereLike_rev (hN : N.ClosedOriented) (hS : N.SphereLike) : N.rev.SphereLike := by
  unfold Net.SphereLike Net.sphereLikeB at hS ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hS ⊢
  obtain ⟨⟨hC, hL⟩, hE⟩ := hS
  exact ⟨⟨by rw [connectedB_rev]; exact hC, fun v => linkCycleB_rev hN (hL v)⟩, by rw [eulerB_rev]; exact hE⟩

end FixedSep
