import FixedSep.Flat

/-!
# The link at a vertex (blueprint node B1c, part 1, §1.1)

G1 spec `notes/g1-specs/2026-10-17-fixedsep-charts.md` (round 1 APPROVE WITH FIXES, fixes in its
§7). The hypothesis of the vertex charts, `IsTriSurface`, and the link of a vertex read as a
cycle `w_0, w_1, …` with the faces `(v, w_k, w_{k+1})`. `closedOriented_of_linkCycleB` (fix 4):
on a nonempty net the two link conditions imply `ClosedOriented`.
-/

set_option autoImplicit false

namespace Net

/-- Closed oriented, every link one cycle, every degree at least 3. -/
def IsTriSurface (N : Net) : Prop :=
  N.ClosedOriented ∧ (∀ v, N.linkCycleB v = true) ∧ ∀ v, 3 ≤ N.deg v

/-- The first link vertex of `v` (`v` itself if `v` has no link arcs). -/
def linkStart (N : Net) (v : Fin N.V) : Fin N.V :=
  match N.linkArcs v with
  | [] => v
  | e :: _ => e.1

/-- The `k`-th link vertex of `v`, `w_k`, counted along the link from `linkStart v`. -/
def lv (N : Net) (v : Fin N.V) (k : ℕ) : Fin N.V := N.linkIter v (N.linkStart v) k

/-- The `k`-th face at `v`, `(v, w_k, w_{k+1})`. -/
def starFace (N : Net) (v : Fin N.V) (k : ℕ) : Fin N.V × Fin N.V × Fin N.V :=
  (v, N.lv v k, N.lv v (k + 1))

end Net

namespace FixedSep

open Net

variable {N : Net}

theorem linkArcs_ne_nil {v : Fin N.V} (hL : N.linkCycleB v = true) : N.linkArcs v ≠ [] := by
  intro h
  simp [Net.linkCycleB, h] at hL

theorem linkStart_mem {v : Fin N.V} (hL : N.linkCycleB v = true) :
    ∃ y, (N.linkStart v, y) ∈ N.linkArcs v := by
  unfold Net.linkStart
  cases h : N.linkArcs v with
  | nil => exact absurd h (linkArcs_ne_nil hL)
  | cons e rest => exact ⟨e.2, by simp⟩

theorem linkIter_add (v a : Fin N.V) (m n : ℕ) :
    N.linkIter v a (m + n) = N.linkIter v (N.linkIter v a m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show N.linkNext v (N.linkIter v a (m + n)) = N.linkNext v (N.linkIter v _ n)
    rw [ih]

theorem lv_deg_add (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true) (k : ℕ) :
    N.lv v (N.deg v + k) = N.lv v k := by
  obtain ⟨y, hy⟩ := linkStart_mem hL
  have hp := (linkIter_exact_period hN hL hy).1
  rw [length_linkArcs hN] at hp
  unfold Net.lv
  rw [linkIter_add, hp]

theorem lv_inj (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true) {j k : ℕ}
    (hj : j < N.deg v) (hk : k < N.deg v) (h : N.lv v j = N.lv v k) : j = k := by
  obtain ⟨y, hy⟩ := linkStart_mem hL
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := N.linkNext v) (x := N.linkStart v)
  rw [minimalPeriod_linkNext hN hL hy, length_linkArcs hN] at hinj
  unfold Net.lv at h
  rw [linkIter_eq_iterate, linkIter_eq_iterate] at h
  exact hinj hj hk h

theorem lv_arc (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true) (k : ℕ) :
    (N.lv v k, N.lv v (k + 1)) ∈ N.linkArcs v := by
  obtain ⟨y, hy⟩ := linkStart_mem hL
  have hs := iterate_mem_starts hN (List.mem_map.2 ⟨_, hy, rfl⟩) k
  obtain ⟨⟨s, t⟩, hst, hs'⟩ := List.mem_map.1 hs
  simp only at hs'
  have h1 : N.lv v k = s := by
    unfold Net.lv
    rw [linkIter_eq_iterate]
    exact hs'.symm
  have h2 : N.lv v (k + 1) = t := by
    show N.linkNext v (N.lv v k) = t
    rw [h1]
    exact linkNext_eq_of_mem hN hst
  rw [h1, h2]
  exact hst

theorem lv_ne (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true) (k : ℕ) :
    v ≠ N.lv v k ∧ N.lv v k ≠ N.lv v (k + 1) ∧ N.lv v (k + 1) ≠ v :=
  ne_of_mem_linkArcs hN (lv_arc hN hL k)

/-- Every link arc at `v` is `(w_k, w_{k+1})` for some `k < deg v`. -/
theorem exists_lv_of_mem (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {x y : Fin N.V} (hxy : (x, y) ∈ N.linkArcs v) :
    ∃ k < N.deg v, N.lv v k = x ∧ N.lv v (k + 1) = y := by
  obtain ⟨a, ha⟩ := linkStart_mem hL
  obtain ⟨k, hk, hk'⟩ := exists_iterate_eq_of_linkCycleB hN hL ha hxy
  rw [length_linkArcs hN] at hk
  have h1 : N.lv v k = x := by
    unfold Net.lv
    rw [linkIter_eq_iterate]
    exact hk'
  refine ⟨k, hk, h1, ?_⟩
  show N.linkNext v (N.lv v k) = y
  rw [h1]
  exact linkNext_eq_of_mem hN hxy

theorem lv_ne_lv (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true) {i j : ℕ}
    (hi : i ≤ N.deg v) (hj : j ≤ N.deg v) (hij : i ≠ j) (h1 : ¬ (i = 0 ∧ j = N.deg v))
    (h2 : ¬ (i = N.deg v ∧ j = 0)) : N.lv v i ≠ N.lv v j := by
  have hd : N.lv v (N.deg v) = N.lv v 0 := by simpa using lv_deg_add hN hL 0
  have hpos : 0 < N.deg v := by
    rw [← length_linkArcs hN]
    exact List.length_pos_of_ne_nil (linkArcs_ne_nil hL)
  intro h
  rcases hi.lt_or_eq with hi | rfl <;> rcases hj.lt_or_eq with hj | rfl
  · exact hij (lv_inj hN hL hi hj h)
  · rw [hd] at h
    have := lv_inj hN hL hi hpos h
    omega
  · rw [hd] at h
    have := lv_inj hN hL hpos hj h
    omega
  · exact hij rfl

/-- The faces at `v` as sets: `starFace v k` has the vertex set of a face. -/
theorem verts_starFace (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (k : ℕ) : ∃ f ∈ N.faces, N.faceSet (N.starFace v k) = N.faceSet f := by
  rcases (mem_linkArcs_iff hN).1 (lv_arc hN hL k) with h | h | h
  · exact ⟨_, h, rfl⟩
  · refine ⟨_, h, ?_⟩
    simp only [Net.faceSet, Net.starFace]
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · refine ⟨_, h, ?_⟩
    simp only [Net.faceSet, Net.starFace]
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- Every face at `v` is a star face of `v`. -/
theorem exists_starFace_of_mem (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hv : v ∈ verts f) :
    ∃ k < N.deg v, N.faceSet f = N.faceSet (N.starFace v k) := by
  obtain ⟨a, b, c⟩ := f
  simp only [Net.verts, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · obtain ⟨k, hk, h1, h2⟩ := exists_lv_of_mem hN hL ((mem_linkArcs_iff hN).2 (Or.inl hf))
    refine ⟨k, hk, ?_⟩
    simp only [Net.starFace, h1, h2]
  · obtain ⟨k, hk, h1, h2⟩ :=
      exists_lv_of_mem hN hL ((mem_linkArcs_iff hN).2 (Or.inr (Or.inl hf)))
    refine ⟨k, hk, ?_⟩
    simp only [Net.faceSet, Net.starFace, h1, h2]
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · obtain ⟨k, hk, h1, h2⟩ :=
      exists_lv_of_mem hN hL ((mem_linkArcs_iff hN).2 (Or.inr (Or.inr hf)))
    refine ⟨k, hk, ?_⟩
    simp only [Net.faceSet, Net.starFace, h1, h2]
    congr 1
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

theorem isTriSurface_of_isPrimeSixNet (h : N.IsPrimeSixNet) : N.IsTriSurface := by
  obtain ⟨hN, hC, hL, -⟩ := isPrimeSixNet_parts h
  exact ⟨hN, hL, three_le_deg hN hC hL⟩

theorem fact_isTriSurface (h : N.IsPrimeSixNet) : Fact N.IsTriSurface :=
  ⟨isTriSurface_of_isPrimeSixNet h⟩

instance instFactIsTriSurface [hP : Fact N.IsPrimeSixNet] : Fact N.IsTriSurface :=
  fact_isTriSurface hP.out

/-! ## `ClosedOriented` from the link conditions (G1 round 1, fix 4)

Nothing here assumes `ClosedOriented`: degenerate faces and repeated directed edges are allowed
until they are excluded. -/

/-- Under `linkCycleB v` alone: the arcs at `v` are a permutation of the consecutive pairs of
an orbit `x` whose first `n` points are distinct and which returns at `n`, the number of arcs. -/
theorem linkCycle_facts {v : Fin N.V} (hL : N.linkCycleB v = true) :
    ∃ x : ℕ → Fin N.V,
      (∀ i j, i < (N.linkArcs v).length → j < (N.linkArcs v).length → x i = x j → i = j) ∧
      x (N.linkArcs v).length = x 0 ∧
      ((List.range (N.linkArcs v).length).map fun k => (x k, x (k + 1))).Perm (N.linkArcs v) := by
  obtain ⟨e, he, hk, hn⟩ := exists_of_linkCycleB hL
  have hpos : 0 < (N.linkArcs v).length := List.length_pos_of_mem he
  have hinj : ∀ i j, i < (N.linkArcs v).length → j < (N.linkArcs v).length →
      N.linkIter v e.1 i = N.linkIter v e.1 j → i = j := by
    have hmp := minimalPeriod_eq_of_exact (f := N.linkNext v) (x := e.1) hpos
      (by simpa [linkIter_eq_iterate] using hn)
      (fun k h1 h2 => by simpa [linkIter_eq_iterate] using hk k h1 h2)
    have h' := Function.iterate_injOn_Iio_minimalPeriod (f := N.linkNext v) (x := e.1)
    rw [hmp] at h'
    intro i j hi hj hij
    rw [linkIter_eq_iterate, linkIter_eq_iterate] at hij
    exact h' hi hj hij
  have hmem : ∀ k < (N.linkArcs v).length,
      (N.linkIter v e.1 k, N.linkIter v e.1 (k + 1)) ∈ N.linkArcs v := by
    intro k hk'
    show (N.linkIter v e.1 k, N.linkNext v (N.linkIter v e.1 k)) ∈ N.linkArcs v
    cases ha : (N.linkArcs v).find? (fun a => a.1 == N.linkIter v e.1 k) with
    | some a =>
      have h1 := List.find?_some ha
      simp only [beq_iff_eq] at h1
      have h2 : N.linkNext v (N.linkIter v e.1 k) = a.2 := by
        simp only [Net.linkNext, ha]
      rw [h2, ← h1]
      exact List.mem_of_find?_eq_some ha
    | none =>
      have hfix : N.linkNext v (N.linkIter v e.1 k) = N.linkIter v e.1 k := by
        simp only [Net.linkNext, ha]
      have hstop : ∀ m, N.linkIter v e.1 (k + m) = N.linkIter v e.1 k := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          show N.linkNext v (N.linkIter v e.1 (k + m)) = _
          rw [ih, hfix]
      have hxk : N.linkIter v e.1 k = e.1 := by
        have h := hstop ((N.linkArcs v).length - k)
        rw [show k + ((N.linkArcs v).length - k) = (N.linkArcs v).length by omega, hn] at h
        exact h.symm
      rw [List.find?_eq_none] at ha
      exact absurd (by simp [hxk]) (ha e he)
  have hnd : ((List.range (N.linkArcs v).length).map
      fun k => (N.linkIter v e.1 k, N.linkIter v e.1 (k + 1))).Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj hij
    simp only [Prod.mk.injEq] at hij
    exact hinj i j (List.mem_range.1 hi) (List.mem_range.1 hj) hij.1
  have hsub : ((List.range (N.linkArcs v).length).map
      fun k => (N.linkIter v e.1 k, N.linkIter v e.1 (k + 1))) ⊆ N.linkArcs v := by
    intro a ha
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 ha
    exact hmem k (List.mem_range.1 hk')
  exact ⟨N.linkIter v e.1, hinj, hn, (hnd.subperm hsub).perm_of_length_le (by simp)⟩

/-- Under `linkCycleB v`: the arcs at `v` have distinct starts. -/
theorem starts_nodup_of_cycle {v : Fin N.V} (hL : N.linkCycleB v = true) :
    ((N.linkArcs v).map Prod.fst).Nodup := by
  obtain ⟨x, hinj, -, hperm⟩ := linkCycle_facts hL
  refine (hperm.map Prod.fst).nodup_iff.1 ?_
  rw [List.map_map]
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hij
  exact hinj i j (List.mem_range.1 hi) (List.mem_range.1 hj) hij

/-- Under `linkCycleB v`: every arc end at `v` is an arc start. -/
theorem exists_start_of_cycle {v a b : Fin N.V} (hL : N.linkCycleB v = true)
    (h : (a, b) ∈ N.linkArcs v) : ∃ c, (b, c) ∈ N.linkArcs v := by
  obtain ⟨x, -, hn, hperm⟩ := linkCycle_facts hL
  obtain ⟨k, hk, hab⟩ := List.mem_map.1 (hperm.mem_iff.2 h)
  rw [List.mem_range] at hk
  simp only [Prod.mk.injEq] at hab
  rcases Nat.lt_or_ge (k + 1) (N.linkArcs v).length with hk1 | hk1
  · exact ⟨x (k + 1 + 1), hperm.mem_iff.1 (List.mem_map.2 ⟨k + 1, List.mem_range.2 hk1,
      by rw [← hab.2]⟩)⟩
  · have hkn : k + 1 = (N.linkArcs v).length := by omega
    refine ⟨x 1, hperm.mem_iff.1 (List.mem_map.2 ⟨0, List.mem_range.2 (by omega), ?_⟩)⟩
    rw [← hab.2, hkn, hn]

/-- Under `linkCycleB v`: every arc start at `v` is an arc end. -/
theorem exists_end_of_cycle {v a b : Fin N.V} (hL : N.linkCycleB v = true)
    (h : (a, b) ∈ N.linkArcs v) : ∃ c, (c, a) ∈ N.linkArcs v := by
  obtain ⟨x, -, hn, hperm⟩ := linkCycle_facts hL
  obtain ⟨k, hk, hab⟩ := List.mem_map.1 (hperm.mem_iff.2 h)
  rw [List.mem_range] at hk
  simp only [Prod.mk.injEq] at hab
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨x ((N.linkArcs v).length - 1), hperm.mem_iff.1 (List.mem_map.2
      ⟨(N.linkArcs v).length - 1, List.mem_range.2 (by omega), ?_⟩)⟩
    rw [← hab.1, show (N.linkArcs v).length - 1 + 1 = (N.linkArcs v).length by omega, hn]
  · refine ⟨x (k - 1), hperm.mem_iff.1 (List.mem_map.2 ⟨k - 1, List.mem_range.2 (by omega), ?_⟩)⟩
    rw [← hab.1, show k - 1 + 1 = k by omega]

/-- Under `linkCycleB v` with at least two arcs: no arc at `v` is a loop `(c, c)`. -/
theorem fst_ne_snd_of_cycle {v a b : Fin N.V} (hL : N.linkCycleB v = true)
    (h2 : 2 ≤ (N.linkArcs v).length) (h : (a, b) ∈ N.linkArcs v) : a ≠ b := by
  obtain ⟨x, hinj, hn, hperm⟩ := linkCycle_facts hL
  obtain ⟨k, hk, hab⟩ := List.mem_map.1 (hperm.mem_iff.2 h)
  rw [List.mem_range] at hk
  simp only [Prod.mk.injEq] at hab
  intro heq
  rw [← hab.1, ← hab.2] at heq
  rcases Nat.lt_or_ge (k + 1) (N.linkArcs v).length with hk1 | hk1
  · have := hinj k (k + 1) hk hk1 heq
    omega
  · rw [show k + 1 = (N.linkArcs v).length by omega, hn] at heq
    have := hinj k 0 hk (by omega) heq
    omega

/-- The other end of a directed edge of `f` at `v` is a vertex of the arc of `f` at `v`. -/
theorem exists_rotAt_of_dedge {v u : Fin N.V} {f : Fin N.V × Fin N.V × Fin N.V}
    (h : (v, u) ∈ [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)] ∨
      (u, v) ∈ [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]) :
    ∃ a, N.rotAt v f = some a ∧ (u = a.1 ∨ u = a.2) := by
  obtain ⟨p, q, r⟩ := f
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  unfold Net.rotAt
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    subst h1 h2 <;> split_ifs <;> simp_all

/-- Under `linkCycleB v`: `deg v` is at most the number of arcs at `v`. -/
theorem deg_le_of_cycle {v : Fin N.V} (hL : N.linkCycleB v = true) :
    N.deg v ≤ (N.linkArcs v).length := by
  have hnd : (N.edges.filter fun e => e.1 == v || e.2 == v).Nodup :=
    (List.nodup_dedup _).filter _
  have hsub : (N.edges.filter fun e => e.1 == v || e.2 == v) ⊆
      (N.linkArcs v).map fun a => N.edgeOf (v, a.1) := by
    intro e he
    rw [List.mem_filter] at he
    obtain ⟨he, hev⟩ := he
    simp only [Bool.or_eq_true, beq_iff_eq] at hev
    obtain ⟨⟨d1, d2⟩, hd, rfl⟩ := mem_edges.1 he
    simp only [Net.dedges, List.mem_flatMap] at hd
    obtain ⟨f, hf, hdf⟩ := hd
    -- the directed edge is `(v, u)` or `(u, v)`, and its edge is `edgeOf (v, u)`
    have key : ∃ u, ((d1, d2) = (v, u) ∨ (d1, d2) = (u, v)) ∧
        N.edgeOf (d1, d2) = N.edgeOf (v, u) := by
      have hev' : d1 = v ∨ d2 = v := by
        rcases edgeOf_eq_or (d1, d2) with h | h <;> rw [h] at hev <;> simp only at hev <;> tauto
      rcases hev' with rfl | rfl
      · exact ⟨d2, Or.inl rfl, rfl⟩
      · exact ⟨d1, Or.inr rfl, (edgeOf_swap (d1, d2)).symm⟩
    obtain ⟨u, hdu, heu⟩ := key
    obtain ⟨a, ha, hua⟩ := exists_rotAt_of_dedge (N := N) (v := v) (u := u) (f := f)
      (by
        rcases hdu with h | h
        · rw [h] at hdf
          exact Or.inl hdf
        · rw [h] at hdf
          exact Or.inr hdf)
    have haA : a ∈ N.linkArcs v := List.mem_filterMap.2 ⟨f, hf, ha⟩
    have hstart : ∃ c, (u, c) ∈ N.linkArcs v := by
      rcases hua with rfl | rfl
      · exact ⟨a.2, haA⟩
      · exact exists_start_of_cycle hL haA
    obtain ⟨c, hc⟩ := hstart
    rw [heu]
    exact List.mem_map.2 ⟨(u, c), hc, rfl⟩
  have := (hnd.subperm hsub).length_le
  rw [List.length_map] at this
  exact this

/-- Per face: the directed edges `(x, y)` and the arcs at `x` starting at `y`. -/
theorem count_dedges_eq (x y : Fin N.V) :
    ∀ l : List (Fin N.V × Fin N.V × Fin N.V),
      (∀ f ∈ l, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) →
      (l.flatMap fun f => [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]).count (x, y) =
        (l.filterMap (N.rotAt x)).countP fun a => a.1 == y
  | [], _ => rfl
  | f :: l, hl => by
    have ih := count_dedges_eq x y l fun g hg => hl g (List.mem_cons_of_mem _ hg)
    obtain ⟨h1, h2, h3⟩ := hl f List.mem_cons_self
    obtain ⟨a, b, c⟩ := f
    simp only at h1 h2 h3
    rw [List.flatMap_cons, List.count_append, ih]
    by_cases ha : a = x
    · have hb' : b ≠ x := fun h => h1 (ha.trans h.symm)
      have hc' : c ≠ x := fun h => h3 (h.trans ha.symm)
      rw [List.filterMap_cons_some (show N.rotAt x (a, b, c) = some (b, c) by simp [Net.rotAt, ha]),
        List.countP_cons]
      simp only [List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq, ha, hb', hc',
        true_and, false_and, if_false, zero_add, add_zero]
      split_ifs <;> omega
    by_cases hb : b = x
    · have hc' : c ≠ x := fun h => h2 (hb.trans h.symm)
      rw [List.filterMap_cons_some (show N.rotAt x (a, b, c) = some (c, a) by simp [Net.rotAt, ha, hb]),
        List.countP_cons]
      simp only [List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq, ha, hb, hc',
        true_and, false_and, if_false, zero_add, add_zero]
      split_ifs <;> omega
    by_cases hc : c = x
    · rw [List.filterMap_cons_some (show N.rotAt x (a, b, c) = some (a, b) by
        simp [Net.rotAt, ha, hb, hc]), List.countP_cons]
      simp only [List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq, ha, hb, hc,
        true_and, false_and, if_false, zero_add, add_zero]
      split_ifs <;> omega
    rw [List.filterMap_cons_none (show N.rotAt x (a, b, c) = none by simp [Net.rotAt, ha, hb, hc])]
    simp only [List.count_cons, List.count_nil, beq_iff_eq, Prod.mk.injEq, ha, hb, hc,
      false_and, if_false, zero_add, add_zero]

/-- **Fix 4: `ClosedOriented` is redundant for nonempty nets.** -/
theorem closedOriented_of_linkCycleB (hV : 0 < N.V) (hL : ∀ v, N.linkCycleB v = true)
    (h3 : ∀ v, 3 ≤ N.deg v) : N.ClosedOriented := by
  have hlen : ∀ w, 3 ≤ (N.linkArcs w).length := fun w => (h3 w).trans (deg_le_of_cycle (hL w))
  have hloop : ∀ w y, (y, y) ∉ N.linkArcs w := fun w y h =>
    fst_ne_snd_of_cycle (hL w) (by linarith [hlen w]) h rfl
  -- faces have three distinct vertices
  have hdist : ∀ f ∈ N.faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1 := by
    intro f hf
    obtain ⟨p, q, r⟩ := f
    have arc : ∀ w y, N.rotAt w (p, q, r) = some (y, y) → False := fun w y h =>
      hloop w y (List.mem_filterMap.2 ⟨_, hf, h⟩)
    refine ⟨fun hpq => ?_, fun hqr => ?_, fun hrp => ?_⟩
    · simp only at hpq
      subst hpq
      by_cases hpr : p = r
      · subst hpr
        exact arc p p (by simp [Net.rotAt])
      · exact arc r p (by simp [Net.rotAt, hpr])
    · simp only at hqr
      subst hqr
      exact arc p q (by simp [Net.rotAt])
    · simp only at hrp
      subst hrp
      by_cases hpq : r = q
      · subst hpq
        exact arc r r (by simp [Net.rotAt])
      · exact arc q r (by simp [Net.rotAt, hpq])
  -- a directed edge `(x, y)` starts the arc of its face at `x` with `y`
  have hstart : ∀ x y, (x, y) ∈ N.dedges → ∃ z, (y, z) ∈ N.linkArcs x := by
    intro x y h
    simp only [Net.dedges, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at h
    obtain ⟨⟨p, q, r⟩, hf, h⟩ := h
    obtain ⟨d1, d2, d3⟩ := hdist _ hf
    simp only [Prod.mk.injEq] at h d1 d2 d3
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨r, List.mem_filterMap.2 ⟨_, hf, by simp [Net.rotAt]⟩⟩
    · exact ⟨p, List.mem_filterMap.2 ⟨_, hf, by simp [Net.rotAt, d1]⟩⟩
    · exact ⟨q, List.mem_filterMap.2 ⟨_, hf, by simp [Net.rotAt, Ne.symm d3, d2]⟩⟩
  -- the start of an arc at `w` differs from `w`
  have hne : ∀ w a b, (a, b) ∈ N.linkArcs w → a ≠ w := by
    intro w a b h
    obtain ⟨f, hf, hfv⟩ := List.mem_filterMap.1 h
    obtain ⟨d1, d2, d3⟩ := hdist f hf
    rcases rotAt_eq_some hfv with rfl | rfl | rfl
    · exact Ne.symm d1
    · exact Ne.symm d2
    · exact Ne.symm d3
  unfold Net.ClosedOriented Net.closedOrientedB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    List.contains_iff_mem, bne_iff_ne, List.any_eq_true, List.mem_finRange, true_implies]
  refine ⟨⟨⟨?_, fun e he => ⟨?_, ?_⟩⟩, fun f hf => ⟨⟨(hdist f hf).1, (hdist f hf).2.1⟩,
    (hdist f hf).2.2⟩⟩, fun v => ?_⟩
  · -- at least four vertices: a vertex and its link
    let v₀ : Fin N.V := ⟨0, hV⟩
    have hnd : (v₀ :: (N.linkArcs v₀).map Prod.fst).Nodup := by
      refine List.nodup_cons.2 ⟨fun hm => ?_, starts_nodup_of_cycle (hL v₀)⟩
      obtain ⟨⟨a, b⟩, hab, ha⟩ := List.mem_map.1 hm
      exact hne v₀ a b hab ha
    have := hnd.length_le_card
    simp only [List.length_cons, List.length_map, Fintype.card_fin] at this
    linarith [hlen v₀]
  · -- each directed edge occurs once
    obtain ⟨x, y⟩ := e
    have hc := count_dedges_eq (N := N) x y N.faces hdist
    have hle : ((N.faces.filterMap (N.rotAt x)).countP fun a => a.1 == y) ≤ 1 :=
      countP_le_one_of_pairwise (g := Prod.fst) (List.pairwise_map.1 (starts_nodup_of_cycle (hL x)))
    have hpos : 0 < N.dedges.count (x, y) := List.count_pos_iff.2 he
    unfold Net.dedges at hpos ⊢
    rw [hc] at hpos ⊢
    unfold Net.linkArcs at hle
    omega
  · -- and its reverse occurs
    obtain ⟨x, y⟩ := e
    obtain ⟨z, hz⟩ := hstart x y he
    obtain ⟨w, hw⟩ := exists_end_of_cycle (hL x) hz
    exact (dedges_of_mem_linkArcs hw).2.2
  · -- every vertex starts a directed edge
    obtain ⟨⟨a, b⟩, hab⟩ : ∃ e, e ∈ N.linkArcs v := by
      cases h : N.linkArcs v with
      | nil => exact absurd h (linkArcs_ne_nil (hL v))
      | cons e rest => exact ⟨e, by simp⟩
    exact ⟨(v, a), (dedges_of_mem_linkArcs hab).1, rfl⟩

end FixedSep
