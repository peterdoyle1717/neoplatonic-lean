import FixedSep.Convex

/-!
# Links and degrees of nets

Link and degree packet of the fixed-separation theorem (G1 spec
`notes/g1-specs/2026-10-17-fixedsep-link.md`), blueprint nodes A2 and A3.

* Counting: `#directed edges = 3F = 2E`, the handshake `Σ deg = 2E`, the faces at a vertex are as
  many as its edges, and with Euler's formula `Σ (6 − deg) = 12`.
* Links: on a closed oriented net the arcs at a vertex have distinct starts and distinct ends, and
  every end is a start. Under `linkCycleB` every start has exact period the degree, and the arcs
  are the consecutive pairs of one cycle.
* Degrees: with connectivity and link cycles every degree is at least 3, a degree-3 vertex of a
  prime net forces the tetrahedron, and every vertex lies on a face missing any other vertex.
* Prime 6-nets with at least five vertices: degrees 4, 5, 6, `2 #deg4 + #deg5 = 12`, between 6
  and 12 cone points; no prime 6-net has five vertices.
-/

namespace FixedSep

variable {N : Net}

/-! ## Closed oriented nets -/

/-- The parts of `ClosedOriented` used below: directed edges occur once, their reverses occur,
and faces have distinct vertices. -/
theorem closedOriented_parts (hN : N.ClosedOriented) :
    N.dedges.Nodup ∧ (∀ e ∈ N.dedges, (e.2, e.1) ∈ N.dedges) ∧
      ∀ f ∈ N.faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1 := by
  unfold Net.ClosedOriented Net.closedOrientedB at hN
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_iff_mem,
    bne_iff_ne] at hN
  obtain ⟨⟨⟨-, hd⟩, hf⟩, -⟩ := hN
  refine ⟨List.nodup_iff_count_le_one.2 fun e => ?_, fun e he => (hd e he).2,
    fun f hf' => ⟨(hf f hf').1.1, (hf f hf').1.2, (hf f hf').2⟩⟩
  by_cases he : e ∈ N.dedges
  · exact (hd e he).1.le
  · rw [List.count_eq_zero_of_not_mem he]
    exact Nat.zero_le _

/-- The directed edges of the faces at different places of the face list are disjoint. -/
theorem faces_pairwise_disjoint (hN : N.ClosedOriented) :
    N.faces.Pairwise fun f g => List.Disjoint [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]
      [(g.1, g.2.1), (g.2.1, g.2.2), (g.2.2, g.1)] :=
  (List.nodup_flatMap.1 (closedOriented_parts hN).1).2

/-- A directed edge lies on only one face. -/
theorem face_eq_of_dedge (hN : N.ClosedOriented) {f g : Fin N.V × Fin N.V × Fin N.V}
    (hf : f ∈ N.faces) (hg : g ∈ N.faces) {d : Fin N.V × Fin N.V}
    (hdf : d ∈ [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)])
    (hdg : d ∈ [(g.1, g.2.1), (g.2.1, g.2.2), (g.2.2, g.1)]) : f = g := by
  by_contra hne
  exact (faces_pairwise_disjoint hN).forall (fun _ _ h => List.Disjoint.symm h) hf hg hne hdf hdg

/-- The ends of a directed edge differ. -/
theorem fst_ne_snd_of_mem_dedges (hN : N.ClosedOriented) {d : Fin N.V × Fin N.V}
    (hd : d ∈ N.dedges) : d.1 ≠ d.2 := by
  simp only [Net.dedges, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hd
  obtain ⟨f, hf, hd⟩ := hd
  obtain ⟨h1, h2, h3⟩ := (closedOriented_parts hN).2.2 f hf
  rcases hd with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

/-! ## Counting -/

/-- Three directed edges per face. -/
theorem length_dedges : N.dedges.length = 3 * N.faces.length := by
  simp [Net.dedges, List.length_flatMap, mul_comm]

theorem edgeOf_eq_or (d : Fin N.V × Fin N.V) : N.edgeOf d = d ∨ N.edgeOf d = (d.2, d.1) := by
  unfold Net.edgeOf
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem edgeOf_swap (d : Fin N.V × Fin N.V) : N.edgeOf (d.2, d.1) = N.edgeOf d := by
  obtain ⟨a, b⟩ := d
  unfold Net.edgeOf
  simp only
  split_ifs with h1 h2 h2
  · rw [le_antisymm h1 h2]
  · rfl
  · rfl
  · exact absurd (le_of_not_ge h1) h2

theorem eq_or_eq_swap_of_edgeOf_eq {d d' : Fin N.V × Fin N.V} (h : N.edgeOf d = N.edgeOf d') :
    d' = d ∨ d' = (d.2, d.1) := by
  rcases edgeOf_eq_or d with h1 | h1 <;> rcases edgeOf_eq_or d' with h2 | h2 <;>
    rw [h1, h2] at h
  · exact Or.inl h.symm
  · right
    rw [h]
  · right
    rw [← h]
  · left
    obtain ⟨a, b⟩ := d
    obtain ⟨a', b'⟩ := d'
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2.symm, h.1.symm⟩

theorem mem_edges {e : Fin N.V × Fin N.V} : e ∈ N.edges ↔ ∃ d ∈ N.dedges, N.edgeOf d = e := by
  simp [Net.edges, List.mem_dedup]

/-- Edges have distinct ends. -/
theorem fst_ne_snd_of_mem_edges (hN : N.ClosedOriented) {e : Fin N.V × Fin N.V}
    (he : e ∈ N.edges) : e.1 ≠ e.2 := by
  obtain ⟨d, hd, rfl⟩ := mem_edges.1 he
  have := fst_ne_snd_of_mem_dedges hN hd
  rcases edgeOf_eq_or d with h | h <;> rw [h]
  · exact this
  · exact this.symm

/-- The directed edges out of `v` correspond to the edges at `v`. -/
theorem length_out_eq_deg (hN : N.ClosedOriented) (v : Fin N.V) :
    (N.dedges.filter fun e => e.1 == v).length = N.deg v := by
  obtain ⟨hnd, hrev, -⟩ := closedOriented_parts hN
  unfold Net.deg
  have hend : N.edges.Nodup := List.nodup_dedup _
  rw [← List.toFinset_card_of_nodup (hnd.filter _), ← List.toFinset_card_of_nodup (hend.filter _)]
  apply Finset.card_nbij N.edgeOf
  · intro d hd
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, beq_iff_eq,
      Bool.or_eq_true] at hd ⊢
    refine ⟨mem_edges.2 ⟨d, hd.1, rfl⟩, ?_⟩
    rcases edgeOf_eq_or d with h | h <;> rw [h]
    · exact Or.inl hd.2
    · exact Or.inr hd.2
  · intro d hd d' hd' h
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, beq_iff_eq] at hd hd'
    rcases eq_or_eq_swap_of_edgeOf_eq h with h' | h'
    · exact h'.symm
    · exfalso
      apply fst_ne_snd_of_mem_dedges hN hd.1
      rw [hd.2, ← hd'.2, h']
  · intro e he
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, beq_iff_eq,
      Bool.or_eq_true] at he
    obtain ⟨he, hv⟩ := he
    obtain ⟨d, hd, rfl⟩ := mem_edges.1 he
    have hv' : d.1 = v ∨ d.2 = v := by
      rcases edgeOf_eq_or d with h | h <;> rw [h] at hv
      · exact hv
      · exact hv.symm
    rcases hv' with hv' | hv'
    · exact ⟨d, by simp [hd, hv'], rfl⟩
    · have hr := hrev d hd
      rw [hv'] at hr
      exact ⟨(d.2, d.1), by simp [hr, hv'], edgeOf_swap d⟩

theorem sum_length_filter_fst {n : ℕ} (L : List (Fin n × Fin n)) :
    ∑ v : Fin n, (L.filter fun e => e.1 == v).length = L.length := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [← List.countP_eq_length_filter, List.countP_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ih]
    simp

theorem sum_length_filter_ends {n : ℕ} :
    ∀ L : List (Fin n × Fin n), (∀ e ∈ L, e.1 ≠ e.2) →
      ∑ v : Fin n, (L.filter fun e => e.1 == v || e.2 == v).length = 2 * L.length
  | [], _ => by simp
  | e :: L, hL => by
    have ih := sum_length_filter_ends L fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have he := hL e List.mem_cons_self
    have key : ∀ v : Fin n, (if (e.1 == v || e.2 == v) = true then 1 else 0) =
        (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) := by
      intro v
      by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v
      · exact absurd (h1.trans h2.symm) he
      all_goals simp [h1, h2]
    simp only [← List.countP_eq_length_filter, List.countP_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ih, Finset.sum_congr rfl fun v _ => key v,
      Finset.sum_add_distrib]
    simp
    ring

/-- The handshake: `Σ deg = 2E`. -/
theorem sum_deg (hN : N.ClosedOriented) : ∑ v, N.deg v = 2 * N.edges.length :=
  sum_length_filter_ends _ fun _ he => fst_ne_snd_of_mem_edges hN he

/-- `#directed edges = 2E`. -/
theorem length_dedges_eq (hN : N.ClosedOriented) : N.dedges.length = 2 * N.edges.length := by
  rw [← sum_deg hN, ← sum_length_filter_fst N.dedges]
  exact Finset.sum_congr rfl fun v _ => length_out_eq_deg hN v

/-- Per face: the arc at `v` and the directed edges out of `v`. -/
theorem length_filterMap_rotAt (v : Fin N.V) :
    ∀ l : List (Fin N.V × Fin N.V × Fin N.V),
      (∀ f ∈ l, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) →
      (l.filterMap (N.rotAt v)).length =
        ((l.flatMap fun f => [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]).filter
          fun e => e.1 == v).length
  | [], _ => rfl
  | f :: l, hl => by
    have ih := length_filterMap_rotAt v l fun g hg => hl g (List.mem_cons_of_mem _ hg)
    obtain ⟨h1, h2, h3⟩ := hl f List.mem_cons_self
    obtain ⟨a, b, c⟩ := f
    simp only at h1 h2 h3
    rw [List.flatMap_cons, List.filter_append, List.length_append, ← ih, List.filterMap_cons]
    by_cases ha : a = v
    · subst ha
      simp [Net.rotAt, Ne.symm h1, h3]
      omega
    by_cases hb : b = v
    · subst hb
      simp [Net.rotAt, ha, Ne.symm h2]
      omega
    by_cases hc : c = v
    · subst hc
      simp [Net.rotAt, ha, hb]
      omega
    simp [Net.rotAt, ha, hb, hc]

/-- The faces at `v` are as many as the edges at `v`. -/
theorem length_linkArcs (hN : N.ClosedOriented) (v : Fin N.V) :
    (N.linkArcs v).length = N.deg v :=
  (length_filterMap_rotAt v N.faces (closedOriented_parts hN).2.2).trans (length_out_eq_deg hN v)

/-- With Euler's formula: `Σ (6 − deg) = 12`. -/
theorem sum_six_sub_deg (hN : N.ClosedOriented) (hE : N.eulerB = true) :
    ∑ v, (6 - (N.deg v : ℤ)) = 12 := by
  have h1 := length_dedges (N := N)
  have h2 := length_dedges_eq hN
  have h3 := sum_deg hN
  have hE' : N.V + N.faces.length = N.edges.length + 2 := by
    simpa [Net.eulerB] using hE
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, h3]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  omega

/-! ## Graph and connectivity -/

theorem graph_adj_iff_adjB (N : Net) (a b : Fin N.V) :
    N.graph.Adj a b ↔ a ≠ b ∧ N.adjB a b = true := by
  simp [Net.graph, Net.adjB, SimpleGraph.fromRel_adj]

theorem adjB_comm (a b : Fin N.V) : N.adjB a b = N.adjB b a := by
  unfold Net.adjB
  exact Bool.or_comm _ _

theorem mem_of_mem_reach {T : Finset (Fin N.V)} (hcl : ∀ u w, u ∈ T → N.adjB u w = true → w ∈ T)
    {v₀ : Fin N.V} (h0 : v₀ ∈ T) : ∀ k, ∀ w ∈ N.reach v₀ k, w ∈ T
  | 0, w, hw => by
    simp only [Net.reach, List.mem_singleton] at hw
    exact hw ▸ h0
  | k + 1, w, hw => by
    simp only [Net.reach, List.mem_append, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true, List.any_eq_true] at hw
    rcases hw with hw | ⟨-, u, hu, huw⟩
    · exact mem_of_mem_reach hcl h0 k w hw
    · exact hcl u w (mem_of_mem_reach hcl h0 k u hu) huw

/-- A nonempty adjacency-closed set of vertices of a connected net is everything. -/
theorem eq_univ_of_adj_closed (hC : N.connectedB = true) {s : Finset (Fin N.V)}
    (hne : s.Nonempty) (hcl : ∀ u w, u ∈ s → N.adjB u w = true → w ∈ s) :
    s = Finset.univ := by
  obtain ⟨x, hx⟩ := hne
  have hV : 0 < N.V := x.pos
  unfold Net.connectedB at hC
  rw [dif_pos hV] at hC
  simp only [List.all_eq_true, List.mem_finRange, true_implies, List.contains_iff_mem] at hC
  by_cases h0 : (⟨0, hV⟩ : Fin N.V) ∈ s
  · exact Finset.eq_univ_of_forall fun w => mem_of_mem_reach hcl h0 _ w (hC w)
  · exfalso
    have hcl' : ∀ u w, u ∈ sᶜ → N.adjB u w = true → w ∈ sᶜ := by
      intro u w hu huw
      rw [Finset.mem_compl] at hu ⊢
      exact fun hw => hu (hcl w u hw (by rw [adjB_comm]; exact huw))
    exact Finset.mem_compl.1 (mem_of_mem_reach hcl' (Finset.mem_compl.2 h0) _ x (hC x)) hx

/-! ## Links -/

/-- Reading a face from `v`. -/
theorem rotAt_eq_some {v : Fin N.V} {f : Fin N.V × Fin N.V × Fin N.V} {x y : Fin N.V}
    (h : N.rotAt v f = some (x, y)) : f = (v, x, y) ∨ f = (y, v, x) ∨ f = (x, y, v) := by
  obtain ⟨a, b, c⟩ := f
  unfold Net.rotAt at h
  split_ifs at h with h1 h2 h3
  · cases h
    simp only at h1
    subst h1
    exact Or.inl rfl
  · cases h
    simp only at h2
    subst h2
    exact Or.inr (Or.inl rfl)
  · cases h
    simp only at h3
    subst h3
    exact Or.inr (Or.inr rfl)

/-- An arc `x → y` at `v` is a face `(v, x, y)` up to rotation. -/
theorem mem_linkArcs_iff (hN : N.ClosedOriented) {v x y : Fin N.V} :
    (x, y) ∈ N.linkArcs v ↔ (v, x, y) ∈ N.faces ∨ (y, v, x) ∈ N.faces ∨ (x, y, v) ∈ N.faces := by
  have hd := (closedOriented_parts hN).2.2
  constructor
  · intro h
    obtain ⟨f, hf, hfv⟩ := List.mem_filterMap.1 h
    rcases rotAt_eq_some hfv with rfl | rfl | rfl
    · exact Or.inl hf
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr hf)
  · intro h
    refine List.mem_filterMap.2 ?_
    rcases h with h | h | h
    · exact ⟨_, h, by simp [Net.rotAt]⟩
    · obtain ⟨h1, -, -⟩ := hd _ h
      simp only at h1
      exact ⟨_, h, by simp [Net.rotAt, h1]⟩
    · obtain ⟨-, h2, h3⟩ := hd _ h
      simp only at h2 h3
      exact ⟨_, h, by simp [Net.rotAt, Ne.symm h3, h2]⟩

/-- Arcs rotate: `x → y` at `v` iff `y → v` at `x`. -/
theorem mem_linkArcs_rotate (hN : N.ClosedOriented) {v x y : Fin N.V} :
    (x, y) ∈ N.linkArcs v ↔ (y, v) ∈ N.linkArcs x := by
  rw [mem_linkArcs_iff hN, mem_linkArcs_iff hN]
  tauto

/-- The three directed edges of the face of an arc. -/
theorem dedges_of_mem_linkArcs {v x y : Fin N.V} (h : (x, y) ∈ N.linkArcs v) :
    (v, x) ∈ N.dedges ∧ (x, y) ∈ N.dedges ∧ (y, v) ∈ N.dedges := by
  obtain ⟨f, hf, hfv⟩ := List.mem_filterMap.1 h
  have key : ∀ d ∈ [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)], d ∈ N.dedges :=
    fun d hd => List.mem_flatMap.2 ⟨f, hf, hd⟩
  rcases rotAt_eq_some hfv with rfl | rfl | rfl <;>
    exact ⟨key _ (by simp), key _ (by simp), key _ (by simp)⟩

/-- The vertices of an arc and its vertex are distinct. -/
theorem ne_of_mem_linkArcs (hN : N.ClosedOriented) {v x y : Fin N.V}
    (h : (x, y) ∈ N.linkArcs v) : v ≠ x ∧ x ≠ y ∧ y ≠ v := by
  obtain ⟨h1, h2, h3⟩ := dedges_of_mem_linkArcs h
  exact ⟨fst_ne_snd_of_mem_dedges hN h1, fst_ne_snd_of_mem_dedges hN h2,
    fst_ne_snd_of_mem_dedges hN h3⟩

/-- A directed edge out of `v` starts an arc at `v`. -/
theorem exists_linkArcs_of_dedge (hN : N.ClosedOriented) {v x : Fin N.V}
    (h : (v, x) ∈ N.dedges) : ∃ y, (x, y) ∈ N.linkArcs v := by
  simp only [Net.dedges, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at h
  obtain ⟨⟨a, b, c⟩, hf, h⟩ := h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨c, (mem_linkArcs_iff hN).2 (Or.inl hf)⟩
  · exact ⟨a, (mem_linkArcs_iff hN).2 (Or.inr (Or.inl hf))⟩
  · exact ⟨b, (mem_linkArcs_iff hN).2 (Or.inr (Or.inr hf))⟩

/-- Every arc end is an arc start. -/
theorem exists_linkArcs_of_end (hN : N.ClosedOriented) {v x y : Fin N.V}
    (h : (x, y) ∈ N.linkArcs v) : ∃ z, (y, z) ∈ N.linkArcs v :=
  exists_linkArcs_of_dedge hN ((closedOriented_parts hN).2.1 _ (dedges_of_mem_linkArcs h).2.2)

/-- A neighbour of `u` starts an arc at `u`. -/
theorem exists_linkArcs_of_adjB (hN : N.ClosedOriented) {u w : Fin N.V}
    (h : N.adjB u w = true) : ∃ y, (w, y) ∈ N.linkArcs u := by
  unfold Net.adjB at h
  simp only [Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact exists_linkArcs_of_dedge hN h
  · exact exists_linkArcs_of_dedge hN ((closedOriented_parts hN).2.1 _ h)

/-- Arcs at `v` with the same start are equal. -/
theorem linkArcs_start_unique (hN : N.ClosedOriented) {v x y y' : Fin N.V}
    (h : (x, y) ∈ N.linkArcs v) (h' : (x, y') ∈ N.linkArcs v) : y = y' := by
  obtain ⟨f, hf, hfv⟩ := List.mem_filterMap.1 h
  obtain ⟨g, hg, hgv⟩ := List.mem_filterMap.1 h'
  have hfg : f = g := face_eq_of_dedge hN hf hg (d := (v, x))
    (by rcases rotAt_eq_some hfv with rfl | rfl | rfl <;> simp)
    (by rcases rotAt_eq_some hgv with rfl | rfl | rfl <;> simp)
  subst hfg
  rw [hfv] at hgv
  simpa using hgv

/-- Arcs at `v` with the same end are equal. -/
theorem linkArcs_end_unique (hN : N.ClosedOriented) {v x x' y : Fin N.V}
    (h : (x, y) ∈ N.linkArcs v) (h' : (x', y) ∈ N.linkArcs v) : x = x' := by
  obtain ⟨f, hf, hfv⟩ := List.mem_filterMap.1 h
  obtain ⟨g, hg, hgv⟩ := List.mem_filterMap.1 h'
  have hfg : f = g := face_eq_of_dedge hN hf hg (d := (y, v))
    (by rcases rotAt_eq_some hfv with rfl | rfl | rfl <;> simp)
    (by rcases rotAt_eq_some hgv with rfl | rfl | rfl <;> simp)
  subst hfg
  rw [hfv] at hgv
  simpa using hgv

/-- The arcs at `v` have pairwise distinct starts (at different places of the list). -/
theorem linkArcs_pairwise_start (hN : N.ClosedOriented) (v : Fin N.V) :
    (N.linkArcs v).Pairwise fun e e' => e.1 ≠ e'.1 := by
  unfold Net.linkArcs
  rw [List.pairwise_filterMap]
  refine (faces_pairwise_disjoint hN).imp ?_
  intro f g hfg b hb b' hb' heq
  obtain ⟨x, y⟩ := b
  obtain ⟨x', y'⟩ := b'
  simp only at heq
  subst heq
  apply hfg (a := (v, x))
  · rcases rotAt_eq_some hb with rfl | rfl | rfl <;> simp
  · rcases rotAt_eq_some hb' with rfl | rfl | rfl <;> simp

theorem starts_nodup (hN : N.ClosedOriented) (v : Fin N.V) :
    ((N.linkArcs v).map Prod.fst).Nodup :=
  List.pairwise_map.2 (linkArcs_pairwise_start hN v)

theorem linkArcs_nodup (hN : N.ClosedOriented) (v : Fin N.V) : (N.linkArcs v).Nodup :=
  (linkArcs_pairwise_start hN v).imp fun h hab => h (by rw [hab])

/-- (8) The successor of an arc start is the arc end. -/
theorem linkNext_eq_of_mem (hN : N.ClosedOriented) {v x y : Fin N.V}
    (hxy : (x, y) ∈ N.linkArcs v) : N.linkNext v x = y := by
  unfold Net.linkNext
  split
  · rename_i e he
    have hmem := List.mem_of_find?_eq_some he
    have hx := List.find?_some he
    simp only [beq_iff_eq] at hx
    obtain ⟨e1, e2⟩ := e
    simp only at hx ⊢
    subst hx
    exact linkArcs_start_unique hN hmem hxy
  · rename_i he
    rw [List.find?_eq_none] at he
    exact absurd (he _ hxy) (by simp)

theorem starts_closed (hN : N.ClosedOriented) {v s : Fin N.V}
    (hs : s ∈ (N.linkArcs v).map Prod.fst) : N.linkNext v s ∈ (N.linkArcs v).map Prod.fst := by
  obtain ⟨⟨s', t⟩, hst, rfl⟩ := List.mem_map.1 hs
  rw [linkNext_eq_of_mem hN hst]
  obtain ⟨z, hz⟩ := exists_linkArcs_of_end hN hst
  exact List.mem_map.2 ⟨_, hz, rfl⟩

theorem linkIter_eq_iterate (v a : Fin N.V) (k : ℕ) : N.linkIter v a k = (N.linkNext v)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

theorem minimalPeriod_eq_of_exact {α : Type*} {f : α → α} {x : α} {n : ℕ} (hn : 0 < n)
    (hx : f^[n] x = x) (hk : ∀ k, 0 < k → k < n → f^[k] x ≠ x) :
    Function.minimalPeriod f x = n := by
  have hp : Function.IsPeriodicPt f n x := hx
  by_contra hne
  exact hk _ (hp.minimalPeriod_pos hn) (lt_of_le_of_ne (hp.minimalPeriod_le hn) hne)
    Function.iterate_minimalPeriod

/-- An orbit of exact period `#S` inside a duplicate-free list `S` exhausts it. -/
theorem orbit_exhausts {α : Type*} [DecidableEq α] {f : α → α} {S : List α} (hS : S.Nodup)
    (hmap : ∀ x ∈ S, f x ∈ S) {x₀ : α} (hx₀ : x₀ ∈ S)
    (hper : Function.minimalPeriod f x₀ = S.length) :
    ∀ s ∈ S, ∃ k < S.length, f^[k] x₀ = s := by
  have hiter : ∀ k, f^[k] x₀ ∈ S := by
    intro k
    induction k with
    | zero => simpa using hx₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hmap _ ih
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := x₀)
  rw [hper] at hinj
  have hcard : ((Finset.range S.length).image fun k => f^[k] x₀).card = S.length := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact hinj (by simpa using hi) (by simpa using hj) hij
  have hsub : ((Finset.range S.length).image fun k => f^[k] x₀) ⊆ S.toFinset := by
    intro y hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
    exact List.mem_toFinset.2 (hiter k)
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [List.toFinset_card_of_nodup hS, hcard])
  intro s hs
  have hs' : s ∈ ((Finset.range S.length).image fun k => f^[k] x₀) :=
    heq ▸ List.mem_toFinset.2 hs
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs'
  exact ⟨k, Finset.mem_range.1 hk, rfl⟩

theorem exists_of_linkCycleB {v : Fin N.V} (hL : N.linkCycleB v = true) :
    ∃ e ∈ N.linkArcs v,
      (∀ k, 0 < k → k < (N.linkArcs v).length → N.linkIter v e.1 k ≠ e.1) ∧
        N.linkIter v e.1 (N.linkArcs v).length = e.1 := by
  unfold Net.linkCycleB at hL
  split at hL
  · simp at hL
  · rename_i e rest heq
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne] at hL
    refine ⟨e, by rw [heq]; simp, fun k hk hkn => ?_, hL.2⟩
    rcases hL.1 k hkn with h | h
    · omega
    · exact h

/-- Under `linkCycleB v`, every arc start at `v` has minimal period the number of arcs. -/
theorem minimalPeriod_linkNext (hN : N.ClosedOriented) {v : Fin N.V}
    (hL : N.linkCycleB v = true) {x y : Fin N.V} (hxy : (x, y) ∈ N.linkArcs v) :
    Function.minimalPeriod (N.linkNext v) x = (N.linkArcs v).length := by
  obtain ⟨e, he, hk, hn⟩ := exists_of_linkCycleB hL
  have hpos : 0 < (N.linkArcs v).length := List.length_pos_of_mem he
  simp only [linkIter_eq_iterate] at hk hn
  have hmp := minimalPeriod_eq_of_exact hpos hn hk
  obtain ⟨i, -, hi⟩ := orbit_exhausts (starts_nodup hN v) (fun s hs => starts_closed hN hs)
    (List.mem_map.2 ⟨e, he, rfl⟩) (by rw [hmp, List.length_map]) x
    (List.mem_map.2 ⟨_, hxy, rfl⟩)
  rw [← hi, Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts hpos hn), hmp]

/-- (9) Under `linkCycleB v`, every arc start has exact period the number of arcs. -/
theorem linkIter_exact_period (hN : N.ClosedOriented) {v : Fin N.V}
    (hL : N.linkCycleB v = true) {x y : Fin N.V} (hxy : (x, y) ∈ N.linkArcs v) :
    N.linkIter v x (N.linkArcs v).length = x ∧
      ∀ k, 0 < k → k < (N.linkArcs v).length → N.linkIter v x k ≠ x := by
  have hmp := minimalPeriod_linkNext hN hL hxy
  simp only [linkIter_eq_iterate]
  refine ⟨?_, fun k hk hkn hfix => ?_⟩
  · rw [← hmp]
    exact Function.iterate_minimalPeriod
  · have := Function.IsPeriodicPt.minimalPeriod_le hk hfix
    omega

/-- Iterates of an arc start are arc starts. -/
theorem iterate_mem_starts (hN : N.ClosedOriented) {v a : Fin N.V}
    (ha : a ∈ (N.linkArcs v).map Prod.fst) (k : ℕ) :
    (N.linkNext v)^[k] a ∈ (N.linkArcs v).map Prod.fst := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact starts_closed hN ih

/-- Under `linkCycleB v`, every arc start lies on the successor orbit of any one. -/
theorem exists_iterate_eq_of_linkCycleB (hN : N.ClosedOriented) {v : Fin N.V}
    (hL : N.linkCycleB v = true) {a b x y : Fin N.V} (hab : (a, b) ∈ N.linkArcs v)
    (hxy : (x, y) ∈ N.linkArcs v) :
    ∃ k < (N.linkArcs v).length, (N.linkNext v)^[k] a = x := by
  obtain ⟨k, hk, hk'⟩ := orbit_exhausts (starts_nodup hN v) (fun s hs => starts_closed hN hs)
    (List.mem_map.2 ⟨_, hab, rfl⟩)
    (by rw [minimalPeriod_linkNext hN hL hab, List.length_map]) x (List.mem_map.2 ⟨_, hxy, rfl⟩)
  exact ⟨k, by simpa using hk, hk'⟩

/-- (10) Under `linkCycleB v`, the arcs at `v` are the consecutive pairs of one cycle. -/
theorem linkArcs_perm_cycle (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {a b : Fin N.V} (hab : (a, b) ∈ N.linkArcs v) :
    ((List.range (N.linkArcs v).length).map fun k =>
      (N.linkIter v a k, N.linkIter v a (k + 1))).Perm (N.linkArcs v) := by
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := N.linkNext v) (x := a)
  rw [minimalPeriod_linkNext hN hL hab] at hinj
  have hnd : ((List.range (N.linkArcs v).length).map fun k =>
      (N.linkIter v a k, N.linkIter v a (k + 1))).Nodup := by
    refine List.Nodup.map_on ?_ (List.nodup_range)
    intro i hi j hj hij
    simp only [Prod.mk.injEq, linkIter_eq_iterate] at hij
    exact hinj (by simpa using hi) (by simpa using hj) hij.1
  rw [List.perm_ext_iff_of_nodup hnd (linkArcs_nodup hN v)]
  intro ⟨p, q⟩
  simp only [List.mem_map, List.mem_range, Prod.mk.injEq, linkIter_eq_iterate]
  constructor
  · rintro ⟨k, hk, rfl, rfl⟩
    obtain ⟨⟨s, t⟩, hst, hs⟩ :=
      List.mem_map.1 (iterate_mem_starts hN (List.mem_map.2 ⟨_, hab, rfl⟩) k)
    simp only at hs
    rw [Function.iterate_succ_apply', ← hs, linkNext_eq_of_mem hN hst]
    exact hst
  · intro hpq
    obtain ⟨k, hk, hk'⟩ := exists_iterate_eq_of_linkCycleB hN hL hab hpq
    refine ⟨k, hk, hk', ?_⟩
    rw [Function.iterate_succ_apply', hk', linkNext_eq_of_mem hN hpq]

/-- The arcs at `v` have pairwise distinct ends (at different places of the list). -/
theorem linkArcs_pairwise_end (hN : N.ClosedOriented) (v : Fin N.V) :
    (N.linkArcs v).Pairwise fun e e' => e.2 ≠ e'.2 := by
  unfold Net.linkArcs
  rw [List.pairwise_filterMap]
  refine (faces_pairwise_disjoint hN).imp ?_
  intro f g hfg b hb b' hb' heq
  obtain ⟨x, y⟩ := b
  obtain ⟨x', y'⟩ := b'
  simp only at heq
  subst heq
  apply hfg (a := (y, v))
  · rcases rotAt_eq_some hb with rfl | rfl | rfl <;> simp
  · rcases rotAt_eq_some hb' with rfl | rfl | rfl <;> simp

/-! ## Degrees -/

/-- Under `linkCycleB u`, a set containing one arc start and closed under the successor contains
every arc start. -/
theorem start_mem_of_closed (hN : N.ClosedOriented) {u : Fin N.V} (hL : N.linkCycleB u = true)
    {p q : Fin N.V} (hpq : (p, q) ∈ N.linkArcs u) {A : Finset (Fin N.V)} (hp : p ∈ A)
    (hA : ∀ s ∈ A, N.linkNext u s ∈ A) {x y : Fin N.V} (hxy : (x, y) ∈ N.linkArcs u) :
    x ∈ A := by
  have hall : ∀ k, (N.linkNext u)^[k] p ∈ A := by
    intro k
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hA _ ih
  obtain ⟨k, -, hk⟩ := exists_iterate_eq_of_linkCycleB hN hL hpq hxy
  exact hk ▸ hall k

theorem start_eq_of_two_cycle (hN : N.ClosedOriented) {u : Fin N.V} (hL : N.linkCycleB u = true)
    {p q : Fin N.V} (hpq : (p, q) ∈ N.linkArcs u) (hqp : (q, p) ∈ N.linkArcs u)
    {x y : Fin N.V} (hxy : (x, y) ∈ N.linkArcs u) : x = p ∨ x = q := by
  have := start_mem_of_closed hN hL hpq (A := {p, q}) (by simp) (by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · rw [linkNext_eq_of_mem hN hpq]
      simp
    · rw [linkNext_eq_of_mem hN hqp]
      simp) hxy
  simpa using this

theorem start_eq_of_three_cycle (hN : N.ClosedOriented) {u : Fin N.V}
    (hL : N.linkCycleB u = true) {p q r : Fin N.V} (hpq : (p, q) ∈ N.linkArcs u)
    (hqr : (q, r) ∈ N.linkArcs u) (hrp : (r, p) ∈ N.linkArcs u)
    {x y : Fin N.V} (hxy : (x, y) ∈ N.linkArcs u) : x = p ∨ x = q ∨ x = r := by
  have := start_mem_of_closed hN hL hpq (A := {p, q, r}) (by simp) (by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · rw [linkNext_eq_of_mem hN hpq]
      simp
    · rw [linkNext_eq_of_mem hN hqr]
      simp
    · rw [linkNext_eq_of_mem hN hrp]
      simp) hxy
  simpa using this

/-- (11) With connectivity and link cycles, every degree is at least 3. -/
theorem three_le_deg (hN : N.ClosedOriented) (hC : N.connectedB = true)
    (hL : ∀ w, N.linkCycleB w = true) (v : Fin N.V) : 3 ≤ N.deg v := by
  rw [← length_linkArcs hN v]
  by_contra hlt
  push Not at hlt
  obtain ⟨⟨a, b⟩, hab, -, -⟩ := exists_of_linkCycleB (hL v)
  obtain ⟨hva, hab', hbv⟩ := ne_of_mem_linkArcs hN hab
  obtain ⟨hper, -⟩ := linkIter_exact_period hN (hL v) hab
  have h1 : N.linkIter v a 1 = b := linkNext_eq_of_mem hN hab
  have hn0 : 0 < (N.linkArcs v).length := List.length_pos_of_mem hab
  have hn2 : (N.linkArcs v).length = 2 := by
    rcases (by omega : (N.linkArcs v).length = 1 ∨ (N.linkArcs v).length = 2) with h | h
    · rw [h, h1] at hper
      exact absurd hper.symm hab'
    · exact h
  rw [hn2] at hper
  have h2 : N.linkNext v b = a := by
    rw [← h1]
    exact hper
  obtain ⟨c, hbc⟩ := exists_linkArcs_of_end hN hab
  have hca : c = a := (linkNext_eq_of_mem hN hbc).symm.trans h2
  rw [hca] at hbc
  have hbva : (b, v) ∈ N.linkArcs a := (mem_linkArcs_rotate hN).1 hab
  have havb : (a, v) ∈ N.linkArcs b := (mem_linkArcs_rotate hN).1 hbc
  have hvba : (v, b) ∈ N.linkArcs a := (mem_linkArcs_rotate hN).1 havb
  have hvab : (v, a) ∈ N.linkArcs b := (mem_linkArcs_rotate hN).1 hbva
  have hT : ∀ u w, u ∈ ({v, a, b} : Finset (Fin N.V)) → N.adjB u w = true →
      w ∈ ({v, a, b} : Finset (Fin N.V)) := by
    intro u w hu huw
    obtain ⟨y, hy⟩ := exists_linkArcs_of_adjB hN huw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with hu | hu | hu <;> rw [hu] at hy
    · rcases start_eq_of_two_cycle hN (hL _) hab hbc hy with h | h <;> simp [h]
    · rcases start_eq_of_two_cycle hN (hL _) hbva hvba hy with h | h <;> simp [h]
    · rcases start_eq_of_two_cycle hN (hL _) havb hvab hy with h | h <;> simp [h]
  have huniv := eq_univ_of_adj_closed hC ⟨v, by simp⟩ hT
  have hcard : (Finset.univ : Finset (Fin N.V)).card ≤ 3 := huniv ▸ Finset.card_le_three
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have := four_le_of_closedOriented hN
  omega

theorem adjB_of_dedge {x y : Fin N.V} (h : (x, y) ∈ N.dedges) :
    N.adjB x y = true ∧ N.adjB y x = true := by
  unfold Net.adjB
  simp [h]

/-- (12) With connectivity and link cycles, a degree-3 vertex of a prime net forces the
tetrahedron. -/
theorem V_eq_four_of_deg_eq_three (hN : N.ClosedOriented) (hC : N.connectedB = true)
    (hL : ∀ w, N.linkCycleB w = true) (hP : N.IsPrime) (v : Fin N.V) (h : N.deg v = 3) :
    N.V = 4 := by
  rw [← length_linkArcs hN v] at h
  obtain ⟨⟨a, b⟩, hab, -, -⟩ := exists_of_linkCycleB (hL v)
  obtain ⟨hper, hk⟩ := linkIter_exact_period hN (hL v) hab
  rw [h] at hper hk
  obtain ⟨c, hbc⟩ := exists_linkArcs_of_end hN hab
  obtain ⟨d, hcd⟩ := exists_linkArcs_of_end hN hbc
  have h1 : N.linkIter v a 1 = b := linkNext_eq_of_mem hN hab
  have h2 : N.linkIter v a 2 = c := by
    show N.linkNext v (N.linkIter v a 1) = c
    rw [h1]
    exact linkNext_eq_of_mem hN hbc
  have h3 : N.linkIter v a 3 = d := by
    show N.linkNext v (N.linkIter v a 2) = d
    rw [h2]
    exact linkNext_eq_of_mem hN hcd
  have hda : d = a := h3.symm.trans hper
  rw [hda] at hcd
  have hab' : a ≠ b := fun e => hk 1 (by omega) (by omega) (h1.trans e.symm)
  have hac : a ≠ c := fun e => hk 2 (by omega) (by omega) (h2.trans e.symm)
  have hbc' : b ≠ c := (ne_of_mem_linkArcs hN hbc).2.1
  have hvc : v ≠ c := (ne_of_mem_linkArcs hN hcd).1
  have hbva : (b, v) ∈ N.linkArcs a := (mem_linkArcs_rotate hN).1 hab
  -- primality: a face on `{a, b, c}`; it is `(a, c, b)` up to rotation
  have hP' := hP
  unfold Net.IsPrime Net.isPrimeB at hP'
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hP'
  have hF := hP' a b c
  simp [hab', hbc', hac, (adjB_of_dedge (dedges_of_mem_linkArcs hab).2.1).1,
    (adjB_of_dedge (dedges_of_mem_linkArcs hbc).2.1).1,
    (adjB_of_dedge (dedges_of_mem_linkArcs hcd).2.1).2] at hF
  obtain ⟨f1, f2, f3, hf, ⟨ha, hb⟩, hc⟩ := hF
  have key : (b, c) ∈ N.linkArcs a ∨ (c, b) ∈ N.linkArcs a := by
    rw [mem_linkArcs_iff hN, mem_linkArcs_iff hN]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab'
      | exact absurd rfl hbc'
      | exact absurd rfl hac
      | simp only [hf, true_or, or_true]
  have hcb : (c, b) ∈ N.linkArcs a := by
    rcases key with key | key
    · exact absurd (linkArcs_start_unique hN key hbva).symm hvc
    · exact key
  clear key ha hb hc hf
  -- the links of `a`, `b`, `c` are 3-cycles
  have hvca : (v, c) ∈ N.linkArcs a := (mem_linkArcs_rotate hN).1 ((mem_linkArcs_rotate hN).1 hcd)
  have hvab : (v, a) ∈ N.linkArcs b := (mem_linkArcs_rotate hN).1 hbva
  have hcvb : (c, v) ∈ N.linkArcs b := (mem_linkArcs_rotate hN).1 hbc
  have hbac : (b, a) ∈ N.linkArcs c := (mem_linkArcs_rotate hN).1 hcb
  have hacb : (a, c) ∈ N.linkArcs b := (mem_linkArcs_rotate hN).1 hbac
  have hvbc : (v, b) ∈ N.linkArcs c := (mem_linkArcs_rotate hN).1 hcvb
  have havc : (a, v) ∈ N.linkArcs c := (mem_linkArcs_rotate hN).1 hcd
  have hT : ∀ u w, u ∈ ({v, a, b, c} : Finset (Fin N.V)) → N.adjB u w = true →
      w ∈ ({v, a, b, c} : Finset (Fin N.V)) := by
    intro u w hu huw
    obtain ⟨y, hy⟩ := exists_linkArcs_of_adjB hN huw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with hu | hu | hu | hu <;> rw [hu] at hy
    · rcases start_eq_of_three_cycle hN (hL _) hab hbc hcd hy with h | h | h <;> simp [h]
    · rcases start_eq_of_three_cycle hN (hL _) hbva hvca hcb hy with h | h | h <;> simp [h]
    · rcases start_eq_of_three_cycle hN (hL _) hvab hacb hcvb hy with h | h | h <;> simp [h]
    · rcases start_eq_of_three_cycle hN (hL _) hvbc hbac havc hy with h | h | h <;> simp [h]
  have huniv := eq_univ_of_adj_closed hC ⟨v, by simp⟩ hT
  have hcard : (Finset.univ : Finset (Fin N.V)).card ≤ 4 := huniv ▸ Finset.card_le_four
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have := four_le_of_closedOriented hN
  omega

theorem countP_le_one_of_pairwise {α β : Type*} [DecidableEq β] {g : α → β} {b : β} :
    ∀ {l : List α}, l.Pairwise (fun x y => g x ≠ g y) → l.countP (fun x => g x == b) ≤ 1
  | [], _ => by simp
  | x :: l, hp => by
    rw [List.countP_cons]
    by_cases hx : g x = b
    · have : l.countP (fun x => g x == b) = 0 := by
        rw [List.countP_eq_zero]
        intro y hy hyb
        simp only [beq_iff_eq] at hyb
        exact List.rel_of_pairwise_cons hp hy (hx.trans hyb.symm)
      simp [this, hx]
    · have := countP_le_one_of_pairwise (g := g) (b := b) (List.Pairwise.of_cons hp)
      simp [hx]
      exact this

/-- (13) Every vertex `u` lies on a face missing any other vertex `v`. -/
theorem exists_face_through_off_of_ne (hN : N.ClosedOriented) (hC : N.connectedB = true)
    (hL : ∀ w, N.linkCycleB w = true) {u v : Fin N.V} (huv : u ≠ v) :
    ∃ f ∈ N.faces, (u = f.1 ∨ u = f.2.1 ∨ u = f.2.2) ∧ OffFace f v := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ e ∈ N.linkArcs u, e.1 = v ∨ e.2 = v := by
    intro ⟨x, y⟩ hxy
    obtain ⟨f, hf, hfv⟩ := List.mem_filterMap.1 hxy
    simp only
    by_contra hne
    push Not at hne
    rcases rotAt_eq_some hfv with rfl | rfl | rfl
    · exact hcon _ hf (Or.inl rfl) ⟨Ne.symm huv, Ne.symm hne.1, Ne.symm hne.2⟩
    · exact hcon _ hf (Or.inr (Or.inl rfl)) ⟨Ne.symm hne.2, Ne.symm huv, Ne.symm hne.1⟩
    · exact hcon _ hf (Or.inr (Or.inr rfl)) ⟨Ne.symm hne.1, Ne.symm hne.2, Ne.symm huv⟩
  have h3 := three_le_deg hN hC hL u
  rw [← length_linkArcs hN u] at h3
  have hc1 := countP_le_one_of_pairwise (g := Prod.fst) (b := v) (linkArcs_pairwise_start hN u)
  have hc2 := countP_le_one_of_pairwise (g := Prod.snd) (b := v) (linkArcs_pairwise_end hN u)
  have hle : (N.linkArcs u).countP (fun e => !(e.1 == v)) ≤
      (N.linkArcs u).countP (fun e => e.2 == v) := by
    refine List.countP_mono_left fun e he h => ?_
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h
    simpa using (hall e he).resolve_left h
  have hsplit := List.length_eq_countP_add_countP (fun e : Fin N.V × Fin N.V => e.1 == v)
    (l := N.linkArcs u)
  simp only [Bool.not_eq_true, Bool.decide_eq_false] at hsplit
  omega

/-! ## Prime 6-nets -/

theorem isPrimeSixNet_parts (h : N.IsPrimeSixNet) :
    N.ClosedOriented ∧ N.connectedB = true ∧ (∀ w, N.linkCycleB w = true) ∧
      N.eulerB = true ∧ N.IsPrime ∧ N.maxDeg ≤ 6 := by
  obtain ⟨hN, hS, hP, hM⟩ := h
  unfold Net.SphereLike Net.sphereLikeB at hS
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hS
  exact ⟨hN, hS.1.1, hS.1.2, hS.2, hP, hM⟩

theorem deg_le_maxDeg (v : Fin N.V) : N.deg v ≤ N.maxDeg := by
  unfold Net.maxDeg
  have key : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro a ha
      rw [List.foldr_cons]
      rcases List.mem_cons.1 ha with rfl | ha
      · exact le_max_left _ _
      · exact le_trans (ih a ha) (le_max_right _ _)
  exact key _ _ (List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩)

/-- (14) In a prime 6-net with at least five vertices every degree is 4, 5 or 6. -/
theorem deg_mem (h : N.IsPrimeSixNet) (hV : 5 ≤ N.V) (v : Fin N.V) :
    N.deg v = 4 ∨ N.deg v = 5 ∨ N.deg v = 6 := by
  obtain ⟨hN, hC, hL, -, hP, hM⟩ := isPrimeSixNet_parts h
  have h3 := three_le_deg hN hC hL v
  have h6 := le_trans (deg_le_maxDeg v) hM
  have hne : N.deg v ≠ 3 := fun h' => by
    have := V_eq_four_of_deg_eq_three hN hC hL hP v h'
    omega
  omega

/-- (15) No prime 6-net has five vertices. -/
theorem V_eq_four_or_six_le (h : N.IsPrimeSixNet) : N.V = 4 ∨ 6 ≤ N.V := by
  obtain ⟨hN, -, -, hE, -, -⟩ := isPrimeSixNet_parts h
  have h4 := four_le_of_closedOriented hN
  by_contra hcon
  push Not at hcon
  have hV : N.V = 5 := by omega
  have hsum := sum_six_sub_deg hN hE
  have hle : ∑ v, (6 - (N.deg v : ℤ)) ≤ ∑ _v : Fin N.V, (2 : ℤ) :=
    Finset.sum_le_sum fun v _ => by
      rcases deg_mem h (by omega) v with h' | h' | h' <;> rw [h'] <;> norm_num
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hV' : ((N.V : ℕ) : ℤ) = 5 := by exact_mod_cast hV
  rw [hV'] at hle
  linarith

/-- (16) The curvature count: `2 #deg4 + #deg5 = 12`. -/
theorem curvature_count (h : N.IsPrimeSixNet) (hV : 5 ≤ N.V) :
    2 * (Finset.univ.filter fun v => N.deg v = 4).card +
      (Finset.univ.filter fun v => N.deg v = 5).card = 12 := by
  obtain ⟨hN, -, -, hE, -, -⟩ := isPrimeSixNet_parts h
  have hsum := sum_six_sub_deg hN hE
  have key : ∀ v, (6 - (N.deg v : ℤ)) =
      2 * (if N.deg v = 4 then 1 else 0) + (if N.deg v = 5 then 1 else 0) := by
    intro v
    rcases deg_mem h hV v with h' | h' | h' <;> simp [h']
  rw [Finset.sum_congr rfl fun v _ => key v, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole] at hsum
  exact_mod_cast hsum

/-- (17) A prime 6-net with at least five vertices has between 6 and 12 cone points. -/
theorem card_cone (h : N.IsPrimeSixNet) (hV : 5 ≤ N.V) :
    6 ≤ (Finset.univ.filter fun v => N.deg v ≠ 6).card ∧
      (Finset.univ.filter fun v => N.deg v ≠ 6).card ≤ 12 := by
  have hc := curvature_count h hV
  have hsplit : (Finset.univ.filter fun v => N.deg v ≠ 6) =
      (Finset.univ.filter fun v => N.deg v = 4) ∪ (Finset.univ.filter fun v => N.deg v = 5) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rcases deg_mem h hV v with h' | h' | h' <;> simp [h']
  have hdisj : Disjoint (Finset.univ.filter fun v => N.deg v = 4)
      (Finset.univ.filter fun v => N.deg v = 5) :=
    Finset.disjoint_filter.2 fun v _ h4 h5 => by omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  omega

end FixedSep
