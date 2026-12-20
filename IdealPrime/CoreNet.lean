import IdealPrime.CoreSpoke

set_option linter.unusedSectionVars false

/-!
# The variational core, packet C13a: the net of a triangulation

G1 spec `notes/g1-specs/2026-11-07-idealprime-core-c13.md` (C13a). The faces of an `ITri` as vertex triples form a
net `T.net` (`tstar` lists the faces in order, each read from corner 0). When a side is determined by its two ends
(`hinj`, from `side_inj`), no side is a loop (`hloop`, from `no_loop`), every label occurs and the vertex orbits of `σ`
are the label classes (`vertexOrb_prime`), that net is a closed oriented triangulated sphere: `closedOriented`
(darts are the sides, `dedges_net`), `eulerB` (from `F + 4 = 2V`), `connectedB` (walks into the literal `reach`,
faces connected by `T.conn`), and `linkCycleB` (the outgoing neighbour of a corner intertwines `σ` with `linkNext`,
and the `σ`-period at a corner is the number of corners at its vertex).
-/

namespace IdealPrime.Core

open IdealPrime FixedSep Finset Fin.NatCast

theorem rot3_iter {α : Type*} (g : Fin 3 → α) (i : ℕ) :
    rot3^[i] (g 0, g 1, g 2) = (g (i : Fin 3), g ((i : Fin 3) + 1), g ((i : Fin 3) + 2)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [rot3, Nat.cast_succ]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [add_assoc]; rfl
    · simp only [add_assoc]; rw [show (1 : Fin 3) + 2 = 0 from rfl, add_zero]

theorem sprod_eq {α β : Type*} (l : List α) (m : List β) : l ×ˢ m = l.flatMap fun a => m.map (Prod.mk a) := rfl

theorem reach_succ {M : Net} {v₀ : Fin M.V} {k : ℕ} {w : Fin M.V} (h : w ∈ M.reach v₀ k) :
    w ∈ M.reach v₀ (k + 1) := by
  simp only [Net.reach, List.mem_append]; exact Or.inl h

theorem reach_mono {M : Net} {v₀ : Fin M.V} {k m : ℕ} (hkm : k ≤ m) {w : Fin M.V} (h : w ∈ M.reach v₀ k) :
    w ∈ M.reach v₀ m := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact reach_succ ih

theorem reach_adj {M : Net} {v₀ : Fin M.V} {k : ℕ} {u w : Fin M.V} (hu : u ∈ M.reach v₀ k)
    (huw : M.adjB u w = true) : w ∈ M.reach v₀ (k + 1) := by
  by_cases hw : w ∈ M.reach v₀ k
  · exact reach_succ hw
  simp only [Net.reach, List.mem_append, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
    List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  exact Or.inr ⟨by rw [Bool.eq_false_iff]; simpa using hw, u, hu, huw⟩

theorem walk_reach {M : Net} {v₀ w : Fin M.V} (p : M.graph.Walk w v₀) : w ∈ M.reach v₀ p.length := by
  induction p with
  | nil => simp [Net.reach]
  | cons h q ih =>
    rw [SimpleGraph.Walk.length_cons]
    refine reach_adj ih ?_
    rw [adjB_comm]; exact ((graph_adj_iff_adjB M _ _).1 h).2

theorem connectedB_of_reachable {M : Net} (h : ∀ a b : Fin M.V, M.graph.Reachable a b) : M.connectedB = true := by
  unfold Net.connectedB
  split
  · next hV =>
    rw [List.all_eq_true]
    intro w _
    obtain ⟨p⟩ := h w ⟨0, hV⟩
    have hp := p.bypass_isPath.length_lt
    rw [Fintype.card_fin] at hp
    simpa using reach_mono hp.le (walk_reach p.bypass)
  · rfl

namespace ITri

variable {N : Net} {lab : Z2 → Fin N.V} {vinf : Fin N.V} (T : ITri N lab vinf)

/-- The vertex triple of face `f`. -/
def tri (f : Fin N.faces.length) : Fin N.V × Fin N.V × Fin N.V := (T.vert (f, 0), T.vert (f, 1), T.vert (f, 2))

/-- The faces of `T` as a list of vertex triples. -/
def tstar : List (Fin N.V × Fin N.V × Fin N.V) := List.ofFn T.tri

/-- The net of `T`. -/
abbrev net : Net := ⟨N.V, T.tstar⟩

/-- The two ends of side `s`. -/
def dart (s : Side N.faces.length) : Fin N.V × Fin N.V := (T.vert s, T.vert (s.1, s.2 + 1))

theorem rot3_tri (f : Fin N.faces.length) (i : ℕ) :
    rot3^[i] (T.tri f) = (T.vert (f, (i : Fin 3)), T.vert (f, (i : Fin 3) + 1), T.vert (f, (i : Fin 3) + 2)) :=
  rot3_iter (fun j => T.vert (f, j)) i

theorem mem_tstar {t : Fin N.V × Fin N.V × Fin N.V} : t ∈ T.tstar ↔ ∃ f, T.tri f = t := List.mem_ofFn

theorem dedges_net : T.net.dedges = ((List.finRange N.faces.length) ×ˢ (List.finRange 3)).map T.dart := by
  simp only [Net.dedges, net, tstar, List.ofFn_eq_map, sprod_eq, List.flatMap_map, List.map_flatMap]
  refine congrArg (List.flatMap · _) (funext fun f => ?_)
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, tri, dart]
  rfl

section simplicial

variable (hinj : ∀ s s' : Side N.faces.length, T.vert s = T.vert s' →
    T.vert (s.1, s.2 + 1) = T.vert (s'.1, s'.2 + 1) → s = s')
  (hloop : ∀ s : Side N.faces.length, T.vert (s.1, s.2 + 1) ≠ T.vert s)
  (hsurj : ∀ v, ∃ c : Side N.faces.length, T.vert c = v)

include hinj in
theorem dart_inj : Function.Injective T.dart := fun s s' h =>
  hinj s s' (congrArg Prod.fst h) (congrArg Prod.snd h)

include hinj in
theorem tri_inj : Function.Injective T.tri := fun f f' h => by
  have := hinj (f, 0) (f', 0) (congrArg Prod.fst h) (congrArg (fun t => t.2.1) h)
  exact congrArg Prod.fst this

include hinj in
theorem nodup_dedges : T.net.dedges.Nodup := by
  rw [dedges_net]
  exact ((List.nodup_finRange _).product (List.nodup_finRange _)).map (T.dart_inj hinj)

theorem mem_dedges {e : Fin N.V × Fin N.V} : e ∈ T.net.dedges ↔ ∃ s, T.dart s = e := by
  rw [dedges_net, List.mem_map]
  exact ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩,
    fun ⟨s, h⟩ => ⟨s, List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩, h⟩⟩

include hinj hloop hsurj in
theorem closedOriented (h4 : 4 ≤ N.V) : T.net.ClosedOriented := by
  unfold Net.ClosedOriented Net.closedOrientedB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, List.contains_iff_mem,
    List.any_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨h4, fun e he => ⟨List.count_eq_one_of_mem (T.nodup_dedges hinj) he, ?_⟩⟩, fun t ht => ?_⟩,
    fun v _ => ?_⟩
  · obtain ⟨s, rfl⟩ := T.mem_dedges.1 he
    exact T.mem_dedges.2 ⟨T.opp s, by simp only [dart, T.vert_opp0, T.vert_opp1]⟩
  · obtain ⟨f, rfl⟩ := T.mem_tstar.1 ht
    exact ⟨⟨fun h => hloop (f, 0) h.symm, fun h => hloop (f, 1) h.symm⟩, fun h => hloop (f, 2) h.symm⟩
  · obtain ⟨c, hc⟩ := hsurj v
    exact ⟨T.dart c, T.mem_dedges.2 ⟨c, rfl⟩, hc⟩

include hinj hloop hsurj in
theorem eulerB (h4 : 4 ≤ N.V) (hFV : N.faces.length + 4 = 2 * N.V) : T.net.eulerB = true := by
  have h1 := length_dedges (N := T.net)
  have h2 := length_dedges_eq (T.closedOriented hinj hloop hsurj h4)
  have h3 : T.net.faces.length = N.faces.length := List.length_ofFn
  unfold Net.eulerB
  simp only [beq_iff_eq]
  change N.V + T.net.faces.length = _
  omega

include hloop in
theorem adj_side (s : Side N.faces.length) : T.net.graph.Adj (T.vert s) (T.vert (s.1, s.2 + 1)) := by
  rw [graph_adj_iff_adjB]
  refine ⟨fun h => hloop s h.symm, ?_⟩
  unfold Net.adjB
  rw [Bool.or_eq_true, List.contains_iff_mem]
  exact Or.inl (T.mem_dedges.2 ⟨s, rfl⟩)

include hloop in
theorem reach_face (f : Fin N.faces.length) (i : Fin 3) : T.net.graph.Reachable (T.vert (f, 0)) (T.vert (f, i)) := by
  have h01 := (T.adj_side hloop (f, 0)).reachable
  have h12 := (T.adj_side hloop (f, 1)).reachable
  fin_cases i
  · rfl
  · exact h01
  · exact h01.trans h12

include hloop in
theorem reach_conn (f f' : Fin N.faces.length) : T.net.graph.Reachable (T.vert (f, 0)) (T.vert (f', 0)) := by
  induction T.conn f f' with
  | refl => rfl
  | @tail g g' _ hst ih =>
    obtain ⟨i, j, hij⟩ := hst
    refine ih.trans ?_
    have h1 := T.reach_face hloop g (i + 1)
    have h2 := T.reach_face hloop g' j
    have h3 : T.vert (g', j) = T.vert (g, i + 1) := by
      have := T.vert_opp0 (g, i); rw [hij] at this; exact this
    rw [h3] at h2
    exact h1.trans h2.symm

include hloop hsurj in
theorem connectedB : T.net.connectedB = true := by
  refine connectedB_of_reachable fun a b => ?_
  obtain ⟨c, rfl⟩ := hsurj a
  obtain ⟨c', rfl⟩ := hsurj b
  exact ((T.reach_face hloop c.1 c.2).symm.trans (T.reach_conn hloop c.1 c'.1)).trans (T.reach_face hloop c'.1 c'.2)

section link

variable (h4 : 4 ≤ N.V)
include hinj hloop hsurj h4

theorem mem_linkArcs {v x y : Fin N.V} : (x, y) ∈ T.net.linkArcs v ↔
    ∃ c : Side N.faces.length, T.vert c = v ∧ T.vert (c.1, c.2 + 1) = x ∧ T.vert (c.1, c.2 + 2) = y := by
  rw [mem_linkArcs_iff (T.closedOriented hinj hloop hsurj h4)]
  simp only [net, T.mem_tstar, tri, Prod.mk.injEq]
  constructor
  · rintro (⟨f, h0, h1, h2⟩ | ⟨f, h0, h1, h2⟩ | ⟨f, h0, h1, h2⟩)
    · exact ⟨(f, 0), h0, h1, h2⟩
    · exact ⟨(f, 1), h1, h2, h0⟩
    · exact ⟨(f, 2), h2, h0, h1⟩
  · rintro ⟨⟨f, i⟩, h0, h1, h2⟩
    fin_cases i
    · exact Or.inl ⟨f, h0, h1, h2⟩
    · exact Or.inr (Or.inl ⟨f, h2, h0, h1⟩)
    · exact Or.inr (Or.inr ⟨f, h1, h2, h0⟩)

theorem length_linkArcs' (v : Fin N.V) :
    (T.net.linkArcs v).length = #{c : Side N.faces.length | T.vert c = v} := by
  classical
  rw [← List.toFinset_card_of_nodup (linkArcs_nodup (T.closedOriented hinj hloop hsurj h4) v)]
  have : (T.net.linkArcs v).toFinset = (univ.filter fun c : Side N.faces.length => T.vert c = v).image
      fun c => (T.vert (c.1, c.2 + 1), T.vert (c.1, c.2 + 2)) := by
    ext ⟨x, y⟩
    rw [List.mem_toFinset, T.mem_linkArcs hinj hloop hsurj h4]
    simp only [mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq]
  rw [this, card_image_of_injOn]
  intro c hc c' hc' h
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hc hc'
  exact hinj c c' (hc.trans hc'.symm) (congrArg Prod.fst h)

theorem next {v : Fin N.V} {c : Side N.faces.length} (hc : T.vert c = v) :
    T.net.linkNext v (T.vert (c.1, c.2 + 1)) = T.vert (c.1, c.2 + 2) :=
  linkNext_eq_of_mem (T.closedOriented hinj hloop hsurj h4) ((T.mem_linkArcs hinj hloop hsurj h4).2 ⟨c, hc, rfl, rfl⟩)

omit hinj hloop hsurj h4 in
theorem vert_sig_succ (c : Side N.faces.length) :
    T.vert ((T.sig c).1, (T.sig c).2 + 1) = T.vert (c.1, c.2 + 2) := by
  rw [sig_apply, T.vert_opp1]; simp only [prevS, fin3_sub1]

theorem iter {v : Fin N.V} {c : Side N.faces.length} (hc : T.vert c = v) (k : ℕ) :
    T.net.linkIter v (T.vert (c.1, c.2 + 1)) k = T.vert (((T.sig ^ k) c).1, ((T.sig ^ k) c).2 + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [linkIter_eq_iterate, Function.iterate_succ_apply', ← linkIter_eq_iterate, ih,
      T.next hinj hloop hsurj h4 ((T.vert_sig_pow c k).trans hc), pow_succ', Equiv.Perm.mul_apply, T.vert_sig_succ]

omit hinj hloop hsurj h4 in
theorem period (horb : ∀ c c' : Side N.faces.length, T.sig.SameCycle c c' ↔ T.vert c = T.vert c')
    (c : Side N.faces.length) :
    Function.minimalPeriod T.sig c = #{c' : Side N.faces.length | T.vert c' = T.vert c} := by
  classical
  set p := Function.minimalPeriod T.sig c
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts (T.sig.injective.mem_periodicPts c)
  have hinj' : Set.InjOn (fun l => (T.sig ^ l) c) (range p : Set ℕ) := by
    intro a ha b hb hab
    simp only [Equiv.Perm.coe_pow] at hab
    exact Function.iterate_injOn_Iio_minimalPeriod (by simpa using ha) (by simpa using hb) hab
  rw [← card_range p, ← card_image_of_injOn hinj']
  congr 1
  ext c'
  simp only [mem_image, mem_range, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨l, -, rfl⟩; exact T.vert_sig_pow c l
  · intro h
    obtain ⟨i, -, hi⟩ := ((horb c c').2 h.symm).exists_pow_eq'
    refine ⟨i % p, Nat.mod_lt _ hp, ?_⟩
    rw [Equiv.Perm.coe_pow] at hi ⊢
    rw [Function.iterate_mod_minimalPeriod_eq, hi]

theorem linkCycleB (horb : ∀ c c' : Side N.faces.length, T.sig.SameCycle c c' ↔ T.vert c = T.vert c')
    (v : Fin N.V) : T.net.linkCycleB v = true := by
  obtain ⟨c₁, hc₁⟩ := hsurj v
  have hmem := (T.mem_linkArcs hinj hloop hsurj h4).2 ⟨c₁, hc₁, rfl, rfl⟩
  have hlen := T.length_linkArcs' hinj hloop hsurj h4 v
  unfold Net.linkCycleB
  split
  · next heq => rw [heq] at hmem; simp at hmem
  · next e l heq =>
    have he : e ∈ T.net.linkArcs v := by rw [heq]; exact List.mem_cons_self
    obtain ⟨c, hc, he1, -⟩ := (T.mem_linkArcs hinj hloop hsurj h4).1 he
    have hper := T.period horb c
    rw [hc] at hper
    have key : ∀ k, T.net.linkIter v e.1 k = e.1 ↔ (T.sig^[k]) c = c := by
      intro k
      rw [← he1, T.iter hinj hloop hsurj h4 hc, ← Equiv.Perm.coe_pow]
      exact ⟨fun h => hinj _ _ ((T.vert_sig_pow c k).trans rfl) h, fun h => by rw [h]⟩
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    rw [hlen, ← hper]
    refine ⟨fun k hk => ?_, (key _).2 Function.iterate_minimalPeriod⟩
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact Or.inl h0
    · exact Or.inr fun h => Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod h0.ne' hk ((key k).1 h)

end link

include hinj hloop hsurj in
theorem sphereLike (h4 : 4 ≤ N.V) (hFV : N.faces.length + 4 = 2 * N.V)
    (horb : ∀ c c' : Side N.faces.length, T.sig.SameCycle c c' ↔ T.vert c = T.vert c') : T.net.SphereLike := by
  unfold Net.SphereLike Net.sphereLikeB
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨T.connectedB hloop hsurj, fun v _ => T.linkCycleB hinj hloop hsurj h4 horb v⟩, T.eulerB hinj hloop hsurj h4 hFV⟩

end simplicial

end ITri

end IdealPrime.Core

