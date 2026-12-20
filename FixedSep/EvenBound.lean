import FixedSep.Cocycle

/-!
# Every mod-2 cycle bounds (B3, Lemma T (ii): Lemma Z)

G1 spec `notes/g1-specs/2026-10-30-fixedsep-thincyl.md`; informal proof `notes/b3-cylinder/lemma-T-ii.md` §3. The mod-2
boundary maps `bd1` (edges to vertices) and `bd2` (faces to edges) of a closed oriented net, with `bd1 * bd2 = 0`; on a
connected net with link cycles and `V + F = E + 2`, `im bd2 = ker bd1` (`range_bd2_eq`). For face sets: a set of edges
with an even number at every vertex is the boundary `faceBdry N X` of a face set `X` (`exists_bdry_eq`), and a face set
with empty boundary is empty or all faces (`eq_empty_or_eq_of_bdry`).
-/

set_option autoImplicit false

namespace FixedSep.Topo

noncomputable section

open FixedSep Net Module
open scoped Matrix

variable {N : Net}

/-! ## Corners, directed edges, edges -/

/-- `a` is a corner of the triple `f`. -/
def IsCornerOf (a : Fin N.V) (f : Fin N.V × Fin N.V × Fin N.V) : Prop :=
  f.1 = a ∨ f.2.1 = a ∨ f.2.2 = a

instance (a : Fin N.V) (f : Fin N.V × Fin N.V × Fin N.V) : Decidable (IsCornerOf a f) := by
  unfold IsCornerOf
  infer_instance

/-- The three directed edges of `f`. -/
def faceDarts (f : Fin N.V × Fin N.V × Fin N.V) : List (Fin N.V × Fin N.V) :=
  [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]

theorem mem_dedges_of_fd {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) {d : Fin N.V × Fin N.V}
    (hd : d ∈ faceDarts f) : d ∈ N.dedges :=
  List.mem_flatMap.2 ⟨f, hf, hd⟩

theorem corners_of_fd {f : Fin N.V × Fin N.V × Fin N.V} {a b : Fin N.V} (h : (a, b) ∈ faceDarts f) :
    IsCornerOf a f ∧ IsCornerOf b f := by
  obtain ⟨x, y, z⟩ := f
  simp only [faceDarts, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  unfold IsCornerOf
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem fd_or_of_corner {f : Fin N.V × Fin N.V × Fin N.V} {a b : Fin N.V} (ha : IsCornerOf a f)
    (hb : IsCornerOf b f) (hab : a ≠ b) : (a, b) ∈ faceDarts f ∨ (b, a) ∈ faceDarts f := by
  obtain ⟨x, y, z⟩ := f
  unfold IsCornerOf at ha hb
  simp only at ha hb
  simp only [faceDarts, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | simp

theorem four_le_V (hN : N.ClosedOriented) : 4 ≤ N.V := by
  unfold Net.ClosedOriented Net.closedOrientedB at hN
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hN
  exact hN.1.1.1

/-- Two different faces through two corners `a ≠ b` are the only faces through them. -/
theorem eq_or_eq_of_corners (hN : N.ClosedOriented) {f g h : Fin N.V × Fin N.V × Fin N.V}
    (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hh : h ∈ N.faces) (hfg : f ≠ g) {a b : Fin N.V}
    (hab : a ≠ b) (haf : IsCornerOf a f) (hbf : IsCornerOf b f) (hag : IsCornerOf a g) (hbg : IsCornerOf b g)
    (hah : IsCornerOf a h) (hbh : IsCornerOf b h) : h = f ∨ h = g := by
  have key : ∀ {p q : Fin N.V × Fin N.V × Fin N.V}, p ∈ N.faces → q ∈ N.faces →
      ∀ d, d ∈ faceDarts p → d ∈ faceDarts q → p = q :=
    fun hp hq _ hdp hdq => face_eq_of_dedge hN hp hq hdp hdq
  rcases fd_or_of_corner haf hbf hab with h1 | h1 <;>
    rcases fd_or_of_corner hag hbg hab with h2 | h2 <;>
    rcases fd_or_of_corner hah hbh hab with h3 | h3
  all_goals first
    | exact absurd (key hf hg _ h1 h2) hfg
    | exact Or.inl (key hh hf _ h3 h1)
    | exact Or.inr (key hh hg _ h3 h2)

theorem exists_rotAt_of_corner {v : Fin N.V} {f : Fin N.V × Fin N.V × Fin N.V} (h : IsCornerOf v f) :
    ∃ a, N.rotAt v f = some a := by
  unfold IsCornerOf at h
  unfold Net.rotAt
  split_ifs <;> simp_all

/-- The corners and directed edges of a face read from its corner `v`. -/
theorem corners_of_rotAt (hN : N.ClosedOriented) {v p q : Fin N.V} {f : Fin N.V × Fin N.V × Fin N.V}
    (hf : f ∈ N.faces) (h : N.rotAt v f = some (p, q)) :
    v ≠ p ∧ p ≠ q ∧ q ≠ v ∧ (∀ w, IsCornerOf w f ↔ v = w ∨ p = w ∨ q = w) ∧ (v, p) ∈ faceDarts f ∧
      (p, q) ∈ faceDarts f ∧ (q, v) ∈ faceDarts f := by
  obtain ⟨h1, h2, h3⟩ := (closedOriented_parts hN).2.2 f hf
  rcases rotAt_eq_some h with rfl | rfl | rfl <;> simp only at h1 h2 h3 <;>
    refine ⟨‹_›, ‹_›, ‹_›, fun w => ?_, by simp [faceDarts], by simp [faceDarts], by simp [faceDarts]⟩ <;>
    simp only [IsCornerOf] <;> tauto

theorem exists_face_corner_of_adjB {u w : Fin N.V} (h : N.adjB u w = true) :
    ∃ k ∈ N.faces, IsCornerOf u k ∧ IsCornerOf w k := by
  unfold Net.adjB at h
  simp only [Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · obtain ⟨k, hk, hd⟩ := List.mem_flatMap.1 h
    exact ⟨k, hk, corners_of_fd hd⟩
  · obtain ⟨k, hk, hd⟩ := List.mem_flatMap.1 h
    exact ⟨k, hk, (corners_of_fd hd).symm⟩

theorem edgeOf_flip (a b : Fin N.V) : N.edgeOf (b, a) = N.edgeOf (a, b) :=
  edgeOf_swap (a, b)

theorem edgeOf_ends (d : Fin N.V × Fin N.V) :
    ((N.edgeOf d).1 = d.1 ∧ (N.edgeOf d).2 = d.2) ∨ ((N.edgeOf d).1 = d.2 ∧ (N.edgeOf d).2 = d.1) := by
  rcases edgeOf_eq_or d with h | h <;> rw [h]
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem lt_of_mem_edges (hN : N.ClosedOriented) {e : Fin N.V × Fin N.V} (he : e ∈ N.edges) :
    e.1 < e.2 := by
  obtain ⟨d, hd, rfl⟩ := mem_edges.1 he
  have hne := fst_ne_snd_of_mem_dedges hN hd
  unfold Net.edgeOf
  split_ifs with h
  · exact lt_of_le_of_ne h hne
  · exact not_le.1 h

/-- An edge is the edge of either ordering of its ends. -/
theorem eq_edgeOf {e : Fin N.V × Fin N.V} (he : e ∈ N.edges) {a b : Fin N.V}
    (h : (e.1 = a ∧ e.2 = b) ∨ (e.1 = b ∧ e.2 = a)) : e = N.edgeOf (a, b) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Prod.mk.eta]
    exact (edgeOf_of_mem_edges he).symm
  · rw [edgeOf_flip, Prod.mk.eta]
    exact (edgeOf_of_mem_edges he).symm

theorem edgeOf_mem_of_corners {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) {a b : Fin N.V}
    (ha : IsCornerOf a f) (hb : IsCornerOf b f) (hab : a ≠ b) : N.edgeOf (a, b) ∈ N.edges := by
  rcases fd_or_of_corner ha hb hab with h | h
  · exact edgeOf_mem_edges (mem_dedges_of_fd hf h)
  · rw [← edgeOf_flip]
    exact edgeOf_mem_edges (mem_dedges_of_fd hf h)

/-- A face lies on the edge `edgeOf (a, b)` iff `a` and `b` are corners. -/
theorem onFace_edgeOf_iff (a b : Fin N.V) (f : Fin N.V × Fin N.V × Fin N.V) :
    (IsCornerOf (N.edgeOf (a, b)).1 f ∧ IsCornerOf (N.edgeOf (a, b)).2 f) ↔ (IsCornerOf a f ∧ IsCornerOf b f) := by
  rcases edgeOf_ends (a, b) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact and_comm

theorem zmod2_eq_of_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-! ## The mod-2 boundary maps -/

/-- Vertex–edge incidence over `ZMod 2`. -/
def bd1 (N : Net) : Matrix (Fin N.V) N.edges.toFinset (ZMod 2) :=
  fun v e => if e.1.1 = v ∨ e.1.2 = v then 1 else 0

/-- Edge–face incidence over `ZMod 2`: both ends of the edge are corners of the face. -/
def bd2 (N : Net) : Matrix N.edges.toFinset N.faces.toFinset (ZMod 2) :=
  fun e f => if IsCornerOf e.1.1 f.1 ∧ IsCornerOf e.1.2 f.1 then 1 else 0

theorem sum_coe_boole {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ e : s, if p e.1 then (1 : ZMod 2) else 0) = ((s.filter p).card : ZMod 2) := by
  rw [Finset.sum_coe_sort s (fun e => if p e then (1 : ZMod 2) else 0), Finset.sum_boole]

/-- The edges at a vertex `v` lying on a face `f` are two or none. -/
theorem even_card_edges_at (hN : N.ClosedOriented) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (v : Fin N.V) :
    Even (N.edges.toFinset.filter fun e => (e.1 = v ∨ e.2 = v) ∧ (IsCornerOf e.1 f ∧ IsCornerOf e.2 f)).card := by
  by_cases hv : IsCornerOf v f
  · obtain ⟨⟨p, q⟩, hpq⟩ := exists_rotAt_of_corner hv
    obtain ⟨hvp, hpq', hqv, hc, -, -, -⟩ := corners_of_rotAt hN hf hpq
    have hcp : IsCornerOf p f := (hc p).2 (Or.inr (Or.inl rfl))
    have hcq : IsCornerOf q f := (hc q).2 (Or.inr (Or.inr rfl))
    have e1 := edgeOf_mem_of_corners hf hv hcp hvp
    have e2 := edgeOf_mem_of_corners hf hv hcq hqv.symm
    have hne : N.edgeOf (v, p) ≠ N.edgeOf (v, q) := by
      intro h
      rcases eq_or_eq_swap_of_edgeOf_eq h with h' | h' <;> simp only [Prod.mk.injEq] at h'
      · exact hpq' h'.2.symm
      · exact hvp h'.1
    have hback : ∀ w, IsCornerOf w f → v ≠ w →
        ((N.edgeOf (v, w)).1 = v ∨ (N.edgeOf (v, w)).2 = v) ∧
          (IsCornerOf (N.edgeOf (v, w)).1 f ∧ IsCornerOf (N.edgeOf (v, w)).2 f) := by
      intro w hw _
      refine ⟨?_, (onFace_edgeOf_iff v w f).2 ⟨hv, hw⟩⟩
      rcases edgeOf_ends (v, w) with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hset : (N.edges.toFinset.filter fun e => (e.1 = v ∨ e.2 = v) ∧
        (IsCornerOf e.1 f ∧ IsCornerOf e.2 f)) = {N.edgeOf (v, p), N.edgeOf (v, q)} := by
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hev, h1, h2⟩
        have hlt := lt_of_mem_edges hN he
        rw [hc] at h1 h2
        rcases hev with hev | hev
        · rcases h2 with h2 | h2 | h2
          · exact absurd (hev.trans h2) hlt.ne
          · exact Or.inl (eq_edgeOf he (Or.inl ⟨hev, h2.symm⟩))
          · exact Or.inr (eq_edgeOf he (Or.inl ⟨hev, h2.symm⟩))
        · rcases h1 with h1 | h1 | h1
          · exact absurd (h1.symm.trans hev.symm) hlt.ne
          · exact Or.inl (eq_edgeOf he (Or.inr ⟨h1.symm, hev⟩))
          · exact Or.inr (eq_edgeOf he (Or.inr ⟨h1.symm, hev⟩))
      · rintro (rfl | rfl)
        · exact ⟨e1, hback p hcp hvp⟩
        · exact ⟨e2, hback q hcq hqv.symm⟩
    rw [hset, Finset.card_pair hne]
    exact even_two
  · have : (N.edges.toFinset.filter fun e => (e.1 = v ∨ e.2 = v) ∧
        (IsCornerOf e.1 f ∧ IsCornerOf e.2 f)) = ∅ := by
      refine Finset.filter_false_of_mem fun e _ => ?_
      rintro ⟨hev | hev, h1, h2⟩
      · exact hv (hev ▸ h1)
      · exact hv (hev ▸ h2)
    rw [this, Finset.card_empty]
    exact ⟨0, rfl⟩

/-- `∂₁ ∂₂ = 0`. -/
theorem bd1_mul_bd2 (hN : N.ClosedOriented) : bd1 N * bd2 N = 0 := by
  ext v ⟨f, hf⟩
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [bd1, bd2, ite_zero_mul_ite_zero, mul_one]
  rw [sum_coe_boole N.edges.toFinset
    (fun e => (e.1 = v ∨ e.2 = v) ∧ (IsCornerOf e.1 f ∧ IsCornerOf e.2 f)), ZMod.natCast_eq_zero_iff_even]
  exact even_card_edges_at hN (List.mem_toFinset.1 hf) v

theorem bd1T_mulVec (hN : N.ClosedOriented) (x : Fin N.V → ZMod 2) (e : N.edges.toFinset) :
    ((bd1 N)ᵀ *ᵥ x) e = x e.1.1 + x e.1.2 := by
  have hlt := lt_of_mem_edges hN (List.mem_toFinset.1 e.2)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, bd1]
  rw [Fintype.sum_eq_add e.1.1 e.1.2 hlt.ne fun w hw => by simp [Ne.symm hw.1, Ne.symm hw.2]]
  simp

/-- The kernel of `δ = ∂₁ᵀ` is the constants (connectivity). -/
theorem ker_bd1T_le (hN : N.ClosedOriented) (hC : N.connectedB = true) :
    LinearMap.ker (bd1 N)ᵀ.mulVecLin ≤ Submodule.span (ZMod 2) {1} := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  have hadj : ∀ u w, N.adjB u w = true → x u = x w := by
    intro u w huw
    by_cases h : u = w
    · rw [h]
    obtain ⟨k, hk, hku, hkw⟩ := exists_face_corner_of_adjB huw
    have he := edgeOf_mem_of_corners hk hku hkw h
    have h0 := congrFun hx ⟨_, List.mem_toFinset.2 he⟩
    rw [bd1T_mulVec hN, Pi.zero_apply] at h0
    rcases edgeOf_ends (u, w) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h0 <;> rw [h1, h2] at h0
    · exact zmod2_eq_of_add_eq_zero _ _ h0
    · exact (zmod2_eq_of_add_eq_zero _ _ h0).symm
  have hV : 0 < N.V := by have := four_le_V hN; omega
  have huniv := eq_univ_of_adj_closed hC (s := Finset.univ.filter fun v => x v = x ⟨0, hV⟩)
    ⟨⟨0, hV⟩, by simp⟩ (by
      intro u w hu huw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [← hadj u w huw, hu])
  rw [Submodule.mem_span_singleton]
  refine ⟨x ⟨0, hV⟩, funext fun v => ?_⟩
  have hv : v ∈ Finset.univ.filter fun v => x v = x ⟨0, hV⟩ := by
    rw [huniv]
    exact Finset.mem_univ v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  simp [hv]

/-- Two different faces with two common corners carry the same value of a face function in the
kernel of `∂₂`. -/
theorem eq_of_bd2 (hN : N.ClosedOriented) {X : N.faces.toFinset → ZMod 2} (hX : bd2 N *ᵥ X = 0)
    {f g : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hfg : f ≠ g)
    {a b : Fin N.V} (hab : a ≠ b) (haf : IsCornerOf a f) (hbf : IsCornerOf b f) (hag : IsCornerOf a g)
    (hbg : IsCornerOf b g) : X ⟨f, List.mem_toFinset.2 hf⟩ = X ⟨g, List.mem_toFinset.2 hg⟩ := by
  have he := edgeOf_mem_of_corners hf haf hbf hab
  have h0 := congrFun hX ⟨_, List.mem_toFinset.2 he⟩
  simp only [Matrix.mulVec, dotProduct, bd2, Pi.zero_apply, onFace_edgeOf_iff] at h0
  have hne : (⟨f, List.mem_toFinset.2 hf⟩ : N.faces.toFinset) ≠ ⟨g, List.mem_toFinset.2 hg⟩ :=
    fun h => hfg (congrArg Subtype.val h)
  rw [Fintype.sum_eq_add _ _ hne] at h0
  · simp only [haf, hbf, hag, hbg, and_self, if_true, one_mul] at h0
    exact zmod2_eq_of_add_eq_zero _ _ h0
  · rintro ⟨h, hh⟩ ⟨hhf, hhg⟩
    rw [if_neg, zero_mul]
    rintro ⟨hah, hbh⟩
    rcases eq_or_eq_of_corners hN hf hg (List.mem_toFinset.1 hh) hfg hab haf hbf hag hbg hah hbh with
      rfl | rfl
    · exact hhf rfl
    · exact hhg rfl

theorem linkNext_cases (v s : Fin N.V) : (s, N.linkNext v s) ∈ N.linkArcs v ∨ N.linkNext v s = s := by
  unfold Net.linkNext
  split
  · rename_i e he
    left
    have hmem := List.mem_of_find?_eq_some he
    have hx := List.find?_some he
    simp only [beq_iff_eq] at hx
    obtain ⟨e1, e2⟩ := e
    simp only at hx ⊢
    rw [← hx]
    exact hmem
  · right
    rfl

open Classical in
/-- A face function in the kernel of `∂₂` is constant on the faces at a vertex (link cycle). -/
theorem eq_of_bd2_at (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true)
    {X : N.faces.toFinset → ZMod 2} (hX : bd2 N *ᵥ X = 0) (v : Fin N.V)
    {f g : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hvf : IsCornerOf v f)
    (hvg : IsCornerOf v g) : X ⟨f, List.mem_toFinset.2 hf⟩ = X ⟨g, List.mem_toFinset.2 hg⟩ := by
  obtain ⟨⟨p, q⟩, hpq⟩ := exists_rotAt_of_corner hvf
  have hpqA : (p, q) ∈ N.linkArcs v := List.mem_filterMap.2 ⟨f, hf, hpq⟩
  set A : Finset (Fin N.V) := Finset.univ.filter fun s => ∀ (k : Fin N.V × Fin N.V × Fin N.V)
    (hk : k ∈ N.faces) (t : Fin N.V), N.rotAt v k = some (s, t) →
      X ⟨k, List.mem_toFinset.2 hk⟩ = X ⟨f, List.mem_toFinset.2 hf⟩ with hA_def
  have huniq : ∀ {k k' : Fin N.V × Fin N.V × Fin N.V}, k ∈ N.faces → k' ∈ N.faces →
      ∀ {s t t' : Fin N.V}, N.rotAt v k = some (s, t) → N.rotAt v k' = some (s, t') → k = k' := by
    intro k k' hk hk' s t t' h1 h2
    exact face_eq_of_dedge hN hk hk' (corners_of_rotAt hN hk h1).2.2.2.2.1
      (corners_of_rotAt hN hk' h2).2.2.2.2.1
  have hp : p ∈ A := by
    simp only [hA_def, Finset.mem_filter, Finset.mem_univ, true_and]
    intro k hk t hkt
    obtain rfl := huniq hk hf hkt hpq
    rfl
  have hA : ∀ s ∈ A, N.linkNext v s ∈ A := by
    intro s hs
    rcases linkNext_cases v s with hst | hst
    · obtain ⟨k₀, hk₀, hk₀v⟩ := List.mem_filterMap.1 hst
      simp only [hA_def, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      intro k hk t hkt
      rw [← hs k₀ hk₀ _ hk₀v]
      by_cases hkk : k = k₀
      · subst hkk
        rfl
      · have c1 := corners_of_rotAt hN hk hkt
        have c2 := corners_of_rotAt hN hk₀ hk₀v
        exact eq_of_bd2 hN hX hk hk₀ hkk c1.1 ((c1.2.2.2.1 v).2 (Or.inl rfl))
          ((c1.2.2.2.1 _).2 (Or.inr (Or.inl rfl))) ((c2.2.2.2.1 v).2 (Or.inl rfl))
          ((c2.2.2.2.1 _).2 (Or.inr (Or.inr rfl)))
    · rw [hst]
      exact hs
  obtain ⟨⟨p', q'⟩, hpq'⟩ := exists_rotAt_of_corner hvg
  have hg' : (p', q') ∈ N.linkArcs v := List.mem_filterMap.2 ⟨g, hg, hpq'⟩
  have hmem := start_mem_of_closed hN (hL v) hpqA hp hA hg'
  simp only [hA_def, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact (hmem g hg q' hpq').symm

open Classical in
/-- The kernel of `∂₂` is the constants (link cycles and connectivity). -/
theorem ker_bd2_le (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true) (hC : N.connectedB = true) :
    LinearMap.ker (bd2 N).mulVecLin ≤ Submodule.span (ZMod 2) {1} := by
  intro X hX
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hX
  have hV : 0 < N.V := by have := four_le_V hN; omega
  obtain ⟨⟨p, q⟩, hpq⟩ := List.exists_mem_of_ne_nil _ (linkArcs_ne_nil (hL ⟨0, hV⟩))
  obtain ⟨f₀, hf₀, -⟩ := List.mem_filterMap.1 hpq
  set T : Finset (Fin N.V) := Finset.univ.filter fun v => ∀ (f : Fin N.V × Fin N.V × Fin N.V)
    (hf : f ∈ N.faces), IsCornerOf v f → X ⟨f, List.mem_toFinset.2 hf⟩ = X ⟨f₀, List.mem_toFinset.2 hf₀⟩
    with hT_def
  have hT0 : f₀.1 ∈ T := by
    simp only [hT_def, Finset.mem_filter, Finset.mem_univ, true_and]
    intro f hf hvf
    exact eq_of_bd2_at hN hL hX f₀.1 hf hf₀ hvf (Or.inl rfl)
  have hcl : ∀ u w, u ∈ T → N.adjB u w = true → w ∈ T := by
    intro u w hu huw
    obtain ⟨k, hk, hku, hkw⟩ := exists_face_corner_of_adjB huw
    simp only [hT_def, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    intro f hf hwf
    rw [eq_of_bd2_at hN hL hX w hf hk hwf hkw]
    exact hu k hk hku
  have huniv := eq_univ_of_adj_closed hC ⟨_, hT0⟩ hcl
  rw [Submodule.mem_span_singleton]
  refine ⟨X ⟨f₀, List.mem_toFinset.2 hf₀⟩, funext fun ⟨f, hf⟩ => ?_⟩
  have h1 : f.1 ∈ T := huniv ▸ Finset.mem_univ _
  simp only [hT_def, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact (h1 f (List.mem_toFinset.1 hf) (Or.inl rfl)).symm

theorem finrank_le_one_of_le_span {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    {S : Submodule (ZMod 2) V} {v : V} (h : S ≤ Submodule.span (ZMod 2) {v}) : finrank (ZMod 2) S ≤ 1 :=
  (Submodule.finrank_mono h).trans ((finrank_span_le_card ({v} : Set V)).trans (by simp))

/-- **`im ∂₂ = ker ∂₁`** on a connected closed oriented net with link cycles and `V + F = E + 2`. -/
theorem range_bd2_eq (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true) (hC : N.connectedB = true)
    (hE : N.eulerB = true) : LinearMap.range (bd2 N).mulVecLin = LinearMap.ker (bd1 N).mulVecLin := by
  have hle : LinearMap.range (bd2 N).mulVecLin ≤ LinearMap.ker (bd1 N).mulVecLin := by
    rintro _ ⟨X, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      bd1_mul_bd2 hN, Matrix.zero_mulVec]
  apply Submodule.eq_of_le_of_finrank_le hle
  have hEc : Fintype.card N.edges.toFinset = N.edges.length := by
    rw [Fintype.card_coe, List.toFinset_card_of_nodup (show N.edges.Nodup from List.nodup_dedup _)]
  have hFc : Fintype.card N.faces.toFinset = N.faces.length := by
    rw [Fintype.card_coe, List.toFinset_card_of_nodup (faces_nodup hN)]
  have hEu : N.V + N.faces.length = N.edges.length + 2 := by simpa [Net.eulerB] using hE
  have r1 := LinearMap.finrank_range_add_finrank_ker (bd1 N).mulVecLin
  have r1T := LinearMap.finrank_range_add_finrank_ker (bd1 N)ᵀ.mulVecLin
  have r2 := LinearMap.finrank_range_add_finrank_ker (bd2 N).mulVecLin
  have hT : (bd1 N)ᵀ.rank = (bd1 N).rank := Matrix.rank_transpose _
  unfold Matrix.rank at hT
  rw [Module.finrank_fintype_fun_eq_card, hEc] at r1
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at r1T
  rw [Module.finrank_fintype_fun_eq_card, hFc] at r2
  have k1 := finrank_le_one_of_le_span (ker_bd1T_le hN hC)
  have k2 := finrank_le_one_of_le_span (ker_bd2_le hN hL hC)
  omega

/-! ## Lemma Z for face sets -/

/-- `∂X`: the edges of `N` with an odd number of faces of `X` on them. -/
def faceBdry (N : Net) (X : Finset (Fin N.V × Fin N.V × Fin N.V)) : Finset (Fin N.V × Fin N.V) :=
  N.edges.toFinset.filter fun e => Odd (X.filter fun f => IsCornerOf e.1 f ∧ IsCornerOf e.2 f).card

theorem not_mem_fd_swap (hN : N.ClosedOriented) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    {a b : Fin N.V} (h : (a, b) ∈ faceDarts f) : (b, a) ∉ faceDarts f := by
  obtain ⟨h1, h2, h3⟩ := (closedOriented_parts hN).2.2 f hf
  obtain ⟨x, y, z⟩ := f
  simp only at h1 h2 h3
  simp only [faceDarts, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- Every edge lies on two different faces. -/
theorem exists_two_faces (hN : N.ClosedOriented) {e : Fin N.V × Fin N.V} (he : e ∈ N.edges) :
    ∃ f g, f ∈ N.faces ∧ g ∈ N.faces ∧ f ≠ g ∧ IsCornerOf e.1 f ∧ IsCornerOf e.2 f ∧ IsCornerOf e.1 g ∧
      IsCornerOf e.2 g := by
  obtain ⟨d, hd, rfl⟩ := mem_edges.1 he
  obtain ⟨f, hf, hdf⟩ := List.mem_flatMap.1 hd
  obtain ⟨g, hg, hdg⟩ := List.mem_flatMap.1 ((closedOriented_parts hN).2.1 d hd)
  have cf := corners_of_fd (f := f) (a := d.1) (b := d.2) hdf
  have cg := corners_of_fd (f := g) (a := d.2) (b := d.1) hdg
  refine ⟨f, g, hf, hg, ?_, ?_⟩
  · rintro rfl
    exact not_mem_fd_swap hN hf hdf hdg
  · rcases edgeOf_ends d with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact ⟨cf.1, cf.2, cg.2, cg.1⟩
    · exact ⟨cf.2, cf.1, cg.1, cg.2⟩

theorem filter_onFace_eq (hN : N.ClosedOriented) {X : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hX : X ⊆ N.faces.toFinset) {f g : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hg : g ∈ N.faces)
    (hfg : f ≠ g) {a b : Fin N.V} (hab : a ≠ b) (haf : IsCornerOf a f) (hbf : IsCornerOf b f)
    (hag : IsCornerOf a g) (hbg : IsCornerOf b g) :
    X.filter (fun h => IsCornerOf a h ∧ IsCornerOf b h) = ({f, g} : Finset _).filter (· ∈ X) := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hh, hah, hbh⟩
    exact ⟨eq_or_eq_of_corners hN hf hg (List.mem_toFinset.1 (hX hh)) hfg hab haf hbf hag hbg hah hbh, hh⟩
  · rintro ⟨rfl | rfl, hh⟩
    · exact ⟨hh, haf, hbf⟩
    · exact ⟨hh, hag, hbg⟩

/-- An edge is on `∂X` iff exactly one of its two faces is in `X`. -/
theorem mem_bdry_iff (hN : N.ClosedOriented) {X : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hX : X ⊆ N.faces.toFinset) {e : Fin N.V × Fin N.V} (he : e ∈ N.edges)
    {f g : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hfg : f ≠ g)
    (h1f : IsCornerOf e.1 f) (h2f : IsCornerOf e.2 f) (h1g : IsCornerOf e.1 g) (h2g : IsCornerOf e.2 g) :
    e ∈ faceBdry N X ↔ ¬(f ∈ X ↔ g ∈ X) := by
  unfold faceBdry
  rw [Finset.mem_filter, filter_onFace_eq hN hX hf hg hfg (lt_of_mem_edges hN he).ne h1f h2f h1g h2g]
  simp only [List.mem_toFinset, he, true_and]
  by_cases hfX : f ∈ X <;> by_cases hgX : g ∈ X <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hfX, hgX, hfg]

/-- **Lemma Z.** On a connected closed oriented net with link cycles and `V + F = E + 2`, a set of
edges with an even number at every vertex is `∂X` for a set `X` of faces. -/
theorem exists_bdry_eq (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true) (hC : N.connectedB = true)
    (hE : N.eulerB = true) {γ : Finset (Fin N.V × Fin N.V)} (hγ : γ ⊆ N.edges.toFinset)
    (hev : ∀ v, Even (γ.filter fun e => e.1 = v ∨ e.2 = v).card) :
    ∃ X ⊆ N.faces.toFinset, faceBdry N X = γ := by
  classical
  have hker : (fun e : N.edges.toFinset => if e.1 ∈ γ then (1 : ZMod 2) else 0) ∈
      LinearMap.ker (bd1 N).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext v
    simp only [Matrix.mulVec, dotProduct, bd1, ite_zero_mul_ite_zero, mul_one, Pi.zero_apply]
    rw [sum_coe_boole N.edges.toFinset (fun e => (e.1 = v ∨ e.2 = v) ∧ e ∈ γ),
      ZMod.natCast_eq_zero_iff_even]
    convert hev v using 2
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨hγ h2, h1, h2⟩
  rw [← range_bd2_eq hN hL hC hE] at hker
  obtain ⟨x, hx⟩ := hker
  rw [Matrix.mulVecLin_apply] at hx
  set X := N.faces.toFinset.filter fun f => ∃ h : f ∈ N.faces.toFinset, x ⟨f, h⟩ = 1 with hX_def
  refine ⟨X, Finset.filter_subset _ _, ?_⟩
  ext e
  by_cases he : e ∈ N.edges.toFinset
  · have h0 := congrFun hx ⟨e, he⟩
    simp only [Matrix.mulVec, dotProduct, bd2] at h0
    have hterm : ∀ f : N.faces.toFinset,
        (if IsCornerOf e.1 f.1 ∧ IsCornerOf e.2 f.1 then (1 : ZMod 2) else 0) * x f =
          if (IsCornerOf e.1 f.1 ∧ IsCornerOf e.2 f.1) ∧ ∃ h : f.1 ∈ N.faces.toFinset, x ⟨f.1, h⟩ = 1 then 1
          else 0 := by
      rintro ⟨f, hf⟩
      rcases zmod2_cases (x ⟨f, hf⟩) with h | h <;> simp [h, List.mem_toFinset.1 hf]
    simp only [hterm] at h0
    rw [sum_coe_boole N.faces.toFinset
      (fun f => (IsCornerOf e.1 f ∧ IsCornerOf e.2 f) ∧ ∃ h : f ∈ N.faces.toFinset, x ⟨f, h⟩ = 1)] at h0
    have hcard : (N.faces.toFinset.filter fun f => (IsCornerOf e.1 f ∧ IsCornerOf e.2 f) ∧
        ∃ h : f ∈ N.faces.toFinset, x ⟨f, h⟩ = 1) = X.filter fun f => IsCornerOf e.1 f ∧ IsCornerOf e.2 f := by
      rw [hX_def, Finset.filter_filter]
      congr 1
      ext f
      exact and_comm
    rw [hcard] at h0
    unfold faceBdry
    rw [Finset.mem_filter]
    simp only [he, true_and]
    by_cases heγ : e ∈ γ
    · simp only [heγ, if_true] at h0
      exact iff_of_true (ZMod.natCast_eq_one_iff_odd.1 h0) heγ
    · simp only [heγ, if_false] at h0
      exact iff_of_false (Nat.not_odd_iff_even.2 (ZMod.natCast_eq_zero_iff_even.1 h0)) heγ
  · unfold faceBdry
    rw [Finset.mem_filter]
    exact iff_of_false (fun h => he h.1) (fun h => he (hγ h))

/-- **Lemma Z, uniqueness.** A face set with empty boundary is empty or everything. -/
theorem eq_empty_or_eq_of_bdry (hN : N.ClosedOriented) (hL : ∀ v, N.linkCycleB v = true)
    (hC : N.connectedB = true) {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset)
    (h : faceBdry N X = ∅) : X = ∅ ∨ X = N.faces.toFinset := by
  classical
  have hker : (fun f : N.faces.toFinset => if f.1 ∈ X then (1 : ZMod 2) else 0) ∈
      LinearMap.ker (bd2 N).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext ⟨e, he⟩
    simp only [Matrix.mulVec, dotProduct, bd2, ite_zero_mul_ite_zero, mul_one, Pi.zero_apply]
    rw [sum_coe_boole N.faces.toFinset (fun f => (IsCornerOf e.1 f ∧ IsCornerOf e.2 f) ∧ f ∈ X),
      ZMod.natCast_eq_zero_iff_even]
    have hne : e ∉ faceBdry N X := by rw [h]; exact Finset.notMem_empty e
    unfold faceBdry at hne
    rw [Finset.mem_filter, not_and, Nat.not_odd_iff_even] at hne
    convert hne he using 2
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨hX h2, h1, h2⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (ker_bd2_le hN hL hC hker)
  rcases zmod2_cases c with rfl | rfl
  · left
    refine Finset.eq_empty_of_forall_notMem fun f hf => ?_
    have := congrFun hc ⟨f, hX hf⟩
    simp [hf] at this
  · right
    refine Finset.Subset.antisymm hX fun f hf => ?_
    have := congrFun hc ⟨f, hf⟩
    by_contra hfX
    simp [hfX] at this

end

end FixedSep.Topo
