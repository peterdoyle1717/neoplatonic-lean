import FixedSep.EvenBound

/-!
# Face sets of a net: boundary parity, the local link lemma, the Gauss–Bonnet double count

B3, Lemma T (ii): G1 spec `notes/g1-specs/2026-10-30-fixedsep-thincyl.md`; informal proof
`notes/b3-cylinder/lemma-T-ii.md` §4, §6.
-/

set_option autoImplicit false

namespace FixedSep.Topo

noncomputable section

open FixedSep Net
open scoped Matrix

variable {N : Net}

theorem bdry_subset (X : Finset (Fin N.V × Fin N.V × Fin N.V)) : faceBdry N X ⊆ N.edges.toFinset :=
  Finset.filter_subset _ _

theorem bd2_mulVec_ind {X : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hX : X ⊆ N.faces.toFinset) (e : N.edges.toFinset) :
    (bd2 N *ᵥ fun f : N.faces.toFinset => if f.1 ∈ X then (1 : ZMod 2) else 0) e =
      if e.1 ∈ faceBdry N X then 1 else 0 := by
  simp only [Matrix.mulVec, dotProduct, bd2, ite_zero_mul_ite_zero, mul_one]
  rw [sum_coe_boole N.faces.toFinset (fun f => (IsCornerOf e.1.1 f ∧ IsCornerOf e.1.2 f) ∧ f ∈ X)]
  have hc : (N.faces.toFinset.filter fun f => (IsCornerOf e.1.1 f ∧ IsCornerOf e.1.2 f) ∧ f ∈ X) =
      X.filter fun f => IsCornerOf e.1.1 f ∧ IsCornerOf e.1.2 f := by
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨hX h2, h1, h2⟩
  rw [hc]
  by_cases h : e.1 ∈ faceBdry N X
  · rw [if_pos h]
    unfold faceBdry at h
    exact ZMod.natCast_eq_one_iff_odd.2 (Finset.mem_filter.1 h).2
  · rw [if_neg h]
    unfold faceBdry at h
    rw [Finset.mem_filter, not_and] at h
    exact ZMod.natCast_eq_zero_iff_even.2 (Nat.not_odd_iff_even.1 (h e.2))

/-- `∂X` has an even number of edges at every vertex. -/
theorem bdry_even (hN : N.ClosedOriented) {X : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hX : X ⊆ N.faces.toFinset) (v : Fin N.V) :
    Even ((faceBdry N X).filter fun e => e.1 = v ∨ e.2 = v).card := by
  have h0 : (bd1 N *ᵥ (bd2 N *ᵥ fun f : N.faces.toFinset => if f.1 ∈ X then (1 : ZMod 2) else 0)) v =
      0 := by
    rw [Matrix.mulVec_mulVec, bd1_mul_bd2 hN, Matrix.zero_mulVec]
    rfl
  rw [funext (bd2_mulVec_ind hX)] at h0
  simp only [Matrix.mulVec, dotProduct, bd1, ite_zero_mul_ite_zero, mul_one] at h0
  rw [sum_coe_boole N.edges.toFinset (fun e => (e.1 = v ∨ e.2 = v) ∧ e ∈ faceBdry N X),
    ZMod.natCast_eq_zero_iff_even] at h0
  convert h0 using 2
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h2, h1⟩
    exact ⟨bdry_subset X h2, h1, h2⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨h2, h1⟩

open Classical in
/-- A face predicate that agrees across every edge at `v` agrees on all faces at `v`. -/
theorem iff_at_of_local (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    (P : Fin N.V × Fin N.V × Fin N.V → Prop)
    (hloc : ∀ k k' : Fin N.V × Fin N.V × Fin N.V, k ∈ N.faces → k' ∈ N.faces → k ≠ k' → ∀ b, v ≠ b →
      IsCornerOf v k → IsCornerOf b k → IsCornerOf v k' → IsCornerOf b k' → (P k ↔ P k'))
    {f g : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hvf : IsCornerOf v f)
    (hvg : IsCornerOf v g) : P f ↔ P g := by
  obtain ⟨⟨p, q⟩, hpq⟩ := exists_rotAt_of_corner hvf
  have hpqA : (p, q) ∈ N.linkArcs v := List.mem_filterMap.2 ⟨f, hf, hpq⟩
  set A : Finset (Fin N.V) := Finset.univ.filter fun s => ∀ (k : Fin N.V × Fin N.V × Fin N.V),
    k ∈ N.faces → ∀ t : Fin N.V, N.rotAt v k = some (s, t) → (P k ↔ P f) with hA_def
  have huniq : ∀ {k k' : Fin N.V × Fin N.V × Fin N.V}, k ∈ N.faces → k' ∈ N.faces →
      ∀ {s t t' : Fin N.V}, N.rotAt v k = some (s, t) → N.rotAt v k' = some (s, t') → k = k' := by
    intro k k' hk hk' s t t' h1 h2
    exact face_eq_of_dedge hN hk hk' (corners_of_rotAt hN hk h1).2.2.2.2.1
      (corners_of_rotAt hN hk' h2).2.2.2.2.1
  have hp : p ∈ A := by
    simp only [hA_def, Finset.mem_filter, Finset.mem_univ, true_and]
    intro k hk t hkt
    obtain rfl := huniq hk hf hkt hpq
    exact Iff.rfl
  have hA : ∀ s ∈ A, N.linkNext v s ∈ A := by
    intro s hs
    rcases linkNext_cases v s with hst | hst
    · obtain ⟨k₀, hk₀, hk₀v⟩ := List.mem_filterMap.1 hst
      simp only [hA_def, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      intro k hk t hkt
      rw [← hs k₀ hk₀ _ hk₀v]
      by_cases hkk : k = k₀
      · subst hkk
        exact Iff.rfl
      · have c1 := corners_of_rotAt hN hk hkt
        have c2 := corners_of_rotAt hN hk₀ hk₀v
        exact hloc k k₀ hk hk₀ hkk _ c1.1 ((c1.2.2.2.1 v).2 (Or.inl rfl))
          ((c1.2.2.2.1 _).2 (Or.inr (Or.inl rfl))) ((c2.2.2.2.1 v).2 (Or.inl rfl))
          ((c2.2.2.2.1 _).2 (Or.inr (Or.inr rfl)))
    · rw [hst]
      exact hs
  obtain ⟨⟨p', q'⟩, hpq'⟩ := exists_rotAt_of_corner hvg
  have hg' : (p', q') ∈ N.linkArcs v := List.mem_filterMap.2 ⟨g, hg, hpq'⟩
  have hmem := start_mem_of_closed hN hL hpqA hp hA hg'
  simp only [hA_def, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact (hmem g hg q' hpq').symm

theorem at_edgeOf (v b : Fin N.V) : (N.edgeOf (v, b)).1 = v ∨ (N.edgeOf (v, b)).2 = v := by
  rcases edgeOf_ends (v, b) with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

/-- **The local link lemma.** With no edge of `∂X` at `v`, the faces at `v` are all in `X` or none. -/
theorem mem_iff_of_not_bdry_at (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset)
    (hv : ∀ e ∈ faceBdry N X, ¬(e.1 = v ∨ e.2 = v))
    {f g : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hvf : IsCornerOf v f)
    (hvg : IsCornerOf v g) : f ∈ X ↔ g ∈ X := by
  refine iff_at_of_local hN hL (· ∈ X) ?_ hf hg hvf hvg
  intro k k' hk hk' hkk' b hvb hvk hbk hvk' hbk'
  have he := edgeOf_mem_of_corners hk hvk hbk hvb
  have hnot : N.edgeOf (v, b) ∉ faceBdry N X := fun h => hv _ h (at_edgeOf v b)
  have c1 := (onFace_edgeOf_iff v b k).2 ⟨hvk, hbk⟩
  have c2 := (onFace_edgeOf_iff v b k').2 ⟨hvk', hbk'⟩
  rw [mem_bdry_iff hN hX he hk hk' hkk' c1.1 c1.2 c2.1 c2.2] at hnot
  exact not_not.1 hnot

/-- A face of `X` and a face outside `X` at `v` put an edge of `∂X` at `v`. -/
theorem exists_bdry_at (hN : N.ClosedOriented) {v : Fin N.V} (hL : N.linkCycleB v = true)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset)
    {f g : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) (hg : g ∈ N.faces) (hvf : IsCornerOf v f)
    (hvg : IsCornerOf v g) (hfX : f ∈ X) (hgX : g ∉ X) : ∃ e ∈ faceBdry N X, e.1 = v ∨ e.2 = v := by
  by_contra h
  exact hgX ((mem_iff_of_not_bdry_at hN hL hX (fun e he hev => h ⟨e, he, hev⟩) hf hg hvf hvg).1 hfX)

/-! ## The Gauss–Bonnet double count -/

theorem card_corners (hN : N.ClosedOriented) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    (Finset.univ.filter fun v => IsCornerOf v f).card = 3 := by
  obtain ⟨h1, h2, h3⟩ := (closedOriented_parts hN).2.2 f hf
  have e : (Finset.univ.filter fun v => IsCornerOf v f) = {f.1, f.2.1, f.2.2} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsCornerOf, Finset.mem_insert,
      Finset.mem_singleton]
    constructor <;> rintro (h | h | h) <;> simp [h]
  rw [e, Finset.card_insert_of_notMem, Finset.card_pair h2]
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨h1, h3.symm⟩

theorem card_ends (hN : N.ClosedOriented) {e : Fin N.V × Fin N.V} (he : e ∈ N.edges) :
    (Finset.univ.filter fun v => e.1 = v ∨ e.2 = v).card = 2 := by
  have e2 : (Finset.univ.filter fun v => e.1 = v ∨ e.2 = v) = {e.1, e.2} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (h | h) <;> simp [h]
  rw [e2, Finset.card_pair (lt_of_mem_edges hN he).ne]

theorem sum_card_corner (hN : N.ClosedOriented) {X : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hX : X ⊆ N.faces.toFinset) : ∑ v, (X.filter fun f => IsCornerOf v f).card = 3 * X.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [mul_one, ← Finset.card_filter]
  exact card_corners hN (List.mem_toFinset.1 (hX hf))

theorem sum_card_end (hN : N.ClosedOriented) {E : Finset (Fin N.V × Fin N.V)}
    (hE : E ⊆ N.edges.toFinset) : ∑ v, (E.filter fun e => e.1 = v ∨ e.2 = v).card = 2 * E.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [mul_one, ← Finset.card_filter]
  exact card_ends hN (List.mem_toFinset.1 (hE he))

/-- The edges with a face of `X` on them. -/
def eX (N : Net) (X : Finset (Fin N.V × Fin N.V × Fin N.V)) : Finset (Fin N.V × Fin N.V) :=
  N.edges.toFinset.filter fun e => ∃ f ∈ X, IsCornerOf e.1 f ∧ IsCornerOf e.2 f

/-- The Gauss–Bonnet count before Euler: `Σ_v (2 f_X(v) − 3 a_X(v)) = 6 (F_X − E_X)`. -/
theorem gb_count (hN : N.ClosedOriented) {X : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hX : X ⊆ N.faces.toFinset) :
    ∑ v, (2 * ((X.filter fun f => IsCornerOf v f).card : ℤ) -
      3 * (((eX N X).filter fun e => e.1 = v ∨ e.2 = v).card : ℤ)) =
      6 * (X.card : ℤ) - 6 * ((eX N X).card : ℤ) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (sum_card_corner hN hX)
  have h2 := congrArg (Nat.cast : ℕ → ℤ) (sum_card_end hN (E := eX N X) (Finset.filter_subset _ _))
  push_cast at h1 h2
  rw [h1, h2]
  ring

theorem isCorner_of_rotAt {v : Fin N.V} {f : Fin N.V × Fin N.V × Fin N.V} {x : Fin N.V × Fin N.V}
    (h : N.rotAt v f = some x) : IsCornerOf v f := by
  unfold Net.rotAt at h
  unfold IsCornerOf
  split_ifs at h with h1 h2 h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

/-- The faces at `v` are `deg v` many. -/
theorem card_faces_at (hN : N.ClosedOriented) (v : Fin N.V) :
    (N.faces.toFinset.filter fun f => IsCornerOf v f).card = N.deg v := by
  rw [← length_linkArcs hN v]
  unfold Net.linkArcs
  rw [List.length_filterMap_eq_countP, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((faces_nodup hN).filter _), List.toFinset_filter]
  congr 1
  ext f
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := exists_rotAt_of_corner h
    rw [hx]
    rfl
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    exact isCorner_of_rotAt hx

/-- The edges at `v` are `deg v` many. -/
theorem card_edges_at (v : Fin N.V) :
    (N.edges.toFinset.filter fun e => e.1 = v ∨ e.2 = v).card = N.deg v := by
  unfold Net.deg
  rw [← List.toFinset_card_of_nodup ((show N.edges.Nodup from List.nodup_dedup _).filter _),
    List.toFinset_filter]
  congr 1
  ext e
  simp only [Finset.mem_filter, Bool.or_eq_true, beq_iff_eq]

/-- At a vertex with all its faces in `X`: `f_X = a_X = deg`. -/
theorem gb_inside (hN : N.ClosedOriented) {X : Finset (Fin N.V × Fin N.V × Fin N.V)}
    (hX : X ⊆ N.faces.toFinset) {v : Fin N.V} (hall : ∀ f ∈ N.faces, IsCornerOf v f → f ∈ X) :
    (X.filter fun f => IsCornerOf v f).card = N.deg v ∧
      ((eX N X).filter fun e => e.1 = v ∨ e.2 = v).card = N.deg v := by
  constructor
  · rw [← card_faces_at hN v]
    congr 1
    ext f
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hX h.1, h.2⟩, fun h => ⟨hall f (List.mem_toFinset.1 h.1) h.2, h.2⟩⟩
  · rw [← card_edges_at v]
    congr 1
    ext e
    simp only [eX, Finset.mem_filter]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    obtain ⟨f, -, hf, -, -, h1f, h2f, -, -⟩ := exists_two_faces hN (List.mem_toFinset.1 h.1)
    refine ⟨f, hall f hf ?_, h1f, h2f⟩
    rcases h.2 with h' | h'
    · exact h' ▸ h1f
    · exact h' ▸ h2f

/-- At a vertex with no face in `X`: `f_X = a_X = 0`. -/
theorem gb_outside {X : Finset (Fin N.V × Fin N.V × Fin N.V)} {v : Fin N.V}
    (hnone : ∀ f ∈ X, ¬IsCornerOf v f) :
    (X.filter fun f => IsCornerOf v f).card = 0 ∧
      ((eX N X).filter fun e => e.1 = v ∨ e.2 = v).card = 0 := by
  constructor
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact hnone
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hev
    simp only [eX, Finset.mem_filter] at he
    obtain ⟨-, f, hf, h1, h2⟩ := he
    rcases hev with h' | h'
    · exact hnone f hf (h' ▸ h1)
    · exact hnone f hf (h' ▸ h2)

end

end FixedSep.Topo
