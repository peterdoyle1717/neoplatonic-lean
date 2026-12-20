import IdealPrime.NonprimeCut

/-! The orientation of the cap is determined by the retained face darts. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Topo Net

variable {V : Type*} [DecidableEq V]

def dartBalance (v : V) (e : V × V) : ℤ :=
  (if e.1 = v then 1 else 0) - (if e.2 = v then 1 else 0)

def unmatchedDarts (D : Finset (V × V)) : Finset (V × V) :=
  D.filter fun e => (e.2,e.1) ∉ D

theorem unmatched_darts_balance (D : Finset (V × V)) (v : V) :
    ∑ e ∈ unmatchedDarts D, dartBalance v e = ∑ e ∈ D, dartBalance v e := by
  let P := D.filter fun e => (e.2,e.1) ∈ D
  have hP (e : V × V) (he : e ∈ P) : (e.2,e.1) ∈ P := by
    simpa only [P, Finset.mem_filter, Prod.mk.eta, and_comm] using he
  have heq : ∑ e ∈ P, dartBalance v e =
      ∑ e ∈ P, dartBalance v (e.2,e.1) := by
    refine Finset.sum_bij (fun e _ => (e.2,e.1)) hP ?_ ?_ (fun _ _ => rfl)
    · intro e _ f _ h
      simpa only [Prod.mk.eta] using congrArg (fun d : V × V => (d.2,d.1)) h
    · intro e he
      exact ⟨(e.2,e.1),hP e he,by simp⟩
  have hneg (e : V × V) : dartBalance v (e.2,e.1) = -dartBalance v e := by
    simp only [dartBalance]
    ring
  simp only [hneg, Finset.sum_neg_distrib] at heq
  have hz : (∑ e ∈ P, dartBalance v e) = 0 := by omega
  have hsplit := Finset.sum_filter_add_sum_filter_not D (fun e => (e.2,e.1) ∈ D) (dartBalance v)
  change (∑ e ∈ P, dartBalance v e) + (∑ e ∈ unmatchedDarts D, dartBalance v e) = _ at hsplit
  simpa only [hz, zero_add] using hsplit

private theorem cap_triangle_orientation {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    {x y z : V × V}
    (hx : x = (a,b) ∨ x = (b,a)) (hy : y = (b,c) ∨ y = (c,b))
    (hz : z = (c,a) ∨ z = (a,c))
    (h : ∀ v, ∑ e ∈ ({x,y,z} : Finset (V × V)), dartBalance v e = 0) :
    ({x,y,z} : Finset (V × V)) = {(a,b),(b,c),(c,a)} ∨
      ({x,y,z} : Finset (V × V)) = {(b,a),(c,b),(a,c)} := by
  have hxy : x ≠ y := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [Prod.mk.injEq, hab, hab.symm, hbc, hbc.symm, hca, hca.symm]
  have hxz : x ≠ z := by
    rcases hx with rfl | rfl <;> rcases hz with rfl | rfl <;> simp [Prod.mk.injEq, hab, hab.symm, hbc, hbc.symm, hca, hca.symm]
  have hyz : y ≠ z := by
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp [Prod.mk.injEq, hab, hab.symm, hbc, hbc.symm, hca, hca.symm]
  have hsum (v : V) : dartBalance v x + (dartBalance v y + dartBalance v z) = 0 := by
    have ht := h v
    rw [Finset.sum_insert (by simp [hxy,hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton] at ht
    exact ht
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | have hA := hsum a
      have hB := hsum b
      simp [dartBalance, hab, hab.symm, hbc, hbc.symm, hca, hca.symm] at hA hB

variable {N : Net}

def selectedDarts (N : Net) (X : Finset (Fin N.V × Fin N.V × Fin N.V)) :
    Finset (Fin N.V × Fin N.V) :=
  ((N.faces.filter (· ∈ X)).flatMap faceDarts).toFinset

private theorem selected_dart_sum (hN : N.ClosedOriented)
    (X : Finset (Fin N.V × Fin N.V × Fin N.V)) (v : Fin N.V) :
    ∑ e ∈ selectedDarts N X, dartBalance v e = 0 := by
  have hsub : ((N.faces.filter (· ∈ X)).flatMap faceDarts).Sublist N.dedges :=
    List.filter_sublist.flatMap _
  rw [selectedDarts, List.sum_toFinset _ (hsub.nodup (closedOriented_parts hN).1)]
  generalize N.faces.filter (· ∈ X) = faces
  induction faces with
  | nil => simp
  | cons f rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, add_zero]
      simp only [faceDarts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, dartBalance]
      ring

private theorem selected_dart_iff (hN : N.ClosedOriented)
    (X : Finset (Fin N.V × Fin N.V × Fin N.V)) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    {d : Fin N.V × Fin N.V} (hd : d ∈ faceDarts f) :
    d ∈ selectedDarts N X ↔ f ∈ X := by
  simp only [selectedDarts, List.mem_toFinset, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨g,⟨hg,hgx⟩,hgd⟩
    obtain rfl := face_eq_of_dedge hN hg hf hgd hd
    exact hgx
  · intro hfx
    exact ⟨f,⟨hf,hfx⟩,hd⟩

private theorem unmatched_iff_boundary (hN : N.ClosedOriented)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset)
    {d : Fin N.V × Fin N.V} (hd : d ∈ N.dedges) :
    N.edgeOf d ∈ faceBdry N X ↔
      d ∈ unmatchedDarts (selectedDarts N X) ∨
        (d.2,d.1) ∈ unmatchedDarts (selectedDarts N X) := by
  have hr := (closedOriented_parts hN).2.1 d hd
  obtain ⟨f,hf,hdf⟩ := List.mem_flatMap.mp hd
  obtain ⟨g,hg,hdg⟩ := List.mem_flatMap.mp hr
  have hfg : f ≠ g := by
    intro he
    subst g
    exact not_mem_fd_swap hN hf hdf hdg
  have hfc := corners_of_fd hdf
  have hgc := corners_of_fd hdg
  have cf := (onFace_edgeOf_iff d.1 d.2 f).mpr hfc
  have cg := (onFace_edgeOf_iff d.1 d.2 g).mpr hgc.symm
  have hbf := mem_bdry_iff hN hX (edgeOf_mem_edges hd) hf hg hfg cf.1 cf.2 cg.1 cg.2
  have hfd := selected_dart_iff hN X hf hdf
  have hgd := selected_dart_iff hN X hg hdg
  simp only [unmatchedDarts, Finset.mem_filter, Prod.mk.eta, hfd, hgd]
  rw [hbf]
  tauto

private theorem directed_of_edgeOf {u w : Fin N.V} (hN : N.ClosedOriented)
    (he : N.edgeOf (u,w) ∈ N.edges) : (u,w) ∈ N.dedges := by
  obtain ⟨d,hd,heq⟩ := mem_edges.mp he
  rcases eq_or_eq_swap_of_edgeOf_eq heq with h | h
  · simpa only [h] using hd
  · have hr := (closedOriented_parts hN).2.1 d hd
    simpa only [h] using hr

private theorem unmatched_is_original (X : Finset (Fin N.V × Fin N.V × Fin N.V))
    {d : Fin N.V × Fin N.V} (hd : d ∈ unmatchedDarts (selectedDarts N X)) : d ∈ N.dedges := by
  have hs := (Finset.mem_filter.mp hd).1
  obtain ⟨f,hf,hdf⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hs)
  exact mem_dedges_of_fd (List.mem_of_mem_filter hf) hdf

/-- The unmatched darts of a side of a triangular cut run in one cyclic order.
The cap face contributes the reversed order. -/
theorem cap_dart_orientation (hN : N.ClosedOriented)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset)
    {a b c : Fin N.V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hB : faceBdry N X = triangleBoundary N a b c) :
    unmatchedDarts (selectedDarts N X) = {(a,b),(b,c),(c,a)} ∨
      unmatchedDarts (selectedDarts N X) = {(b,a),(c,b),(a,c)} := by
  let U := unmatchedDarts (selectedDarts N X)
  have hU (u w : Fin N.V) (he : N.edgeOf (u,w) ∈ triangleBoundary N a b c) :
      ∃ d ∈ U, d = (u,w) ∨ d = (w,u) := by
    have hbdy : N.edgeOf (u,w) ∈ faceBdry N X := by rw [hB]; exact he
    have hd := directed_of_edgeOf hN (List.mem_toFinset.mp (bdry_subset X hbdy))
    rcases (unmatched_iff_boundary hN hX hd).mp hbdy with h | h
    · exact ⟨(u,w),h,Or.inl rfl⟩
    · exact ⟨(w,u),h,Or.inr rfl⟩
  obtain ⟨x,hx,hx'⟩ := hU a b (by simp [triangleBoundary])
  obtain ⟨y,hy,hy'⟩ := hU b c (by simp [triangleBoundary])
  obtain ⟨z,hz,hz'⟩ := hU c a (by simp [triangleBoundary])
  have hsame (d e : Fin N.V × Fin N.V) (hd : d ∈ U) (he : e ∈ U)
      (hedge : N.edgeOf d = N.edgeOf e) : d = e := by
    rcases eq_or_eq_swap_of_edgeOf_eq hedge with h | h
    · exact h.symm
    · exact ((Finset.mem_filter.mp hd).2 (h ▸ (Finset.mem_filter.mp he).1)).elim
  have grab (d : Fin N.V × Fin N.V) (hd : d ∈ U) : N.edgeOf d ∈ triangleBoundary N a b c := by
    rw [← hB]
    exact (unmatched_iff_boundary hN hX (unmatched_is_original X hd)).mpr (Or.inl hd)
  have heq : U = {x,y,z} := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hd
      have hh := grab d hd
      simp only [triangleBoundary, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with h | h | h
      · left
        apply hsame d x hd hx
        rcases hx' with rfl | rfl
        · exact h
        · rwa [edgeOf_flip a b]
      · right; left
        apply hsame d y hd hy
        rcases hy' with rfl | rfl
        · exact h
        · rwa [edgeOf_flip b c]
      · right; right
        apply hsame d z hd hz
        rcases hz' with rfl | rfl
        · exact h
        · rwa [edgeOf_flip c a]
    · rintro (rfl | rfl | rfl)
      · exact hx
      · exact hy
      · exact hz
  have hsum (v : Fin N.V) : ∑ e ∈ U, dartBalance v e = 0 :=
    (unmatched_darts_balance (selectedDarts N X) v).trans (selected_dart_sum hN X v)
  change U = _ ∨ U = _
  rw [heq] at hsum ⊢
  exact cap_triangle_orientation hab hbc hca hx' hy' hz' hsum

end IdealPrime.Nonprime
