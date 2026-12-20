import Lob.CornerPartition
import Lob.Cone

theorem closed_oriented_dedge_count_one (N : Net) (hN : N.ClosedOriented) (e : Fin N.V × Fin N.V) (he : e ∈ N.dedges) : N.dedges.count e = 1 := by
  unfold Net.ClosedOriented Net.closedOrientedB at hN
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hN
  have hD : (N.dedges.all fun e => N.dedges.count e == 1 && N.dedges.contains (e.2, e.1)) = true := hN.1.1.2
  have h := (List.all_eq_true.mp hD) e he
  simp at h
  exact h.1

theorem closed_oriented_dedge_reverse_mem (N : Net) (hN : N.ClosedOriented) (e : Fin N.V × Fin N.V) (he : e ∈ N.dedges) : (e.2, e.1) ∈ N.dedges := by
  rcases e with ⟨a, b⟩
  unfold Net.ClosedOriented Net.closedOrientedB at hN
  simp at hN
  exact ((hN.1.1.2 a b he).2)

theorem closed_oriented_face_distinct (N : Net) (hN : N.ClosedOriented) (f : Fin N.V × Fin N.V × Fin N.V) (hf : f ∈ N.faces) : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1 := by
  unfold Net.ClosedOriented at hN
  unfold Net.closedOrientedB at hN
  simp at hN
  have hf' : (f.1, f.2.1, f.2.2) ∈ N.faces := by
    simpa only [Prod.mk.eta] using hf
  have hface := hN.1.2 f.1 f.2.1 f.2.2 hf'
  exact ⟨hface.1.1, hface.1.2, hface.2⟩

private lemma face_out_count {n : Nat} (v : Fin n) (f : Fin n × Fin n × Fin n)
    (h1 : f.1 ≠ f.2.1) (h2 : f.2.1 ≠ f.2.2) (h3 : f.2.2 ≠ f.1) :
    (([(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]).filter
        (fun d => d.1 == v)).length =
      if (f.1 == v || f.2.1 == v || f.2.2 == v) then 1 else 0 := by
  by_cases e1 : f.1 = v <;> by_cases e2 : f.2.1 = v <;> by_cases e3 : f.2.2 = v <;>
    simp_all [List.filter_cons]

private lemma stepA_aux {n : Nat} (v : Fin n)
    (l : List (Fin n × Fin n × Fin n))
    (hdist : ∀ f ∈ l, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) :
    (l.filter (fun f => f.1 == v || f.2.1 == v || f.2.2 == v)).length =
      ((l.flatMap fun f => [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]).filter
        (fun d => d.1 == v)).length := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    have hf := hdist f (List.mem_cons_self ..)
    have hl : ∀ g ∈ l, g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.2.2 ≠ g.1 :=
      fun g hg => hdist g (List.mem_cons_of_mem _ hg)
    have hcount := face_out_count v f hf.1 hf.2.1 hf.2.2
    rw [List.flatMap_cons, List.filter_append, List.length_append, hcount,
        ← ih hl, List.filter_cons]
    by_cases hPf : (f.1 == v || f.2.1 == v || f.2.2 == v) = true
    · rw [if_pos hPf, if_pos hPf, List.length_cons]
      omega
    · rw [if_neg hPf, if_neg hPf]
      omega

/-- Step A: faces containing `v` are counted by outgoing dedges at `v`. -/
private lemma faces_eq_out_dedges (N : Net) (hN : N.ClosedOriented) (v : Fin N.V) :
    ((N.faces.filter (fun f => f.1 == v || f.2.1 == v || f.2.2 == v)).length) =
      ((N.dedges.filter (fun d => d.1 == v)).length) :=
  stepA_aux v N.faces (fun f hf => closed_oriented_face_distinct N hN f hf)

private lemma edgeOf_comm (N : Net) (a b : Fin N.V) :
    N.edgeOf (a, b) = N.edgeOf (b, a) := by
  show (if a ≤ b then (a, b) else (b, a)) = (if b ≤ a then (b, a) else (a, b))
  rcases le_total a b with h | h
  · rcases eq_or_lt_of_le h with rfl | hlt
    · rfl
    · rw [if_pos h, if_neg (not_le.2 hlt)]
  · rcases eq_or_lt_of_le h with rfl | hlt
    · rfl
    · rw [if_neg (not_le.2 hlt), if_pos h]

private lemma edgeOf_fst_or_snd (N : Net) (v u : Fin N.V) :
    (N.edgeOf (v, u)).1 = v ∨ (N.edgeOf (v, u)).2 = v := by
  unfold Net.edgeOf
  by_cases h : v ≤ u <;> simp [h]

private lemma edgeOf_inj_at (N : Net) (v a b : Fin N.V)
    (h : N.edgeOf (v, a) = N.edgeOf (v, b)) : a = b := by
  have h' : (if v ≤ a then ((v, a) : Fin N.V × Fin N.V) else (a, v)) =
      (if v ≤ b then ((v, b) : Fin N.V × Fin N.V) else (b, v)) := h
  by_cases ha : v ≤ a <;> by_cases hb : v ≤ b
  · rw [if_pos ha, if_pos hb] at h'
    exact (Prod.ext_iff.1 h').2
  · rw [if_pos ha, if_neg hb] at h'
    exact absurd (le_of_eq (Prod.ext_iff.1 h').1) hb
  · rw [if_neg ha, if_pos hb] at h'
    exact absurd (le_of_eq ((Prod.ext_iff.1 h').1).symm) ha
  · rw [if_neg ha, if_neg hb] at h'
    exact (Prod.ext_iff.1 h').1

private lemma edgeOf_coords (N : Net) (d : Fin N.V × Fin N.V) :
    N.edgeOf d = d ∨ N.edgeOf d = (d.2, d.1) := by
  unfold Net.edgeOf
  by_cases h : d.1 ≤ d.2 <;> simp [h]

/-- Step B: outgoing dedges at `v` are counted by undirected edges at `v`. -/
private lemma out_dedges_eq_deg (N : Net) (hN : N.ClosedOriented) (v : Fin N.V) :
    ((N.dedges.filter (fun d => d.1 == v)).length) = N.deg v := by
  have hnodupD : N.dedges.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro a
    by_cases ha : a ∈ N.dedges
    · exact le_of_eq (closed_oriented_dedge_count_one N hN a ha)
    · simp [List.count_eq_zero.2 ha]
  have hnodupOut : (N.dedges.filter (fun d => d.1 == v)).Nodup := hnodupD.filter _
  have hinj : ∀ d ∈ N.dedges.filter (fun d => d.1 == v),
      ∀ d' ∈ N.dedges.filter (fun d => d.1 == v),
      N.edgeOf d = N.edgeOf d' → d = d' := by
    intro d hd d' hd' he
    have h1 : d.1 = v := by simpa using (List.mem_filter.1 hd).2
    have h2 : d'.1 = v := by simpa using (List.mem_filter.1 hd').2
    have hd2 : (v, d.2) = d := by rw [← h1]
    have hd2' : (v, d'.2) = d' := by rw [← h2]
    -- (eta for pairs is definitional; the rw closes these goals)
    have he' : N.edgeOf (v, d.2) = N.edgeOf (v, d'.2) := by
      rw [hd2, hd2']; exact he
    have : d.2 = d'.2 := edgeOf_inj_at N v d.2 d'.2 he'
    calc d = (v, d.2) := hd2.symm
      _ = (v, d'.2) := by rw [this]
      _ = d' := hd2'
  have hnodupMap : ((N.dedges.filter (fun d => d.1 == v)).map N.edgeOf).Nodup :=
    List.Nodup.map_on hinj hnodupOut
  have hnodupE : ((N.edges.filter (fun e => e.1 == v || e.2 == v))).Nodup := by
    unfold Net.edges
    exact (List.nodup_dedup _).filter _
  have hmem : ∀ x, x ∈ (N.dedges.filter (fun d => d.1 == v)).map N.edgeOf ↔
      x ∈ N.edges.filter (fun e => e.1 == v || e.2 == v) := by
    intro x
    constructor
    · rintro hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      have hdD : d ∈ N.dedges := (List.mem_filter.1 hd).1
      have hdv : d.1 = v := by simpa using (List.mem_filter.1 hd).2
      refine List.mem_filter.2 ⟨?_, ?_⟩
      · unfold Net.edges
        exact List.mem_dedup.2 (List.mem_map.2 ⟨d, hdD, rfl⟩)
      · have hor := edgeOf_fst_or_snd N v d.2
        have hde : (v, d.2) = d := by rw [← hdv]
        rw [hde] at hor
        rcases hor with h | h <;> simp [h]
    · rintro hx
      obtain ⟨hxE, hxv⟩ := List.mem_filter.1 hx
      unfold Net.edges at hxE
      obtain ⟨d, hdD, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hxE)
      have hv : (N.edgeOf d).1 = v ∨ (N.edgeOf d).2 = v := by
        simpa using hxv
      have hcoords : d.1 = v ∨ d.2 = v := by
        rcases edgeOf_coords N d with h | h
        · rw [h] at hv; exact hv
        · rw [h] at hv; exact hv.symm
      rcases hcoords with h | h
      · exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hdD, by simp [h]⟩, rfl⟩
      · have hrev : (d.2, d.1) ∈ N.dedges :=
          closed_oriented_dedge_reverse_mem N hN d hdD
        refine List.mem_map.2 ⟨(d.2, d.1), List.mem_filter.2 ⟨hrev, by simp [h]⟩, ?_⟩
        exact (edgeOf_comm N d.2 d.1).trans (by rfl)
  have hfin : ((N.dedges.filter (fun d => d.1 == v)).map N.edgeOf).toFinset =
      (N.edges.filter (fun e => e.1 == v || e.2 == v)).toFinset := by
    ext x
    simp only [List.mem_toFinset]
    exact hmem x
  have hlen : ((N.dedges.filter (fun d => d.1 == v)).map N.edgeOf).length =
      (N.edges.filter (fun e => e.1 == v || e.2 == v)).length := by
    rw [← List.toFinset_card_of_nodup hnodupMap,
        ← List.toFinset_card_of_nodup hnodupE, hfin]
  have := hlen
  rw [List.length_map] at this
  simpa [Net.deg] using this

theorem closed_oriented_faces_at_vertex_eq_deg (N : Net) (hN : N.ClosedOriented) (v : Fin N.V) : ((N.faces.filter (fun f => f.1 == v || f.2.1 == v || f.2.2 == v)).length) = N.deg v := by
  rw [faces_eq_out_dedges N hN v, out_dedges_eq_deg N hN v]

private lemma length_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun a => !(p a))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hpa : p a <;> simp [List.filter_cons, hpa] <;> omega

private lemma closed_oriented_V_ge_4 (N : Net) (hN : N.ClosedOriented) :
    4 ≤ N.V := by
  unfold Net.ClosedOriented Net.closedOrientedB at hN
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hN
  exact hN.1.1.1

private lemma dedge_no_loop (N : Net) (hN : N.ClosedOriented) :
    ∀ d ∈ N.dedges, d.1 ≠ d.2 := by
  intro d hd
  unfold Net.dedges at hd
  obtain ⟨f, hf, hdf⟩ := List.mem_flatMap.1 hd
  have hdist := closed_oriented_face_distinct N hN f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  rcases hdf with rfl | rfl | rfl
  · exact hdist.1
  · exact hdist.2.1
  · exact hdist.2.2

private lemma coned_length_add (N : Net) (v0 : Fin N.V) :
    (N.coned v0).length +
      (N.faces.filter (fun f => f.1 == v0 || f.2.1 == v0 || f.2.2 == v0)).length =
      N.faces.length := by
  have h := length_filter_not N.faces
    (fun f => f.1 == v0 || f.2.1 == v0 || f.2.2 == v0)
  unfold Net.coned
  omega

private lemma adjB_iff_dedge (N : Net) (hN : N.ClosedOriented) (v w : Fin N.V) :
    N.adjB v w = true ↔ (v, w) ∈ N.dedges := by
  unfold Net.adjB
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · simpa using h
    · have hm : (w, v) ∈ N.dedges := by simpa using h
      simpa using closed_oriented_dedge_reverse_mem N hN (w, v) hm
  · intro h
    exact Bool.or_eq_true_iff.2 (Or.inl (by simpa using h))

private lemma adj_count_eq_deg (N : Net) (hN : N.ClosedOriented) (v0 : Fin N.V) :
    ((List.finRange N.V).filter
        (fun w => !(w == v0) && N.adjB v0 w)).length = N.deg v0 := by
  rw [← out_dedges_eq_deg N hN v0]
  have hnodupD : N.dedges.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro a
    by_cases ha : a ∈ N.dedges
    · exact le_of_eq (closed_oriented_dedge_count_one N hN a ha)
    · simp [List.count_eq_zero.2 ha]
  have hnodupOut : (N.dedges.filter (fun d => d.1 == v0)).Nodup := hnodupD.filter _
  have hinj : ∀ d ∈ N.dedges.filter (fun d => d.1 == v0),
      ∀ d' ∈ N.dedges.filter (fun d => d.1 == v0),
      d.2 = d'.2 → d = d' := by
    intro d hd d' hd' h2
    have e1 : d.1 = v0 := by simpa using (List.mem_filter.1 hd).2
    have e2 : d'.1 = v0 := by simpa using (List.mem_filter.1 hd').2
    calc d = (d.1, d.2) := rfl
      _ = (v0, d'.2) := by rw [e1, h2]
      _ = (d'.1, d'.2) := by rw [e2]
      _ = d' := rfl
  have hnodupMap : ((N.dedges.filter (fun d => d.1 == v0)).map Prod.snd).Nodup :=
    List.Nodup.map_on hinj hnodupOut
  have hnodupL : ((List.finRange N.V).filter
      (fun w => !(w == v0) && N.adjB v0 w)).Nodup :=
    (List.nodup_finRange _).filter _
  have hmem : ∀ w, w ∈ (N.dedges.filter (fun d => d.1 == v0)).map Prod.snd ↔
      w ∈ (List.finRange N.V).filter (fun w => !(w == v0) && N.adjB v0 w) := by
    intro w
    constructor
    · rintro hw
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hw
      have hdD : d ∈ N.dedges := (List.mem_filter.1 hd).1
      have hdv : d.1 = v0 := by simpa using (List.mem_filter.1 hd).2
      have hne : d.2 ≠ v0 := by
        intro h
        exact dedge_no_loop N hN d hdD (hdv.trans h.symm)
      have hdd : (v0, d.2) ∈ N.dedges := by
        have : (d.1, d.2) ∈ N.dedges := by simpa using hdD
        rwa [hdv] at this
      refine List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩
      simp [hne, (adjB_iff_dedge N hN v0 d.2).2 hdd]
    · rintro hw
      obtain ⟨-, hcond⟩ := List.mem_filter.1 hw
      have hne : w ≠ v0 := by
        rcases Bool.and_eq_true_iff.1 hcond with ⟨h1, -⟩
        simpa using h1
      have hadj : N.adjB v0 w = true :=
        (Bool.and_eq_true_iff.1 hcond).2
      have hdd : (v0, w) ∈ N.dedges := (adjB_iff_dedge N hN v0 w).1 hadj
      exact List.mem_map.2 ⟨(v0, w),
        List.mem_filter.2 ⟨hdd, by simp⟩, rfl⟩
  have hfin : ((N.dedges.filter (fun d => d.1 == v0)).map Prod.snd).toFinset =
      ((List.finRange N.V).filter
        (fun w => !(w == v0) && N.adjB v0 w)).toFinset := by
    ext w
    simp only [List.mem_toFinset]
    exact (hmem w).symm.symm
  have hlen := congrArg Finset.card hfin
  rw [List.toFinset_card_of_nodup hnodupMap,
      List.toFinset_card_of_nodup hnodupL, List.length_map] at hlen
  omega

private lemma count_v0_one (N : Net) (v0 : Fin N.V) :
    ((List.finRange N.V).filter (fun w => w == v0)).length = 1 := by
  have hmem : v0 ∈ List.finRange N.V := List.mem_finRange _
  have hnd : (List.finRange N.V).Nodup := List.nodup_finRange _
  have hcount : (List.finRange N.V).count v0 = 1 := by
    have hle := List.nodup_iff_count_le_one.1 hnd v0
    have hge := List.count_pos_iff.2 hmem
    omega
  rw [← List.countP_eq_length_filter]
  simpa [List.count] using hcount

private lemma nonadj_partition (N : Net) (hN : N.ClosedOriented) (v0 : Fin N.V) :
    1 + N.deg v0 +
      ((List.finRange N.V).filter
        (fun w => !(w == v0) && !(N.adjB v0 w))).length = N.V := by
  have h1 := length_filter_not (List.finRange N.V) (fun w => w == v0)
  have h2 := length_filter_not
    ((List.finRange N.V).filter (fun w => !(w == v0)))
    (fun w => N.adjB v0 w)
  rw [List.filter_filter, List.filter_filter] at h2
  have hc1 := count_v0_one N v0
  have hadj := adj_count_eq_deg N hN v0
  have hlen : (List.finRange N.V).length = N.V := List.length_finRange
  simp only [Bool.and_comm] at h2
  simp only [] at h1 h2
  omega

theorem base_vertex_count_formula (N : Net) (hN : N.ClosedOriented) (hF : N.faces.length = 2 * N.V - 4) (v0 : Fin N.V) : (N.deg v0 : ℝ) - ((N.coned v0).length : ℝ) + 2 * ((((List.finRange N.V).filter (fun w => !(w == v0) && !(N.adjB v0 w))).length : ℝ)) = 2 := by
  have hV4 := closed_oriented_V_ge_4 N hN
  have hconed : (N.coned v0).length + N.deg v0 = N.faces.length := by
    have h1 := coned_length_add N v0
    have h2 := closed_oriented_faces_at_vertex_eq_deg N hN v0
    omega
  have hpart := nonadj_partition N hN v0
  have hFR : (N.faces.length : ℝ) = 2 * (N.V : ℝ) - 4 := by
    rw [hF]
    have h4 : (4 : ℕ) ≤ 2 * N.V := by omega
    push_cast [Nat.cast_sub h4]
    ring
  have hconedR : ((N.coned v0).length : ℝ) + (N.deg v0 : ℝ) =
      (N.faces.length : ℝ) := by exact_mod_cast hconed
  have hpartR : (1 : ℝ) + (N.deg v0 : ℝ) +
      (((List.finRange N.V).filter
        (fun w => !(w == v0) && !(N.adjB v0 w))).length : ℝ) = (N.V : ℝ) := by
    exact_mod_cast hpart
  linarith

theorem coned_faces_at_adjacent_eq_deg_sub_two (N : Net) (hN : N.ClosedOriented) (v0 w : Fin N.V) (hw : w ≠ v0) (hadj : N.adjB v0 w = true) : (((N.coned v0).filter (fun f => f.1 == w || f.2.1 == w || f.2.2 == w)).length) + 2 = N.deg w := by
  have hvw : v0 ≠ w := by intro h; exact hw h.symm
  let contains : Fin N.V → (Fin N.V × Fin N.V × Fin N.V) → Bool := fun v f => f.1 == v || f.2.1 == v || f.2.2 == v
  let fedges : (Fin N.V × Fin N.V × Fin N.V) → List (Fin N.V × Fin N.V) := fun f => [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]
  have hface : ∀ f : Fin N.V × Fin N.V × Fin N.V,
      f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1 →
      (fedges f).count (v0, w) + (fedges f).count (w, v0) =
        if contains v0 f && contains w f then 1 else 0 := by
    intro f hdist
    rcases f with ⟨a,b,c⟩
    by_cases ha0 : a = v0 <;> by_cases hb0 : b = v0 <;> by_cases hc0 : c = v0 <;>
    by_cases haw : a = w <;> by_cases hbw : b = w <;> by_cases hcw : c = w <;>
    simp [fedges, contains, ha0, hb0, hc0, haw, hbw, hcw, hvw] at * <;> try exact hw
  have hcount_filter : ∀ fs : List (Fin N.V × Fin N.V × Fin N.V),
      (∀ f ∈ fs, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) →
      (fs.filter (fun f => contains v0 f && contains w f)).length =
        (fs.flatMap fedges).count (v0, w) + (fs.flatMap fedges).count (w, v0) := by
    intro fs hdist
    induction fs with
    | nil => simp
    | cons f fs ih =>
        have hf : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1 := hdist f (by simp)
        have hfs : ∀ g ∈ fs, g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.2.2 ≠ g.1 := by
          intro g hg
          exact hdist g (by simp [hg])
        have hih := ih hfs
        have hfacef := hface f hf
        by_cases hp : contains v0 f && contains w f
        · simp [hp, hih] at *
          omega
        · simp [hp, hih] at *
          omega
  have hAdjMem : (v0, w) ∈ N.dedges ∨ (w, v0) ∈ N.dedges := by
    unfold Net.adjB at hadj
    rw [Bool.or_eq_true] at hadj
    rcases hadj with h | h
    · left
      simpa using h
    · right
      simpa using h
  have hmem_vw : (v0, w) ∈ N.dedges := by
    rcases hAdjMem with h | h
    · exact h
    · exact closed_oriented_dedge_reverse_mem N hN (w, v0) h
  have hmem_wv : (w, v0) ∈ N.dedges := by
    rcases hAdjMem with h | h
    · exact closed_oriented_dedge_reverse_mem N hN (v0, w) h
    · exact h
  have hcnt_vw : N.dedges.count (v0, w) = 1 := closed_oriented_dedge_count_one N hN (v0, w) hmem_vw
  have hcnt_wv : N.dedges.count (w, v0) = 1 := closed_oriented_dedge_count_one N hN (w, v0) hmem_wv
  have hboth_len : (N.faces.filter (fun f => contains v0 f && contains w f)).length = 2 := by
    have hdist_faces : ∀ f ∈ N.faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1 := by
      intro f hf
      exact closed_oriented_face_distinct N hN f hf
    have hcf := hcount_filter N.faces hdist_faces
    have hcnt_vw' : (N.faces.flatMap fedges).count (v0, w) = 1 := by
      simpa [Net.dedges, fedges] using hcnt_vw
    have hcnt_wv' : (N.faces.flatMap fedges).count (w, v0) = 1 := by
      simpa [Net.dedges, fedges] using hcnt_wv
    rw [hcf, hcnt_vw', hcnt_wv']
  have hsplit_len : ((N.coned v0).filter (contains w)).length + 2 = (N.faces.filter (contains w)).length := by
    have hpart := List.length_eq_length_filter_add (l := N.faces.filter (contains w)) (f := contains v0)
    have hboth_comm : ((N.faces.filter (contains w)).filter (contains v0)).length =
        (N.faces.filter (fun f => contains v0 f && contains w f)).length := by
      simp [List.filter_comm]
    have hnot_comm : ((N.faces.filter (contains w)).filter (fun x => !contains v0 x)).length =
        ((N.coned v0).filter (contains w)).length := by
      change ((N.faces.filter (contains w)).filter (fun x => !contains v0 x)).length =
        ((N.faces.filter (fun x => !contains v0 x)).filter (contains w)).length
      rw [List.filter_comm]
    rw [hboth_comm, hnot_comm, hboth_len] at hpart
    omega
  have hdeg := closed_oriented_faces_at_vertex_eq_deg N hN w
  exact (hsplit_len.trans (by simpa [contains] using hdeg))

theorem coned_faces_at_nonadjacent_eq_deg (N : Net) (hN : N.ClosedOriented) (v0 w : Fin N.V) (hw : w ≠ v0) (hadj : N.adjB v0 w = false) : (((N.coned v0).filter (fun f => f.1 == w || f.2.1 == w || f.2.2 == w)).length) = N.deg w := by
  rw [← closed_oriented_faces_at_vertex_eq_deg N hN w]
  unfold Net.coned
  simp only [List.filter_filter]
  let containsW : (Fin N.V × Fin N.V × Fin N.V) → Bool := fun f => f.1 == w || f.2.1 == w || f.2.2 == w
  let avoidsV0 : (Fin N.V × Fin N.V × Fin N.V) → Bool := fun f => !(f.1 == v0 || f.2.1 == v0 || f.2.2 == v0)
  change (List.filter (fun a => containsW a && avoidsV0 a) N.faces).length = (List.filter containsW N.faces).length
  have hmem_edge12 : ∀ f ∈ N.faces, N.dedges.contains (f.1, f.2.1) = true := by
    intro f hf
    rw [List.contains_iff]
    unfold Net.dedges
    simp only [List.mem_flatMap, List.mem_cons, List.mem_singleton]
    exact ⟨f, hf, Or.inl rfl⟩
  have hmem_edge23 : ∀ f ∈ N.faces, N.dedges.contains (f.2.1, f.2.2) = true := by
    intro f hf
    rw [List.contains_iff]
    unfold Net.dedges
    simp only [List.mem_flatMap, List.mem_cons, List.mem_singleton]
    exact ⟨f, hf, Or.inr (Or.inl rfl)⟩
  have hmem_edge31 : ∀ f ∈ N.faces, N.dedges.contains (f.2.2, f.1) = true := by
    intro f hf
    rw [List.contains_iff]
    unfold Net.dedges
    simp only [List.mem_flatMap, List.mem_cons, List.mem_singleton]
    exact ⟨f, hf, Or.inr (Or.inr (Or.inl rfl))⟩
  have himp : ∀ f ∈ N.faces, containsW f = true → avoidsV0 f = true := by
    intro f hf hfw
    have hwpos : f.1 = w ∨ f.2.1 = w ∨ f.2.2 = w := by
      unfold containsW at hfw
      simp only [Bool.or_eq_true, beq_iff_eq] at hfw
      rcases hfw with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hnotv : ¬ (f.1 = v0 ∨ f.2.1 = v0 ∨ f.2.2 = v0) := by
      intro hvpos
      rcases hwpos with hw1 | hw2 | hw3
      · rcases hvpos with hv1 | hv2 | hv3
        · exact hw (hw1.symm.trans hv1)
        · have hadjtrue : N.adjB v0 w = true := by
            unfold Net.adjB
            rw [← hv2, ← hw1]
            simp only [hmem_edge12 f hf, Bool.or_true]
          rw [hadj] at hadjtrue
          contradiction
        · have hadjtrue : N.adjB v0 w = true := by
            unfold Net.adjB
            rw [← hv3, ← hw1]
            simp only [hmem_edge31 f hf, Bool.true_or]
          rw [hadj] at hadjtrue
          contradiction
      · rcases hvpos with hv1 | hv2 | hv3
        · have hadjtrue : N.adjB v0 w = true := by
            unfold Net.adjB
            rw [← hv1, ← hw2]
            simp only [hmem_edge12 f hf, Bool.true_or]
          rw [hadj] at hadjtrue
          contradiction
        · exact hw (hw2.symm.trans hv2)
        · have hadjtrue : N.adjB v0 w = true := by
            unfold Net.adjB
            rw [← hv3, ← hw2]
            simp only [hmem_edge23 f hf, Bool.or_true]
          rw [hadj] at hadjtrue
          contradiction
      · rcases hvpos with hv1 | hv2 | hv3
        · have hadjtrue : N.adjB v0 w = true := by
            unfold Net.adjB
            rw [← hv1, ← hw3]
            simp only [hmem_edge31 f hf, Bool.or_true]
          rw [hadj] at hadjtrue
          contradiction
        · have hadjtrue : N.adjB v0 w = true := by
            unfold Net.adjB
            rw [← hv2, ← hw3]
            simp only [hmem_edge23 f hf, Bool.true_or]
          rw [hadj] at hadjtrue
          contradiction
        · exact hw (hw3.symm.trans hv3)
    unfold avoidsV0
    cases hvb : (f.1 == v0 || f.2.1 == v0 || f.2.2 == v0)
    · simp only [Bool.not_false]
    · have hvpos : f.1 = v0 ∨ f.2.1 = v0 ∨ f.2.2 = v0 := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hvb
        rcases hvb with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      exact False.elim (hnotv hvpos)
  have hlen_aux : ∀ l : List (Fin N.V × Fin N.V × Fin N.V), (∀ f ∈ l, containsW f = true → avoidsV0 f = true) →
      (List.filter (fun a => containsW a && avoidsV0 a) l).length = (List.filter containsW l).length := by
    intro l
    induction l with
    | nil =>
        intro _
        simp only [List.filter_nil, List.length_nil]
    | cons f fs ih =>
        intro hl
        simp only [List.mem_cons] at hl
        simp only [List.filter_cons]
        by_cases hcw : containsW f = true
        · have hav : avoidsV0 f = true := hl f (Or.inl rfl) hcw
          simp only [hcw, hav, Bool.true_and]
          have htail : ∀ x ∈ fs, containsW x = true → avoidsV0 x = true := by
            intro x hx
            exact hl x (Or.inr hx)
          exact congrArg Nat.succ (ih htail)
        · have hcwfalse : containsW f = false := by cases h : containsW f <;> simp_all
          simp only [hcwfalse, Bool.false_and]
          have htail : ∀ x ∈ fs, containsW x = true → avoidsV0 x = true := by
            intro x hx
            exact hl x (Or.inr hx)
          exact ih htail
  exact hlen_aux N.faces himp

theorem feasible_cone_edge_nonadj (N : Net) (v0 w : Fin N.V) (x : Nat → Fin 3 → ℝ) (hFeas : N.Feasible v0 x) (hw : w ≠ v0) (hadj : N.adjB v0 w = false) : N.angleSum v0 x (N.edgeOf (v0, w)) = 2 * Real.pi := by
  rcases hFeas with ⟨hface, hcone, hpos⟩
  exact hcone w hw hadj

theorem feasible_face_finRange_sum (N : Net) (v0 : Fin N.V) (x : Nat → Fin 3 → ℝ) (hFeas : N.Feasible v0 x) (i : Nat) (hi : i < (N.coned v0).length) : ((List.finRange 3).map (fun j => x i j)).sum = Real.pi := by
  have h := hFeas.1 i hi
  norm_num [List.finRange]
  rw [← h]
  ring

def conjecture_baseSurfaceMassPartition : Prop :=
  ∀ (N : Net) (hN : N.ClosedOriented) (v0 : Fin N.V) (x : Nat → Fin 3 → ℝ) (hFeas : N.Feasible v0 x),
    (((N.edges.filter (fun e => e.1 == v0 || e.2 == v0)).map (N.angleSum v0 x)).sum) = ((N.coned v0).length : ℝ) * Real.pi - (2 * Real.pi) * ((((List.finRange N.V).filter (fun w => !(w == v0) && !(N.adjB v0 w))).length : ℝ))

theorem angle_mass_base_vertex_of_partition (hpart : conjecture_baseSurfaceMassPartition) (N : Net) (hN : N.ClosedOriented) (hF : N.faces.length = 2 * N.V - 4) (v0 : Fin N.V) (x : Nat → Fin 3 → ℝ) (hFeas : N.Feasible v0 x) : (((N.edges.filter (fun e => e.1 == v0 || e.2 == v0)).map (N.angleSum v0 x)).sum) = ((N.deg v0 : ℝ) - 2) * Real.pi := by
  have hmass := hpart N hN v0 x hFeas
  rw [hmass]
  have hcount := base_vertex_count_formula N hN hF v0
  let c : ℝ := ((N.coned v0).length : ℝ)
  let m : ℝ := ((((List.finRange N.V).filter (fun w => !(w == v0) && !(N.adjB v0 w))).length : ℝ))
  let d : ℝ := (N.deg v0 : ℝ)
  have hfac : c - 2 * m = d - 2 := by
    dsimp [c, m, d]
    nlinarith [hcount]
  calc
    ((N.coned v0).length : ℝ) * Real.pi - (2 * Real.pi) * ((((List.finRange N.V).filter (fun w => !(w == v0) && !(N.adjB v0 w))).length : ℝ))
        = (c - 2 * m) * Real.pi := by
          dsimp [c, m]
          ring
    _ = (d - 2) * Real.pi := by rw [hfac]
    _ = ((N.deg v0 : ℝ) - 2) * Real.pi := by rfl

theorem list_sum_const_sub {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) : (l.map (fun a => c - f a)).sum = (l.length : ℝ) * c - (l.map f).sum := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul, sub_zero]
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.cast_add, Nat.cast_one]
      ring

-- ------- routing toolkit: sum exchange and per-angle edge counts -------

private lemma sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

private lemma sum_map_swap {α β : Type*} (L : List α) (I : List β) (F : β → α → ℝ) :
    (L.map (fun e => (I.map (fun i => F i e)).sum)).sum =
      (I.map (fun i => (L.map (fun e => F i e)).sum)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have h := sum_map_add I (fun i => F i e) (fun i => (L.map (fun e' => F i e')).sum)
    calc ((e :: L).map fun e' => (I.map fun i => F i e').sum).sum
        = (I.map fun i => F i e).sum
            + (L.map fun e' => (I.map fun i => F i e').sum).sum := by simp
      _ = (I.map fun i => F i e).sum
            + (I.map fun i => (L.map fun e' => F i e').sum).sum := by rw [ih]
      _ = (I.map fun i => F i e + (L.map fun e' => F i e').sum).sum := h.symm
      _ = (I.map fun i => ((e :: L).map fun e' => F i e').sum).sum := by
          refine congrArg _ (List.map_congr_left fun i _ => ?_)
          simp

private lemma sum_map_ite_count {α : Type*} (L : List α) (p : α → Bool) (c : ℝ) :
    (L.map (fun e => if p e then c else 0)).sum = c * ((L.filter p).length : ℝ) := by
  induction L with
  | nil => simp
  | cons e L ih =>
    cases hp : p e <;> simp [List.filter_cons, hp, ih] <;> push_cast <;> ring

/-- `angleSum` summed over an edge list, exchanged to a per-angle count. -/
private lemma sum_angleSum_exchanged (N : Net) (v0 : Fin N.V)
    (x : Nat → Fin 3 → ℝ) (L : List (Fin N.V × Fin N.V)) :
    (L.map (N.angleSum v0 x)).sum =
      ((List.range (N.coned v0).length).map (fun i =>
        ((List.finRange 3).map (fun j =>
          x i j * ((L.filter
            (N.contributesB v0 ((N.coned v0).getD i (v0, v0, v0)) j)).length : ℝ))).sum)).sum := by
  unfold Net.angleSum
  rw [sum_map_swap]
  refine congrArg _ (List.map_congr_left fun i _ => ?_)
  rw [sum_map_swap]
  refine congrArg _ (List.map_congr_left fun j _ => ?_)
  exact sum_map_ite_count L _ (x i j)

private lemma filter_pair_length {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (L : List α) (a b : α) (hab : a ≠ b) :
    ((L.filter (fun e => e == a || e == b)).length) = L.count a + L.count b := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    by_cases hea : e = a
    · subst hea
      have : (e == b) = false := by
        simp [beq_eq_false_iff_ne]; exact hab
      simp [List.filter_cons, List.count_cons, this, ih]
      omega
    · by_cases heb : e = b
      · subst heb
        have : (e == a) = false := by
          simp [beq_eq_false_iff_ne]; exact fun h => hab h.symm
        simp [List.filter_cons, List.count_cons, this, hea, ih]
        omega
      · simp [List.filter_cons, List.count_cons, hea, heb, ih]

/-- membership form of `N.edges`: exactly the normalized dedges. -/
private lemma mem_edges_iff (N : Net) (e : Fin N.V × Fin N.V) :
    e ∈ N.edges ↔ ∃ d ∈ N.dedges, N.edgeOf d = e := by
  unfold Net.edges
  rw [List.mem_dedup, List.mem_map]

private lemma map_range_getD {α β : Type*} (l : List α) (d : α) (h : α → β) :
    (List.range l.length).map (fun i => h (l.getD i d)) = l.map h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.map_cons]
    congr 1

private lemma coned_avoids_v0 (N : Net) (v0 : Fin N.V) :
    ∀ f ∈ N.coned v0, f.1 ≠ v0 ∧ f.2.1 ≠ v0 ∧ f.2.2 ≠ v0 := by
  intro f hf
  have h := (List.mem_filter.1 hf).2
  refine ⟨?_, ?_, ?_⟩
  · intro he; rw [he] at h; simp at h
  · intro he; rw [he] at h; simp at h
  · intro he; rw [he] at h; simp at h

private lemma faceVertex_ne_v0 (N : Net) (v0 : Fin N.V)
    (f : Fin N.V × Fin N.V × Fin N.V) (hf : f ∈ N.coned v0) (j : Fin 3) :
    N.faceVertex f j ≠ v0 := by
  obtain ⟨h1, h2, h3⟩ := coned_avoids_v0 N v0 f hf
  unfold Net.faceVertex
  by_cases hj0 : j = 0
  · simpa [hj0] using h1
  · by_cases hj1 : j = 1
    · simpa [hj0, hj1] using h2
    · simpa [hj0, hj1] using h3

private lemma coneEdge_touches_v0 (N : Net) (v0 : Fin N.V) (f) (j : Fin 3) :
    (N.coneEdgeForAngle v0 f j).1 = v0 ∨ (N.coneEdgeForAngle v0 f j).2 = v0 :=
  edgeOf_fst_or_snd N v0 (N.faceVertex f j)

private lemma oppEdge_avoids_v0 (N : Net) (v0 : Fin N.V) (f)
    (hf : f ∈ N.coned v0) (j : Fin 3) :
    ¬((N.oppEdge f j).1 = v0 ∨ (N.oppEdge f j).2 = v0) := by
  have h1 := faceVertex_ne_v0 N v0 f hf (j + 1)
  have h2 := faceVertex_ne_v0 N v0 f hf (j + 2)
  unfold Net.oppEdge
  rcases edgeOf_coords N (N.faceVertex f (j+1), N.faceVertex f (j+2)) with hc | hc <;>
    rw [hc] <;> rintro (h | h) <;> simp_all

private lemma contributesB_eq_pair (N : Net) (v0 : Fin N.V) (f)
    (hf : f ∈ N.coned v0) (j : Fin 3) (e : Fin N.V × Fin N.V) :
    N.contributesB v0 f j e =
      ((N.coneEdgeForAngle v0 f j == e) || (N.oppEdge f j == e)) := by
  unfold Net.contributesB
  by_cases hto : e.1 = v0 ∨ e.2 = v0
  · rw [if_pos hto]
    have hopp : (N.oppEdge f j == e) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      exact oppEdge_avoids_v0 N v0 f hf j hto
    rw [hopp, Bool.or_false]
  · rw [if_neg hto]
    have hcone : (N.coneEdgeForAngle v0 f j == e) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      exact hto (coneEdge_touches_v0 N v0 f j)
    rw [hcone, Bool.false_or]

private lemma cone_ne_opp (N : Net) (v0 : Fin N.V) (f)
    (hf : f ∈ N.coned v0) (j : Fin 3) :
    N.coneEdgeForAngle v0 f j ≠ N.oppEdge f j := by
  intro h
  exact oppEdge_avoids_v0 N v0 f hf j (h ▸ coneEdge_touches_v0 N v0 f j)

private lemma filter_pair_length' {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    (L : List α) (a b : α) (hab : a ≠ b) :
    ((L.filter (fun e => (a == e) || (b == e))).length) = L.count a + L.count b := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    by_cases hea : a = e
    · subst hea
      rw [List.filter_cons_of_pos (by simp), List.length_cons, ih]
      simp [List.count_cons, beq_iff_eq, hab, Ne.symm hab]
      omega
    · by_cases heb : b = e
      · subst heb
        rw [List.filter_cons_of_pos (by simp), List.length_cons, ih]
        simp [List.count_cons, beq_iff_eq, hab, Ne.symm hab]
        omega
      · have h1 : (a == e) = false := beq_eq_false_iff_ne.2 hea
        have h2 : (b == e) = false := beq_eq_false_iff_ne.2 heb
        rw [List.filter_cons_of_neg (by simp [h1, h2]), ih]
        simp [List.count_cons, beq_iff_eq, Ne.symm hea, Ne.symm heb]

private lemma touch_edgeOf (N : Net) (a b w : Fin N.V) :
    ((N.edgeOf (a, b)).1 == w || (N.edgeOf (a, b)).2 == w) = ((a == w) || (b == w)) := by
  unfold Net.edgeOf
  by_cases h : a ≤ b
  · rw [if_pos h]
  · rw [if_neg h]
    exact Bool.or_comm _ _

private lemma edges_nodup (N : Net) : N.edges.Nodup := by
  unfold Net.edges
  exact List.nodup_dedup _

private lemma count_mem_nodup {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    {l : List α} (hl : l.Nodup) (a : α) :
    l.count a = if a ∈ l then 1 else 0 := by
  by_cases ha : a ∈ l
  · rw [if_pos ha]
    have h1 := List.nodup_iff_count_le_one.1 hl a
    have h2 := List.count_pos_iff.2 ha
    omega
  · rw [if_neg ha]
    exact List.count_eq_zero.2 ha

private lemma count_filter' {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    (l : List α) (p : α → Bool) (a : α) :
    (l.filter p).count a = if p a = true then l.count a else 0 := by
  induction l with
  | nil => cases hp : p a <;> simp [hp]
  | cons e l ih =>
    by_cases hea : e = a
    · subst hea
      cases hp : p e <;>
        simp [List.filter_cons, List.count_cons, hp, ih, beq_iff_eq]
    · cases hp : p e <;> cases hpa : p a <;>
        simp [List.filter_cons, List.count_cons, hp, hpa, hea, ih, beq_iff_eq,
          Ne.symm hea]

private lemma oppEdge_mem_edges (N : Net) (v0 : Fin N.V) (f)
    (hf : f ∈ N.coned v0) (j : Fin 3) : N.oppEdge f j ∈ N.edges := by
  have hfF : f ∈ N.faces := (List.mem_filter.1 hf).1
  have hd : (N.faceVertex f (j + 1), N.faceVertex f (j + 2)) ∈ N.dedges := by
    unfold Net.dedges
    refine List.mem_flatMap.2 ⟨f, hfF, ?_⟩
    fin_cases j <;> simp [Net.faceVertex]
  exact (mem_edges_iff N _).2 ⟨_, hd, rfl⟩

private lemma indicator_add {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (hpq : ¬(p ∧ q)) (hr : r ↔ p ∨ q) :
    ((if p then (1 : ℝ) else 0) + (if q then 1 else 0)) = if r then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

/-- The per-angle contribution count over the edges at `w`, adjacent case:
equals the indicator of `w ∈ f`, for every corner `j`. -/
def conjecture_cntAdjacent : Prop :=
  ∀ (N : Net) (hN : N.ClosedOriented) (v0 w : Fin N.V)
    (hw : w ≠ v0) (hadj : N.adjB v0 w = true) (f)
    (hf : f ∈ N.coned v0) (j : Fin 3),
    (((N.edges.filter (fun e => e.1 == w || e.2 == w)).filter
        (N.contributesB v0 f j)).length : ℝ) =
      if (f.1 == w || f.2.1 == w || f.2.2 == w) then 1 else 0

def conjecture_surfaceMassAdjacentPartition : Prop :=
  ∀ (N : Net) (hN : N.ClosedOriented) (v0 w : Fin N.V) (x : Nat → Fin 3 → ℝ) (hFeas : N.Feasible v0 x) (hw : w ≠ v0) (hadj : N.adjB v0 w = true),
    (((N.edges.filter (fun e => e.1 == w || e.2 == w)).map (N.angleSum v0 x)).sum) = ((((N.coned v0).filter (fun f => f.1 == w || f.2.1 == w || f.2.2 == w)).length : ℝ) * Real.pi)

theorem angle_mass_adjacent_vertex_of_partition (hpart : conjecture_surfaceMassAdjacentPartition) (N : Net) (hN : N.ClosedOriented) (v0 w : Fin N.V) (x : Nat → Fin 3 → ℝ) (hFeas : N.Feasible v0 x) (hw : w ≠ v0) (hadj : N.adjB v0 w = true) : (((N.edges.filter (fun e => e.1 == w || e.2 == w)).map (N.angleSum v0 x)).sum) = ((N.deg w : ℝ) - 2) * Real.pi := by
  classical
  have hmass := hpart N hN v0 w x hFeas hw hadj
  rw [hmass]
  have hcount := coned_faces_at_adjacent_eq_deg_sub_two N hN v0 w hw hadj
  have hcountR : (((((N.coned v0).filter (fun f => f.1 == w || f.2.1 == w || f.2.2 == w)).length : ℝ) + 2) = (N.deg w : ℝ)) := by
    exact_mod_cast hcount
  rw [← hcountR]
  ring

def conjecture_surfaceMassNonadjacentPartition : Prop :=
  ∀ (N : Net) (hN : N.ClosedOriented) (v0 w : Fin N.V) (x : Nat → Fin 3 → ℝ) (hFeas : N.Feasible v0 x) (hw : w ≠ v0) (hadj : N.adjB v0 w = false),
    (((N.edges.filter (fun e => e.1 == w || e.2 == w)).map (N.angleSum v0 x)).sum) + N.angleSum v0 x (N.edgeOf (v0, w)) = ((((N.coned v0).filter (fun f => f.1 == w || f.2.1 == w || f.2.2 == w)).length : ℝ) * Real.pi)

theorem angle_mass_nonadjacent_vertex_of_partition (hpart : conjecture_surfaceMassNonadjacentPartition) (N : Net) (hN : N.ClosedOriented) (v0 w : Fin N.V) (x : Nat → Fin 3 → ℝ) (hFeas : N.Feasible v0 x) (hw : w ≠ v0) (hadj : N.adjB v0 w = false) : (((N.edges.filter (fun e => e.1 == w || e.2 == w)).map (N.angleSum v0 x)).sum) = ((N.deg w : ℝ) - 2) * Real.pi := by
  have hpart := hpart N hN v0 w x hFeas hw hadj
  have hcone := feasible_cone_edge_nonadj N v0 w x hFeas hw hadj
  have hcount := coned_faces_at_nonadjacent_eq_deg N hN v0 w hw hadj
  rw [hcone, hcount] at hpart
  nlinarith [hpart]

theorem vertex_bend_from_angle_mass (N : Net) (v0 v : Fin N.V) (x : Nat → Fin 3 → ℝ) (hmass : (((N.edges.filter (fun e => e.1 == v || e.2 == v)).map (N.angleSum v0 x)).sum) = ((N.deg v : ℝ) - 2) * Real.pi) : N.vertexBendSum v0 x v = 2 * Real.pi := by
  unfold Net.vertexBendSum Net.bend Net.deg at *
  rw [list_sum_const_sub]
  rw [hmass]
  ring


/-- L1 (TARGETS.md): the slice identity. Conditional on the three named finite partitions. -/
theorem slice_identity_of_partitions
    (hbase : conjecture_baseSurfaceMassPartition)
    (hadjacent : conjecture_surfaceMassAdjacentPartition)
    (hnonadjacent : conjecture_surfaceMassNonadjacentPartition) : conjecture_sliceIdentity := by
  unfold conjecture_sliceIdentity
  intro N v0 x hClosed hFaces hFeas v
  by_cases hv : v = v0
  · subst hv
    exact vertex_bend_from_angle_mass N v v x (angle_mass_base_vertex_of_partition hbase N hClosed hFaces v x hFeas)
  · by_cases hadj : N.adjB v0 v = true
    · exact vertex_bend_from_angle_mass N v0 v x (angle_mass_adjacent_vertex_of_partition hadjacent N hClosed v0 v x hFeas hv hadj)
    · have hadjFalse : N.adjB v0 v = false := by
        cases h : N.adjB v0 v
        · rfl
        · exfalso
          exact hadj h
      exact vertex_bend_from_angle_mass N v0 v x (angle_mass_nonadjacent_vertex_of_partition hnonadjacent N hClosed v0 v x hFeas hv hadjFalse)
