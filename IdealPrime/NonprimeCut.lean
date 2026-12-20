import FixedSep.FaceCount

/-! The face partition and corner sets of a cut along a missing triangle. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Topo Net

variable {N : Net}

def triangleBoundary (N : Net) (a b c : Fin N.V) : Finset (Fin N.V × Fin N.V) :=
  {N.edgeOf (a,b), N.edgeOf (b,c), N.edgeOf (c,a)}

def cornerSet (N : Net) (X : Finset (Fin N.V × Fin N.V × Fin N.V)) : Finset (Fin N.V) :=
  Finset.univ.filter fun v => ∃ f ∈ X, IsCornerOf v f

private theorem cornerSet_mem {X : Finset (Fin N.V × Fin N.V × Fin N.V)} {v : Fin N.V} :
    v ∈ cornerSet N X ↔ ∃ f ∈ X, IsCornerOf v f := by
  simp [cornerSet]

private theorem incident_edgeOf (u w v : Fin N.V) :
    (N.edgeOf (u,w)).1 = v ∨ (N.edgeOf (u,w)).2 = v ↔ u = v ∨ w = v := by
  rcases edgeOf_ends (N := N) (u,w) with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [h1,h2]
  · rw [h1,h2,or_comm]

private theorem distinct_triangle_edges {a b c : Fin N.V}
    (hab : a ≠ b) (hca : c ≠ a) :
    N.edgeOf (a,b) ≠ N.edgeOf (b,c) := by
  intro he
  have hs := eq_or_eq_swap_of_edgeOf_eq he
  simp only [Prod.mk.injEq] at hs
  rcases hs with ⟨h,_⟩ | ⟨_,h⟩
  · exact hab h.symm
  · exact hca h

theorem triangle_boundary_even {a b c : Fin N.V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (v : Fin N.V) :
    Even ((triangleBoundary N a b c).filter fun e => e.1 = v ∨ e.2 = v).card := by
  have e1 := distinct_triangle_edges (N := N) hab hca
  have e2 := distinct_triangle_edges (N := N) hbc hab
  have e3 := distinct_triangle_edges (N := N) hca hbc
  by_cases hva : v = a
  · subst v
    simp [triangleBoundary, Finset.filter_insert, Finset.filter_singleton, incident_edgeOf,
      hab.symm, hca, e3.symm]
  by_cases hvb : v = b
  · subst v
    simp [triangleBoundary, Finset.filter_insert, Finset.filter_singleton, incident_edgeOf,
      hbc.symm, hab, e1]
  by_cases hvc : v = c
  · subst v
    simp [triangleBoundary, Finset.filter_insert, Finset.filter_singleton, incident_edgeOf,
      hca.symm, hbc, e2]
  simp [triangleBoundary, Finset.filter_insert, Finset.filter_singleton, incident_edgeOf,
    Ne.symm hva, Ne.symm hvb, Ne.symm hvc]

private theorem seam_faces_on_two_sides (hN : N.ClosedOriented)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset)
    {u w : Fin N.V} (he : N.edgeOf (u,w) ∈ faceBdry N X) :
    ∃ f ∈ X, ∃ g ∈ N.faces.toFinset \ X,
      IsCornerOf u f ∧ IsCornerOf w f ∧ IsCornerOf u g ∧ IsCornerOf w g := by
  have hmem : N.edgeOf (u,w) ∈ N.edges := List.mem_toFinset.mp (bdry_subset X he)
  obtain ⟨f,g,hf,hg,hne,h1f,h2f,h1g,h2g⟩ := exists_two_faces hN hmem
  have hnot := (mem_bdry_iff hN hX hmem hf hg hne h1f h2f h1g h2g).mp he
  have cf := (onFace_edgeOf_iff u w f).mp ⟨h1f,h2f⟩
  have cg := (onFace_edgeOf_iff u w g).mp ⟨h1g,h2g⟩
  by_cases hfx : f ∈ X
  · have hgn : g ∉ X := fun hgx => hnot (iff_of_true hfx hgx)
    exact ⟨f,hfx,g,Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hg,hgn⟩,cf.1,cf.2,cg.1,cg.2⟩
  · have hgx : g ∈ X := by by_contra hgx; exact hnot (iff_of_false hfx hgx)
    exact ⟨g,hgx,f,Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hf,hfx⟩,cg.1,cg.2,cf.1,cf.2⟩

private theorem corner_off_missing_face (hN : N.ClosedOriented) {a b c : Fin N.V}
    (hab : a ≠ b) {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (hc : ¬ IsCornerOf c f) :
    ∃ v, IsCornerOf v f ∧ v ∉ ({a,b,c} : Finset (Fin N.V)) := by
  classical
  by_contra! he
  have hs : (Finset.univ.filter fun v => IsCornerOf v f) ⊆ ({a,b} : Finset (Fin N.V)) := by
    intro v hv
    have hvf := (Finset.mem_filter.mp hv).2
    have hh := he v hvf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh ⊢
    rcases hh with h | h | rfl
    · exact Or.inl h
    · exact Or.inr h
    · exact (hc hvf).elim
  have hle := Finset.card_le_card hs
  rw [card_corners hN hf] at hle
  simp [hab] at hle

/-- The two sides have exactly their three seam vertices in common.
Each side of a missing triangle omits some vertex of the original net. -/
theorem missing_triangle_face_partition (hN : N.ClosedOriented) (hS : N.SphereLike)
    {a b c : Fin N.V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (eab : N.edgeOf (a,b) ∈ N.edges) (ebc : N.edgeOf (b,c) ∈ N.edges)
    (eca : N.edgeOf (c,a) ∈ N.edges)
    (hmissing : ∀ f ∈ N.faces, ¬ (IsCornerOf a f ∧ IsCornerOf b f ∧ IsCornerOf c f)) :
    ∃ X ⊆ N.faces.toFinset, faceBdry N X = triangleBoundary N a b c ∧
      cornerSet N X ∩ cornerSet N (N.faces.toFinset \ X) = {a,b,c} ∧
      (cornerSet N X).card < N.V ∧ (cornerSet N (N.faces.toFinset \ X)).card < N.V := by
  classical
  unfold Net.SphereLike Net.sphereLikeB at hS
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hS
  obtain ⟨⟨hC,hL⟩,hE⟩ := hS
  have he : triangleBoundary N a b c ⊆ N.edges.toFinset := by
    intro e he
    simp only [triangleBoundary, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr eab
    · exact List.mem_toFinset.mpr ebc
    · exact List.mem_toFinset.mpr eca
  obtain ⟨X,hX,hB⟩ := exists_bdry_eq hN hL hC hE he (triangle_boundary_even (N := N) hab hbc hca)
  have habX : N.edgeOf (a,b) ∈ faceBdry N X := by rw [hB]; simp [triangleBoundary]
  have hbcX : N.edgeOf (b,c) ∈ faceBdry N X := by rw [hB]; simp [triangleBoundary]
  obtain ⟨f,hf,g,hg,hfa,hfb,hga,hgb⟩ := seam_faces_on_two_sides hN hX habX
  obtain ⟨p,hp,q,hq,_,hpc,_,hqc⟩ := seam_faces_on_two_sides hN hX hbcX
  have hcommon : cornerSet N X ∩ cornerSet N (N.faces.toFinset \ X) = {a,b,c} := by
    ext v
    simp only [Finset.mem_inter, cornerSet_mem, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨f',hf',hvf⟩,⟨g',hg',hvg⟩⟩
      obtain ⟨e,he',hv⟩ := exists_bdry_at hN (hL v) hX (List.mem_toFinset.mp (hX hf'))
        (List.mem_toFinset.mp (Finset.mem_sdiff.mp hg').1) hvf hvg hf' (Finset.mem_sdiff.mp hg').2
      simp only [hB, triangleBoundary, Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl | rfl <;> rw [incident_edgeOf] at hv <;> aesop
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨f,hf,hfa⟩,⟨g,hg,hga⟩⟩
      · exact ⟨⟨f,hf,hfb⟩,⟨g,hg,hgb⟩⟩
      · exact ⟨⟨p,hp,hpc⟩,⟨q,hq,hqc⟩⟩
  have hfn : f ∈ N.faces := List.mem_toFinset.mp (hX hf)
  have hgn : g ∈ N.faces := List.mem_toFinset.mp (Finset.mem_sdiff.mp hg).1
  obtain ⟨v,hfv,hv⟩ := corner_off_missing_face hN hab hfn
    (fun h => hmissing f hfn ⟨hfa,hfb,h⟩)
  obtain ⟨w,hgw,hw⟩ := corner_off_missing_face hN hab hgn
    (fun h => hmissing g hgn ⟨hga,hgb,h⟩)
  have hvl : v ∈ cornerSet N X := cornerSet_mem.mpr ⟨f,hf,hfv⟩
  have hwr : w ∈ cornerSet N (N.faces.toFinset \ X) := cornerSet_mem.mpr ⟨g,hg,hgw⟩
  have hvr : v ∉ cornerSet N (N.faces.toFinset \ X) := by
    intro hr
    apply hv
    rw [← hcommon]
    exact Finset.mem_inter.mpr ⟨hvl,hr⟩
  have hwl : w ∉ cornerSet N X := by
    intro hl
    apply hw
    rw [← hcommon]
    exact Finset.mem_inter.mpr ⟨hl,hwr⟩
  have hlt (S : Finset (Fin N.V)) (z : Fin N.V) (hz : z ∉ S) : S.card < N.V := by
    have hh : insert z S ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hh
    rw [Finset.card_insert_of_notMem hz, Finset.card_univ, Fintype.card_fin] at hc
    omega
  exact ⟨X,hX,hB,hcommon,hlt _ w hwl,hlt _ v hvr⟩

end IdealPrime.Nonprime
