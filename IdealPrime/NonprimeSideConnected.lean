import IdealPrime.NonprimeCappedNet

/-! Each side of a missing triangular face is connected across its retained edges. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Topo Net

variable {N : Net}

def cutSideGraph (N : Net) (X : Finset (Fin N.V × Fin N.V × Fin N.V)) : SimpleGraph X where
  Adj f g := f ≠ g ∧ ∃ e ∈ N.edges, IsCornerOf e.1 f.1 ∧ IsCornerOf e.2 f.1 ∧
    IsCornerOf e.1 g.1 ∧ IsCornerOf e.2 g.1
  symm := by
    intro f g h
    obtain ⟨hne,e,he,h1f,h2f,h1g,h2g⟩ := h
    exact ⟨hne.symm,e,he,h1g,h2g,h1f,h2f⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem seam_incident (u w v : Fin N.V) :
    (N.edgeOf (u,w)).1 = v ∨ (N.edgeOf (u,w)).2 = v ↔ u = v ∨ w = v := by
  rcases edgeOf_ends (N := N) (u,w) with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · rw [h1,h2]
  · rw [h1,h2,or_comm]

private theorem seam_incident_parity
    {B : Finset (Fin N.V × Fin N.V)} {a b c : Fin N.V}
    (hab : a ≠ b) (hca : c ≠ a) (hB : B ⊆ triangleBoundary N a b c)
    (heven : Even (B.filter fun e => e.1 = a ∨ e.2 = a).card) :
    N.edgeOf (a,b) ∈ B ↔ N.edgeOf (c,a) ∈ B := by
  have hfilter : B.filter (fun e => e.1 = a ∨ e.2 = a) =
      ({N.edgeOf (a,b),N.edgeOf (c,a)} : Finset _).filter (· ∈ B) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he,hi⟩
      have h := hB he
      simp only [triangleBoundary, Finset.mem_insert, Finset.mem_singleton] at h
      refine ⟨?_,he⟩
      rcases h with rfl | rfl | rfl
      · exact Or.inl rfl
      · rw [seam_incident] at hi
        exact (hi.elim hab.symm hca).elim
      · exact Or.inr rfl
    · rintro ⟨rfl | rfl,he⟩
      · exact ⟨he,(seam_incident a b a).mpr (Or.inl rfl)⟩
      · exact ⟨he,(seam_incident c a a).mpr (Or.inr rfl)⟩
  rw [hfilter] at heven
  by_cases h1 : N.edgeOf (a,b) ∈ B <;> by_cases h2 : N.edgeOf (c,a) ∈ B <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h1, h2] at heven ⊢

theorem even_subboundary_of_triangle {B : Finset (Fin N.V × Fin N.V)} {a b c : Fin N.V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hB : B ⊆ triangleBoundary N a b c)
    (heven : ∀ v, Even (B.filter fun e => e.1 = v ∨ e.2 = v).card) :
    B = ∅ ∨ B = triangleBoundary N a b c := by
  have hA := seam_incident_parity hab hca hB (heven a)
  have hsub : B ⊆ triangleBoundary N b c a := by
    intro e he
    have h := hB he
    simp only [triangleBoundary, Finset.mem_insert, Finset.mem_singleton] at h ⊢
    tauto
  have hB' := seam_incident_parity hbc hab hsub (heven b)
  by_cases hab' : N.edgeOf (a,b) ∈ B
  · right
    apply Finset.Subset.antisymm hB
    intro e he
    simp only [triangleBoundary, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hab'
    · exact hB'.mpr hab'
    · exact hA.mp hab'
  · left
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    have h := hB he
    simp only [triangleBoundary, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact hab' he
    · exact hab' (hB'.mp he)
    · exact hab' (hA.mpr he)

private noncomputable def faceComponent (N : Net) (X : Finset (Fin N.V × Fin N.V × Fin N.V))
    (f : X) : Finset (Fin N.V × Fin N.V × Fin N.V) := by
  classical
  exact X.filter fun g => ∃ hg : g ∈ X, (cutSideGraph N X).Reachable f ⟨g,hg⟩

private theorem mem_component {X : Finset (Fin N.V × Fin N.V × Fin N.V)} {f : X} {g : X} :
    g.1 ∈ faceComponent N X f ↔ (cutSideGraph N X).Reachable f g := by
  simp only [faceComponent, Finset.mem_filter]
  exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨g.2,g.2,h⟩⟩

private theorem component_boundary_subset (hN : N.ClosedOriented)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset) (s : X) :
    faceBdry N (faceComponent N X s) ⊆ faceBdry N X := by
  classical
  let R := faceComponent N X s
  have hRX : R ⊆ X := Finset.filter_subset _ _
  have hR := hRX.trans hX
  intro e he
  have he' := List.mem_toFinset.mp (bdry_subset R he)
  obtain ⟨f,g,hf,hg,hfg,h1f,h2f,h1g,h2g⟩ := exists_two_faces hN he'
  have hR' := (mem_bdry_iff hN hR he' hf hg hfg h1f h2f h1g h2g).mp he
  by_contra hn
  have hX' := not_not.mp fun hh => hn ((mem_bdry_iff hN hX he' hf hg hfg h1f h2f h1g h2g).mpr hh)
  have hstep (hfx : f ∈ X) (hgx : g ∈ X) :
      (cutSideGraph N X).Adj ⟨f,hfx⟩ ⟨g,hgx⟩ := by
    unfold cutSideGraph
    exact ⟨fun h => hfg (congrArg Subtype.val h),e,he',h1f,h2f,h1g,h2g⟩
  apply hR'
  constructor
  · intro hfr
    have hfx := hRX hfr
    have hgx := hX'.mp hfx
    exact (mem_component (g := ⟨g,hgx⟩)).mpr
      (((mem_component (g := ⟨f,hfx⟩)).mp hfr).trans (hstep hfx hgx).reachable)
  · intro hgr
    have hgx := hRX hgr
    have hfx := hX'.mpr hgx
    exact (mem_component (g := ⟨f,hfx⟩)).mpr
      (((mem_component (g := ⟨g,hgx⟩)).mp hgr).trans (hstep hfx hgx).symm.reachable)

theorem cut_side_faces_reachable (hN : N.ClosedOriented) (hS : N.SphereLike)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset)
    {a b c : Fin N.V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hB : faceBdry N X = triangleBoundary N a b c) (s t : X) :
    (cutSideGraph N X).Reachable s t := by
  classical
  unfold Net.SphereLike Net.sphereLikeB at hS
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hS
  obtain ⟨⟨hC,hL⟩,_⟩ := hS
  have he : N.edgeOf (a,b) ∈ faceBdry N X := by rw [hB]; simp [triangleBoundary]
  have he' := List.mem_toFinset.mp (bdry_subset X he)
  obtain ⟨f,g,hf,hg,hfg,h1f,h2f,h1g,h2g⟩ := exists_two_faces hN he'
  have hX' := (mem_bdry_iff hN hX he' hf hg hfg h1f h2f h1g h2g).mp he
  have full (u : X) : faceBdry N (faceComponent N X u) = triangleBoundary N a b c := by
    have hsub : (faceComponent N X u) ⊆ X := Finset.filter_subset _ _
    have hR := hsub.trans hX
    have hbd := component_boundary_subset hN hX u
    rw [hB] at hbd
    refine (even_subboundary_of_triangle hab hbc hca hbd (bdry_even hN hR)).resolve_left ?_
    intro hzero
    rcases eq_empty_or_eq_of_bdry hN hL hC hR hzero with hempty | hall
    · have hu : u.1 ∈ faceComponent N X u := mem_component.mpr SimpleGraph.Reachable.rfl
      rw [hempty] at hu
      exact Finset.notMem_empty _ hu
    · have hxeq : X = N.faces.toFinset := Finset.Subset.antisymm hX fun w hw => hsub (hall.symm ▸ hw)
      have hfx : f ∈ X := hxeq.symm ▸ List.mem_toFinset.mpr hf
      have hgx : g ∈ X := hxeq.symm ▸ List.mem_toFinset.mpr hg
      exact hX' (iff_of_true hfx hgx)
  have comp (u : X) : ¬ (f ∈ faceComponent N X u ↔ g ∈ faceComponent N X u) := by
    have hsub : faceComponent N X u ⊆ X := Finset.filter_subset _ _
    apply (mem_bdry_iff hN (hsub.trans hX) he' hf hg hfg h1f h2f h1g h2g).mp
    rw [full u, ← hB]
    exact he
  have hsub (u : X) : faceComponent N X u ⊆ X := Finset.filter_subset _ _
  by_cases hfx : f ∈ X
  · have hgx : g ∉ X := fun hgx => hX' (iff_of_true hfx hgx)
    have hfr (u : X) : f ∈ faceComponent N X u := by
      by_contra hn
      exact comp u (iff_of_false hn fun hr => hgx (hsub u hr))
    exact ((mem_component (g := ⟨f,hfx⟩)).mp (hfr s)).trans
      ((mem_component (g := ⟨f,hfx⟩)).mp (hfr t)).symm
  · have hgx : g ∈ X := by by_contra hn; exact hX' (iff_of_false hfx hn)
    have hgr (u : X) : g ∈ faceComponent N X u := by
      by_contra hn
      exact comp u (iff_of_false (fun hr => hfx (hsub u hr)) hn)
    exact ((mem_component (g := ⟨g,hgx⟩)).mp (hgr s)).trans
      ((mem_component (g := ⟨g,hgx⟩)).mp (hgr t)).symm

end IdealPrime.Nonprime
