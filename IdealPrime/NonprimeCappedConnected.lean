import IdealPrime.NonprimeSideConnected
import IdealPrime.CoreNet

/-! The vertex graph of a capped side is connected. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Topo Net

variable {N : Net}

private theorem face_reaches_corner {M : Net} (hM : M.ClosedOriented)
    {f : Fin M.V × Fin M.V × Fin M.V} (hf : f ∈ M.faces)
    {v : Fin M.V} (hv : IsCornerOf v f) : M.graph.Reachable f.1 v := by
  obtain ⟨h1,_,h3⟩ := Nondeg.face_adj hM hf
  rcases hv with rfl | rfl | rfl
  · exact SimpleGraph.Reachable.rfl
  · exact h1.reachable
  · exact h3.symm.reachable

private theorem lift_corner {M : Net} {D : Fin M.V → Fin N.V}
    {g : Fin M.V × Fin M.V × Fin M.V} {v : Fin N.V}
    (h : IsCornerOf v (mapFace D g)) :
    ∃ u, IsCornerOf u g ∧ D u = v := by
  rcases h with h | h | h
  · exact ⟨g.1,Or.inl rfl,h⟩
  · exact ⟨g.2.1,Or.inr (Or.inl rfl),h⟩
  · exact ⟨g.2.2,Or.inr (Or.inr rfl),h⟩

theorem reindexed_capped_connected
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset)
    (cap : Fin N.V × Fin N.V × Fin N.V)
    (hcap : ∀ v, IsCornerOf v cap → v ∈ cornerSet N X)
    (hR : ∀ s t : X, (cutSideGraph N X).Reachable s t)
    (hM : (reindexFaces (cap :: N.faces.filter (· ∈ X))).ClosedOriented) :
    (reindexFaces (cap :: N.faces.filter (· ∈ X))).connectedB = true := by
  classical
  let L := cap :: N.faces.filter (· ∈ X)
  let M := reindexFaces L
  let D : Fin M.V → Fin N.V := decodeVertex L
  have hD : Function.Injective D := fun _ _ h =>
    (faceListNumbering L).symm.injective (Subtype.ext h)
  have hlifts (f : X) : ∃ g ∈ M.faces, mapFace D g = f.1 := by
    have hf : f.1 ∈ L := List.mem_cons.mpr (Or.inr
      (List.mem_filter.mpr ⟨List.mem_toFinset.mp (hX f.2),decide_eq_true_eq.mpr f.2⟩))
    rw [← reindexed_faces_decode L] at hf
    exact List.mem_map.mp hf
  choose lift hface hdecode using hlifts
  have hcorner (f : X) {v : Fin N.V} (hv : IsCornerOf v f.1) :
      ∃ u, IsCornerOf u (lift f) ∧ D u = v := by
    apply lift_corner
    rwa [hdecode]
  have adjacent (f g : X) (h : (cutSideGraph N X).Adj f g) :
      M.graph.Reachable (lift f).1 (lift g).1 := by
    change f ≠ g ∧ ∃ e ∈ N.edges, IsCornerOf e.1 f.1 ∧ IsCornerOf e.2 f.1 ∧
      IsCornerOf e.1 g.1 ∧ IsCornerOf e.2 g.1 at h
    obtain ⟨_,e,_,hf,_,hg,_⟩ := h
    obtain ⟨u,hu,hue⟩ := hcorner f hf
    obtain ⟨w,hw,hwe⟩ := hcorner g hg
    have huw := hD (hue.trans hwe.symm)
    subst w
    exact (face_reaches_corner hM (hface f) hu).trans
      (face_reaches_corner hM (hface g) hw).symm
  have hwalk {s t : X} (p : (cutSideGraph N X).Walk s t) :
      M.graph.Reachable (lift s).1 (lift t).1 := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h _ ih => exact (adjacent _ _ h).trans ih
  have covered (v : Fin M.V) : ∃ f : X, IsCornerOf v (lift f) := by
    have hv : D v ∈ faceListSupport L := ((faceListNumbering L).symm v).2
    simp only [faceListSupport,List.mem_toFinset,List.mem_flatMap,List.mem_cons,
      List.mem_nil_iff,or_false] at hv
    obtain ⟨f,hf,hvf⟩ := hv
    have hret : ∃ g ∈ X, IsCornerOf (D v) g := by
      have hc : IsCornerOf (D v) f := by simpa only [IsCornerOf,eq_comm] using hvf
      rcases List.mem_cons.mp hf with rfl | hx
      · simpa only [cornerSet,Finset.mem_filter,Finset.mem_univ,true_and] using hcap (D v) hc
      · exact ⟨f,decide_eq_true_eq.mp (List.mem_filter.mp hx).2,hc⟩
    obtain ⟨g,hg,hgv⟩ := hret
    obtain ⟨u,hu,he⟩ := hcorner ⟨g,hg⟩ hgv
    exact ⟨⟨g,hg⟩,hD he ▸ hu⟩
  apply Core.connectedB_of_reachable
  intro u w
  obtain ⟨f,hf⟩ := covered u
  obtain ⟨g,hg⟩ := covered w
  obtain ⟨p⟩ := hR f g
  exact (face_reaches_corner hM (hface f) hf).symm.trans
    ((hwalk p).trans (face_reaches_corner hM (hface g) hg))

private theorem seam_endpoint_support (hN : N.ClosedOriented)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset)
    {u w : Fin N.V} (he : N.edgeOf (u,w) ∈ faceBdry N X) :
    u ∈ cornerSet N X := by
  have he' := List.mem_toFinset.mp (bdry_subset X he)
  obtain ⟨f,g,hf,hg,hfg,h1f,h2f,h1g,h2g⟩ := exists_two_faces hN he'
  have hmem := (mem_bdry_iff hN hX he' hf hg hfg h1f h2f h1g h2g).mp he
  simp only [cornerSet,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hfx : f ∈ X
  · exact ⟨f,hfx,((onFace_edgeOf_iff u w f).mp ⟨h1f,h2f⟩).1⟩
  · have hgx : g ∈ X := by by_contra hn; exact hmem (iff_of_false hfx hn)
    exact ⟨g,hgx,((onFace_edgeOf_iff u w g).mp ⟨h1g,h2g⟩).1⟩

theorem capped_side_connected (hN : N.ClosedOriented) (hS : N.SphereLike)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset)
    {a b c : Fin N.V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hB : faceBdry N X = triangleBoundary N a b c)
    {cap : Fin N.V × Fin N.V × Fin N.V} (hc : cap = (a,b,c) ∨ cap = (a,c,b))
    (hM : (reindexFaces (cap :: N.faces.filter (· ∈ X))).ClosedOriented) :
    (reindexFaces (cap :: N.faces.filter (· ∈ X))).connectedB = true := by
  apply reindexed_capped_connected hX cap ?_ (cut_side_faces_reachable hN hS hX hab hbc hca hB) hM
  have ha := seam_endpoint_support hN hX (u := a) (w := b) (by rw [hB]; simp [triangleBoundary])
  have hb := seam_endpoint_support hN hX (u := b) (w := c) (by rw [hB]; simp [triangleBoundary])
  have hc' := seam_endpoint_support hN hX (u := c) (w := a) (by rw [hB]; simp [triangleBoundary])
  intro v hv
  rcases hc with rfl | rfl <;> rcases hv with h | h | h <;>
    rw [← h] <;> assumption

end IdealPrime.Nonprime
