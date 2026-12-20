import IdealPrime.NonprimeLeafEdges

/-! Vertex support on the two sides of a cut and in its prime leaves. -/
namespace IdealPrime.Nonprime

open FixedSep.Topo

theorem mem_decodeVertex_range_iff {V : Type*} [DecidableEq V] (L : List (V × V × V)) (v : V) :
    v ∈ Set.range (decodeVertex L) ↔ v ∈ faceListSupport L := by
  constructor
  · rintro ⟨j,rfl⟩
    exact ((faceListNumbering L).symm j).property
  · intro hv
    exact ⟨faceListNumbering L ⟨v,hv⟩,by simp [decodeVertex]⟩

private theorem mem_support_iff_corner {N : Net} {L : List (Fin N.V × Fin N.V × Fin N.V)}
    {v : Fin N.V} : v ∈ faceListSupport L ↔ ∃ f ∈ L, IsCornerOf v f := by
  simp only [faceListSupport,List.mem_toFinset,List.mem_flatMap,IsCornerOf,List.mem_cons,
    List.mem_nil_iff,or_false,eq_comm]

private theorem incident_edge_endpoints {N : Net} (u w v : Fin N.V) :
    (N.edgeOf (u,w)).1 = v ∨ (N.edgeOf (u,w)).2 = v ↔ u = v ∨ w = v := by
  rcases edgeOf_ends (N := N) (u,w) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂,or_comm]

private theorem seam_corner_iff {N : Net}
    {a b c v : Fin N.V} {cap : Fin N.V × Fin N.V × Fin N.V}
    (hc : cap = (a,b,c) ∨ cap = (a,c,b)) :
    IsCornerOf v cap ↔ v ∈ ({a,b,c} : Finset (Fin N.V)) := by
  rcases hc with rfl | rfl <;>
    simp only [IsCornerOf,Finset.mem_insert,Finset.mem_singleton,eq_comm,or_comm]

theorem capped_support_inter {N : Net} (hN : N.ClosedOriented)
    (hL : ∀ v, N.linkCycleB v = true) (a b c : Fin N.V)
    (X : Finset (Fin N.V × Fin N.V × Fin N.V)) (hX : X ⊆ N.faces.toFinset)
    (hB : faceBdry N X = triangleBoundary N a b c)
    (cap₁ cap₂ : Fin N.V × Fin N.V × Fin N.V)
    (hc₁ : cap₁ = (a,b,c) ∨ cap₁ = (a,c,b))
    (hc₂ : cap₂ = (cap₁.1,cap₁.2.2,cap₁.2.1)) :
    faceListSupport (cap₁ :: N.faces.filter (· ∈ X)) ∩
      faceListSupport (cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X))) = {a,b,c} := by
  have hc₂' : cap₂ = (a,b,c) ∨ cap₂ = (a,c,b) := by
    rw [hc₂]
    rcases hc₁ with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  ext v
  simp only [Finset.mem_inter,mem_support_iff_corner]
  constructor
  · rintro ⟨⟨f,hf,hvf⟩,⟨g,hg,hvg⟩⟩
    by_contra hv
    have hf' := (List.mem_cons.mp hf).resolve_left
      (fun h => hv ((seam_corner_iff hc₁).mp (h ▸ hvf)))
    have hg' := (List.mem_cons.mp hg).resolve_left
      (fun h => hv ((seam_corner_iff hc₂').mp (h ▸ hvg)))
    obtain ⟨hfn,hfx⟩ := List.mem_filter.mp hf'
    obtain ⟨hgn,hgx⟩ := List.mem_filter.mp hg'
    obtain ⟨e,he,hev⟩ := exists_bdry_at hN (hL v) hX hfn hgn hvf hvg
      (of_decide_eq_true hfx) (Finset.mem_sdiff.mp (of_decide_eq_true hgx)).2
    simp only [hB,triangleBoundary,Finset.mem_insert,Finset.mem_singleton] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases he with rfl | rfl | rfl
    · rcases (incident_edge_endpoints a b v).mp hev with h | h
      · exact hv (Or.inl h.symm)
      · exact hv (Or.inr (Or.inl h.symm))
    · rcases (incident_edge_endpoints b c v).mp hev with h | h
      · exact hv (Or.inr (Or.inl h.symm))
      · exact hv (Or.inr (Or.inr h.symm))
    · rcases (incident_edge_endpoints c a v).mp hev with h | h
      · exact hv (Or.inr (Or.inr h.symm))
      · exact hv (Or.inl h.symm)
  · intro hv
    exact ⟨⟨cap₁,List.mem_cons_self,(seam_corner_iff hc₁).mpr hv⟩,
      ⟨cap₂,List.mem_cons_self,(seam_corner_iff hc₂').mpr hv⟩⟩

def primeLeafHasVertex : ∀ {N : Net}, PrimeCutTree N → List Bool → Fin N.V → Prop
  | _, .leaf _, p, _ => p = []
  | N, .split _ _ _ _ _ _ _ X _ _ cap₁ cap₂ _ _ _ _ left right, p, v =>
      match p with
      | [] => False
      | false :: p' => ∃ w, decodeVertex (cap₁ :: N.faces.filter (· ∈ X)) w = v ∧
          primeLeafHasVertex left p' w
      | true :: p' => ∃ w, decodeVertex (cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X))) w = v ∧
          primeLeafHasVertex right p' w

theorem prime_leaf_has_vertex_address {N : Net} (T : PrimeCutTree N) :
    ∀ {p v}, primeLeafHasVertex T p v → p ∈ primeLeafAddresses T := by
  induction T with
  | leaf _ => intro _ _ hv; exact hv
  | split hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    intro p v hv
    cases p with
    | nil => exact hv
    | cons side p =>
      cases side with
      | false => obtain ⟨_,_,hw⟩ := hv; exact ihL hw
      | true => obtain ⟨_,_,hw⟩ := hv; exact ihR hw

private theorem lift_corner {M N : Net} (D : Fin M.V → Fin N.V)
    {f : Fin M.V × Fin M.V × Fin M.V} {v : Fin N.V} (hv : IsCornerOf v (mapFace D f)) :
    ∃ w, D w = v ∧ IsCornerOf w f := by
  rcases hv with h | h | h
  · exact ⟨f.1,h,Or.inl rfl⟩
  · exact ⟨f.2.1,h,Or.inr (Or.inl rfl)⟩
  · exact ⟨f.2.2,h,Or.inr (Or.inr rfl)⟩

theorem face_route_has_corner {N : Net} (T : PrimeCutTree N) :
    ∀ {f p v}, p ∈ faceRoutes T f → IsCornerOf v f → primeLeafHasVertex T p v := by
  induction T with
  | leaf _ => intro _ _ _ hp _; exact hp.1
  | split hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    intro f p v hp hv
    cases p with
    | nil => exact hp
    | cons side p =>
      cases side with
      | false =>
        obtain ⟨g,_,hgf,hp'⟩ := hp
        rw [← hgf] at hv
        obtain ⟨w,hw,hcorner⟩ := lift_corner _ hv
        exact ⟨w,hw,ihL hp' hcorner⟩
      | true =>
        obtain ⟨g,_,hgf,hp'⟩ := hp
        rw [← hgf] at hv
        obtain ⟨w,hw,hcorner⟩ := lift_corner _ hv
        exact ⟨w,hw,ihR hp' hcorner⟩

theorem cap_route_has_corner {N : Net} {cap : Fin N.V × Fin N.V × Fin N.V}
    {retained : List (Fin N.V × Fin N.V × Fin N.V)}
    {T : PrimeCutTree (reindexFaces (cap :: retained))} {p : List Bool} {v : Fin N.V}
    (hp : p ∈ capRoutes cap retained T) (hv : IsCornerOf v cap) :
    ∃ w, decodeVertex (cap :: retained) w = v ∧ primeLeafHasVertex T p w := by
  obtain ⟨g,_,hg,hp'⟩ := hp
  rw [← hg] at hv
  obtain ⟨w,hw,hcorner⟩ := lift_corner _ hv
  exact ⟨w,hw,face_route_has_corner T hp' hcorner⟩

end IdealPrime.Nonprime
