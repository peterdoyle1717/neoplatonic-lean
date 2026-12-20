import IdealPrime.NonprimeCap
import IdealPrime.NonprimeReindex

/-! Close a cut side by the single oppositely oriented cap. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Topo Net

variable {N : Net}

theorem boundary_complement (hN : N.ClosedOriented)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset) :
    faceBdry N (N.faces.toFinset \ X) = faceBdry N X := by
  ext e
  by_cases he : e ∈ N.edges
  · obtain ⟨f,g,hf,hg,hfg,h1f,h2f,h1g,h2g⟩ := exists_two_faces hN he
    rw [mem_bdry_iff hN Finset.sdiff_subset he hf hg hfg h1f h2f h1g h2g,
      mem_bdry_iff hN hX he hf hg hfg h1f h2f h1g h2g]
    simp only [Finset.mem_sdiff, List.mem_toFinset, hf, hg, true_and]
    tauto
  · exact iff_of_false (fun h => he (List.mem_toFinset.mp (bdry_subset _ h)))
      (fun h => he (List.mem_toFinset.mp (bdry_subset _ h)))

private theorem closed_cap_of_darts (hN : N.ClosedOriented)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset)
    (cap : Fin N.V × Fin N.V × Fin N.V)
    (hcap : cap.1 ≠ cap.2.1 ∧ cap.2.1 ≠ cap.2.2 ∧ cap.2.2 ≠ cap.1)
    (hmissing : ∀ f ∈ N.faces, ¬ (IsCornerOf cap.1 f ∧ IsCornerOf cap.2.1 f ∧ IsCornerOf cap.2.2 f))
    (hdarts : ∀ d, d ∈ faceDarts cap ↔ (d.2,d.1) ∈ unmatchedDarts (selectedDarts N X)) :
    let L := cap :: N.faces.filter (· ∈ X)
    (reindexFaces L).ClosedOriented ∧ (reindexFaces L).V = (cornerSet N X).card := by
  let L := N.faces.filter (· ∈ X)
  let D := faceListDarts L
  let Dcap := faceDarts cap
  have hDL : selectedDarts N X = D.toFinset := rfl
  have hmemL {f : Fin N.V × Fin N.V × Fin N.V} : f ∈ L ↔ f ∈ X := by
    simp only [L, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (hX h),h⟩⟩
  have hDnd : D.Nodup := by
    have hsub : D.Sublist N.dedges := List.filter_sublist.flatMap _
    exact hsub.nodup (closedOriented_parts hN).1
  have hcapnd : Dcap.Nodup := by
    obtain ⟨h1,h2,h3⟩ := hcap
    simp only [Dcap, faceDarts, List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
      List.nodup_nil, and_true, Prod.mk.injEq]
    aesop
  have hdisj (d : Fin N.V × Fin N.V) (hc : d ∈ Dcap) (hd : d ∈ D) : False := by
    have hu := Finset.mem_filter.mp ((hdarts d).mp hc)
    apply hu.2
    rw [hDL]
    exact List.mem_toFinset.mpr hd
  have hrev (d : Fin N.V × Fin N.V) (hd : d ∈ Dcap ++ D) : (d.2,d.1) ∈ Dcap ++ D := by
    rcases List.mem_append.mp hd with hc | hl
    · have hu := (Finset.mem_filter.mp ((hdarts d).mp hc)).1
      rw [hDL, List.mem_toFinset] at hu
      exact List.mem_append.mpr (Or.inr hu)
    · by_cases hm : (d.2,d.1) ∈ D
      · exact List.mem_append.mpr (Or.inr hm)
      · apply List.mem_append.mpr
        left
        apply (hdarts (d.2,d.1)).mpr
        apply Finset.mem_filter.mpr
        simpa only [Prod.mk.eta, hDL, List.mem_toFinset] using And.intro hl hm
  have hDfaces {d : Fin N.V × Fin N.V} (hd : d ∈ D) :
      ∃ f ∈ X, d ∈ faceDarts f := by
    obtain ⟨f,hf,hd⟩ := List.mem_flatMap.mp hd
    exact ⟨f,hmemL.mp hf,hd⟩
  have hcapSupport (v : Fin N.V) (hv : IsCornerOf v cap) : v ∈ cornerSet N X := by
    have hstart : ∃ d ∈ Dcap, d.1 = v := by
      rcases hv with h | h | h
      · exact ⟨(cap.1,cap.2.1),by simp [Dcap,faceDarts],h⟩
      · exact ⟨(cap.2.1,cap.2.2),by simp [Dcap,faceDarts],h⟩
      · exact ⟨(cap.2.2,cap.1),by simp [Dcap,faceDarts],h⟩
    obtain ⟨d,hd,hdv⟩ := hstart
    have hdr := (Finset.mem_filter.mp ((hdarts d).mp hd)).1
    rw [hDL, List.mem_toFinset] at hdr
    obtain ⟨f,hf,hdf⟩ := hDfaces hdr
    have hc := (corners_of_fd hdf).2
    simpa only [cornerSet, Finset.mem_filter, Finset.mem_univ, true_and] using
      (show ∃ g ∈ X, IsCornerOf v g from ⟨f,hf,hdv ▸ hc⟩)
  have hS : faceListSupport (cap :: L) = cornerSet N X := by
    ext v
    simp only [faceListSupport, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
      List.mem_nil_iff, or_false]
    constructor
    · rintro ⟨f,rfl | hf,hv⟩
      · exact hcapSupport v (by simpa only [IsCornerOf, eq_comm] using hv)
      · simpa only [cornerSet, Finset.mem_filter, Finset.mem_univ, true_and] using
          (show ∃ g ∈ X, IsCornerOf v g from ⟨f,hmemL.mp hf,by
            simpa only [IsCornerOf, eq_comm] using hv⟩)
    · intro hv
      simp only [cornerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨f,hf,hv⟩ := hv
      exact ⟨f,Or.inr (hmemL.mpr hf),by simpa only [IsCornerOf, eq_comm] using hv⟩
  have htwo : (cap.2.1,cap.1) ∈ D := by
    have hu := (hdarts (cap.1,cap.2.1)).mp (by simp [faceDarts])
    simpa only [hDL, List.mem_toFinset] using (Finset.mem_filter.mp hu).1
  obtain ⟨f,hf,hdf⟩ := hDfaces htwo
  have hfN := List.mem_toFinset.mp (hX hf)
  have hfc := corners_of_fd hdf
  have hnot : ¬ IsCornerOf cap.2.2 f := fun h => hmissing f hfN ⟨hfc.2,hfc.1,h⟩
  have hcontained : insert cap.2.2 (Finset.univ.filter fun v => IsCornerOf v f) ⊆ cornerSet N X := by
    intro v hv
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact hcapSupport _ (Or.inr (Or.inr rfl))
    · simpa only [cornerSet, Finset.mem_filter, Finset.mem_univ, true_and] using
        (show ∃ g ∈ X, IsCornerOf v g from ⟨f,hf,(Finset.mem_filter.mp hv).2⟩)
  have hthird : cap.2.2 ∉ (Finset.univ.filter fun v => IsCornerOf v f) :=
    fun h => hnot (Finset.mem_filter.mp h).2
  have hlt := Finset.card_le_card hcontained
  rw [Finset.card_insert_of_notMem hthird,card_corners hN hfN] at hlt
  have h4 : 4 ≤ (faceListSupport (cap :: L)).card := by rw [hS]; omega
  refine ⟨reindex_closed_oriented (cap :: L) h4 ?_ ?_ ?_, ?_⟩
  · change (Dcap ++ D).Nodup
    exact List.nodup_append.mpr ⟨hcapnd,hDnd,fun d hc e he h => hdisj d hc (h.symm ▸ he)⟩
  · exact hrev
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hcap
    · exact (closedOriented_parts hN).2.2 g (List.mem_toFinset.mp (hX (hmemL.mp hg)))
  · exact congrArg Finset.card hS

theorem closed_capped_side (hN : N.ClosedOriented)
    {X : Finset (Fin N.V × Fin N.V × Fin N.V)} (hX : X ⊆ N.faces.toFinset)
    {a b c : Fin N.V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hB : faceBdry N X = triangleBoundary N a b c)
    (hmissing : ∀ f ∈ N.faces, ¬ (IsCornerOf a f ∧ IsCornerOf b f ∧ IsCornerOf c f)) :
    ∃ cap, (cap = (a,b,c) ∨ cap = (a,c,b)) ∧
      let M := reindexFaces (cap :: N.faces.filter (· ∈ X))
      M.ClosedOriented ∧ M.V = (cornerSet N X).card := by
  rcases cap_dart_orientation hN hX hab hbc hca hB with h | h
  · refine ⟨(a,c,b), Or.inr rfl,
      closed_cap_of_darts hN hX (a,c,b) ⟨hca.symm,hbc.symm,hab.symm⟩ ?_ ?_⟩
    · rintro f hf ⟨h1,h2,h3⟩
      exact hmissing f hf ⟨h1,h3,h2⟩
    · rintro ⟨u,w⟩
      simp only [faceDarts,List.mem_cons,List.mem_nil_iff,or_false,h,
        Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
      tauto
  · refine ⟨(a,b,c), Or.inl rfl,
      closed_cap_of_darts hN hX (a,b,c) ⟨hab,hbc,hca⟩ hmissing ?_⟩
    rintro ⟨u,w⟩
    simp only [faceDarts,List.mem_cons,List.mem_nil_iff,or_false,h,
      Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    tauto

/-- A missing triangular face yields two smaller closed oriented capped nets
with the encoded face lists displayed explicitly. -/
theorem two_smaller_closed_caps (hN : N.ClosedOriented) (hS : N.SphereLike)
    {a b c : Fin N.V} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (eab : N.edgeOf (a,b) ∈ N.edges) (ebc : N.edgeOf (b,c) ∈ N.edges)
    (eca : N.edgeOf (c,a) ∈ N.edges)
    (hmissing : ∀ f ∈ N.faces, ¬ (IsCornerOf a f ∧ IsCornerOf b f ∧ IsCornerOf c f)) :
    ∃ X ⊆ N.faces.toFinset, faceBdry N X = triangleBoundary N a b c ∧
      ∃ cap₁ cap₂ : Fin N.V × Fin N.V × Fin N.V,
        let X₂ := N.faces.toFinset \ X
        let M₁ := reindexFaces (cap₁ :: N.faces.filter (· ∈ X))
        let M₂ := reindexFaces (cap₂ :: N.faces.filter (· ∈ X₂))
        M₁.ClosedOriented ∧ M₂.ClosedOriented ∧ M₁.V < N.V ∧ M₂.V < N.V := by
  obtain ⟨X,hX,hB,_,hsmall₁,hsmall₂⟩ :=
    missing_triangle_face_partition hN hS hab hbc hca eab ebc eca hmissing
  obtain ⟨cap₁,_,hc₁,hv₁⟩ := closed_capped_side hN hX hab hbc hca hB hmissing
  obtain ⟨cap₂,_,hc₂,hv₂⟩ := closed_capped_side hN Finset.sdiff_subset hab hbc hca
    ((boundary_complement hN hX).trans hB) hmissing
  exact ⟨X,hX,hB,cap₁,cap₂,hc₁,hc₂,by rw [hv₁]; exact hsmall₁,by rw [hv₂]; exact hsmall₂⟩

end IdealPrime.Nonprime
