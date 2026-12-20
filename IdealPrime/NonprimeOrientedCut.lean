import IdealPrime.NonprimeSixCaps

/-! Nonprimality gives an actual smaller split with opposite oriented caps. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Topo Net

variable {N : Net}

private theorem normalized_edge_of_adjB {a b : Fin N.V} (h : N.adjB a b = true) :
    N.edgeOf (a,b) ∈ N.edges := by
  simp only [Net.adjB,Bool.or_eq_true,List.contains_iff_mem] at h
  rcases h with h | h
  · exact mem_edges.mpr ⟨(a,b),h,rfl⟩
  · exact mem_edges.mpr ⟨(b,a),h,edgeOf_swap (a,b)⟩

theorem missing_triangle_of_not_prime (h : ¬N.IsPrime) :
    ∃ a b c : Fin N.V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      N.edgeOf (a,b) ∈ N.edges ∧ N.edgeOf (b,c) ∈ N.edges ∧ N.edgeOf (c,a) ∈ N.edges ∧
      ∀ f ∈ N.faces, ¬ (IsCornerOf a f ∧ IsCornerOf b f ∧ IsCornerOf c f) := by
  classical
  unfold Net.IsPrime Net.isPrimeB at h
  simp only [List.all_eq_true,List.mem_finRange,true_implies] at h
  push Not at h
  obtain ⟨a,b,c,h⟩ := h
  have hguard : (a != b && b != c && a != c && N.adjB a b && N.adjB b c && N.adjB a c) = true := by
    by_contra hn
    exact h (by rw [Bool.eq_false_iff.mpr hn]; rfl)
  have hnot : ¬ N.faces.any (fun f =>
      [f.1,f.2.1,f.2.2].contains a && [f.1,f.2.1,f.2.2].contains b &&
        [f.1,f.2.1,f.2.2].contains c) = true :=
    fun ht => h (by rw [ht,Bool.or_true])
  simp only [Bool.and_eq_true,bne_iff_ne] at hguard
  obtain ⟨⟨⟨⟨⟨hab,hbc⟩,hac⟩,eab⟩,ebc⟩,eac⟩ := hguard
  refine ⟨a,b,c,hab,hbc,hac.symm,normalized_edge_of_adjB eab,normalized_edge_of_adjB ebc,?_,?_⟩
  · rw [edgeOf_swap (a,c)]
    exact normalized_edge_of_adjB eac
  · intro f hf hcorners
    apply hnot
    apply List.any_eq_true.mpr
    refine ⟨f,hf,?_⟩
    simp only [IsCornerOf,eq_comm] at hcorners
    simpa only [Bool.and_eq_true,List.contains_iff_mem,List.mem_cons,List.mem_nil_iff,
      or_false,and_assoc] using hcorners

private theorem retained_reverse_first_cap_dart
    (X : Finset (Fin N.V × Fin N.V × Fin N.V)) (cap : Fin N.V × Fin N.V × Fin N.V)
    (hcap : cap.1 ≠ cap.2.1 ∧ cap.2.1 ≠ cap.2.2 ∧ cap.2.2 ≠ cap.1)
    (hM : (reindexFaces (cap :: N.faces.filter (· ∈ X))).ClosedOriented) :
    ∃ f ∈ N.faces, f ∈ X ∧ (cap.2.1,cap.1) ∈ faceDarts f := by
  let L := cap :: N.faces.filter (· ∈ X)
  let M := reindexFaces L
  let D : Fin M.V → Fin N.V := decodeVertex L
  let P := Prod.map D D
  have he : (cap.1,cap.2.1) ∈ faceListDarts L :=
    List.mem_flatMap.mpr ⟨cap,List.mem_cons_self,by simp⟩
  rw [← reindexed_darts_decode L] at he
  obtain ⟨e,he,heq⟩ := List.mem_map.mp he
  have hrev : (cap.2.1,cap.1) ∈ faceListDarts L := by
    rw [← reindexed_darts_decode L]
    exact List.mem_map.mpr ⟨(e.2,e.1),(closedOriented_parts hM).2.1 _ he,
      Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)⟩
  have hno : (cap.2.1,cap.1) ∉ faceDarts cap := by
    obtain ⟨hab,hbc,hca⟩ := hcap
    simp only [faceDarts,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq]
    rintro (⟨h,_⟩ | ⟨_,h⟩ | ⟨h,_⟩)
    · exact hab h.symm
    · exact hca h.symm
    · exact hbc h
  change (cap.2.1,cap.1) ∈ faceDarts cap ++ faceListDarts (N.faces.filter (· ∈ X)) at hrev
  obtain ⟨f,hf,hd⟩ := List.mem_flatMap.mp ((List.mem_append.mp hrev).resolve_left hno)
  exact ⟨f,(List.mem_filter.mp hf).1,decide_eq_true_eq.mp (List.mem_filter.mp hf).2,hd⟩

theorem nonprime_oriented_split (hN : N.IsSixNet) (hp : ¬N.IsPrime) :
    ∃ (a b c : Fin N.V) (X : Finset (Fin N.V × Fin N.V × Fin N.V)),
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ X ⊆ N.faces.toFinset ∧ faceBdry N X = triangleBoundary N a b c ∧
      ∃ cap₁ cap₂ : Fin N.V × Fin N.V × Fin N.V,
        (cap₁ = (a,b,c) ∨ cap₁ = (a,c,b)) ∧ cap₂ = (cap₁.1,cap₁.2.2,cap₁.2.1) ∧
        let X₂ := N.faces.toFinset \ X
        let M₁ := reindexFaces (cap₁ :: N.faces.filter (· ∈ X))
        let M₂ := reindexFaces (cap₂ :: N.faces.filter (· ∈ X₂))
        M₁.IsSixNet ∧ M₂.IsSixNet ∧ M₁.V < N.V ∧ M₂.V < N.V := by
  obtain ⟨a,b,c,hab,hbc,hca,eab,ebc,eca,hmiss⟩ := missing_triangle_of_not_prime hp
  obtain ⟨X,hX,hB,cap₁,cap₂,hc₁,hc₂,hM₁,hM₂,hsmall₁,hsmall₂⟩ :=
    two_smaller_six_caps hN hab hbc hca eab ebc eca hmiss
  have hdistinct : cap₁.1 ≠ cap₁.2.1 ∧ cap₁.2.1 ≠ cap₁.2.2 ∧ cap₁.2.2 ≠ cap₁.1 := by
    rcases hc₁ with rfl | rfl
    · exact ⟨hab,hbc,hca⟩
    · exact ⟨hca.symm,hbc.symm,hab.symm⟩
  have hne : cap₁ ≠ cap₂ := by
    intro he
    subst cap₂
    obtain ⟨f,hf,hfx,hdf⟩ := retained_reverse_first_cap_dart X cap₁ hdistinct hM₁.1
    obtain ⟨g,hg,hgx,hdg⟩ :=
      retained_reverse_first_cap_dart (N.faces.toFinset \ X) cap₁ hdistinct hM₂.1
    have hfg := face_eq_of_dedge hN.1 hf hg hdf hdg
    exact (Finset.mem_sdiff.mp hgx).2 (hfg ▸ hfx)
  have hrev : cap₂ = (cap₁.1,cap₁.2.2,cap₁.2.1) := by
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl <;>
      first | rfl | exact (hne rfl).elim
  exact ⟨a,b,c,X,hab,hbc,hca,hX,hB,cap₁,cap₂,hc₁,hrev,hM₁,hM₂,hsmall₁,hsmall₂⟩

end IdealPrime.Nonprime
