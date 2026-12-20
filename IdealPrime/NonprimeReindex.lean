import Lob.Net

/-! Number the vertices that occur in a face list. -/
namespace IdealPrime.Nonprime

variable {V W : Type*} [DecidableEq V]

def faceListSupport (L : List (V × V × V)) : Finset V :=
  (L.flatMap fun f => [f.1,f.2.1,f.2.2]).toFinset

private theorem mem_faceListSupport {L : List (V × V × V)} {v : V} :
    v ∈ faceListSupport L ↔ ∃ f ∈ L, v ∈ [f.1,f.2.1,f.2.2] := by
  simp only [faceListSupport, List.mem_toFinset, List.mem_flatMap]

noncomputable def faceListNumbering (L : List (V × V × V)) :
    faceListSupport L ≃ Fin (faceListSupport L).card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe _)

noncomputable def decodeVertex (L : List (V × V × V)) (v : Fin (faceListSupport L).card) : V :=
  ((faceListNumbering L).symm v).1

private theorem decodeVertex_injective (L : List (V × V × V)) :
    Function.Injective (decodeVertex L) := fun _ _ h =>
  (faceListNumbering L).symm.injective (Subtype.ext h)

def mapFace (g : V → W) (f : V × V × V) : W × W × W :=
  (g f.1,g f.2.1,g f.2.2)

def faceListDarts (L : List (V × V × V)) : List (V × V) :=
  L.flatMap fun f => [(f.1,f.2.1),(f.2.1,f.2.2),(f.2.2,f.1)]

private noncomputable def encodeFace (L : List (V × V × V)) (f : {f // f ∈ L}) :
    Fin (faceListSupport L).card × Fin (faceListSupport L).card × Fin (faceListSupport L).card :=
  (faceListNumbering L ⟨f.1.1,mem_faceListSupport.mpr ⟨f.1,f.2,by simp⟩⟩,
    faceListNumbering L ⟨f.1.2.1,mem_faceListSupport.mpr ⟨f.1,f.2,by simp⟩⟩,
    faceListNumbering L ⟨f.1.2.2,mem_faceListSupport.mpr ⟨f.1,f.2,by simp⟩⟩)

noncomputable def reindexFaces (L : List (V × V × V)) : Net :=
  ⟨(faceListSupport L).card, L.attach.map (encodeFace L)⟩

theorem reindexed_faces_decode (L : List (V × V × V)) :
    (reindexFaces L).faces.map (mapFace (decodeVertex L)) = L := by
  have he : mapFace (decodeVertex L) ∘ encodeFace L = Subtype.val := by
    funext f
    simp only [Function.comp_apply, mapFace, encodeFace, decodeVertex, Equiv.symm_apply_apply]
  simp only [reindexFaces, List.map_map, he, List.attach_map_subtype_val]

theorem reindexed_darts_decode (L : List (V × V × V)) :
    (reindexFaces L).dedges.map (Prod.map (decodeVertex L) (decodeVertex L)) = faceListDarts L := by
  conv_rhs => rw [← reindexed_faces_decode L]
  simpa only [Net.dedges, faceListDarts, List.flatMap_map] using
    (List.map_flatMap (l := (reindexFaces L).faces)
      (f := Prod.map (decodeVertex L) (decodeVertex L))
      (g := fun f => [(f.1,f.2.1),(f.2.1,f.2.2),(f.2.2,f.1)]))

private theorem face_vertex_starts_dart {L : List (V × V × V)} {v : V} (h : v ∈ faceListSupport L) :
    ∃ d ∈ faceListDarts L, d.1 = v := by
  obtain ⟨f,hf,hvf⟩ := mem_faceListSupport.mp h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hvf
  rcases hvf with rfl | rfl | rfl
  · exact ⟨(f.1,f.2.1),List.mem_flatMap.mpr ⟨f,hf,by simp⟩,rfl⟩
  · exact ⟨(f.2.1,f.2.2),List.mem_flatMap.mpr ⟨f,hf,by simp⟩,rfl⟩
  · exact ⟨(f.2.2,f.1),List.mem_flatMap.mpr ⟨f,hf,by simp⟩,rfl⟩

theorem reindex_closed_oriented (L : List (V × V × V)) (h4 : 4 ≤ (faceListSupport L).card)
    (hnd : (faceListDarts L).Nodup)
    (hrev : ∀ d ∈ faceListDarts L, (d.2,d.1) ∈ faceListDarts L)
    (hface : ∀ f ∈ L, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) :
    (reindexFaces L).ClosedOriented := by
  let N := reindexFaces L
  let decode := decodeVertex L
  let decPair := Prod.map decode decode
  have hD : N.dedges.map decPair = faceListDarts L := reindexed_darts_decode L
  have hF : N.faces.map (mapFace decode) = L := reindexed_faces_decode L
  have hdi := decodeVertex_injective L
  have hpi : Function.Injective decPair := fun e d he =>
    Prod.ext (hdi (congrArg Prod.fst he)) (hdi (congrArg Prod.snd he))
  have hnodup : N.dedges.Nodup := by
    rw [← hD] at hnd
    exact List.Nodup.of_map decPair hnd
  change N.ClosedOriented
  unfold Net.ClosedOriented Net.closedOrientedB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, List.contains_iff_mem,
    List.any_eq_true, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨h4, ?_⟩, ?_⟩, ?_⟩
  · intro d hd
    refine ⟨List.count_eq_one_of_mem hnodup hd, ?_⟩
    have hm : decPair d ∈ faceListDarts L := by rw [← hD]; exact List.mem_map.mpr ⟨d,hd,rfl⟩
    have hr := hrev (decPair d) hm
    rw [← hD] at hr
    obtain ⟨e,he,hed⟩ := List.mem_map.mp hr
    have heq : e = (d.2,d.1) := hpi hed
    exact heq ▸ he
  · intro f hf
    have hmap : mapFace decode f ∈ N.faces.map (mapFace decode) :=
      List.mem_map.mpr ⟨f,hf,rfl⟩
    have hm : mapFace decode f ∈ L :=
      (congrArg (fun l : List (V × V × V) => mapFace decode f ∈ l) hF).mp hmap
    obtain ⟨h1,h2,h3⟩ := hface (mapFace decode f) hm
    exact ⟨⟨fun h => h1 (congrArg decode h),fun h => h2 (congrArg decode h)⟩,
      fun h => h3 (congrArg decode h)⟩
  · intro v _
    have hs : decode v ∈ faceListSupport L := ((faceListNumbering L).symm v).2
    obtain ⟨d,hd,hv⟩ := face_vertex_starts_dart hs
    rw [← hD] at hd
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hd
    exact ⟨e,he,hdi ((congrArg Prod.fst heq).trans hv)⟩

end IdealPrime.Nonprime
