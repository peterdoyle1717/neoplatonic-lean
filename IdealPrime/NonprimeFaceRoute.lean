import IdealPrime.NonprimeCutTree

/-! The unique prime leaf containing an ordered face. -/
namespace IdealPrime.Nonprime

theorem reindexed_tail_faces_decode {V : Type*} [DecidableEq V] (cap : V × V × V)
    (retained : List (V × V × V)) :
    (reindexFaces (cap :: retained)).faces.tail.map (mapFace (decodeVertex (cap :: retained))) =
      retained := by
  have h := congrArg List.tail (reindexed_faces_decode (cap :: retained))
  cases hfaces : (reindexFaces (cap :: retained)).faces <;>
    simpa [hfaces] using h

private theorem mapFace_decode_injective {V : Type*} [DecidableEq V]
    (L : List (V × V × V)) : Function.Injective (mapFace (decodeVertex L)) := by
  have hd : Function.Injective (decodeVertex L) := fun _ _ h =>
    (faceListNumbering L).symm.injective (Subtype.ext h)
  intro u v h
  exact Prod.ext (hd (congrArg Prod.fst h)) (Prod.ext
    (hd (congrArg (fun f => f.2.1) h)) (hd (congrArg (fun f => f.2.2) h)))

private theorem decoded_tail_mem {V : Type*} [DecidableEq V] {cap f : V × V × V}
    {retained : List (V × V × V)} {g}
    (hg : g ∈ (reindexFaces (cap :: retained)).faces.tail)
    (hgf : mapFace (decodeVertex (cap :: retained)) g = f) : f ∈ retained := by
  rw [← reindexed_tail_faces_decode cap retained]
  exact List.mem_map.mpr ⟨g,hg,hgf⟩

theorem exists_unique_retained_face_lift {V : Type*} [DecidableEq V] (cap f : V × V × V)
    (retained : List (V × V × V)) (hf : f ∈ retained) :
    ∃! g, g ∈ (reindexFaces (cap :: retained)).faces.tail ∧
      mapFace (decodeVertex (cap :: retained)) g = f := by
  rw [← reindexed_tail_faces_decode cap retained] at hf
  obtain ⟨g,hg,hgf⟩ := List.mem_map.mp hf
  exact ⟨g,⟨hg,hgf⟩,fun g' hg' => mapFace_decode_injective _ (hg'.2.trans hgf.symm)⟩

def faceRoutes : ∀ {N : Net}, PrimeCutTree N → (Fin N.V × Fin N.V × Fin N.V) → Set (List Bool)
  | N, .leaf _, f => {p | p = [] ∧ f ∈ N.faces}
  | N, .split _ _ _ _ _ _ _ X _ _ cap₁ cap₂ _ _ _ _ left right, f =>
      let L := cap₁ :: N.faces.filter (· ∈ X)
      let U := cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X))
      {p | match p with
        | [] => False
        | false :: q => ∃ g ∈ (reindexFaces L).faces.tail,
            mapFace (decodeVertex L) g = f ∧ q ∈ faceRoutes left g
        | true :: q => ∃ g ∈ (reindexFaces U).faces.tail,
            mapFace (decodeVertex U) g = f ∧ q ∈ faceRoutes right g}

theorem exists_unique_face_route {N : Net} (T : PrimeCutTree N) :
    ∀ f ∈ N.faces, ∃! p, p ∈ faceRoutes T f := by
  induction T with
  | @leaf N hN =>
    intro f hf
    exact ⟨[],⟨rfl,hf⟩,fun _ hp => hp.1⟩
  | @split N hN a b c hab hbc hca X hX hB cap₁ cap₂ hcap₁ hcap₂ hs₁ hs₂ left right ihL ihU =>
    intro f hf
    by_cases hx : f ∈ X
    · obtain ⟨g,⟨hg,hgf⟩,heg⟩ := exists_unique_retained_face_lift cap₁ f
        (N.faces.filter (· ∈ X)) (List.mem_filter.mpr ⟨hf, by simpa using hx⟩)
      obtain ⟨p,hp,hep⟩ := ihL g (List.mem_of_mem_tail hg)
      refine ⟨false :: p, ⟨g,hg,hgf,hp⟩, ?_⟩
      intro q hq
      cases q with
      | nil => exact False.elim hq
      | cons h q =>
        cases h with
        | false =>
          obtain ⟨g',hg',hg'f,hq'⟩ := hq
          have hgg := heg g' ⟨hg',hg'f⟩
          exact congrArg (false :: ·) (hep q (hgg ▸ hq'))
        | true =>
          obtain ⟨g',hg',hg'f,_⟩ := hq
          have hz := (List.mem_filter.mp (decoded_tail_mem hg' hg'f)).2
          exact False.elim ((Finset.mem_sdiff.mp (of_decide_eq_true hz)).2 hx)
    · have hxc : f ∈ N.faces.toFinset \ X := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hf,hx⟩
      obtain ⟨g,⟨hg,hgf⟩,heg⟩ := exists_unique_retained_face_lift cap₂ f
        (N.faces.filter (· ∈ (N.faces.toFinset \ X))) (List.mem_filter.mpr ⟨hf,by simpa using hxc⟩)
      obtain ⟨p,hp,hep⟩ := ihU g (List.mem_of_mem_tail hg)
      refine ⟨true :: p, ⟨g,hg,hgf,hp⟩, ?_⟩
      intro q hq
      cases q with
      | nil => exact False.elim hq
      | cons h q =>
        cases h with
        | false =>
          obtain ⟨g',hg',hg'f,_⟩ := hq
          exact False.elim (hx (of_decide_eq_true (List.mem_filter.mp (decoded_tail_mem hg' hg'f)).2))
        | true =>
          obtain ⟨g',hg',hg'f,hq'⟩ := hq
          have hgg := heg g' ⟨hg',hg'f⟩
          exact congrArg (true :: ·) (hep q (hgg ▸ hq'))

end IdealPrime.Nonprime
