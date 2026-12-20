import IdealPrime.NonprimeLeafConnected
import IdealPrime.NonprimeLeafSupport
import FiniteRadius.Statement
import FixedSep.Flat

/-! A retained listed face cannot be used as a later internal cap. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Topo FiniteRadius

private theorem cut_tree_is_six_net {N : Net} (T : PrimeCutTree N) : N.IsSixNet := by
  cases T with
  | leaf h => exact ⟨h.1,h.2.1,h.2.2.2⟩
  | split h => exact h

private theorem capped_tail_corners_not_all_in_cap {N : Net}
    (cap : Fin N.V × Fin N.V × Fin N.V)
    (rest : List (Fin N.V × Fin N.V × Fin N.V))
    (T : PrimeCutTree (reindexFaces (cap :: rest)))
    {p : List Bool} (hc : p ∈ capRoutes cap rest T)
    {g : Fin (reindexFaces (cap :: rest)).V × Fin (reindexFaces (cap :: rest)).V ×
      Fin (reindexFaces (cap :: rest)).V} (hg : g ∈ (reindexFaces (cap :: rest)).faces.tail)
    (hall : ∀ w ∈ faceVerts g, decodeVertex (cap :: rest) w ∈ faceVerts cap) : False := by
  let M := reindexFaces (cap :: rest)
  let D := decodeVertex (cap :: rest)
  have hd : Function.Injective D := fun _ _ h => (faceListNumbering _).symm.injective (Subtype.ext h)
  have hM := cut_tree_is_six_net T
  obtain ⟨k,hk,hDk,_⟩ := hc
  have hfaces : k ∈ M.faces := by
    change M.faces.head? = some k at hk
    cases hs : M.faces with
    | nil => simp [hs] at hk
    | cons a as =>
      have hak : a = k := by simpa [hs] using hk
      exact List.mem_cons.mpr (Or.inl hak.symm)
  have hgt : g ∈ M.faces := List.mem_of_mem_tail hg
  have hsub : faceVerts g ⊆ faceVerts k := by
    intro v hv
    have hn : D v ∈ faceVerts (mapFace D k) := hDk.symm ▸ hall v hv
    simp only [faceVerts,Finset.mem_insert,Finset.mem_singleton,mapFace] at hn ⊢
    exact hn.elim (fun h => Or.inl (hd h)) (fun h => h.elim
      (fun h => Or.inr (Or.inl (hd h))) (fun h => Or.inr (Or.inr (hd h))))
  have card {f : Fin M.V × Fin M.V × Fin M.V} (hf : f ∈ M.faces) : (faceVerts f).card = 3 := by
    obtain ⟨ha,hb,hc⟩ := (closedOriented_parts hM.1).2.2 f hf
    simp [faceVerts,ha,hb,hc.symm]
  have he := Finset.eq_of_subset_of_card_le hsub (by rw [card hgt,card hfaces])
  have hlinks := hM.2.1
  unfold Net.SphereLike Net.sphereLikeB at hlinks
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies] at hlinks
  have hgk := face_eq_of_verts_eq hM.1 hlinks.1.2
    (three_le_deg hM.1 hlinks.1.1 hlinks.1.2) hgt hfaces he
  have hn := faces_nodup hM.1
  change M.faces.head? = some k at hk
  change M.faces.Nodup at hn
  change g ∈ M.faces.tail at hg
  cases hs : M.faces with
  | nil => simp [hs] at hk
  | cons a as =>
    rw [hs,List.nodup_cons] at hn
    have hak : a = k := by simpa [hs] using hk
    exact hn.1 (by simpa [hs,hak,hgk] using hg)

theorem routed_face_has_corner_missing_from_adjacent_leaf {N : Net} (T : PrimeCutTree N) :
    ∀ (f : Fin N.V × Fin N.V × Fin N.V) (p q : List Bool),
      p ∈ faceRoutes T f → primeBlockAdjacent T p q →
      ∃ v, IsCornerOf v f ∧ ¬primeLeafHasVertex T q v := by
  induction T with
  | leaf _ =>
    intro f p q hf h
    exact h.elim False.elim False.elim
  | @split N hN a b c hab hbc hca X hX hB cap₁ cap₂ hc₁ hc₂ hs₁ hs₂ left right ihL ihR =>
    intro f p q hf h
    let L := cap₁ :: N.faces.filter (· ∈ X)
    let R := cap₂ :: N.faces.filter (· ∈ (N.faces.toFinset \ X))
    let D := decodeVertex L
    let E := decodeVertex R
    have inj (list : List (Fin N.V × Fin N.V × Fin N.V)) :
        Function.Injective (decodeVertex list) := fun _ _ h =>
      (faceListNumbering list).symm.injective (Subtype.ext h)
    have hlinks := hN.2.1
    unfold Net.SphereLike Net.sphereLikeB at hlinks
    simp only [Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies] at hlinks
    have hseam : faceListSupport L ∩ faceListSupport R = {a,b,c} :=
      capped_support_inter hN.1 hlinks.1.2 a b c X hX hB cap₁ cap₂ hc₁ hc₂
    have shared {v : Fin N.V} (hd : v ∈ Set.range D) (he : v ∈ Set.range E) :
        v ∈ ({a,b,c} : Finset (Fin N.V)) := by
      rw [← hseam]
      exact Finset.mem_inter.mpr
        ⟨(mem_decodeVertex_range_iff L v).mp hd,(mem_decodeVertex_range_iff R v).mp he⟩
    have hface_set : (faceVerts cap₁ : Finset (Fin N.V)) = {a,b,c} := by
      rcases hc₁ with hc | hc
      · simp [hc,faceVerts]
      · ext v; simp [hc,faceVerts,or_comm]
    have hface_set' : (faceVerts cap₂ : Finset (Fin N.V)) = {a,b,c} := by
      rw [hc₂,← hface_set]
      ext v
      simp [faceVerts,or_comm]
    have corner_map {U : Net} (J : Fin U.V → Fin N.V)
        {g : Fin U.V × Fin U.V × Fin U.V} {v : Fin U.V} (hv : IsCornerOf v g) :
        IsCornerOf (J v) (mapFace J g) := by
      rcases hv with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    cases p with
    | nil => exact False.elim hf
    | cons i p =>
      cases q with
      | nil => cases i <;> exact h.elim False.elim False.elim
      | cons j q =>
        cases i <;> cases j
        · obtain ⟨g,_,hgf,hp⟩ := hf
          obtain ⟨v,hv,hn⟩ := ihL g p q hp h
          refine ⟨D v,hgf ▸ corner_map D hv,?_⟩
          rintro ⟨w,hw,hq⟩
          exact hn (((inj L) hw) ▸ hq)
        · obtain ⟨g,hg,hgf,_⟩ := hf
          have hc : p ∈ capRoutes cap₁ _ left := h.elim And.left False.elim
          by_contra! hn
          apply capped_tail_corners_not_all_in_cap cap₁ _ left hc hg
          intro w hw
          have hv : IsCornerOf (D w) f := hgf ▸ corner_map D
            (by simpa [faceVerts,IsCornerOf,eq_comm] using hw)
          obtain ⟨z,hz,_⟩ := hn (D w) hv
          rw [hface_set]
          exact shared ⟨w,rfl⟩ ⟨z,hz⟩
        · obtain ⟨g,hg,hgf,_⟩ := hf
          have hc : p ∈ capRoutes cap₂ _ right := h.elim False.elim And.right
          by_contra! hn
          apply capped_tail_corners_not_all_in_cap cap₂ _ right hc hg
          intro w hw
          have hv : IsCornerOf (E w) f := hgf ▸ corner_map E
            (by simpa [faceVerts,IsCornerOf,eq_comm] using hw)
          obtain ⟨z,hz,_⟩ := hn (E w) hv
          rw [hface_set']
          exact shared ⟨z,hz⟩ ⟨w,rfl⟩
        · obtain ⟨g,_,hgf,hp⟩ := hf
          obtain ⟨v,hv,hn⟩ := ihR g p q hp h
          refine ⟨E v,hgf ▸ corner_map E hv,?_⟩
          rintro ⟨w,hw,hq⟩
          exact hn (((inj R) hw) ▸ hq)

end IdealPrime.Nonprime
