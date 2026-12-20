import IdealPrime.NonprimeCappedNet
import IdealPrime.NonprimeLinkOrbit

/-! Adding the cap closes the directed link at every retained vertex. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Topo Net

variable {N : Net}

theorem reindexed_link_arc_iff (L : List (Fin N.V × Fin N.V × Fin N.V))
    (v x y : Fin (reindexFaces L).V) :
    (x,y) ∈ (reindexFaces L).linkArcs v ↔
      ∃ f ∈ L, N.rotAt (decodeVertex L v) f = some (decodeVertex L x,decodeVertex L y) := by
  let M := reindexFaces L
  let D : Fin M.V → Fin N.V := decodeVertex L
  let P := Prod.map D D
  have hD : Function.Injective D := fun _ _ h =>
    (faceListNumbering L).symm.injective (Subtype.ext h)
  have hP : Function.Injective P := fun a b h =>
    Prod.ext (hD (congrArg Prod.fst h)) (hD (congrArg Prod.snd h))
  have hrot (g : Fin M.V × Fin M.V × Fin M.V) :
      (M.rotAt v g).map P = N.rotAt (D v) (mapFace D g) := by
    simp only [Net.rotAt,mapFace,hD.eq_iff]
    split_ifs <;> rfl
  change (x,y) ∈ M.linkArcs v ↔ ∃ f ∈ L, N.rotAt (D v) f = some (D x,D y)
  rw [Net.linkArcs]
  constructor
  · intro h
    obtain ⟨g,hg,hvg⟩ := List.mem_filterMap.mp h
    refine ⟨mapFace D g,?_ ,?_⟩
    · rw [← reindexed_faces_decode L]
      exact List.mem_map.mpr ⟨g,hg,rfl⟩
    · rw [← hrot g,hvg]
      rfl
  · rintro ⟨f,hf,hvf⟩
    rw [← reindexed_faces_decode L] at hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    refine List.mem_filterMap.mpr ⟨g,hg,?_⟩
    change N.rotAt (D v) (mapFace D g) = some (D x,D y) at hvf
    rw [← hrot g] at hvf
    cases hvg : M.rotAt v g with
    | none => simp [hvg] at hvf
    | some a =>
      have he : P a = P (x,y) := by
        simpa only [hvg,Option.map_some,Option.some.injEq] using hvf
      exact congrArg some (hP he)

private theorem reverse_not_in_rotated_face {cap : Fin N.V × Fin N.V × Fin N.V} {u a b : Fin N.V}
    (hrot : N.rotAt u cap = some (a,b)) (h1 : u ≠ a) (h2 : a ≠ b) (h3 : b ≠ u) :
    (a,u) ∉ faceDarts cap := by
  rcases rotAt_eq_some hrot with rfl | rfl | rfl <;>
    simp [faceDarts,h1,h2,Ne.symm h1,Ne.symm h3]

theorem capped_link_cycle (hN : N.ClosedOriented) (hL : ∀ u, N.linkCycleB u = true)
    (X : Finset (Fin N.V × Fin N.V × Fin N.V)) (cap : Fin N.V × Fin N.V × Fin N.V)
    (hM : (reindexFaces (cap :: N.faces.filter (· ∈ X))).ClosedOriented)
    (v : Fin (reindexFaces (cap :: N.faces.filter (· ∈ X))).V) :
    (reindexFaces (cap :: N.faces.filter (· ∈ X))).linkCycleB v = true := by
  classical
  let L := cap :: N.faces.filter (· ∈ X)
  let M := reindexFaces L
  let D : Fin M.V → Fin N.V := decodeVertex L
  let starts := (M.linkArcs v).map Prod.fst
  let m := M.linkNext v
  let n := N.linkNext (D v)
  have hD : Function.Injective D := fun _ _ h =>
    (faceListNumbering L).symm.injective (Subtype.ext h)
  have origin {x y : Fin M.V} (h : (x,y) ∈ M.linkArcs v) :
      N.rotAt (D v) cap = some (D x,D y) ∨ (D x,D y) ∈ N.linkArcs (D v) := by
    obtain ⟨f,hf,hr⟩ := (reindexed_link_arc_iff L v x y).mp h
    rcases List.mem_cons.mp hf with rfl | hf
    · exact Or.inl hr
    · exact Or.inr (List.mem_filterMap.mpr ⟨f,(List.mem_filter.mp hf).1,hr⟩)
  have mArc {x : Fin M.V} (hx : x ∈ starts) : (x,m x) ∈ M.linkArcs v := by
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hx
    rw [show m a = b from linkNext_eq_of_mem hM hab]
    exact hab
  have agrees {s : Fin M.V}
      (h : ∀ k, (D (m^[k] s), D (m (m^[k] s))) ∈ N.linkArcs (D v)) (k : ℕ) :
      D (m^[k] s) = n^[k] (D s) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',← ih]
      exact (linkNext_eq_of_mem hN (h k)).symm
  have start_of_arc {x y : Fin M.V} (xy : (x,y) ∈ M.linkArcs v) : x ∈ starts :=
    List.mem_map.mpr ⟨_,xy,rfl⟩
  by_cases hasCap : ∃ x y, (x,y) ∈ M.linkArcs v ∧ N.rotAt (D v) cap = some (D x,D y)
  · obtain ⟨c,d,hcd,hrot⟩ := hasCap
    have hrev := (closedOriented_parts hM).2.1 _ (dedges_of_mem_linkArcs hcd).1
    have hmem : (D c,D v) ∈ faceListDarts L := by
      rw [← reindexed_darts_decode L]
      exact List.mem_map.mpr ⟨(c,v),hrev,rfl⟩
    obtain ⟨hvc,hcdne,hdv⟩ := ne_of_mem_linkArcs hM hcd
    have hnocap := reverse_not_in_rotated_face hrot
      (fun h => hvc (hD h)) (fun h => hcdne (hD h)) (fun h => hdv (hD h))
    have hret : (D c,D v) ∈ faceListDarts (N.faces.filter (· ∈ X)) := by
      change (D c,D v) ∈ faceDarts cap ++ faceListDarts (N.faces.filter (· ∈ X)) at hmem
      exact (List.mem_append.mp hmem).resolve_left hnocap
    obtain ⟨f,hf,hfd⟩ := List.mem_flatMap.mp hret
    have hnv := mem_dedges_of_fd (List.mem_filter.mp hf).1 hfd
    obtain ⟨z,hcz⟩ := exists_linkArcs_of_dedge hN ((closedOriented_parts hN).2.1 _ hnv)
    apply linkCycleB_of_common_destination hM (start_of_arc hcd)
    intro s hs
    by_contra! hnever
    have old (k : ℕ) : (D (m^[k] s),D (m (m^[k] s))) ∈ N.linkArcs (D v) := by
      have hk := mArc (iterate_mem_starts hM hs k)
      apply (origin hk).resolve_left
      intro hr
      have hq : D (m^[k] s) = D c := congrArg Prod.fst (Option.some.inj (hr.symm.trans hrot))
      exact hnever k (hD hq)
    have hstart : (D s,D (m s)) ∈ N.linkArcs (D v) := old 0
    obtain ⟨k,_,hk⟩ := exists_iterate_eq_of_linkCycleB hN (hL _) hstart hcz
    exact hnever k (hD ((agrees old k).trans hk))
  · obtain ⟨f,hf,hvf⟩ := exists_face_of_closedOriented hM v
    have hvf' : IsCornerOf v f := by simpa only [IsCornerOf,eq_comm] using hvf
    obtain ⟨⟨c,d⟩,hr⟩ := exists_rotAt_of_corner hvf'
    have hcd : (c,d) ∈ M.linkArcs v := List.mem_filterMap.mpr ⟨f,hf,hr⟩
    have old {x y : Fin M.V} (h : (x,y) ∈ M.linkArcs v) : (D x,D y) ∈ N.linkArcs (D v) :=
      (origin h).resolve_left (fun hr => hasCap ⟨x,y,h,hr⟩)
    apply linkCycleB_of_common_destination hM (start_of_arc hcd)
    intro s hs
    obtain ⟨k,_,hk⟩ := exists_iterate_eq_of_linkCycleB hN (hL _) (old (mArc hs)) (old hcd)
    exact ⟨k,hD ((agrees (fun j => old (mArc (iterate_mem_starts hM hs j))) k).trans hk)⟩

end IdealPrime.Nonprime
