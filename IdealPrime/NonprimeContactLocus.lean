import IdealPrime.NonprimeActualApex
import IdealPrime.NonprimeFourLink

/-! Actual listed face supports distinguish the positive face and edge contacts. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius
open scoped BigOperators

theorem ideal_positive_lift_face_support_iff {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (S : Finset (Fin N.V)) (c : Fin N.V → ℝ) (hc : ∀ i ∈ S, 0 < c i) :
    FixedSep.mink (idealFaceOutwardNormal R f) (∑ i ∈ S, c i • R.vec i) = 0 ↔
      S ⊆ faceVerts f := by
  let n := idealFaceOutwardNormal R f
  obtain ⟨_,ha,hb,hc',hoff⟩ := ideal_face_outward_normal hN R hR hf
  have hz (j : Fin N.V) (hj : j ∈ faceVerts f) : FixedSep.mink n (R.vec j) = 0 := by
    simp only [faceVerts,Finset.mem_insert,Finset.mem_singleton] at hj
    rw [mink_comm]
    rcases hj with rfl | rfl | rfl
    exacts [ha,hb,hc']
  have hneg (j : Fin N.V) (hj : j ∉ faceVerts f) : FixedSep.mink n (R.vec j) < 0 := by
    apply hoff
    simpa only [OffFace,faceVerts,Finset.mem_insert,Finset.mem_singleton,not_or] using hj
  let L : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := FixedSep.mink n
      map_add' := fun x y => by simp only [FixedSep.mink,Pi.add_apply]; ring
      map_smul' := fun a x => mink_smul_right a n x }
  have hsum : FixedSep.mink n (∑ i ∈ S, c i • R.vec i) =
      ∑ i ∈ S, c i * FixedSep.mink n (R.vec i) := by
    change L (∑ i ∈ S, c i • R.vec i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => mink_smul_right (c i) n _
  change FixedSep.mink n _ = 0 ↔ _
  rw [hsum]
  constructor
  · intro he i hi
    by_contra hif
    classical
    have hterm (j : Fin N.V) (hj : j ∈ S) : c j * FixedSep.mink n (R.vec j) ≤ 0 := by
      by_cases hjf : j ∈ faceVerts f
      · rw [hz j hjf,mul_zero]
      · exact (mul_neg_of_pos_of_neg (hc j hj) (hneg j hjf)).le
    have hrest := Finset.sum_nonpos (s := S.erase i)
      (fun j hj => hterm j (Finset.mem_of_mem_erase hj))
    have hsplit := Finset.sum_erase_add S (fun j => c j * FixedSep.mink n (R.vec j)) hi
    linarith only [he,hrest,hsplit,mul_neg_of_pos_of_neg (hc i hi) (hneg i hif)]
  · intro h
    exact Finset.sum_eq_zero fun i hi => by rw [hz i (h hi),mul_zero]

theorem ideal_equal_positive_lifts_same_exposed_labels {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {S T : Finset (Fin N.V)} {s t : Fin N.V → ℝ}
    (hs : ∀ i ∈ S, 0 < s i) (ht : ∀ i ∈ T, 0 < t i)
    (hS : ∀ i ∉ S, ∃ f ∈ N.faces, S ⊆ faceVerts f ∧ i ∉ faceVerts f)
    (hT : ∀ i ∉ T, ∃ f ∈ N.faces, T ⊆ faceVerts f ∧ i ∉ faceVerts f)
    (he : (∑ i ∈ S, s i • R.vec i) = ∑ i ∈ T, t i • R.vec i) : S = T := by
  have hfaces (f : Fin N.V × Fin N.V × Fin N.V) (hf : f ∈ N.faces) :
      S ⊆ faceVerts f ↔ T ⊆ faceVerts f := by
    rw [← ideal_positive_lift_face_support_iff hN R hR hf S s hs,
      ← ideal_positive_lift_face_support_iff hN R hR hf T t ht,he]
  apply Finset.Subset.antisymm
  · intro i hi
    by_contra h
    obtain ⟨f,hf,hTf,hif⟩ := hT i h
    exact hif ((hfaces f hf).mpr hTf hi)
  · intro i hi
    by_contra h
    obtain ⟨f,hf,hSf,hif⟩ := hS i h
    exact hif ((hfaces f hf).mp hSf hi)

theorem degree_four_arc_edge_exposed {N : Net} (hN : N.ClosedOriented) {i j l : Fin N.V}
    (hjl : (j,l) ∈ N.linkArcs i) (hLi : N.linkCycleB i = true) (hi : N.deg i = 4) :
    ∀ x ∉ ({i,j} : Finset (Fin N.V)),
      ∃ f ∈ N.faces, ({i,j} : Finset (Fin N.V)) ⊆ faceVerts f ∧ x ∉ faceVerts f := by
  intro x hx
  have hx' : x ≠ i ∧ x ≠ j := by simpa using hx
  obtain ⟨o,hlo⟩ := exists_linkArcs_of_end hN hjl
  obtain ⟨p,hop⟩ := exists_linkArcs_of_end hN hlo
  obtain ⟨hpj,hnodup⟩ := degree_four_link_close hN hLi hi hjl hlo hop
  have hlp : l ≠ p := by simp at hnodup; tauto
  by_cases hl : x = l
  · have hp : x ≠ p := hl ▸ hlp
    rcases (mem_linkArcs_iff hN).mp hpj with hf | hf | hf
    · exact ⟨(i,p,j),hf,by simp [faceVerts,Finset.insert_subset_iff],
        by simp [faceVerts,hx'.1,hx'.2,hp]⟩
    · exact ⟨(j,i,p),hf,by simp [faceVerts,Finset.insert_subset_iff],
        by simp [faceVerts,hx'.1,hx'.2,hp]⟩
    · exact ⟨(p,j,i),hf,by simp [faceVerts,Finset.insert_subset_iff],
        by simp [faceVerts,hx'.1,hx'.2,hp]⟩
  · rcases (mem_linkArcs_iff hN).mp hjl with hf | hf | hf
    · exact ⟨(i,j,l),hf,by simp [faceVerts,Finset.insert_subset_iff],
        by simp [faceVerts,hx'.1,hx'.2,hl]⟩
    · exact ⟨(l,i,j),hf,by simp [faceVerts],
        by simp [faceVerts,hx'.1,hx'.2,hl]⟩
    · exact ⟨(j,l,i),hf,by simp [faceVerts,Finset.insert_subset_iff],
        by simp [faceVerts,hx'.1,hx'.2,hl]⟩

end IdealPrime.Nonprime
