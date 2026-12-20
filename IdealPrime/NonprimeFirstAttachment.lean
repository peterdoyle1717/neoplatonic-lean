import IdealPrime.NonprimeActualApex
import IdealPrime.NonprimeExposedHulls

/-! The first outward ideal tetrahedron meets the closed Klein core in its attaching face. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius

private noncomputable def kleinOutwardSeparator (n : Fin 4 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun y := -(n 0 * y 0 + n 1 * y 1 + n 2 * y 2)
  map_add' y z := by simp only [Pi.add_apply]; ring
  map_smul' a y := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private theorem klein_outward_separator_height (n x : Fin 4 → ℝ) (hx : 0 < x 3) :
    kleinOutwardSeparator n (klein x) - (-n 3) = -FixedSep.mink n x / x 3 := by
  change -(n 0 * (x 0 / x 3) + n 1 * (x 1 / x 3) + n 2 * (x 2 / x 3)) - (-n 3) = _
  unfold FixedSep.mink
  field_simp
  ring

theorem ideal_first_attachment_inter {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    let d := outwardApex (R.vec f.1) (R.vec f.2.1) (R.vec f.2.2) (idealFaceOutwardNormal R f)
    let triangle := (klein ∘ R.vec) '' (faceVerts f : Set (Fin N.V))
    convexHull ℝ (Set.range (klein ∘ R.vec)) ∩ convexHull ℝ (insert (klein d) triangle) =
      convexHull ℝ triangle := by
  classical
  intro d triangle
  let n := idealFaceOutwardNormal R f
  let P : Option (Fin N.V) → Fin 3 → ℝ := fun i =>
    i.elim (klein d) (klein ∘ R.vec)
  let core : Finset (Option (Fin N.V)) := Finset.univ.image some
  let seam : Finset (Option (Fin N.V)) := (faceVerts f).image some
  let tet := insert none seam
  obtain ⟨_,ha,hb,hc,hoff⟩ := ideal_face_outward_normal hN R hR hf
  obtain ⟨_,hdtime,_,_,_,hdpos⟩ := ideal_face_outward_apex hN R hR hf
  have hface (v : Fin N.V) (hv : v ∈ faceVerts f) : FixedSep.mink n (R.vec v) = 0 := by
    simp only [faceVerts,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (mink_comm _ _).trans ha
    · exact (mink_comm _ _).trans hb
    · exact (mink_comm _ _).trans hc
  have hvertex (v : Fin N.V) :
      -n 3 ≤ kleinOutwardSeparator n (P (some v)) ∧
      (kleinOutwardSeparator n (P (some v)) = -n 3 ↔ v ∈ faceVerts f) := by
    have hh := klein_outward_separator_height n (R.vec v) (R.future v)
    change kleinOutwardSeparator n (P (some v)) - (-n 3) = _ at hh
    by_cases hv : v ∈ faceVerts f
    · have he : kleinOutwardSeparator n (P (some v)) = -n 3 := by
        rw [hface v hv,neg_zero,zero_div] at hh
        exact sub_eq_zero.mp hh
      exact ⟨he.ge,iff_of_true he hv⟩
    · have hv' : OffFace f v := by simpa only [faceVerts,Finset.mem_insert,Finset.mem_singleton,
        OffFace,not_or] using hv
      have hpos : 0 < -FixedSep.mink n (R.vec v) / (R.vec v) 3 :=
        div_pos (neg_pos.mpr (hoff v hv')) (R.future v)
      have hlt : -n 3 < kleinOutwardSeparator n (P (some v)) := sub_pos.mp (hh ▸ hpos)
      exact ⟨hlt.le,iff_of_false hlt.ne' hv⟩
  have hd : kleinOutwardSeparator n (P none) < -n 3 := by
    have hh := klein_outward_separator_height n d hdtime
    change kleinOutwardSeparator n (P none) - (-n 3) = _ at hh
    have hneg : -FixedSep.mink n d / d 3 < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hdpos) hdtime
    exact sub_neg.mp (hh ▸ hneg)
  have core_labels {i : Option (Fin N.V)} : i ∈ core ↔ ∃ v, some v = i := by
    simp only [core,Finset.mem_image,Finset.mem_univ,true_and]
  have seam_labels {i : Option (Fin N.V)} : i ∈ seam ↔ ∃ v ∈ faceVerts f, some v = i := by
    simp only [seam,Finset.mem_image]
  have hcore : P '' (core : Set _) = Set.range (klein ∘ R.vec) := by
    ext y
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨v,rfl⟩ := core_labels.mp hi
      exact ⟨v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨some v,core_labels.mpr ⟨v,rfl⟩,rfl⟩
  have hseam : P '' (seam : Set _) = triangle := by
    ext y
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨v,hv,rfl⟩ := seam_labels.mp hi
      exact ⟨v,hv,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨some v,seam_labels.mpr ⟨v,hv,rfl⟩,rfl⟩
  have ht : P '' (tet : Set _) = insert (klein d) triangle := by
    ext y
    constructor
    · rintro ⟨i,hi,rfl⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hseam ▸ ⟨i,hi,rfl⟩)
    · intro hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact ⟨none,Finset.mem_insert_self _ _,rfl⟩
      · rw [← hseam] at hy
        obtain ⟨i,hi,rfl⟩ := hy
        exact ⟨i,Finset.mem_insert_of_mem hi,rfl⟩
  have hi : core ∩ tet = seam := by
    ext i
    cases i <;> simp [core_labels,seam_labels,tet,Finset.mem_inter]
  have hsep := finite_hulls_inter_of_separator P core tet (kleinOutwardSeparator n) (-n 3)
    (by
      intro i hi
      obtain ⟨v,rfl⟩ := core_labels.mp hi
      exact (hvertex v).1)
    (by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hd.le
      · obtain ⟨v,hv,rfl⟩ := seam_labels.mp hi
        exact ((hvertex v).2.mpr hv).le)
    (by
      intro i hi
      obtain ⟨v,rfl⟩ := core_labels.mp hi
      exact (hvertex v).2.trans (by simp [tet,Finset.mem_insert,seam_labels]))
  rwa [hi,hcore,hseam,ht] at hsep

end IdealPrime.Nonprime
