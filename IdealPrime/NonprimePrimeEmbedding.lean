import IdealPrime.CoreReal
import IdealPrime.NonprimeExposedHulls
import FixedSep.Nondeg

/-! The Klein triangles of a strictly convex ideal realization embed. -/
namespace IdealPrime.Nonprime

open FiniteRadius
open scoped BigOperators

theorem klein_triangle_affineIndependent (p : Fin 3 → Fin 4 → ℝ)
    (ht : ∀ i, 0 < p i 3) (hn : ∀ i, FixedSep.mink (p i) (p i) = 0)
    (hG : ∀ i j, i ≠ j → FixedSep.mink (p i) (p j) = -1) :
    AffineIndependent ℝ (klein ∘ p) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hcomb i
  rw [Finset.weightedVSub_eq_linear_combination Finset.univ hw] at hcomb
  let c (j : Fin 3) := w j / p j 3
  have hspace (j k : Fin 3) :
      c j * p j (Fin.castSucc k) = w j * klein (p j) k := by
    simp only [c,klein]
    ring
  have htime (j : Fin 3) : c j * p j 3 = w j := div_mul_cancel₀ _ (ht j).ne'
  have hz : ∑ j, c j • p j = 0 := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      change (∑ k, c k * p k 3) = 0
      simpa only [htime] using hw
    · simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,hspace,Function.comp_apply]
        using congrFun hcomb k
  have hpair (j : Fin 3) : ∑ k, c k * FixedSep.mink (p j) (p k) = 0 := by
    have h := congrArg (FixedSep.mink (p j)) hz
    simp only [FixedSep.mink,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h ⊢
    linear_combination h
  have h0 := hpair 0
  have h1 := hpair 1
  have h2 := hpair 2
  simp only [Fin.sum_univ_three,hn,hG 0 1 (by decide),hG 0 2 (by decide),mul_zero] at h0
  simp only [Fin.sum_univ_three,hn,hG 1 0 (by decide),hG 1 2 (by decide),mul_zero] at h1
  simp only [Fin.sum_univ_three,hn,hG 2 0 (by decide),hG 2 1 (by decide),mul_zero] at h2
  have z0 : c 0 = 0 := by linarith only [h0,h1,h2]
  have z1 : c 1 = 0 := by linarith only [h0,h1,h2]
  have z2 : c 2 = 0 := by linarith only [h0,h1,h2]
  have hz' : ∀ j, c j = 0 := by
    intro j
    fin_cases j
    · exact z0
    · exact z1
    · exact z2
  rw [← htime i,hz' i,zero_mul]

private theorem faceDet_eq_zero_on_face {N : Net} (R : FixedSep.IdealRealization N)
    (f : Fin N.V × Fin N.V × Fin N.V) {v : Fin N.V} (hv : v ∈ faceVerts f) :
    FixedSep.faceDet R f v = 0 := by
  simp only [faceVerts,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact Matrix.det_zero_of_row_eq (i := (3 : Fin 4)) (j := 0) (by decide) rfl
  · exact Matrix.det_zero_of_row_eq (i := (3 : Fin 4)) (j := 1) (by decide) rfl
  · exact Matrix.det_zero_of_row_eq (i := (3 : Fin 4)) (j := 2) (by decide) rfl

theorem ideal_strictlyConvex_face_hull_inter_vertices {N : Net}
    (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (U : Finset (Fin N.V)) :
    hull R.vec (faceVerts f) ∩ hull R.vec U = hull R.vec (faceVerts f ∩ U) := by
  let n := faceNormal (R.vec f.1) (R.vec f.2.1) (R.vec f.2.2)
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun q => n 0 * q 0 + n 1 * q 1 + n 2 * q 2
      map_add' := by intro q r; simp only [Pi.add_apply]; ring
      map_smul' := by intro s q; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  let P (v : Fin N.V) := klein (R.vec v)
  have hscale (v : Fin N.V) :
      R.vec v 3 * (L (P v) - n 3) = FixedSep.faceDet R f v := by
    rw [FixedSep.faceDet,← mink_faceNormal]
    change R.vec v 3 *
      (n 0 * (R.vec v 0 / R.vec v 3) + n 1 * (R.vec v 1 / R.vec v 3) +
        n 2 * (R.vec v 2 / R.vec v 3) - n 3) = FixedSep.mink n (R.vec v)
    unfold FixedSep.mink
    field_simp [(R.future v).ne']
  have hplane (v) (hv : v ∈ faceVerts f) : L (P v) = n 3 := by
    have he := (hscale v).trans (faceDet_eq_zero_on_face R f hv)
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (R.future v).ne')
  have hoff (v) (hv : v ∉ faceVerts f) : n 3 < L (P v) := by
    have hnot : FixedSep.OffFace f v := by
      simpa only [faceVerts,Finset.mem_insert,Finset.mem_singleton,not_or,FixedSep.OffFace] using hv
    have hd := hR f hf v hnot
    rw [← hscale v] at hd
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (R.future v)).mp hd)
  have hge (v) : n 3 ≤ L (P v) := by
    by_cases hv : v ∈ faceVerts f
    · exact (hplane v hv).ge
    · exact (hoff v hv).le
  have heq (v) : L (P v) = n 3 ↔ v ∈ faceVerts f :=
    ⟨fun he => by_contra fun hv => (ne_of_gt (hoff v hv)) he, hplane v⟩
  have hsep := finite_hulls_inter_of_separator P U (faceVerts f) L (n 3)
    (fun v _ => hge v) (fun v hv => (hplane v hv).le) (fun v _ => heq v)
  simpa only [hull,Set.inter_comm,Finset.inter_comm] using hsep

theorem ideal_strictlyConvex_face_hulls_inter {N : Net}
    (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces)
    (g : Fin N.V × Fin N.V × Fin N.V) :
    hull R.vec (faceVerts f) ∩ hull R.vec (faceVerts g) =
      hull R.vec (faceVerts f ∩ faceVerts g) :=
  ideal_strictlyConvex_face_hull_inter_vertices R hR hf (faceVerts g)

theorem ideal_faces_affineIndependent {N : Net} (hN : N.ClosedOriented)
    (R : FixedSep.IdealRealization N) :
    ∀ f ∈ N.faces, AffineIndependent ℝ ![klein (R.vec f.1),klein (R.vec f.2.1),klein (R.vec f.2.2)] := by
  intro f hf
  obtain ⟨hab,hbc,hca⟩ := FixedSep.Nondeg.face_adj hN hf
  have hba := hab.symm
  have hcb := hbc.symm
  have hac := hca.symm
  let v : Fin 3 → Fin N.V := ![f.1,f.2.1,f.2.2]
  have hprods (i j : Fin 3) (hij : i ≠ j) :
      FixedSep.mink (R.vec (v i)) (R.vec (v j)) = -1 := by
    apply R.equilateral
    fin_cases i <;> fin_cases j <;> simp_all [v]
  have ha := klein_triangle_affineIndependent (R.vec ∘ v) (fun j => R.future (v j))
    (fun j => R.null (v j)) hprods
  have hv : klein ∘ (R.vec ∘ v) = ![klein (R.vec f.1),klein (R.vec f.2.1),klein (R.vec f.2.2)] := by
    funext i
    fin_cases i <;> rfl
  rwa [hv] at ha

theorem ideal_strictlyConvex_embedded {N : Net} (hN : N.ClosedOriented)
    (R : FixedSep.IdealRealization N) (hR : FixedSep.StrictlyConvex R) :
    Embedded N R.vec := by
  refine ⟨ideal_faces_affineIndependent hN R,?_⟩
  intro f hf g _
  exact (ideal_strictlyConvex_face_hulls_inter R hR hf g).subset

theorem idealPrime_embedded (N : Net) (hN : N.IsPrimeSixNet) :
    ∃ R : FixedSep.IdealRealization N, FixedSep.StrictlyConvex R ∧ Embedded N R.vec := by
  obtain ⟨R,hR⟩ := IdealPrime.idealPrime N hN
  exact ⟨R,hR,ideal_strictlyConvex_embedded hN.1 R hR⟩

end IdealPrime.Nonprime
