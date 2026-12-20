import IdealPrime.NonprimeClosedBranchContact
import IdealPrime.NonprimeContactLocus
import IdealPrime.NonprimeHomogeneousSeparator

/-! Exact closed intersections of branch hulls with different active contact labels. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius BigOperators

set_option maxHeartbeats 850000 in
theorem ideal_exposed_label_hulls_inter {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : StrictlyConvex R) (S T : Finset (Fin N.V))
    (hT : ∀ i ∉ T, ∃ f ∈ N.faces, T ⊆ faceVerts f ∧ i ∉ faceVerts f) :
    hull R.vec S ∩ hull R.vec T = hull R.vec (S ∩ T) := by
  classical
  let I := {i : Fin N.V // i ∉ T}
  have hen (i : I) : ∃ f ∈ N.faces, T ⊆ faceVerts f ∧ i.val ∉ faceVerts f := hT i.val i.property
  choose f hf hcont hnot using hen
  let F (i : I) := idealFaceOutwardNormal R (f i)
  let n := ∑ i : I, F i
  have hs (i : I) (v : Fin N.V) :
      FixedSep.mink (F i) (R.vec v) ≤ 0 ∧
        (FixedSep.mink (F i) (R.vec v) = 0 ↔ v ∈ faceVerts (f i)) := by
    obtain ⟨_,hA,hB,hC,hOff⟩ := ideal_face_outward_normal hN R hR (hf i)
    by_cases hm : v ∈ faceVerts (f i)
    · have he : FixedSep.mink (F i) (R.vec v) = 0 := by
        simp only [faceVerts,Finset.mem_insert,Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        exacts [(mink_comm _ _).trans hA,(mink_comm _ _).trans hB,(mink_comm _ _).trans hC]
      exact ⟨he.le,iff_of_true he hm⟩
    · have hv : OffFace (f i) v := by
        simpa only [faceVerts,Finset.mem_insert,Finset.mem_singleton,not_or,OffFace] using hm
      exact ⟨(hOff v hv).le,iff_of_false (hOff v hv).ne hm⟩
  have hsum (v : Fin N.V) : FixedSep.mink n (R.vec v) = ∑ i : I, FixedSep.mink (F i) (R.vec v) := by
    simp only [n,FixedSep.mink,Finset.sum_apply,Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hn (v : Fin N.V) : FixedSep.mink n (R.vec v) ≤ 0 :=
    (hsum v).trans_le (Finset.sum_nonpos fun i _ => (hs i v).1)
  have hz (v : Fin N.V) : FixedSep.mink n (R.vec v) = 0 ↔ v ∈ T := by
    rw [hsum]
    constructor
    · intro h
      by_contra hv
      let i : I := ⟨v,hv⟩
      have he := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => (hs i v).1)).mp h i (Finset.mem_univ i)
      exact hnot i ((hs i v).2.mp he)
    · intro h
      exact Finset.sum_eq_zero fun i _ => (hs i v).2.mpr (hcont i h)
  let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => -(n 0*y 0+n 1*y 1+n 2*y 2)
      map_add' := by intro x y; simp only [Pi.add_apply]; ring
      map_smul' := by intro r y; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  have hScale (v : Fin N.V) :
      L (klein (R.vec v)) - (-n 3) = -FixedSep.mink n (R.vec v) / R.vec v 3 := by
    change -(n 0*((R.vec v) 0/(R.vec v) 3)+n 1*((R.vec v) 1/(R.vec v) 3)+
      n 2*((R.vec v) 2/(R.vec v) 3)) - (-n 3) = _
    unfold FixedSep.mink
    field_simp [(R.future v).ne']
    ring
  have hL (v : Fin N.V) : -n 3 ≤ L (klein (R.vec v)) :=
    sub_nonneg.mp ((hScale v).symm ▸ div_nonneg (neg_nonneg.mpr (hn v)) (R.future v).le)
  have hzero (v : Fin N.V) : L (klein (R.vec v)) = -n 3 ↔ v ∈ T := by
    rw [← sub_eq_zero,hScale,div_eq_zero_iff]
    simp [(R.future v).ne',hz v]
  exact finite_hulls_inter_of_separator (klein ∘ R.vec) S T L (-n 3)
    (fun v _ => hL v) (fun v hv => ((hzero v).mpr hv).le) (fun v _ => hzero v)

theorem ideal_same_contact_exposed_labels {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : StrictlyConvex R) (X q r : Fin 4 → ℝ)
    (hq : q ∈ idealUnitCore R) (hr : r ∈ idealUnitCore R)
    {s t : ℝ} {S T : Finset (Fin N.V)} {u v : Fin N.V → ℝ}
    (hS : ∀ i ∉ S, ∃ f ∈ N.faces, S ⊆ faceVerts f ∧ i ∉ faceVerts f)
    (hT : ∀ i ∉ T, ∃ f ∈ N.faces, T ⊆ faceVerts f ∧ i ∉ faceVerts f)
    (hu : ∀ i ∈ S, 0 < u i) (hv : ∀ i ∈ T, 0 < v i)
    (hqe : q = ∑ i ∈ S, u i • R.vec i) (hre : r = ∑ i ∈ T, v i • R.vec i)
    (hminq : ∀ x ∈ idealUnitCore R, s ≤ -FixedSep.mink X x ∧ (-FixedSep.mink X x = s ↔ x = q))
    (hminr : ∀ x ∈ idealUnitCore R, t ≤ -FixedSep.mink X x ∧ (-FixedSep.mink X x = t ↔ x = r)) :
    S = T := by
  have hs : -FixedSep.mink X q = s := ((hminq q hq).2).mpr rfl
  have ht : -FixedSep.mink X r = t := ((hminr r hr).2).mpr rfl
  have he : s = t := le_antisymm (ht ▸ (hminq r hr).1) (hs ▸ (hminr q hq).1)
  have hql : r = q := (hminq r hr).2.mp (ht.trans he.symm)
  exact ideal_equal_positive_lifts_same_exposed_labels hN R hR hu hv hS hT (hqe.symm.trans (hql.symm.trans hre))

theorem ideal_distinct_branches_closed_inter {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : StrictlyConvex R) (U V : Set (Fin 3 → ℝ))
    (S T : Finset (Fin N.V))
    (hT : ∀ i ∉ T, ∃ f ∈ N.faces, T ⊆ faceVerts f ∧ i ∉ faceVerts f)
    (hU : convexHull ℝ (Set.range (klein ∘ R.vec)) ∩ U = hull R.vec S)
    (hV : convexHull ℝ (Set.range (klein ∘ R.vec)) ∩ V = hull R.vec T)
    (A B : Finset (Fin N.V) → Prop) (hdist : ∀ M, A M → B M → False)
    (hUE : ∀ M, A M → ∀ i ∉ M, ∃ f ∈ N.faces, M ⊆ faceVerts f ∧ i ∉ faceVerts f)
    (hVE : ∀ M, B M → ∀ i ∉ M, ∃ f ∈ N.faces, M ⊆ faceVerts f ∧ i ∉ faceVerts f)
    (hu : ∀ X : Fin 4 → ℝ, 0 < X 3 → klein X ∈ U →
      klein X ∉ convexHull ℝ (Set.range (klein ∘ R.vec)) →
      ∃ M, A M ∧ ∃ q ∈ idealUnitCore R, ∃ h : ℝ, ∃ s : Fin N.V → ℝ,
        (∀ i ∈ M, 0 < s i) ∧ q = (∑ i ∈ M, s i • R.vec i) ∧
        ∀ x ∈ idealUnitCore R, h ≤ -FixedSep.mink X x ∧ (-FixedSep.mink X x = h ↔ x = q))
    (hv : ∀ X : Fin 4 → ℝ, 0 < X 3 → klein X ∈ V →
      klein X ∉ convexHull ℝ (Set.range (klein ∘ R.vec)) →
      ∃ M, B M ∧ ∃ q ∈ idealUnitCore R, ∃ h : ℝ, ∃ s : Fin N.V → ℝ,
        (∀ i ∈ M, 0 < s i) ∧ q = (∑ i ∈ M, s i • R.vec i) ∧
        ∀ x ∈ idealUnitCore R, h ≤ -FixedSep.mink X x ∧ (-FixedSep.mink X x = h ↔ x = q)) :
    U ∩ V = hull R.vec (S ∩ T) := by
  rw [← ideal_exposed_label_hulls_inter hN R hR S T hT,← hU,← hV]
  apply Set.Subset.antisymm
  · rintro y ⟨hyU,hyV⟩
    suffices hm : y ∈ convexHull ℝ (Set.range (klein ∘ R.vec)) from ⟨⟨hm,hyU⟩,⟨hm,hyV⟩⟩
    by_contra hy
    let X : Fin 4 → ℝ := ![y 0,y 1,y 2,1]
    have hX : klein X = y := by funext j; fin_cases j <;> simp [klein,X]
    have hXt : 0 < X 3 := by change (0 : ℝ) < 1; norm_num
    obtain ⟨M,hM,q,hq,s,a,ha,hqa,hminq⟩ := hu X hXt (hX.symm ▸ hyU) (hX.symm ▸ hy)
    obtain ⟨J,hJ,r,hr,t,b,hb,hrb,hminr⟩ := hv X hXt (hX.symm ▸ hyV) (hX.symm ▸ hy)
    have he := ideal_same_contact_exposed_labels hN R hR X q r hq hr (hUE M hM) (hVE J hJ)
      ha hb hqa hrb hminq hminr
    exact hdist M hM (he.symm ▸ hJ)
  · rintro y ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩
    exact ⟨h₁,h₂⟩

end IdealPrime.Nonprime
