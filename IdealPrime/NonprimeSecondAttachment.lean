import IdealPrime.NonprimeSecondApex
import IdealPrime.NonprimeExposedHulls

/-! The closed core and seam intersections of the second tetrahedron. -/
namespace IdealPrime.Nonprime

open FixedSep FixedSep.Nondeg FiniteRadius

private noncomputable def kleinSeparator (n : Fin 4 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun y := -(n 0 * y 0 + n 1 * y 1 + n 2 * y 2)
  map_add' y z := by simp only [Pi.add_apply]; ring
  map_smul' a y := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private theorem klein_separator_level (n x : Fin 4 → ℝ) (hx : 0 < x 3) :
    kleinSeparator n (klein x) - (-n 3) = -FixedSep.mink n x / x 3 := by
  change -(n 0 * (x 0 / x 3) + n 1 * (x 1 / x 3) + n 2 * (x 2 / x 3)) - (-n 3) = _
  unfold FixedSep.mink
  field_simp
  ring

private theorem klein_separator_signs (n x : Fin 4 → ℝ) (hx : 0 < x 3) :
    (-n 3 ≤ kleinSeparator n (klein x) ↔ FixedSep.mink n x ≤ 0) ∧
    (kleinSeparator n (klein x) ≤ -n 3 ↔ 0 ≤ FixedSep.mink n x) ∧
    (kleinSeparator n (klein x) = -n 3 ↔ FixedSep.mink n x = 0) := by
  have h := klein_separator_level n x hx
  have hlo : 0 ≤ kleinSeparator n (klein x) - (-n 3) ↔ FixedSep.mink n x ≤ 0 := by
    rw [h,le_div_iff₀ hx,zero_mul,neg_nonneg]
  have hhi : kleinSeparator n (klein x) - (-n 3) ≤ 0 ↔ 0 ≤ FixedSep.mink n x := by
    rw [h,div_le_iff₀ hx,zero_mul,neg_nonpos]
  have lo := sub_nonneg.symm.trans hlo
  have hi := sub_nonpos.symm.trans hhi
  refine ⟨lo,hi,?_⟩
  exact le_antisymm_iff.trans ((and_congr hi lo).trans (and_comm.trans le_antisymm_iff.symm))

private theorem hull_inter_two_sections {ι : Type*} (P : ι → Fin 3 → ℝ)
    (S U S₀ U₀ : Finset ι) (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (b : ℝ)
    (hS₀ : S₀ ⊆ S) (hU₀ : U₀ ⊆ U) (hsub : U₀ ⊆ S₀)
    (hS : ∀ i ∈ S, b ≤ L (P i)) (hU : ∀ i ∈ U, L (P i) ≤ b)
    (heS : ∀ i ∈ S, L (P i) = b ↔ i ∈ S₀)
    (heU : ∀ i ∈ U, L (P i) = b ↔ i ∈ U₀) :
    convexHull ℝ (P '' (S : Set ι)) ∩ convexHull ℝ (P '' (U : Set ι)) =
      convexHull ℝ (P '' (U₀ : Set ι)) := by
  have hsectionS := finite_hull_exposed_section P S S₀ L b hS₀ hS heS
  have hsectionU := finite_hull_exposed_section P U U₀ (-L) (-b) hU₀
    (fun i hi => by simpa using hU i hi)
    (fun i hi => by simpa using heU i hi)
  apply Set.Subset.antisymm
  · rintro y ⟨hyS,hyU⟩
    have hlo := (convexHull_min
      (show P '' (S : Set ι) ⊆ L ⁻¹' Set.Ici b from by
        rintro _ ⟨i,hi,rfl⟩; exact hS i hi)
      ((convex_Ici b).linear_preimage L)) hyS
    have hhi := (convexHull_min
      (show P '' (U : Set ι) ⊆ L ⁻¹' Set.Iic b from by
        rintro _ ⟨i,hi,rfl⟩; exact hU i hi)
      ((convex_Iic b).linear_preimage L)) hyU
    have hz : L y = b := le_antisymm hhi hlo
    rw [← hsectionU]
    exact ⟨hyU,by simp [hz]⟩
  · intro y hy
    exact ⟨convexHull_mono (Set.image_mono (hsub.trans hS₀)) hy,
      convexHull_mono (Set.image_mono hU₀) hy⟩

theorem ideal_second_attachment_intersections {N : Net} (hN : N.ClosedOriented)
    (R : IdealRealization N) (hR : FixedSep.StrictlyConvex R)
    {f : Fin N.V × Fin N.V × Fin N.V} (hf : f ∈ N.faces) :
    let A := klein (R.vec f.1)
    let B := klein (R.vec f.2.1)
    let C := klein (R.vec f.2.2)
    let d := outwardApex (R.vec f.1) (R.vec f.2.1) (R.vec f.2.2) (idealFaceOutwardNormal R f)
    let D := klein d
    let E := klein (reflectedApex (R.vec f.1) (R.vec f.2.1) d (R.vec f.2.2))
    let second := convexHull ℝ ({E,D,A,B} : Set (Fin 3 → ℝ))
    convexHull ℝ (Set.range (klein ∘ R.vec)) ∩ second =
        convexHull ℝ ({A,B} : Set (Fin 3 → ℝ)) ∧
      convexHull ℝ ({C,D,A,B} : Set (Fin 3 → ℝ)) ∩ second =
        convexHull ℝ ({D,A,B} : Set (Fin 3 → ℝ)) := by
  classical
  intro A B C d D E second
  let n := idealFaceOutwardNormal R f
  let e := reflectedApex (R.vec f.1) (R.vec f.2.1) d (R.vec f.2.2)
  let M := e - R.vec f.2.2
  let ι := Option (Option (Fin N.V))
  let old : Fin N.V → ι := fun v => some (some v)
  let p : ι → Fin 4 → ℝ := fun i => i.elim e (fun j => j.elim d R.vec)
  let P := klein ∘ p
  let a : ι := old f.1
  let b : ι := old f.2.1
  let c : ι := old f.2.2
  let J : ι := some none
  let K : ι := none
  let core := Finset.univ.image old
  let edge : Finset ι := {a,b}
  let face := insert c edge
  let seam := insert J edge
  let first := insert c seam
  let next := insert K seam
  obtain ⟨_,hna,hnb,hnc,hoff⟩ := ideal_face_outward_normal hN R hR hf
  obtain ⟨_,hdt,_,_,_,hnd⟩ := ideal_face_outward_apex hN R hR hf
  obtain ⟨_,het,_,_,_,hne⟩ := ideal_face_second_apex hN R hR hf
  obtain ⟨hma,hmb,hmd,hmc,hme⟩ := ideal_second_seam_separator hN R hR hf
  obtain ⟨hab,hbc,hca⟩ := (closedOriented_parts hN).2.2 f hf
  have old_inj {v w : Fin N.V} : old v = old w ↔ v = w :=
    ⟨fun h => Option.some.inj (Option.some.inj h),congrArg old⟩
  have d_ne_old (v : Fin N.V) : J ≠ old v := by
    intro h
    have he : (none : Option (Fin N.V)) = some v := Option.some.inj h
    cases he
  have old_ne_e (v : Fin N.V) : old v ≠ K := by
    intro h
    have he : (some (some v) : Option (Option (Fin N.V))) = none := h
    cases he
  have hnt : ∀ i, 0 < p i 3 := by
    rintro (i | i)
    · exact het
    · cases i with
      | none => exact hdt
      | some v => exact R.future v
  have hnA : FixedSep.mink n (p a) = 0 := (mink_comm _ _).trans hna
  have hnB : FixedSep.mink n (p b) = 0 := (mink_comm _ _).trans hnb
  have hnC : FixedSep.mink n (p c) = 0 := (mink_comm _ _).trans hnc
  have hnD : 0 < FixedSep.mink n (p J) := hnd
  have hnE : 0 < FixedSep.mink n (p K) := by
    change 0 < FixedSep.mink n e
    rw [show FixedSep.mink n e = Real.sqrt (3/2) from hne]
    positivity
  have hcore (i : ι) : i ∈ core ↔ ∃ v, old v = i := by
    simp only [core,Finset.mem_image,Finset.mem_univ,true_and]
  have hfacecore : face ⊆ core := by
    intro i hi
    simp only [face,edge,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> exact (hcore _).mpr ⟨_,rfl⟩
  have hedgenext : edge ⊆ next := by
    intro i hi
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi)
  have hedgeface : edge ⊆ face := fun _ hi => Finset.mem_insert_of_mem hi
  have hcoreSigns (i : ι) (hi : i ∈ core) : FixedSep.mink n (p i) ≤ 0 ∧
      (FixedSep.mink n (p i) = 0 ↔ i ∈ face) := by
    obtain ⟨v,rfl⟩ := (hcore i).mp hi
    have heq : old v ∈ face ↔ v = f.2.2 ∨ v = f.1 ∨ v = f.2.1 := by
      simp only [face,edge,c,a,b,Finset.mem_insert,Finset.mem_singleton,old_inj]
    by_cases hv : old v ∈ face
    · have hz : FixedSep.mink n (p (old v)) = 0 := by
        rcases heq.mp hv with rfl | rfl | rfl
        · exact hnC
        · exact hnA
        · exact hnB
      exact ⟨hz.le,iff_of_true hz hv⟩
    · have ho : OffFace f v := by
        rw [heq] at hv
        simpa [OffFace,not_or,and_comm,and_left_comm,and_assoc] using hv
      have hl : FixedSep.mink n (p (old v)) < 0 := hoff v ho
      exact ⟨hl.le,iff_of_false hl.ne hv⟩
  have hnextSigns (i : ι) (hi : i ∈ next) : 0 ≤ FixedSep.mink n (p i) ∧
      (FixedSep.mink n (p i) = 0 ↔ i ∈ edge) := by
    simp only [next,seam,edge,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨hnE.le,by simp [hnE.ne',edge,K,a,b,old]⟩
    · exact ⟨hnD.le,by simp [hnD.ne',edge,a,b,d_ne_old]⟩
    · exact ⟨hnA.ge,by simp [hnA,edge]⟩
    · exact ⟨hnB.ge,by simp [hnB,edge]⟩
  have hope := hull_inter_two_sections P core next face edge (kleinSeparator n) (-n 3)
    hfacecore hedgenext hedgeface
    (fun i hi => (klein_separator_signs n (p i) (hnt i)).1.mpr (hcoreSigns i hi).1)
    (fun i hi => (klein_separator_signs n (p i) (hnt i)).2.1.mpr (hnextSigns i hi).1)
    (fun i hi => (klein_separator_signs n (p i) (hnt i)).2.2.trans (hcoreSigns i hi).2)
    (fun i hi => (klein_separator_signs n (p i) (hnt i)).2.2.trans (hnextSigns i hi).2)
  have hs₁ (i : ι) (hi : i ∈ first) : FixedSep.mink M (p i) ≤ 0 ∧
      (FixedSep.mink M (p i) = 0 ↔ i ∈ next) := by
    simp only [first,seam,edge,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨by change FixedSep.mink M (R.vec f.2.2) ≤ 0; rw [hmc]; norm_num,
        by change FixedSep.mink M (R.vec f.2.2) = 0 ↔ c ∈ next
           rw [hmc]
           simp [next,seam,edge,c,a,b,old_ne_e,(d_ne_old _).symm,old_inj,hbc.symm,hca]⟩
    · exact ⟨hmd.le,iff_of_true hmd (by simp [next,seam])⟩
    · exact ⟨hma.le,iff_of_true hma (by simp [next,seam,edge])⟩
    · exact ⟨hmb.le,iff_of_true hmb (by simp [next,seam,edge])⟩
  have hs₂ (i : ι) (hi : i ∈ next) : 0 ≤ FixedSep.mink M (p i) := by
    simp only [next,seam,edge,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · change 0 ≤ FixedSep.mink M e
      rw [hme]
      norm_num
    · exact hmd.ge
    · exact hma.ge
    · exact hmb.ge
  have hmeet := finite_hulls_inter_of_separator P first next (kleinSeparator M) (-M 3)
    (fun i hi => (klein_separator_signs M (p i) (hnt i)).1.mpr (hs₁ i hi).1)
    (fun i hi => (klein_separator_signs M (p i) (hnt i)).2.1.mpr (hs₂ i hi))
    (fun i hi => (klein_separator_signs M (p i) (hnt i)).2.2.trans (hs₁ i hi).2)
  have hi : first ∩ next = seam := by
    ext i
    simp only [first,next,Finset.mem_inter,Finset.mem_insert]
    have hnk : c ≠ K := by simp [c,K,old]
    constructor
    · rintro ⟨he | h, ht⟩
      · rcases ht with he' | h'
        · exact (hnk (he.symm.trans he')).elim
        · exact h'
      · exact h
    · exact fun h => ⟨Or.inr h,Or.inr h⟩
  have hcoreP : P '' (core : Set ι) = Set.range (klein ∘ R.vec) := by
    ext y
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨v,rfl⟩ := (hcore i).mp hi
      exact ⟨v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨old v,(hcore _).mpr ⟨v,rfl⟩,rfl⟩
  have hedgeP : P '' (edge : Set ι) = {A,B} := by
    simp only [edge,Finset.coe_insert,Finset.coe_singleton,Set.image_insert_eq,Set.image_singleton]
    rfl
  have hseamP : P '' (seam : Set ι) = {D,A,B} := by
    rw [show (seam : Set ι) = insert J (edge : Set ι) from Finset.coe_insert J edge,
      Set.image_insert_eq,hedgeP]
    rfl
  have hfirstP : P '' (first : Set ι) = {C,D,A,B} := by
    rw [show (first : Set ι) = insert c (seam : Set ι) from Finset.coe_insert c seam,
      Set.image_insert_eq,hseamP]
    rfl
  have hnextP : P '' (next : Set ι) = {E,D,A,B} := by
    rw [show (next : Set ι) = insert K (seam : Set ι) from Finset.coe_insert K seam,
      Set.image_insert_eq,hseamP]
    rfl
  rw [hcoreP,hnextP,hedgeP] at hope
  rw [hi,hfirstP,hnextP,hseamP] at hmeet
  exact ⟨hope,hmeet⟩

end IdealPrime.Nonprime
